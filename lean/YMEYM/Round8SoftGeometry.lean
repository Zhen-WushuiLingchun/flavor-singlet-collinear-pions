import YMEYM.Round8Supplement
import YMEYM.Round8PointChart
import YMEYM.ActualVectorCyclic283YM

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275
open scoped BigOperators

private theorem rotated_filter {α : Type*} {W U : List α} (f : α → Bool) (h : W ~r U) :
    W.filter f ~r U.filter f := by
  obtain ⟨r, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_lhs => rw [← List.take_append_drop (r % W.length) W, List.filter_append]
  exact List.isRotated_append

theorem soft_rotation (pre post : List ℕ) (ℓ : ℕ) :
    (pre ++ ℓ :: post) ~r (ℓ :: (post ++ pre)) := by
  simpa only [List.cons_append] using (List.isRotated_append (l := pre) (l' := ℓ :: post))

/-- The hard part of an interval of the full cycle is an interval of the hard cycle. -/
theorem hard_infix_of_soft_infix {pre post X : List ℕ} {ℓ r : ℕ}
    (hnd : (pre ++ ℓ :: post).Nodup) (hX : X <:+: (pre ++ ℓ :: post).rotate r) :
    ∃ r', X.filter (fun a => a != ℓ) <:+: (post ++ pre).rotate r' := by
  let W := pre ++ ℓ :: post
  let H := post ++ pre
  have rW : W ~r (ℓ :: H) := soft_rotation pre post ℓ
  have hNo : ℓ ∉ H := (List.nodup_cons.mp (rW.nodup_iff.mp hnd)).1
  obtain ⟨pre', post', hh⟩ := hX
  have rX : (ℓ :: H) ~r (pre' ++ X ++ post') := rW.symm.trans ⟨r, hh.symm⟩
  have hF := rotated_filter (fun a : ℕ => a != ℓ) rX
  have hEq : H.filter (fun a => a != ℓ) = H := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hn : a ≠ ℓ := fun he => hNo (he ▸ ha)
    simp [hn]
  obtain ⟨r', hr'⟩ := hF
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, hEq,
    List.filter_append] at hr'
  exact ⟨r', _, _, hr'.symm⟩

theorem rotated_split_of_cyclic_infix {α : Type*} {W X : List α} {r : ℕ}
    (hX : X <:+: W.rotate r) : ∃ Y : List α, W ~r (X ++ Y) := by
  obtain ⟨A, B, h⟩ := hX
  have hr : W ~r (A ++ (X ++ B)) := ⟨r, by simpa only [List.append_assoc] using h.symm⟩
  exact ⟨B ++ A, by
    simpa only [List.append_assoc] using hr.trans (List.isRotated_append (l := A) (l' := X ++ B))⟩

private theorem neighbor_from_pair {H Y : List ℕ} {ℓ a : ℕ}
    (hh : H ≠ []) (hnd : (ℓ :: H).Nodup)
    (hpair : (ℓ :: H) ~r ([ℓ, a] ++ Y) ∨ (ℓ :: H) ~r ([a, ℓ] ++ Y)) :
    H.head? = some a ∨ H.getLast? = some a := by
  rcases hpair with hr | hr
  · left
    cases H with
    | nil => exact (hh rfl).elim
    | cons b V =>
      have heq := List.isRotated_next_eq hr hnd (show ℓ ∈ ℓ :: b :: V by simp)
      simpa only [List.cons_append, List.nil_append, List.next_cons_cons_eq, List.head?_cons,
        Option.some.injEq] using heq
  · right
    have hne : ℓ ≠ a := by
      intro h
      subst a
      have hbad := hr.nodup_iff.mp hnd
      simp at hbad
    have heq := List.isRotated_prev_eq hr hnd (show ℓ ∈ ℓ :: H by simp)
    rw [List.prev_getLast_cons, List.getLast_cons hh] at heq
    change H.getLast hh = List.prev (a :: ℓ :: Y) ℓ _ at heq
    rw [List.prev_cons_cons_of_ne Y ℓ a _ hne] at heq
    rw [List.getLast?_eq_getLast hh, heq]

section Fractions

variable {R K σ : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field K] [Fintype σ]

theorem regularAt_ne_zero {ev : R →+* K} {z : FractionRing R} {a : K}
    (h : RegularAt ev z a) (ha : a ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact ha (regularAt_unique ev h regularAt_zero)

private theorem dot_mom_right {F : Type*} [Field F]
    (G : Matrix σ σ F) (k : ℕ → σ → F) (u : σ → F) (w : List ℕ) :
    dot G u (mom k w) = (w.map fun a => dot G u (k a)).sum := by
  induction w with
  | nil => simp [mom_nil, dot_zero_right]
  | cons a w ih => rw [mom_cons, dot_add_right, ih]; rfl

/-- Sum of the upper-triangular entries on the positions of a word. -/
def pairMass {F : Type*} [CommRing F] (s : ℕ → ℕ → F) : List ℕ → F
  | [] => 0
  | a :: w => (w.map (s a)).sum + pairMass s w

private theorem pairMass_congr {F : Type*} [CommRing F] (s v : ℕ → ℕ → F) (w : List ℕ)
    (h : ∀ a ∈ w, ∀ b ∈ w, s a b = v a b) : pairMass s w = pairMass v w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [pairMass]
    have he : w.map (s a) = w.map (v a) := List.map_congr_left fun b hb => h a (by simp) b (by simp [hb])
    rw [he, ih fun a' ha b hb => h a' (by simp [ha]) b (by simp [hb])]

private theorem mass_eq_pairMass {F : Type*} [Field F]
    (G : Matrix σ σ F) (k : ℕ → σ → F) (hG : G.IsSymm) (w : List ℕ)
    (hn : ∀ a ∈ w, dot G (k a) (k a) = 0) :
    dot G (mom k w) (mom k w) = pairMass (fun a b => 2 * dot G (k a) (k b)) w := by
  induction w with
  | nil => simp [mom_nil, pairMass, dot_zero_left]
  | cons a w ih =>
    rw [mom_cons, dot_add_left, dot_add_right, dot_add_right, hn a (by simp), zero_add,
      dot_comm hG (mom k w) (k a), ih (fun b hb => hn b (by simp [hb])), pairMass]
    rw [← add_assoc, ← two_mul, dot_mom_right, List.sum_map_mul_left]

theorem sum_pairMass {F : Type*} [CommRing F] (s : ℕ → ℕ → F) (w : List ℕ)
    (hs : ∀ a ∈ w, ∀ b ∈ w, s a b = s b a) (hz : ∀ a ∈ w, s a a = 0) :
    (w.map fun a => (w.map fun b => s a b).sum).sum = 2 * pairMass s w := by
  induction w with
  | nil => simp [pairMass]
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, hz a (by simp), zero_add, pairMass]
    rw [List.sum_map_add]
    have he : (w.map fun b => s b a).sum = (w.map (s a)).sum := by
      congr 1
      exact List.map_congr_left fun b hb => hs _ (by simp [hb]) _ (by simp)
    rw [he, ih (fun b hb c hc => hs b (by simp [hb]) c (by simp [hc]))
      (fun b hb => hz b (by simp [hb]))]
    ring

private theorem pairMass_regular (ev : R →+* K) {s : ℕ → ℕ → FractionRing R} {v : ℕ → ℕ → K}
    (w : List ℕ) (hs : ∀ a ∈ w, ∀ b ∈ w, RegularAt ev (s a b) (v a b)) :
    RegularAt ev (pairMass s w) (pairMass v w) := by
  induction w with
  | nil => exact regularAt_zero
  | cons a w ih =>
    rw [pairMass, pairMass]
    exact (regularAt_list_sum w (s a) (v a) (fun b hb => hs a (by simp) b (by simp [hb]))).add
      (ih fun b hb c hc => hs b (by simp [hb]) c (by simp [hc]))

private theorem pairMass_filter_zero {F : Type*} [CommRing F] (s : ℕ → ℕ → F) (ℓ : ℕ)
    (hr : ∀ a, s ℓ a = 0) (hc : ∀ a, s a ℓ = 0) (X : List ℕ) :
    pairMass s X = pairMass s (X.filter (fun a => a != ℓ)) := by
  have hsum (a : ℕ) (w : List ℕ) : (w.map (s a)).sum =
      ((w.filter (fun t => t != ℓ)).map (s a)).sum := by
    induction w with
    | nil => rfl
    | cons b V ih =>
      by_cases hb : b = ℓ
      · subst b; simp [hc, ih]
      · simp [hb, ih]
  induction X with
  | nil => rfl
  | cons a X ih =>
    by_cases ha : a = ℓ
    · subst a
      have hzero : (X.map (s ℓ)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
        exact hr a
      simp [pairMass, hzero, ih]
    · simp [pairMass, ha, hsum, ih]

variable {ev : R →+* K} {ε : R} {n ℓ : ℕ}
variable {G : Matrix σ σ (FractionRing R)} {k : ℕ → σ → FractionRing R}
variable {kh : σ → FractionRing R} {pre post : List ℕ} {s0 : ℕ → ℕ → K} {t0 : ℕ → K}

private theorem mem_hard_of_mem {a : ℕ} (ha : a ∈ pre ++ ℓ :: post) (hn : a ≠ ℓ) :
    a ∈ pre ++ post := by
  simpa only [List.mem_append, List.mem_cons, hn, false_or] using ha

private theorem mem_word_of_hard {a : ℕ} (ha : a ∈ pre ++ post) : a ∈ pre ++ ℓ :: post := by
  simp only [List.mem_append, List.mem_cons] at ha ⊢
  tauto

private theorem live_of_mem
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0) {a : ℕ} (ha : a ∈ pre ++ ℓ :: post) :
    1 ≤ a ∧ a ≤ n := by
  have h' := List.mem_range'_1.mp (h.1.mem_iff.mp ha)
  omega

theorem softPath_regular_invariant
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0) (a b : ℕ)
    (ha : a ∈ pre ++ ℓ :: post) (hb : b ∈ pre ++ ℓ :: post) :
    RegularAt ev (2 * dot G (k a) (k b)) (if a = ℓ ∨ b = ℓ then 0 else s0 a b) := by
  have h' := h
  obtain ⟨_, hz, hG, hnull, _, hk, hs, ht, _, _⟩ := h'
  have hE : RegularAt ev (algebraMap R (FractionRing R) ε) 0 := by
    rw [← hz]
    exact regularAt_of_base ε
  by_cases ha' : a = ℓ
  · subst a
    rw [if_pos (Or.inl rfl)]
    by_cases hb' : b = ℓ
    · subst b
      have hℓ := live_of_mem h ha
      rw [hnull ℓ hℓ.1 hℓ.2, mul_zero]
      exact regularAt_zero
    · rw [hk, dot_smul_left, mul_left_comm]
      simpa only [zero_mul] using hE.mul (ht b (mem_hard_of_mem hb hb'))
  · by_cases hb' : b = ℓ
    · subst b
      rw [if_pos (Or.inr rfl), dot_comm hG, hk, dot_smul_left, mul_left_comm]
      simpa only [zero_mul] using hE.mul (ht a (mem_hard_of_mem ha ha'))
    · rw [if_neg (not_or_intro ha' hb')]
      exact hs a (mem_hard_of_mem ha ha') b (mem_hard_of_mem hb hb')

theorem softPath_regular_hard_channel_value
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0)
    {r : ℕ} {X : List ℕ} (hX : X <:+: (pre ++ ℓ :: post).rotate r)
    (h2 : 2 ≤ (X.filter (fun a => a != ℓ)).length)
    (h3 : (X.filter (fun a => a != ℓ)).length + 3 ≤ n) :
    pairMass s0 (X.filter (fun a => a != ℓ)) ≠ 0 ∧
      RegularAt ev (dot G (mom k X) (mom k X)) (pairMass s0 (X.filter (fun a => a != ℓ))) := by
  have h' := h
  obtain ⟨hperm, _, hG, hnull, _, _, hs, _, hhard, _⟩ := h'
  let V := X.filter (fun a => a != ℓ)
  let v : ℕ → ℕ → K := fun a b => if a = ℓ ∨ b = ℓ then 0 else s0 a b
  have hw (a : ℕ) (ha : a ∈ X) : a ∈ pre ++ ℓ :: post := List.mem_rotate.mp (hX.subset ha)
  have hv (a : ℕ) (ha : a ∈ V) : a ∈ pre ++ post := by
    obtain ⟨ha', hn⟩ := List.mem_filter.mp ha
    exact mem_hard_of_mem (hw a ha') (by simpa using hn)
  have hnd := hperm.nodup_iff.mpr List.nodup_range'
  obtain ⟨r', hr'⟩ := hard_infix_of_soft_infix hnd hX
  have hsym (a : ℕ) (ha : a ∈ V) (b : ℕ) (hb : b ∈ V) : s0 a b = s0 b a := by
    apply regularAt_unique ev (hs a (hv a ha) b (hv b hb))
    simpa only [dot_comm hG (k b) (k a)] using hs b (hv b hb) a (hv a ha)
  have hz (a : ℕ) (ha : a ∈ V) : s0 a a = 0 := by
    have hₐ := live_of_mem h (mem_word_of_hard (hv a ha))
    have ha' := hs a (hv a ha) a (hv a ha)
    rw [hnull a hₐ.1 hₐ.2, mul_zero] at ha'
    exact regularAt_unique ev ha' regularAt_zero
  have hm := hhard r' V hr' h2 h3
  rw [sum_pairMass s0 V hsym hz] at hm
  refine ⟨fun hzero => hm (by rw [hzero, mul_zero]), ?_⟩
  have hreg := pairMass_regular ev X (fun a ha b hb => softPath_regular_invariant h a b (hw a ha) (hw b hb))
  have hd := mass_eq_pairMass G k hG X (fun a ha =>
    hnull a (live_of_mem h (hw a ha)).1 (live_of_mem h (hw a ha)).2)
  rw [hd]
  change RegularAt ev (pairMass (fun a b => 2 * dot G (k a) (k b)) X) (pairMass v X) at hreg
  rw [pairMass_filter_zero v ℓ (by simp [v]) (by simp [v])] at hreg
  have heq : pairMass v V = pairMass s0 V := by
    apply pairMass_congr
    intro a ha b hb
    have hna : a ≠ ℓ := by simpa using (List.mem_filter.mp ha).2
    have hnb : b ≠ ℓ := by simpa using (List.mem_filter.mp hb).2
    simp [v, hna, hnb]
  rwa [heq] at hreg

theorem softPath_regular_hard_channel
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0)
    {r : ℕ} {X : List ℕ} (hX : X <:+: (pre ++ ℓ :: post).rotate r)
    (h2 : 2 ≤ (X.filter (fun a => a != ℓ)).length)
    (h3 : (X.filter (fun a => a != ℓ)).length + 3 ≤ n) :
    ∃ M : K, M ≠ 0 ∧ RegularAt ev (dot G (mom k X) (mom k X)) M :=
  ⟨_, softPath_regular_hard_channel_value h hX h2 h3⟩

theorem softPath_soft_pair_mass
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0) (a : ℕ)
    (ha : a ∈ pre ++ post) :
    dot G (mom k [ℓ, a]) (mom k [ℓ, a]) =
      algebraMap R (FractionRing R) ε * (2 * dot G kh (k a)) := by
  have hℓ := live_of_mem h (a := ℓ) (by simp)
  have hₐ := live_of_mem h (mem_word_of_hard ha)
  obtain ⟨_, _, hG, hnull, _, hk, _, _, _, _⟩ := h
  have hmass := mass_eq_pairMass G k hG [ℓ, a] (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hnull _ hℓ.1 hℓ.2
    · exact hnull _ hₐ.1 hₐ.2)
  rw [hmass]
  simp only [pairMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hk, dot_smul_left]
  ring

/- The hard word controls every cyclic interval except an adjacent two-leg soft
   channel and the complement of such a channel. In those cases the propagator
   is the parameter times a regular unit. -/
theorem softPath_nonzero_channels
    (h : SoftPath ev ε n G k kh pre ℓ post s0 t0) (hε : ε ≠ 0) (hn : 4 ≤ n) :
    ∀ (r : ℕ) (X : List ℕ), X <:+: (pre ++ ℓ :: post).rotate r →
      2 ≤ X.length → X.length + 2 ≤ n → dot G (mom k X) (mom k X) ≠ 0 := by
  let W := pre ++ ℓ :: post
  let H := post ++ pre
  have hlen : W.length = n := h.1.length_eq.trans (List.length_range' ..)
  have hHlen : H.length + 1 = n := by simp [W, H] at hlen ⊢; omega
  have hH : H ≠ [] := by intro he; simp [he] at hHlen; omega
  have hrot : W ~r (ℓ :: H) := soft_rotation pre post ℓ
  have hnd := h.1.nodup_iff.mpr List.nodup_range'
  have hnDH := hrot.nodup_iff.mp hnd
  have ht := h.2.2.2.2.2.2.2.1
  have hneighbor := h.2.2.2.2.2.2.2.2.2
  have hE : (algebraMap R (FractionRing R)) ε ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hε
  have hpair (P Q : List ℕ) (hpq : W ~r P ++ Q) (hp : P.length = 2) (hs : ℓ ∈ P) :
      dot G (mom k P) (mom k P) ≠ 0 := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hp
    have hm (a : ℕ) (ha : a ∈ W) (hne : a ≠ ℓ)
        (hnbor : H.head? = some a ∨ H.getLast? = some a) :
        dot G (mom k [ℓ, a]) (mom k [ℓ, a]) ≠ 0 := by
      have hah := mem_hard_of_mem ha hne
      rw [softPath_soft_pair_mass h a hah]
      exact mul_ne_zero hE (regularAt_ne_zero (ht a hah) (hneighbor a hnbor))
    have hap : a ∈ W := hpq.mem_iff.mpr (by simp)
    have hbp : b ∈ W := hpq.mem_iff.mpr (by simp)
    have hab : a ≠ b := by
      intro hh
      subst b
      have hh' := hpq.nodup_iff.mp hnd
      simp at hh'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hm b hbp (Ne.symm hab) (neighbor_from_pair hH hnDH (.inl (hrot.symm.trans hpq)))
    · have hswap : mom k [a, ℓ] = mom k [ℓ, a] := by
        simp only [mom_cons, mom_nil, add_zero]
        exact add_comm _ _
      rw [hswap]
      exact hm a hap hab (neighbor_from_pair hH hnDH (.inr (hrot.symm.trans hpq)))
  intro r X hX hl hu
  obtain ⟨Y, hr⟩ := rotated_split_of_cyclic_infix hX
  have hxy : X.length + Y.length = n := by simpa using hr.perm.length_eq.symm.trans hlen
  have hndX := (List.nodup_append.mp (hr.nodup_iff.mp hnd)).1
  by_cases hℓ : ℓ ∈ X
  · have hhardlen : (X.filter (fun a => a != ℓ)).length = X.length - 1 :=
      (congrArg List.length (hndX.erase_eq_filter ℓ)).symm.trans (List.length_erase_of_mem hℓ)
    by_cases hx2 : X.length = 2
    · exact hpair X Y hr hx2 hℓ
    · obtain ⟨M, hM, hregular⟩ := softPath_regular_hard_channel h hX (by omega) (by omega)
      exact regularAt_ne_zero hregular hM
  · have hhardlen : (X.filter (fun a => a != ℓ)).length = X.length := by
      rw [← hndX.erase_eq_filter ℓ, List.erase_of_not_mem hℓ]
    by_cases hb : X.length + 3 ≤ n
    · obtain ⟨M, hM, hregular⟩ := softPath_regular_hard_channel h hX (by omega) (by omega)
      exact regularAt_ne_zero hregular hM
    · have hY2 : Y.length = 2 := by omega
      have hℓY : ℓ ∈ Y := by
        have hmem := hr.mem_iff.mp (show ℓ ∈ W by simp [W])
        exact (List.mem_append.mp hmem).resolve_left hℓ
      have hr' : W ~r Y ++ X := hr.trans List.isRotated_append
      have hY := hpair Y X hr' hY2 hℓY
      have hm : mom k (X ++ Y) = 0 := by
        unfold mom
        rw [← (hr.perm.map k).sum_eq]
        exact ((h.1.map k).sum_eq).trans h.2.2.2.2.1
      rw [ActualVectorCyclic283.complementary_masses G k rfl hm]
      exact hY

end Fractions

end
end PionProjection.Contact
