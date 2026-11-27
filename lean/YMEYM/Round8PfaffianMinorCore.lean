import YMEYM.Round8Supplement

/-!
The list-order signs of the recursive Pfaffian used by the frozen statements.
The fuel, first-row expansion, and relabelling lemmas below follow the accepted
second-batch `PfaffianPhase` proof, where those lemmas are private.
-/
set_option autoImplicit false

namespace PionProjection.TracePair.PfaffianOrder

open scoped BigOperators
open PionProjection.PfaffianPhase

private theorem pfFuel_agree {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (L : List ℕ)
    (f g : ℕ) (he : L.length % 2 = 0) (hf : L.length ≤ 2 * f) (hg : L.length ≤ 2 * g) :
    pfFuel M f L = pfFuel M g L := by
  cases hL : L with
  | nil => simp [pfFuel]
  | cons a U =>
    rw [hL] at he hf hg
    cases f with
    | zero => simp at hf
    | succ f =>
      cases g with
      | zero => simp at hg
      | succ g =>
        simp only [pfFuel]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        have hl := List.length_eraseIdx_of_lt hj'
        simp only [List.length_cons] at hf hg he
        rw [pfFuel_agree M (U.eraseIdx j) f g (by omega) (by omega) (by omega)]
termination_by L.length
decreasing_by simp only [hL, List.length_cons]; omega

private theorem pf_cons_indices {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (a : ℕ) (U : List ℕ)
    (he : (a :: U).length % 2 = 0) :
    pf M (a :: U) = ((List.range U.length).map fun j =>
      (-1 : R) ^ j * M a (U.getD j 0) * pf M (U.eraseIdx j)).sum := by
  change pfFuel M (U.length + 1) (a :: U) = _
  rw [pfFuel]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have hl := List.length_eraseIdx_of_lt hj'
  simp only [List.length_cons] at he
  unfold pf
  rw [pfFuel_agree M (U.eraseIdx j) U.length (U.eraseIdx j).length (by omega) (by omega) (by omega)]

theorem pf_cons_terms {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (a : ℕ) (U : List ℕ)
    (he : (a :: U).length % 2 = 0) (hn : U.Nodup) :
    pf M (a :: U) = ∑ b ∈ U.toFinset, (-1 : R) ^ U.idxOf b * M a b * pf M (U.erase b) := by
  rw [pf_cons_indices M a U he, List.sum_toFinset _ hn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < U.length := by simpa using hj₂
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem U 0 hj,
      List.erase_eq_eraseIdx_of_idxOf, hn.idxOf_getElem j hj]

private theorem pfFuel_map_labels {R : Type*} [CommRing R] (M : ℕ → ℕ → R)
    (g : ℕ → ℕ) (f : ℕ) (L : List ℕ) :
    pfFuel M f (L.map g) = pfFuel (fun a b => M (g a) (g b)) f L := by
  induction f generalizing L with
  | zero => cases L <;> rfl
  | succ f ih =>
    cases L with
    | nil => rfl
    | cons a U =>
      simp only [List.map_cons, pfFuel, List.length_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [List.eraseIdx_map, ih, List.getD_eq_getElem (U.map g) _ (by simpa using hj'),
        List.getD_eq_getElem U 0 hj', List.getElem_map]

private theorem pf_map_labels {R : Type*} [CommRing R] (M : ℕ → ℕ → R)
    (g : ℕ → ℕ) (L : List ℕ) :
    pf M (L.map g) = pf (fun a b => M (g a) (g b)) L := by
  simp only [pf, List.length_map, pfFuel_map_labels]

section Swap

variable {K : Type*} [CommRing K]

private theorem erase_toFinset (T : List ℕ) (hT : T.Nodup) (b : ℕ) :
    (T.erase b).toFinset = T.toFinset.erase b := by
  ext a
  simp [hT.mem_erase_iff]

private theorem sign_erase_swap (T : List ℕ) (hT : T.Nodup) (b c : ℕ)
    (hb : b ∈ T) (hc : c ∈ T) (hbc : b ≠ c) :
    (-1 : K) ^ T.idxOf b * (-1 : K) ^ (T.erase b).idxOf c =
      -( (-1 : K) ^ T.idxOf c * (-1 : K) ^ (T.erase c).idxOf b) := by
  induction T with
  | nil => simp at hb
  | cons a T ih =>
    have hT' := (List.nodup_cons.mp hT).2
    by_cases hba : b = a
    · subst b
      have hca : c ≠ a := hbc.symm
      simp only [List.erase_cons_head, List.erase_cons_tail (by simp [hca.symm] : ¬(a == c)),
        List.idxOf_cons_ne _ hca.symm, List.idxOf_cons_self, pow_zero, pow_succ,
        one_mul, mul_one, mul_neg_one, neg_neg]
    by_cases hca : c = a
    · subst c
      simp only [List.erase_cons_head, List.erase_cons_tail (by simp [Ne.symm hba] : ¬(a == b)),
        List.idxOf_cons_ne _ (Ne.symm hba), List.idxOf_cons_self, pow_zero, pow_succ,
        one_mul, mul_one, mul_neg_one]
    have h := ih hT' (by simpa [hba] using hb) (by simpa [hca] using hc)
    simpa only [List.erase_cons_tail (by simp [Ne.symm hba] : ¬(a == b)),
      List.erase_cons_tail (by simp [Ne.symm hca] : ¬(a == c)),
      List.idxOf_cons_ne _ (Ne.symm hba), List.idxOf_cons_ne _ (Ne.symm hca),
      pow_succ, mul_neg_one, neg_mul_neg] using h

private def doubleTerm (M : ℕ → ℕ → K) (i j : ℕ) (T : List ℕ) (b c : ℕ) : K :=
  if b = c then 0 else
    (-1 : K) ^ T.idxOf b * (-1 : K) ^ (T.erase b).idxOf c *
      (M i b * M j c * pf M ((T.erase b).erase c))

private theorem doubleTerm_swap (M : ℕ → ℕ → K) (i j : ℕ) (T : List ℕ)
    (hT : T.Nodup) {b c : ℕ} (hb : b ∈ T.toFinset) (hc : c ∈ T.toFinset) :
    doubleTerm M i j T b c = -doubleTerm M j i T c b := by
  by_cases h : b = c
  · simp [doubleTerm, h]
  simp only [doubleTerm, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [sign_erase_swap (K := K) T hT b c (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) h,
    List.erase_comm b c]
  ring

private theorem pf_head_two_rows (M : ℕ → ℕ → K) (i j : ℕ) (T : List ℕ)
    (he : T.length % 2 = 0) (hT : T.Nodup) (hj : j ∉ T) :
    pf M (i :: j :: T) =
      M i j * pf M T - ∑ b ∈ T.toFinset, ∑ c ∈ T.toFinset, doubleTerm M i j T b c := by
  have he' : (i :: j :: T).length % 2 = 0 := by simp; omega
  rw [pf_cons_terms M i (j :: T) he' (List.nodup_cons.mpr ⟨hj, hT⟩), List.toFinset_cons,
    Finset.sum_insert (by simpa using hj)]
  simp only [List.idxOf_cons_self, pow_zero, one_mul, List.erase_cons_head]
  have hterm (b : ℕ) (hb : b ∈ T.toFinset) :
      (-1 : K) ^ (j :: T).idxOf b * M i b * pf M ((j :: T).erase b) =
        -∑ c ∈ T.toFinset, doubleTerm M i j T b c := by
    have hb' := List.mem_toFinset.mp hb
    have hbj : b ≠ j := fun h => hj (h ▸ hb')
    have hlen := List.length_erase_of_mem hb'
    have hpos := List.length_pos_of_mem hb'
    have hEven : (j :: T.erase b).length % 2 = 0 := by simp; omega
    rw [List.idxOf_cons_ne _ hbj.symm, pow_succ, List.erase_cons_tail (by simp [hbj.symm]),
      pf_cons_terms M j _ hEven (hT.erase b), Finset.mul_sum]
    have hsum := Finset.sum_erase_add T.toFinset (doubleTerm M i j T b) hb
    have hdiag : doubleTerm M i j T b b = 0 := by simp [doubleTerm]
    rw [hdiag, add_zero] at hsum
    rw [← hsum, ← erase_toFinset T hT b, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    have hcb : c ≠ b := (hT.mem_erase_iff.mp (List.mem_toFinset.mp hc)).1
    simp only [doubleTerm, ite_eq_right hcb.symm]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem pf_swap_head (M : ℕ → ℕ → K) (hM : ∀ i j, M i j = -M j i)
    (i j : ℕ) (T : List ℕ) (he : T.length % 2 = 0) (hT : T.Nodup)
    (hi : i ∉ T) (hj : j ∉ T) : pf M (i :: j :: T) = -pf M (j :: i :: T) := by
  rw [pf_head_two_rows M i j T he hT hj, pf_head_two_rows M j i T he hT hi]
  have hsum : (∑ b ∈ T.toFinset, ∑ c ∈ T.toFinset, doubleTerm M i j T b c) =
      -(∑ b ∈ T.toFinset, ∑ c ∈ T.toFinset, doubleTerm M j i T b c) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    exact doubleTerm_swap M i j T hT hb hc
  rw [hsum, hM i j]
  ring

private theorem adjacent_perm (U : List ℕ) (i j : ℕ) (T : List ℕ) :
    (U ++ i :: j :: T).Perm (U ++ j :: i :: T) :=
  (List.Perm.swap j i T).append_left U

/-- The Pfaffian changes sign under an adjacent transposition of distinct entries. -/
private theorem pf_adjacent_swap (M : ℕ → ℕ → K) (hM : ∀ i j, M i j = -M j i)
    (U : List ℕ) (i j : ℕ) (T : List ℕ)
    (he : (U ++ i :: j :: T).length % 2 = 0) (hn : (U ++ i :: j :: T).Nodup) :
    pf M (U ++ i :: j :: T) = -pf M (U ++ j :: i :: T) := by
  cases hU : U with
  | nil =>
    rw [hU] at he hn
    have hi := (List.nodup_cons.mp hn).1
    have hj := List.nodup_cons.mp (List.nodup_cons.mp hn).2
    apply pf_swap_head M hM i j T (by simp at he; omega) hj.2
    · exact fun hb => hi (by simp [hb])
    · exact hj.1
  | cons a U =>
    rw [hU] at he hn
    let L := U ++ i :: j :: T
    let R := U ++ j :: i :: T
    have hL : L.Nodup := (List.nodup_cons.mp hn).2
    have perm : L.Perm R := adjacent_perm U i j T
    have hR : R.Nodup := perm.nodup_iff.mp hL
    have hjL : (a :: L).length % 2 = 0 := he
    have hjR : (a :: R).length % 2 = 0 := by
      change (R.length + 1) % 2 = 0
      rw [← perm.length_eq]
      exact hjL
    have hLR : L.toFinset = R.toFinset := by
      ext b
      simpa only [List.mem_toFinset] using (perm.mem_iff (a := b))
    change pf M (a :: L) = -pf M (a :: R)
    rw [pf_cons_terms M a L hjL hL, pf_cons_terms M a R hjR hR, ← hLR, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    have hNd := List.nodup_append.mp hL
    have hij : i ≠ j := by
      intro hij
      exact (List.nodup_cons.mp hNd.2.1).1 (by simp [hij])
    have hiU : i ∉ U := fun hi => hNd.2.2 i hi i (by simp) rfl
    have hjU : j ∉ U := fun hj => hNd.2.2 j hj j (by simp) rfl
    by_cases hbi : b = i
    · subst b
      simp only [L, R, List.idxOf_append_of_notMem hiU, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hij.symm, List.erase_append_right _ hiU, List.erase_cons_head,
        List.erase_cons_tail (by simp [hij.symm] : ¬(j == i)), Nat.add_zero,
        ← Nat.add_assoc, pow_succ]
      ring
    by_cases hbj : b = j
    · subst b
      simp only [L, R, List.idxOf_append_of_notMem hjU, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hij, List.erase_append_right _ hjU, List.erase_cons_head,
        List.erase_cons_tail (by simp [hij] : ¬(i == j)), Nat.add_zero,
        ← Nat.add_assoc, pow_succ]
      ring
    have recurse (U' T' : List ℕ) (hshort : U'.length < (a :: U).length)
        (hleft : L.erase b = U' ++ i :: j :: T') (hright : R.erase b = U' ++ j :: i :: T')
        (hidx : L.idxOf b = R.idxOf b) :
        (-1 : K) ^ L.idxOf b * M a b * pf M (L.erase b) =
          -((-1 : K) ^ R.idxOf b * M a b * pf M (R.erase b)) := by
      have hErase := List.length_erase_of_mem hb'
      have hPos := List.length_pos_of_mem hb'
      have hlen : (U' ++ i :: j :: T').length % 2 = 0 := by
        rw [← hleft, hErase]
        simp only [List.length_cons] at hjL
        omega
      have hn' : (U' ++ i :: j :: T').Nodup := hleft ▸ hL.erase b
      rw [hleft, hright, hidx, pf_adjacent_swap M hM U' i j T' hlen hn']
      ring
    by_cases hbU : b ∈ U
    · apply recurse (U.erase b) T
      · have h := List.length_erase_of_mem hbU; simp; omega
      · exact List.erase_append_left _ hbU
      · exact List.erase_append_left _ hbU
      · simp only [L, R, List.idxOf_append_of_mem hbU]
    · apply recurse U (T.erase b) (by simp)
      · simp only [L, List.erase_append_right _ hbU,
          List.erase_cons_tail (by simp [Ne.symm hbi] : ¬(i == b)),
          List.erase_cons_tail (by simp [Ne.symm hbj] : ¬(j == b))]
      · simp only [R, List.erase_append_right _ hbU,
          List.erase_cons_tail (by simp [Ne.symm hbi] : ¬(i == b)),
          List.erase_cons_tail (by simp [Ne.symm hbj] : ¬(j == b))]
      · simp only [L, R, List.idxOf_append_of_notMem hbU, List.idxOf_cons_ne _ (Ne.symm hbi),
          List.idxOf_cons_ne _ (Ne.symm hbj)]
termination_by U.length
decreasing_by simpa only [hU] using hshort

/-- Moving the first entry of a suffix past `U` contributes `(-1)^U.length`. -/
theorem pf_move_insert (M : ℕ → ℕ → K) (hM : ∀ i j, M i j = -M j i)
    (P U V : List ℕ) (i : ℕ)
    (he : (P ++ i :: (U ++ V)).length % 2 = 0)
    (hn : (P ++ i :: (U ++ V)).Nodup) :
    pf M (P ++ i :: (U ++ V)) = (-1 : K) ^ U.length * pf M (P ++ U ++ i :: V) := by
  induction U generalizing P with
  | nil => simp
  | cons j U ih =>
    simp only [List.cons_append] at he hn ⊢
    have hstep := pf_adjacent_swap M hM P i j (U ++ V) he hn
    have hp := adjacent_perm P i j (U ++ V)
    have hnew : ((P ++ [j]) ++ i :: (U ++ V)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hp.nodup_iff.mp hn
    have henew : ((P ++ [j]) ++ i :: (U ++ V)).length % 2 = 0 := by
      simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using he
    have hrest := ih (P ++ [j]) henew hnew
    simp only [List.append_assoc, List.singleton_append] at hrest
    rw [hstep, hrest, List.length_cons, pow_succ]
    simp only [List.append_assoc, List.cons_append]
    ring

end Swap

/-- An even list beginning with a duplicate has zero Pfaffian. The auxiliary
label zero is fresh because the lists used in the frozen statements are positive. -/
theorem pf_cons_duplicate {K : Type*} [Field K] [CharZero K]
    (M : ℕ → ℕ → K) (hM : ∀ i j, M i j = -M j i)
    (a : ℕ) (T : List ℕ) (hT : T.Nodup) (h0 : 0 ∉ T) (ha : a ∈ T)
    (he : (a :: T).length % 2 = 0) : pf M (a :: T) = 0 := by
  obtain ⟨U, V, rfl⟩ := List.mem_iff_append.mp ha
  let f (b : ℕ) := if b = 0 then a else b
  let M' (b c : ℕ) := M (f b) (f c)
  have hM' (b c : ℕ) : M' b c = -M' c b := hM (f b) (f c)
  have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
  have hMap (L : List ℕ) (hL : 0 ∉ L) : L.map f = L := by
    conv_rhs => rw [← List.map_id L]
    apply List.map_congr_left
    intro b hb
    have hb0 : b ≠ 0 := fun h => hL (h ▸ hb)
    simp [f, hb0]
  have hU := hMap U (fun h => h0 (by simp [h]))
  have hV := hMap V (fun h => h0 (by simp [h]))
  have hnd : (0 :: U ++ a :: V).Nodup := List.nodup_cons.mpr ⟨h0, hT⟩
  have hnd' : (U ++ 0 :: a :: V).Nodup := List.perm_middle.nodup_iff.mpr hnd
  have he0 : (0 :: U ++ a :: V).length % 2 = 0 := he
  have he' : (U ++ 0 :: a :: V).length % 2 = 0 := by
    rw [List.perm_middle.length_eq]
    exact he0
  have hmove := pf_move_insert M' hM' [] U (a :: V) 0 he0 hnd
  simp only [List.nil_append] at hmove
  have hswap := pf_adjacent_swap M' hM' U 0 a V he' hnd'
  have hsame : pf M' (U ++ 0 :: a :: V) = pf M' (U ++ a :: 0 :: V) := by
    rw [← pf_map_labels M f, ← pf_map_labels M f]
    simp [f, hU, hV, ha0]
  rw [← hsame] at hswap
  have hz : pf M' (U ++ 0 :: a :: V) = 0 := by
    linear_combination hswap / 2
  rw [hz, mul_zero, ← pf_map_labels M f] at hmove
  simpa [f, hU, hV, ha0] using hmove

end PionProjection.TracePair.PfaffianOrder
