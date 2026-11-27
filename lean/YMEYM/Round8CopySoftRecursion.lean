import YMEYM.Round8CopySoftModel
import YMEYM.Round8CopySoftSums

set_option autoImplicit false

namespace PionProjection.Contact.CopySoftModel
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorWardYM282
open TensorSpecialization281 TensorSpecialization281.LocalSpec

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]

def RelState (S : LocalSpec A F K) (u : State F σ) (v : State K σ) : Prop :=
  S.RelV u.1 v.1 ∧ S.Rel u.2 v.2

private theorem RelState.zero (S : LocalSpec A F K) : RelState S (0 : State F σ) 0 :=
  ⟨RelV.zero, Rel.zero⟩

private theorem RelState.add {S : LocalSpec A F K} {u u' : State F σ} {v v' : State K σ}
    (h : RelState S u v) (h' : RelState S u' v') : RelState S (u + u') (v + v') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

private theorem RelState.sub {S : LocalSpec A F K} {u u' : State F σ} {v v' : State K σ}
    (h : RelState S u v) (h' : RelState S u' v') : RelState S (u - u') (v - v') :=
  ⟨h.1.sub h'.1, h.2.sub h'.2⟩

private theorem RelState.neg {S : LocalSpec A F K} {u : State F σ} {v : State K σ}
    (h : RelState S u v) : RelState S (-u) (-v) :=
  ⟨h.1.neg, h.2.neg⟩

private theorem RelState.smul {S : LocalSpec A F K} {u : State F σ} {v : State K σ}
    {c : F} {d : K} (hc : S.Rel c d) (h : RelState S u v) : RelState S (c • u) (d • v) :=
  ⟨h.1.smul hc, hc.mul h.2⟩

private theorem RelState.list_sum {S : LocalSpec A F K} {ι : Type*}
    (xs : List ι) {f : ι → State F σ} {g : ι → State K σ}
    (h : ∀ x ∈ xs, RelState S (f x) (g x)) :
    RelState S (xs.map f).sum (xs.map g).sum := by
  induction xs with
  | nil => exact RelState.zero S
  | cons a xs ih => exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem RelState.sum2 {S : LocalSpec A F K} (w : List ℕ)
    {f : List ℕ → List ℕ → State F σ} {g : List ℕ → List ℕ → State K σ}
    (h : ∀ x y, x ++ y = w → x ≠ [] → y ≠ [] → RelState S (f x y) (g x y)) :
    RelState S (sum2 w f) (sum2 w g) :=
  RelState.list_sum _ fun s hs =>
    h s.1 s.2 (mem_splits2.mp hs).1 (mem_splits2.mp hs).2.1 (mem_splits2.mp hs).2.2

variable {S : LocalSpec A F K} {H : Matrix σ σ F} {B : Matrix σ σ K}
variable {p : ℕ → σ → F} {b : ℕ → σ → K}

theorem letter_rel (hp : ∀ i, S.RelV (p i) (b i)) (a r : ℕ) :
    RelState S (letter p a r) (letter b a r) := by
  by_cases h : r = a
  · simpa only [letter, h, ite_true] using
      (show RelState S (0, 1) (0, 1) from
        ⟨RelV.zero, ⟨1, map_one _, map_one _⟩⟩)
  · simpa only [letter, h, ite_false] using
      (show RelState S (p r, 0) (b r, 0) from ⟨hp r, Rel.zero⟩)

theorem vertex_rel (hH : S.RelM H B) (hp : ∀ i, S.RelV (p i) (b i))
    (x y : List ℕ) {u v : State F σ} {ur vr : State K σ}
    (hu : RelState S u ur) (hv : RelState S v vr) :
    RelState S (vertex H p x y u v) (vertex B b x y ur vr) := by
  exact (RelState.smul (rel_dot hH hu.1 (relV_mom hp y)) hv).sub
    (RelState.smul (rel_dot hH hv.1 (relV_mom hp x)) hu)

private theorem vertex_smul {L : Type*} [Field L] (G : Matrix σ σ L) (p₀ : ℕ → σ → L)
    (x y : List ℕ) (u v : State L σ) (c d : L) :
    vertex G p₀ x y (c • u) (d • v) = (c * d) • vertex G p₀ x y u v := by
  apply Prod.ext
  · change (dot G (c • u.1) (mom p₀ y)) • (d • v.1) -
      (dot G (d • v.1) (mom p₀ x)) • (c • u.1) =
      (c*d) • (dot G u.1 (mom p₀ y) • v.1 - dot G v.1 (mom p₀ x) • u.1)
    rw [dot_smul_left, dot_smul_left, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> ring
  · change (dot G (c • u.1) (mom p₀ y)) * (d * v.2) -
      (dot G (d • v.1) (mom p₀ x)) * (c * u.2) =
      (c*d) * (dot G u.1 (mom p₀ y) * v.2 - dot G v.1 (mom p₀ x) * u.2)
    rw [dot_smul_left, dot_smul_left]
    ring

private theorem mom_dropSoft {L : Type*} [Field L] (p₀ : ℕ → σ → L) (ℓ : ℕ) (h : p₀ ℓ = 0)
    (w : List ℕ) : mom p₀ (dropSoft ℓ w) = mom p₀ w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a = ℓ
    · subst a
      simpa [dropSoft, mom_cons, h] using ih
    · have he : dropSoft ℓ (a :: w) = a :: dropSoft ℓ w := by simp [dropSoft, ha]
      rw [he, mom_cons, mom_cons, ih]

private theorem vertex_dropSoft (ℓ : ℕ) (h : b ℓ = 0) (x y : List ℕ) (u v : State K σ) :
    vertex B b x y u v = vertex B b (dropSoft ℓ x) (dropSoft ℓ y) u v := by
  unfold vertex
  rw [mom_dropSoft b ℓ h, mom_dropSoft b ℓ h]

theorem vertex_soft_rel (hH : S.RelM H B) (hp : ∀ i, S.RelV (p i) (b i))
    (ell : ℕ) (hsoft : b ell = 0) (x y : List ℕ) {u v : State F σ} {ur vr : State K σ}
    (hu : RelState S u (softSign (K := K) ell x • ur))
    (hv : RelState S v (softSign (K := K) ell y • vr)) :
    RelState S (vertex H p x y u v) ((softSign (K := K) ell x * softSign (K := K) ell y) •
      vertex B b (dropSoft ell x) (dropSoft ell y) ur vr) := by
  have hr := vertex_rel hH hp x y hu hv
  rw [vertex_smul, vertex_dropSoft ell hsoft] at hr
  exact hr

variable {m : List ℕ → F} {c : List ℕ → K} {a ell : ℕ}

theorem numer_soft_rel (hH : S.RelM H B) (hp : ∀ i, S.RelV (p i) (b i)) (hsoft : b ell = 0)
    (w : List ℕ) (hnd : w.Nodup)
    (hchildren : ∀ x y, x ++ y = w → x ≠ [] → y ≠ [] →
      (RelState S (current H p m a x) (softSign (K := K) ell x • current B b c a (dropSoft ell x))) ∧
      (RelState S (current H p m a y) (softSign (K := K) ell y • current B b c a (dropSoft ell y)))) :
    RelState S (numer H p m a w) (softSign (K := K) ell w • numer B b c a (dropSoft ell w)) := by
  have hsum := RelState.sum2 w (fun x y hxy hx hy =>
    vertex_soft_rel hH hp ell hsoft x y (hchildren x y hxy hx hy).1 (hchildren x y hxy hx hy).2)
  rw [sum2_boundary_delete w ell hnd
    (fun x y => vertex B b x y (current B b c a x) (current B b c a y))] at hsum
  exact hsum

theorem current_nil (G : Matrix σ σ F) (q : ℕ → σ → F) (s : List ℕ → F) (a₀ : ℕ) :
    current G q s a₀ [] = 0 := by
  rw [current_eq]
  simp [numer, splits2_nil]

theorem current_pair_rel
    (hH : H.IsSymm) (hp : ∀ i, S.RelV (p i) (b i))
    (hne : ell ≠ a) (hsoft : b ell = 0) {r : ℕ} (hr : r ≠ ell)
    (hm : m [ell, r] = dot H (p ell) (p r)) (hm' : m [r, ell] = dot H (p ell) (p r))
    (hn : dot H (p ell) (p r) ≠ 0) :
    RelState S (current H p m a [ell, r]) (current B b c a [r]) ∧
      RelState S (current H p m a [r, ell]) (-current B b c a [r]) := by
  have eq₁ : current H p m a [ell, r] =
      letter p a r - if r = a then 0 else letter p a ell := by
    rw [current_eq]
    simp only [numer, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.succ_ne_self,
      ite_false, splits2_pair, List.map_singleton, Prod.fst, Prod.snd, List.sum_singleton,
      current_single, vertex, mom_singleton, hm]
    by_cases h : r = a
    · subst r
      simp only [letter, ite_true, hne, ite_false, dot_zero_left, zero_smul, sub_zero,
        smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
    ·
      simp only [letter, h, hne, ite_true, ite_false, dot_zero_left, zero_smul, sub_zero,
        smul_sub, smul_smul, dot_comm hH (p r) (p ell), inv_mul_cancel₀ hn, one_smul]
  have eq₂ : current H p m a [r, ell] = -current H p m a [ell, r] := by
    rw [current_eq, current_eq]
    simp only [numer, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.succ_ne_self,
      ite_false, splits2_pair, List.map_singleton, Prod.fst, Prod.snd, List.sum_singleton, hm, hm']
    rw [← smul_neg]
    congr 1
    simp only [vertex, neg_sub]
  have hzero : letter b a ell = 0 := by simp [letter, hne, hsoft]
  have hbase : RelState S (current H p m a [ell, r]) (current B b c a [r]) := by
    rw [eq₁, current_single]
    by_cases hr : r = a
    · simp only [hr, ite_true, sub_zero]
      exact letter_rel hp a a
    · simp only [hr, ite_false]
      simpa only [hzero, sub_zero] using (letter_rel hp a r).sub (letter_rel hp a ell)
  exact ⟨hbase, eq₂ ▸ hbase.neg⟩

theorem dropSoft_length {w : List ℕ} (hnd : w.Nodup) (ell : ℕ) :
    (dropSoft ell w).length = w.length - if ell ∈ w then 1 else 0 := by
  by_cases hm : ell ∈ w
  · rw [ite_eq_left hm]
    unfold dropSoft
    rw [← hnd.erase_eq_filter ell, List.length_erase_of_mem hm]
  · rw [ite_eq_right hm, dropSoft_of_absent hm, Nat.sub_zero]

theorem dropSoft_length_mono {x y : List ℕ} (h : List.Sublist x y) (ell : ℕ) :
    (dropSoft ell x).length ≤ (dropSoft ell y).length :=
  (h.filter (fun a => a != ell)).length_le

theorem short_current_soft_rel (hH : S.RelM H B) (hp : ∀ i, S.RelV (p i) (b i))
    (hne : ell ≠ a) (hsoft : b ell = 0) (W : List ℕ) (hnd : W.Nodup)
    (hMass : ∀ x : List ℕ, x <:+: W → 2 ≤ (dropSoft ell x).length →
      (dropSoft ell x).length + 2 ≤ W.length →
      S.Rel (m x) (c (dropSoft ell x)) ∧ c (dropSoft ell x) ≠ 0)
    (hpair : ∀ r : ℕ,
      ([ell,r] <:+: W ∨ [r,ell] <:+: W) → r ≠ ell →
      RelState S (current H p m a [ell,r]) (current B b c a [r]) ∧
      RelState S (current H p m a [r,ell]) (-current B b c a [r])) :
    ∀ x : List ℕ, x <:+: W → (dropSoft ell x).length + 2 ≤ W.length →
      RelState S (current H p m a x) (softSign (K := K) ell x • current B b c a (dropSoft ell x)) := by
  intro x hx hbound
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hndx := hx.sublist.nodup hnd
    by_cases hz : x = []
    · subst x
      rw [show dropSoft ell [] = [] by rfl, current_nil, current_nil, smul_zero]
      exact RelState.zero (σ := σ) S
    by_cases hone : x.length = 1
    · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hone
      rw [current_single]
      by_cases hr : r = ell
      · subst r
        simp only [sign_singleton, zero_smul]
        change RelState S _ (0, 0)
        simpa only [letter, hne, ite_false, hsoft] using letter_rel hp a ell
      · have hnot : ell ∉ [r] := by simpa only [List.mem_singleton] using Ne.symm hr
        rw [sign_of_absent hnot, one_smul, dropSoft_of_absent hnot, current_single]
        exact letter_rel hp a r
    have hmin : 2 ≤ x.length := by have := List.length_pos_of_ne_nil hz; omega
    by_cases htwo : x.length = 2 ∧ ell ∈ x
    · obtain ⟨r, s, rfl⟩ := List.length_eq_two.mp htwo.1
      have hrs : r ≠ s := by simpa using hndx
      have hloc := htwo.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
      rcases hloc with rfl | rfl
      · have hn : ell ∉ [s] := by simpa only [List.mem_singleton] using hrs
        have hd : dropSoft ell [ell, s] = [s] := by simp [dropSoft, hrs.symm]
        rw [sign_head hn (by simp), one_smul, hd]
        exact (hpair s (.inl hx) hrs.symm).1
      · have hn : ell ∉ [r] := by simpa only [List.mem_singleton] using hrs.symm
        have hd : dropSoft ell [r, ell] = [r] := by simp [dropSoft, hrs]
        change RelState S _ (softSign (K := K) ell ([r] ++ [ell]) • _)
        rw [sign_tail hn (by simp), neg_one_smul, hd]
        exact (hpair r (.inr hx) hrs).2
    have hh : 2 ≤ (dropSoft ell x).length := by
      rw [dropSoft_length hndx]
      by_cases h : ell ∈ x
      · rw [ite_eq_left h]
        have ht : x.length ≠ 2 := fun hl => htwo ⟨hl, h⟩
        omega
      · rw [ite_eq_right h]
        omega
    have hm := hMass x hx hh hbound
    have HN : RelState S (numer H p m a x) (softSign (K := K) ell x • numer B b c a (dropSoft ell x)) := by
      apply numer_soft_rel hH hp hsoft x hndx
      intro y z hxy hy hz'
      obtain ⟨⟨hyI, hyLt⟩, ⟨hzI, hzLt⟩⟩ := split2_facts hxy hy hz'
      exact ⟨ih y.length (by omega) y (hyI.trans hx)
        (by have := dropSoft_length_mono hyI.sublist ell; omega) rfl,
        ih z.length (by omega) z (hzI.trans hx)
        (by have := dropSoft_length_mono hzI.sublist ell; omega) rfl⟩
    rw [current_eq, ite_eq_right hone, current_eq, ite_eq_right (by omega)]
    have he := RelState.smul (hm.1.inv hm.2) HN
    rwa [smul_comm (c (dropSoft ell x))⁻¹ (softSign (K := K) ell x)] at he

private theorem wide_hard_child {x y W : List ℕ} (hndx : x.Nodup) (hxy : x.length + y.length = W.length)
    (hy : y ≠ []) (hmem : ell ∈ x ∨ ell ∈ y) (hbig : ¬ (dropSoft ell x).length + 2 ≤ W.length) :
    ell ∉ x ∧ y = [ell] := by
  have hypos := List.length_pos_of_ne_nil hy
  have hh := dropSoft_length hndx ell
  have hno : ell ∉ x := by
    intro hm
    rw [ite_eq_left hm] at hh
    have hxpos := List.length_pos_of_mem hm
    omega
  have hly : y.length = 1 := by
    rw [ite_eq_right hno] at hh
    omega
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hly
  have hr := List.mem_singleton.mp (hmem.resolve_left hno)
  exact ⟨hno, by rw [hr]⟩

theorem root_numer_soft_rel (hH : S.RelM H B) (hp : ∀ i, S.RelV (p i) (b i))
    (hne : ell ≠ a) (hsoft : b ell = 0) (W : List ℕ) (hnd : W.Nodup)
    (hWlen : 3 ≤ W.length) (hℓ : ell ∈ W) (ha : a ∈ W)
    (hshort : ∀ x : List ℕ, x <:+: W → (dropSoft ell x).length + 2 ≤ W.length →
      RelState S (current H p m a x) (softSign (K := K) ell x • current B b c a (dropSoft ell x)))
    (hboundary : ∀ Y : List ℕ, (W = ell :: Y ∨ W = Y ++ [ell]) →
      m Y ≠ 0 ∧ dot H (p ell) (mom p Y) = -(m Y)) :
    RelState S (numer H p m a W) 0 := by
  let J := current H p m a
  let J₀ := current B b c a
  let f : List ℕ → List ℕ → State F σ := fun x y => vertex H p x y (J x) (J y)
  let g : List ℕ → List ℕ → State K σ := fun x y =>
    (softSign (K := K) ell x * softSign (K := K) ell y) •
      vertex B b (dropSoft ell x) (dropSoft ell y) (J₀ (dropSoft ell x)) (J₀ (dropSoft ell y))
  have hfx (x y : List ℕ) (hx : x <:+: W) (hy : y <:+: W)
      (hxB : (dropSoft ell x).length + 2 ≤ W.length) (hyB : (dropSoft ell y).length + 2 ≤ W.length) :
      RelState S (f x y) (g x y) :=
    vertex_soft_rel hH hp ell hsoft x y (hshort x hx hxB) (hshort y hy hyB)
  have hJhard (Y : List ℕ) (hY : Y <:+: W) (hYlen : Y.length + 1 = W.length) (hYno : ell ∉ Y) :
      RelState S (numer H p m a Y) (numer B b c a Y) := by
    have hYnd := hY.sublist.nodup hnd
    have hny := numer_soft_rel hH hp hsoft Y hYnd (a := a) (m := m) (c := c) (ell := ell) (by
      intro x y hxy hxn hyn
      obtain ⟨⟨hxi, hxl⟩, ⟨hyi, hyl⟩⟩ := split2_facts hxy hxn hyn
      have hxd := dropSoft_length_mono hxi.sublist ell
      have hyd := dropSoft_length_mono hyi.sublist ell
      rw [dropSoft_of_absent hYno] at hxd hyd
      have hxD := dropSoft_length (hxi.sublist.nodup hYnd) ell
      have hyD := dropSoft_length (hyi.sublist.nodup hYnd) ell
      exact ⟨hshort x (hxi.trans hY) (by omega), hshort y (hyi.trans hY) (by omega)⟩)
    simpa only [dropSoft_of_absent hYno, sign_of_absent hYno, one_smul] using hny
  have hlead (Y : List ℕ) (hW : W = ell :: Y ∨ W = Y ++ [ell])
      (hYn : Y.Nodup) (haY : a ∈ Y) (hYlen : 2 ≤ Y.length) :
      f [ell] Y = -numer H p m a Y := by
    have ⟨hm, hc⟩ := hboundary Y hW
    have hJy : (J Y).1 = 0 := (current_anchor_support H p m a Y hYn).2 haY
    have hcy : m Y • J Y = numer H p m a Y := by
      change m Y • current H p m a Y = _
      rw [current_eq, ite_eq_right (by omega), smul_smul, mul_inv_cancel₀ hm, one_smul]
    have hJℓ : J [ell] = (p ell, 0) := by
      change current H p m a [ell] = _
      rw [current_single]
      simp [letter, hne]
    change vertex H p [ell] Y (J [ell]) (J Y) = _
    rw [vertex, hJy, hJℓ, dot_zero_left, zero_smul, sub_zero, hc, neg_smul, hcy]
  have htail (Y : List ℕ) (hW : W = ell :: Y ∨ W = Y ++ [ell])
      (hYn : Y.Nodup) (haY : a ∈ Y) (hYlen : 2 ≤ Y.length) :
      f Y [ell] = numer H p m a Y := by
    have hflip : f Y [ell] = -(f [ell] Y) := by
      change vertex H p Y [ell] (J Y) (J [ell]) = -vertex H p [ell] Y (J [ell]) (J Y)
      rw [vertex, vertex, neg_sub]
    rw [hflip, hlead Y hW hYn haY hYlen, neg_neg]
  obtain ⟨L, Y, rfl⟩ := List.mem_iff_append.mp hℓ
  have hleft : ell ∉ L := by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 ell hm ell (by simp) rfl
  have hright := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  rcases eq_or_ne L [] with rfl | hLn
  · simp only [List.nil_append] at hWlen hnd ha hboundary hJhard hfx hlead ⊢
    have hylen : 2 ≤ Y.length := by simp only [List.length_cons] at hWlen; omega
    have hYne : Y ≠ [] := by intro h; simp [h] at hylen
    have hYI : Y <:+: ell :: Y := ⟨[ell], [], by simp⟩
    have haY : a ∈ Y := (List.mem_cons.mp ha).resolve_left (Ne.symm hne)
    have hLead : RelState S (f [ell] Y) (-numer B b c a Y) := by
      rw [hlead Y (.inl rfl) (List.nodup_cons.mp hnd).2 haY hylen]
      exact (hJhard Y hYI (by simp) hright).neg
    have hRest : RelState S (sum2 Y (fun x y => f (ell :: x) y)) (numer B b c a Y) := by
      change RelState S _ (sum2 Y (fun x y => vertex B b x y (J₀ x) (J₀ y)))
      apply RelState.sum2
      intro x y hxy hx hy
      have hxyLen := congrArg List.length hxy
      simp only [List.length_append] at hxyLen
      have hxi : ell :: x <:+: ell :: Y := ⟨[], y, by simp [← hxy]⟩
      have hyi : y <:+: ell :: Y := ⟨ell :: x, [], by simp [← hxy]⟩
      have hxn : ell ∉ x := fun h => hright (hxy ▸ List.mem_append_left _ h)
      have hyn : ell ∉ y := fun h => hright (hxy ▸ List.mem_append_right _ h)
      have hxD : dropSoft ell (ell :: x) = x := by simpa using
        (dropSoft_insert (ℓ := ell) (pre := []) (post := x) (by simp) hxn)
      have hyD := dropSoft_of_absent hyn
      have hr := hfx _ _ hxi hyi (by rw [hxD]; have := List.length_pos_of_ne_nil hy; simp; omega)
        (by rw [hyD]; have := List.length_pos_of_ne_nil hx; simp; omega)
      simpa [g, sign_head hxn hx, sign_of_absent hyn, hxD, hyD] using hr
    change RelState S (sum2 (ell :: Y) f) 0
    rw [sum2_cons ell hYne]
    simpa only [neg_add_cancel] using hLead.add hRest
  · rcases eq_or_ne Y [] with rfl | hYn
    · change RelState S (sum2 (L ++ [ell]) f) 0
      have hll : L.length + 1 = (L ++ [ell]).length := by simp
      have hLlen : 2 ≤ L.length := by change 3 ≤ (L ++ [ell]).length at hWlen; omega
      have hLI : L <:+: L ++ [ell] := ⟨[], [ell], by simp⟩
      have haL : a ∈ L := by
        simpa only [List.mem_append, List.mem_singleton, Ne.symm hne, or_false] using ha
      have hTail : RelState S (f L [ell]) (numer B b c a L) := by
        rw [htail L (.inr rfl) (hLI.sublist.nodup hnd) haL hLlen]
        exact hJhard L hLI hll hleft
      have hRest : RelState S (sum2 L (fun x y => f x (y ++ [ell]))) (-numer B b c a L) := by
        rw [← neg_one_smul K (numer B b c a L)]
        let N : State K σ →+ State K σ := (LinearMap.lsmul K (State K σ) (-1 : K)).toAddMonoidHom
        change RelState S _ (N (sum2 L (fun x y => vertex B b x y (J₀ x) (J₀ y))))
        rw [sum2_map_hom]
        apply RelState.sum2
        intro x y hxy hx hy
        have hxyLen := congrArg List.length hxy
        simp only [List.length_append] at hxyLen
        have hxi : x <:+: L ++ [ell] := ⟨[], y ++ [ell], by simp [← hxy, List.append_assoc]⟩
        have hyi : y ++ [ell] <:+: L ++ [ell] := ⟨x, [], by simp [← hxy, List.append_assoc]⟩
        have hxn : ell ∉ x := fun h => hleft (hxy ▸ List.mem_append_left _ h)
        have hyn : ell ∉ y := fun h => hleft (hxy ▸ List.mem_append_right _ h)
        have hxD := dropSoft_of_absent hxn
        have hyD : dropSoft ell (y ++ [ell]) = y := by simpa using
          (dropSoft_insert (ℓ := ell) (pre := y) (post := []) hyn (by simp))
        have hr := hfx _ _ hxi hyi (by rw [hxD, ← hll]; have := List.length_pos_of_ne_nil hy; omega)
          (by rw [hyD, ← hll]; have := List.length_pos_of_ne_nil hx; omega)
        simpa [g, N, sign_of_absent hxn, sign_tail hyn hy, hxD, hyD] using hr
      rw [ActualVectorCyclic283.sum2_append_singleton L ell hLn]
      simpa only [neg_add_cancel] using hRest.add hTail
    · have hsign : softSign (K := K) ell (L ++ ell :: Y) = 0 := sign_middle hleft hright hLn hYn
      have hcur : RelState S (sum2 (L ++ ell :: Y) f) (sum2 (L ++ ell :: Y) g) := by
        apply RelState.sum2
        intro x y hxy hx hy
        obtain ⟨⟨hxi, hxl⟩,⟨hyi,hyl⟩⟩ := split2_facts hxy hx hy
        have hxyLen := congrArg List.length hxy
        have hsum : x.length + y.length = (L ++ ell :: Y).length := by simpa only [List.length_append] using hxyLen
        have hm0 : ell ∈ x ++ y := by rw [hxy]; simp
        have hm : ell ∈ x ∨ ell ∈ y := List.mem_append.mp hm0
        refine hfx x y hxi hyi ?_ ?_
        · by_contra hbig
          obtain ⟨hno, rfl⟩ := wide_hard_child (hxi.sublist.nodup hnd) hsum hy hm hbig
          rw [← hxy, sign_tail hno hx] at hsign
          exact (neg_ne_zero.mpr one_ne_zero) hsign
        · by_contra hbig
          obtain ⟨hno, rfl⟩ := wide_hard_child (hyi.sublist.nodup hnd)
            (by omega : y.length + x.length = (L ++ ell :: Y).length) hx hm.symm hbig
          rw [← hxy, List.singleton_append, sign_head hno hy] at hsign
          exact one_ne_zero hsign
      dsimp only [g] at hcur
      rw [sum2_boundary_delete _ ell hnd (fun x y => vertex B b x y (J₀ x) (J₀ y)),
        hsign, zero_smul] at hcur
      exact hcur

end
end PionProjection.Contact.CopySoftModel
