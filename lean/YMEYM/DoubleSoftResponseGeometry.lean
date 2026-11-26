import YMEYM.DoubleSoftContract

/-! Root changes for conserved Cayley words and the unit-channel condition
for every rooted hard numerator. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM CayleyTrees ChiralSoftRegular CayleyCollinearInterpolation CayleyCollinearDomain

theorem rootedHard_map {α β : Type*} (c : ℕ) (w : List α) (f : α → β) :
    rootedHard c (w.map f) = (rootedHard c w).map f := by
  simp [rootedHard, List.map_rotate, List.map_dropLast]

theorem rootedHard_zero_cons {α : Type*} (a : α) (w : List α) :
    rootedHard 0 (a :: w) = w := by
  have hr : (a :: w).rotate 1 = w ++ [a] := List.rotate_append_length_eq [a] w
  simp [rootedHard, hr]

private theorem infix_rotate_or_complement {α : Type*} {u w : List α} {j : ℕ}
    (h : u <:+: w.rotate j) : u <:+: w ∨ ∃ v, v <:+: w ∧ (u ++ v).Perm w := by
  let k := j % w.length
  have hw : w.take k ++ w.drop k = w := List.take_append_drop k w
  have hu : u <:+: w.drop k ++ w.take k := by
    simpa only [List.rotate_eq_drop_append_take_mod, k] using h
  rcases List.infix_append_iff.mp hu with hR | hL | ⟨uR, uL, rfl, hR, hL⟩
  · exact Or.inl (hw ▸ hR.trans List.infix_append_right)
  · exact Or.inl (hw ▸ hL.trans List.infix_append_left)
  obtain ⟨vR, hR⟩ := List.suffix_iff_exists_eq_append.mp hR
  obtain ⟨vL, hL⟩ := List.prefix_iff_exists_eq_append.mp hL
  rw [hR, hL] at hw
  refine Or.inr ⟨vL ++ vR, ?_, ?_⟩
  · rw [← hw]
    simpa only [List.append_assoc] using List.infix_append uL (vL ++ vR) uR
  · rw [← hw]
    simpa only [List.append_assoc] using
      (List.perm_append_comm : (uR ++ (uL ++ vL ++ vR)).Perm ((uL ++ vL ++ vR) ++ uR))

section Reroot

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem numer_rotate_one_conserved (B : LinearMap.BilinForm F V) (w : List V)
    (heven : w.length % 2 = 0) (hc : w.sum = 0) :
    numer B (w.rotate 1).dropLast = numer B w.dropLast := by
  cases w with
  | nil => simp
  | cons a w =>
    cases w using List.reverseRecOn with
    | nil => simp at heven
    | append_singleton m b =>
      have hm : m.length % 2 = 0 := by
        simp only [List.length_cons, List.length_append, List.length_nil] at heven
        omega
      have hlast : b = -(a + m.sum) := by
        apply eq_neg_of_add_eq_zero_left
        simpa [add_comm, add_left_comm] using hc
      change numer B (rootedHard 0 (a :: (m ++ [b]))) = numer B (a :: (m ++ [b])).dropLast
      rw [rootedHard_zero_cons]
      have hdrop : (a :: (m ++ [b])).dropLast = a :: m := by
        change ((a :: m) ++ [b]).dropLast = a :: m
        exact List.dropLast_concat
      rw [hdrop, hlast]
      exact (CayleyReroot.numer_reroot B a m hm).symm

/-- A conserved even word can be amputated at every cyclic position. -/
theorem numer_rotate_conserved (B : LinearMap.BilinForm F V) (w : List V)
    (heven : w.length % 2 = 0) (hc : w.sum = 0) (j : ℕ) :
    numer B (w.rotate j).dropLast = numer B w.dropLast := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← List.rotate_rotate]
    rw [numer_rotate_one_conserved B (w.rotate j) (by simpa only [List.length_rotate] using heven)
      (((List.rotate_perm w j).sum_eq).trans hc)]
    exact ih

end Reroot

section HardWord

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem parent_add_eq (p q : ι → K) : parent (p + q) = parent p + parent q := by
  funext i
  simp [parent, soft, mul_add]

theorem AdjacentPhysical.hard_atZero_sum {G : Matrix ι ι K} {p q : ι → K}
    {l r : ι → PowerSeries K} {M : List (ι → PowerSeries K)}
    (h : AdjacentPhysical G p q l M r) : ((hardWord l M r).map atZero).sum = 0 := by
  rw [zero_sum]
  funext i
  have hi := congrArg (fun x : ι → PowerSeries K => PowerSeries.constantCoeff (x i)) h.cons
  simpa [parent, soft, atZero] using hi

private theorem hard_infix_unit {G : Matrix ι ι K} {P : ι → K}
    {l r : ι → PowerSeries K} {M : List (ι → PowerSeries K)}
    (D : PositionalDomain G P l M r) {u : List (ι → PowerSeries K)}
    (hu : u <:+: hardWord l M r) (h3 : 3 ≤ u.length)
    (hlen : u.length + 3 ≤ (hardWord l M r).length) (hodd : Odd u.length) :
    prop (Matrix.toBilin' G) (u.map atZero) ≠ 0 := by
  have hu' : u <:+: hardWord l M r ++ [0] := hu.trans List.infix_append_left
  obtain ⟨s, hs, h⟩ := (isInfix_iff_drop_take _ _).mp hu'
  simp only [List.length_append, List.length_singleton, hardWord_length] at hs hlen
  rw [h]
  apply D.interval' _ _ (Nat.odd_iff.mp hodd) h3 (by omega) (by omega) (by omega) (by omega)

/-- Only proper odd hard channels are needed for the rooted numerator.
Wrapped hard intervals use their complementary nonwrapped blocks. -/
theorem AdjacentPhysical.rootedHard_intervalUnits {G : Matrix ι ι K} {p q : ι → K}
    {l r : ι → PowerSeries K} {M : List (ι → PowerSeries K)}
    (h : AdjacentPhysical G p q l M r) (c : ℕ) :
    CayleyJetRecursion.IntervalUnits G atZero (rootedHard c (hardWord l M r))
      ((rootedHard c (hardWord l M r)).length - 2) := by
  intro u hu h3 hlen hodd
  have hd : u.length + 3 ≤ (hardWord l M r).length := by
    simp only [rootedHard, List.length_dropLast, List.length_rotate] at hlen
    omega
  have hcyclic : u <:+: (hardWord l M r).rotate (c + 1) :=
    hu.trans (List.dropLast_prefix _).isInfix
  rcases infix_rotate_or_complement hcyclic with hin | ⟨v, hv, hp⟩
  · exact hard_infix_unit h.domain hin h3 hd hodd
  have hsumLength : u.length + v.length = (hardWord l M r).length := by
    simpa only [List.length_append] using hp.length_eq
  have heven : (hardWord l M r).length % 2 = 0 := by
    rw [hardWord_length]
    have := h.even
    omega
  have hvo : Odd v.length := by
    have := Nat.odd_iff.mp hodd
    apply Nat.odd_iff.mpr
    omega
  have hunit := hard_infix_unit h.domain hv (by omega) (by omega) hvo
  have hsum : (u.map atZero).sum + (v.map atZero).sum = 0 := by
    simpa only [List.map_append, List.sum_append] using (hp.map atZero).sum_eq.trans h.hard_atZero_sum
  have hneg := eq_neg_of_add_eq_zero_left hsum
  simpa only [prop, total, hneg, map_neg, LinearMap.neg_apply, neg_neg] using hunit

end HardWord

end
end PionProjection.DoubleSoft
