import YMEYM.KLTMarkedCurrent

namespace PionProjection.KLTResidue
open YMEYM DiskPeriodBG

private theorem firstSum {K : Type*} [AddMonoid K] (l : List (K × K)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons z t ih => simp [ih]

/-- For words with a common unique first letter only the ordered product contributes. -/
theorem numHead {K : Type*} [Field K] (s : ℕ → ℕ → K) (a : ℕ) (U V : List ℕ) (hu : a ∉ U) :
    (numer s (a::U) (a::V)).1 =
    ((decomp2 (a::U)).map fun p => ((decomp2 (a::V)).map fun q =>
      (phi s p.1 q.1).1 * (phi s p.2 q.2).1).sum).sum := by
  simp only [numer, numerAux, quadPart, firstSum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hz := DiskLeadingCollapse.phi_zero_missing s p.2 q.1 a
    (DiskLeadingCollapse.head_not_right hu hp) (DiskLeadingCollapse.head_mem_left hq)
  simp [hz]

theorem splitTail {I X : List ℕ} {p : List ℕ × List ℕ} (hp : p ∈ decomp2 (I++X))
    (h : I.length ≤ p.1.length) :
    p.1 = I ++ p.1.drop I.length ∧ p.1.drop I.length ++ p.2 = X := by
  have eq := (decomp2_spec _ _ hp).2.2
  have takeEq := congrArg (List.take I.length) eq
  rw [List.take_append_of_le_length h, List.take_append_length] at takeEq
  have first : p.1 = I ++ p.1.drop I.length := by
    exact (List.take_append_drop I.length p.1).symm.trans
      (congrArg (fun t => t ++ p.1.drop I.length) takeEq)
  have eq' := congrArg (List.drop I.length) eq
  simpa only [List.drop_append_of_le_length h, List.drop_append_length] using And.intro first eq'

theorem collapseSum {K : Type*} [Field K] (I J X Y : List ℕ) (x : ℕ)
    (hI : I ≠ []) (hJ : J ≠ []) (f : List ℕ → List ℕ → List ℕ → List ℕ → K) :
    ((decomp2 (I++X)).map fun p =>
        ((decomp2 (J++Y)).map fun q =>
          if I.length ≤ p.1.length ∧ J.length ≤ q.1.length then
            f (p.1.drop I.length) p.2 (q.1.drop J.length) q.2 else 0).sum).sum =
    ((decomp2 (x::X)).map fun p => ((decomp2 (x::Y)).map fun q =>
        f p.1.tail p.2 q.1.tail q.2).sum).sum := by
  calc
    _ = ((decomp2 (I++X)).map fun p =>
        if I.length ≤ p.1.length then ((decomp2 (x::Y)).map fun q =>
          f (p.1.drop I.length) p.2 q.1.tail q.2).sum else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      by_cases h : I.length ≤ p.1.length
      · simp only [h, true_and, ite_true]
        exact BGRightCut140.sum_decomp2_prefix_marked J Y x hJ _
      · simp [h]
    _ = _ := BGRightCut140.sum_decomp2_prefix_marked I X x hI
      (fun V W => ((decomp2 (x::Y)).map fun q => f V W q.1.tail q.2).sum)

end PionProjection.KLTResidue
