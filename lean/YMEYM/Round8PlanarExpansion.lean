import YMEYM.CayleyTrees
import YMEYM.PlanarTreeWeights20261015

/-! Comparison of the independently enumerated tree weights with Cayley recursion. -/
set_option autoImplicit false

namespace PionProjection.PlanarTrees
noncomputable section

open YMEYM PlanarTreeWeights20261015

private theorem splits_eq {α : Type*} (w : List α) :
    ArcOddSplits20261015.splits w = CayleyTrees.splits w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [ArcOddSplits20261015.splits_cons, CayleyTrees.splits_cons, ih]; rfl

private theorem oddSplits_eq {α : Type*} (w : List α) :
    ArcOddSplits20261015.oddSplits w = CayleyTrees.oddSplits w := by
  unfold ArcOddSplits20261015.oddSplits CayleyTrees.oddSplits
  rw [splits_eq]

variable {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem treeSumFuel_eq_currFuel (B : LinearMap.BilinForm K V) (k : α → V) :
    ∀ (n : ℕ) (w : List α),
      treeSumFuel (fun p => CayleyTrees.vertex B (p.map (List.map k)))
        (fun X => -(CayleyTrees.prop B (X.map k))⁻¹) n w = CayleyTrees.currFuel B n (w.map k)
  | 0, w => by rw [treeSumFuel_zero, CayleyTrees.currFuel_zero]
  | n + 1, w => by
    rw [treeSumFuel_succ, CayleyTrees.currFuel_succ, List.length_map, oddSplits_eq]
    split_ifs
    · rfl
    · have h : (((CayleyTrees.oddSplits w).map fun p =>
          CayleyTrees.vertex B (p.map (List.map k)) *
          (p.map (treeSumFuel (fun p => CayleyTrees.vertex B (p.map (List.map k)))
            (fun X => -(CayleyTrees.prop B (X.map k))⁻¹) n)).prod).sum) =
          CayleyTrees.numerFuel B n (w.map k) := by
        simp only [CayleyTrees.numerFuel, CayleyTrees.oddSplits_map, List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply, List.map_map]
        congr 2
        exact List.map_congr_left fun b _ => treeSumFuel_eq_currFuel B k n b
      rw [h]
      ring

theorem curr_eq_treeSum (B : LinearMap.BilinForm K V) (k : α → V) (w : List α) :
    CayleyTrees.curr B (w.map k) =
      treeSum (fun p => CayleyTrees.vertex B (p.map (List.map k)))
        (fun X => -(CayleyTrees.prop B (X.map k))⁻¹) w := by
  rw [CayleyTrees.curr, List.length_map]
  exact (treeSumFuel_eq_currFuel B k w.length w).symm

theorem numer_eq_rootSum (B : LinearMap.BilinForm K V) (k : α → V) (w : List α) :
    CayleyTrees.numer B (w.map k) =
      rootSum (fun p => CayleyTrees.vertex B (p.map (List.map k)))
        (fun X => -(CayleyTrees.prop B (X.map k))⁻¹) w := by
  cases w with
  | nil => simp [CayleyTrees.numer, CayleyTrees.numerFuel_nil, rootSum,
      PlanarTreeEnumeration20261015.completeTrees, PlanarTreeEnumeration20261015.enumerateTrees]
  | cons a w =>
    change _ = rootSumFuel _ _ (w.length + 1) (a :: w)
    rw [rootSumFuel_succ, oddSplits_eq, ← CayleyTrees.numerFuel_eq_numer B (n := w.length)
      (by simp only [List.length_cons, List.length_map]; omega)]
    simp only [CayleyTrees.numerFuel, CayleyTrees.oddSplits_map, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, List.map_map]
    congr 2
    exact List.map_congr_left fun b _ => (treeSumFuel_eq_currFuel B k w.length b).symm

end
end PionProjection.PlanarTrees
