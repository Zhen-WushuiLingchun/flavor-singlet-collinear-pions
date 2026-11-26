import YMEYM.HiddenZerosRootedInputs

/-! Split the actual cyclic source cuts according to direct attachment of the marked leg. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM YMEYM.QTDSQuarticTreeSum237

noncomputable section

def markedCutWeight {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (j : ℕ) (p : List (List (Fin r))) : K :=
  (1 / (p.length : K)) *
    wVertex (p.map fun b => ChiralAction.tBlock (form r s) (src K r) (vec K r b))
      (altPattern (decide (j % 2 = 0)) p.length) *
    polProd (JQ r s im true) (JQ r s im false) p (altPattern (decide (j % 2 = 0)) p.length)

def indirectCutSum {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (i : Fin r) : K :=
  ((List.range r).map fun j =>
    (((ChiralAction.srcSplits ((cyc r i.val).rotate j)).filter fun p => decide ([i] ∉ p)).map
      (markedCutWeight r s im j)).sum).sum

private theorem dm_as_label_sum {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K)
    (im : K) (w : List (Fin r)) :
    dm r s im 0 (vec K r w) =
      ((List.range w.length).map fun j =>
        ((ChiralAction.srcSplits (w.rotate j)).map (markedCutWeight r s im j)).sum).sum := by
  unfold dm vec quarticSourceTreeSum
  rw [List.length_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [← List.map_rotate, ChiralAction.srcSplits_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [markedCutWeight, Function.comp_def, List.length_map, List.map_map, polProd_map, vec]
  rfl

private theorem sum_divide_cuts {K α : Type*} [Field K] (P : α → Prop) [DecidablePred P]
    (f : α → K) (l : List α) :
    (l.map f).sum = ((l.filter fun p => decide (P p)).map f).sum +
      ((l.filter fun p => decide (¬ P p)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a <;> simp [h, ih] <;> ring

/-- The split into direct and indirect cuts is exact on the frozen regular domain.
The remaining indirect sum has the original source-rooted orientations. -/
theorem F_eq_direct_add_indirect {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1)
    (i : Fin r) (table : IsTable r s) (reg : Regular r s) :
    F r s = directSum r s im i false + indirectCutSum r s im i := by
  rw [F_eq_marked_dm r s im him i table reg, dm_as_label_sum]
  simp only [cyc, List.length_rotate, List.length_finRange]
  unfold directSum indirectCutSum
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  exact sum_divide_cuts (fun p : List (List (Fin r)) => [i] ∈ p)
    (markedCutWeight r s im j) (ChiralAction.srcSplits ((cyc r i.val).rotate j))

end
end PionProjection.HiddenZeros
