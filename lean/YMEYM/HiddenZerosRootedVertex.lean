import YMEYM.HiddenZerosBase

/-! The literal quartic-action vertex with the marked external pion and one source branch. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

noncomputable section

private theorem pair_of_block {K : Type*} [Field K] [CharZero K] (r : ℕ)
    (s : Fin r → Fin r → K) (i : Fin r) (b : List (Fin r)) :
    2 * form r s (leg K r i) (vec K r b).sum = pairSum r s i b := by
  induction b with
  | nil => simp [vec, pairSum]
  | cons j rest ih =>
    simp only [vec, pairSum, List.map_cons, List.sum_cons, LinearMap.map_add] at *
    rw [mul_add, form_leg, ih]
    ring

private theorem three_momenta {K : Type*} [Field K] (r : ℕ) (i : Fin r)
    (left middle right : List (Fin r))
    (flat : cyc r i.val = i :: (left ++ middle ++ right)) :
    (vec K r left).sum + (vec K r middle).sum + (vec K r right).sum + src K r =
      -leg K r i := by
  have eq : (vec K r (cyc r i.val)).sum = (vec K r (List.finRange r)).sum :=
    ((List.rotate_perm (List.finRange r) i.val).map (leg K r)).sum_eq
  rw [src_eq_neg_sum_legs, ← eq, flat]
  simp only [vec, List.map_cons, List.map_append, List.sum_append, List.sum_cons]
  abel

private def attached {K : Type*} [Field K] (r : ℕ) (placement branch : Fin 3)
    (b : List (Fin r)) : List (Fin r → K) :=
  vec K r b ++ if placement = branch then [src K r] else []

/-- The root is positive in the alternating assignment. The unique branch with a
source insertion carries \(P\) in addition to its hard-word momentum. Only the
middle placement contributes the additional \(t_i\). -/
theorem rooted_quartic_kernel {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1)
    (i : Fin r) (table : IsTable r s) (left middle right : List (Fin r))
    (flat : cyc r i.val = i :: (left ++ middle ++ right)) (placement : Fin 3) :
    QTDSQuarticAction238.quarticActionVertex (gmat r s) im
      [attached r placement 0 left, attached r placement 1 middle, attached r placement 2 right] true =
      -pairSum r s i middle - if placement = 1 then charge r s i else 0 := by
  have symm : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  have momentum := three_momenta (K := K) r i left middle right flat
  have whole : CayleyTrees.total
      (attached r placement (0 : Fin 3) left ++ attached r placement 1 middle ++ attached r placement 2 right)
      = -leg K r i := by
    rw [← momentum]
    fin_cases placement <;> simp [attached, CayleyTrees.total, List.sum_append] <;> abel
  have middle_sum : CayleyTrees.total (attached r placement 1 middle) =
      (vec K r middle).sum + if placement = 1 then src K r else 0 := by
    unfold attached CayleyTrees.total
    split_ifs <;> simp [List.sum_append]
  rw [QTDSQuarticAction238.quarticActionVertex_minus_kernel symm him, whole, middle_sum,
    QTDSQuarticAction238.metric_bilin_symm symm]
  change 2 * form r s (-leg K r i)
      ((vec K r middle).sum + if placement = 1 then src K r else 0) = _
  simp only [map_neg, LinearMap.neg_apply, LinearMap.map_add, mul_add, mul_neg]
  rw [pair_of_block]
  split_ifs <;> simp [sub_eq_add_neg]
  change 2 * form r s (leg K r i) (src K r) = charge r s i
  simpa [ChiralAction.tBlock, CayleyTrees.total] using tBlock_leg_eq_charge s i

end
end PionProjection.HiddenZeros
