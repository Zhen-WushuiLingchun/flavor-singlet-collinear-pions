import YMEYM.HiddenZerosBase

/-! The six exchange diagrams and the contact term in the seven-point source. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM
open scoped BigOperators

universe u

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem tripleNorm {r : ℕ} (s : Fin r → Fin r → K) (hs : IsTable r s)
    (a b c : Fin r) :
    form r s (leg K r a + leg K r b + leg K r c) (leg K r a + leg K r b + leg K r c) =
      s a b + s a c + s b c := by
  simp only [map_add, LinearMap.add_apply, form_leg, hs.2]
  rw [hs.1 b a, hs.1 c a, hs.1 c b]
  ring

theorem pairNorm {r : ℕ} (s : Fin r → Fin r → K) (hs : IsTable r s)
    (a c : Fin r) :
    form r s (leg K r a + leg K r c) (leg K r a + leg K r c) = s a c := by
  simp only [map_add, LinearMap.add_apply, form_leg, hs.2]
  rw [hs.1 c a]
  ring

theorem tBlock_three_legs {r : ℕ} (s : Fin r → Fin r → K) (a b c : Fin r) :
    ChiralAction.tBlock (form r s) (src K r) [leg K r a, leg K r b, leg K r c] =
      charge r s a + charge r s b + charge r s c := by
  rw [← tBlock_leg_eq_charge s a, ← tBlock_leg_eq_charge s b, ← tBlock_leg_eq_charge s c]
  simp only [ChiralAction.tBlock, CayleyTrees.total, List.sum_cons, List.sum_nil, add_zero,
    map_add, LinearMap.add_apply]
  ring

private def localSix (B : LinearMap.BilinForm K (Fin 6 → K)) (P : Fin 6 → K)
    (w : List (Fin 6 → K)) : K :=
  ((ChiralAction.srcSplits w).map fun p =>
    (1 / (p.length : K)) * ChiralAction.Vlist (p.map (ChiralAction.tBlock B P)) *
      (p.map (CayleyTrees.curr B)).prod).sum

private def contact (t1 t2 t3 t4 t5 t6 : K) : K :=
  t1*t2*t3*t4 + t2*t3*t4*t5 + t3*t4*t5*t6 + t4*t5*t6*t1 + t5*t6*t1*t2 + t6*t1*t2*t3

omit [CharZero K] in
private theorem Vlist_six (a b c d e f : K) :
    ChiralAction.Vlist [a, b, c, d, e, f] = -contact a b c d e f / 12 := by
  unfold ChiralAction.Vlist
  change ChiralAction.Vphi 6 (fun i : Fin 6 => ([a,b,c,d,e,f] : List K).getD i 0) = _
  rw [ChiralAction.Vphi_six, Fin.sum_univ_six]
  norm_num [contact, Fin.reduceAdd]

private theorem srcSplits_six {α : Type*} (a b c d e f : α) :
    ChiralAction.srcSplits [a, b, c, d, e, f] =
      [[[a],[b],[c],[d],[e],[f]], [[a,b,c],[d],[e],[f]], [[a],[b,c,d],[e],[f]],
       [[a],[b],[c,d,e],[f]], [[a],[b],[c],[d,e,f]]] := by
  simp [ChiralAction.srcSplits, CayleyTrees.splits]

private def exchange (s : Fin 6 → Fin 6 → K) (a b c d e f : Fin 6) : K :=
  s a c * (charge 6 s a + charge 6 s b + charge 6 s c) *
    charge 6 s d * charge 6 s e * charge 6 s f / (s a b + s a c + s b c)

private theorem localSix_eq (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s)
    (a b c d e f : Fin 6) :
    localSix (form 6 s) (src K 6)
        [leg K 6 a, leg K 6 b, leg K 6 c, leg K 6 d, leg K 6 e, leg K 6 f] =
      (exchange s a b c d e f + exchange s b c d e f a +
        exchange s c d e f a b + exchange s d e f a b c) / 48 -
      contact (charge 6 s a) (charge 6 s b) (charge 6 s c)
        (charge 6 s d) (charge 6 s e) (charge 6 s f) / 72 := by
  simp only [localSix, srcSplits_six, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    DiskSource.Vlist_four, Vlist_six, CayleyTrees.curr_singleton, CayleyTrees.curr_three,
    tripleNorm s hs, pairNorm s hs, tBlock_leg_eq_charge, tBlock_three_legs, exchange]
  push_cast
  ring

theorem sevenCompact : SevenCompactContract.{u} := by
  intro K _ _ s hs _
  change ChiralAction.treeSum (form 6 s) (src K 6) (vec K 6 (List.finRange 6)) = _
  unfold ChiralAction.treeSum
  change (([0, 1, 2, 3, 4, 5] : List ℕ).map fun j =>
    localSix (form 6 s) (src K 6) ((vec K 6 (List.finRange 6)).rotate j)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change
    localSix (form 6 s) (src K 6) [leg K 6 0, leg K 6 1, leg K 6 2, leg K 6 3, leg K 6 4, leg K 6 5] +
    (localSix (form 6 s) (src K 6) [leg K 6 1, leg K 6 2, leg K 6 3, leg K 6 4, leg K 6 5, leg K 6 0] +
    (localSix (form 6 s) (src K 6) [leg K 6 2, leg K 6 3, leg K 6 4, leg K 6 5, leg K 6 0, leg K 6 1] +
    (localSix (form 6 s) (src K 6) [leg K 6 3, leg K 6 4, leg K 6 5, leg K 6 0, leg K 6 1, leg K 6 2] +
    (localSix (form 6 s) (src K 6) [leg K 6 4, leg K 6 5, leg K 6 0, leg K 6 1, leg K 6 2, leg K 6 3] +
    (localSix (form 6 s) (src K 6) [leg K 6 5, leg K 6 0, leg K 6 1, leg K 6 2, leg K 6 3, leg K 6 4] + 0))))) = _
  simp only [localSix_eq s hs, Fin.sum_univ_six, Fin.reduceAdd, exchange, contact]
  ring

theorem sevenSum : SevenSumContract.{u} := by
  intro K _ _ s hs
  simp only [X7, Y7, charge, Fin.sum_univ_six, hs.2]
  rw [hs.1 5 0, hs.1 5 1, hs.1 1 0]
  ring

theorem X7_ne_zero (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s) (h : Regular 6 s) :
    X7 s ≠ 0 := by
  have h0 := h 0 (by decide) 0 3 (by decide)
    (by change 3 + 2 ≤ 6; decide) (by decide) (by change 0 + 3 ≤ 6; decide)
  change form 6 s (CayleyTrees.total [leg K 6 0, leg K 6 1, leg K 6 2])
      (CayleyTrees.total [leg K 6 0, leg K 6 1, leg K 6 2]) ≠ 0 at h0
  simpa only [CayleyTrees.total, List.sum_cons, List.sum_nil, add_zero, ← add_assoc,
    tripleNorm s hs, X7] using h0

theorem Y7_ne_zero (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s) (h : Regular 6 s) :
    Y7 s ≠ 0 := by
  have h5 := h 5 (by decide) 0 3 (by decide)
    (by change 3 + 2 ≤ 6; decide) (by decide) (by change 0 + 3 ≤ 6; decide)
  change form 6 s (CayleyTrees.total [leg K 6 5, leg K 6 0, leg K 6 1])
      (CayleyTrees.total [leg K 6 5, leg K 6 0, leg K 6 1]) ≠ 0 at h5
  simpa only [CayleyTrees.total, List.sum_cons, List.sum_nil, add_zero, ← add_assoc,
    tripleNorm s hs, Y7] using h5

theorem sevenReduced : SevenReducedContract.{u} := by
  intro K _ _ s hs hreg h0 h1
  rw [sevenCompact K s hs hreg]
  simp only [Fin.sum_univ_six, Fin.reduceAdd, h0, h1, zero_add, add_zero, zero_mul,
    mul_zero, zero_div, sub_zero, sub_self, X7, Y7, f4]
  rw [hs.1 5 1]
  ring

end
end PionProjection.HiddenZeros

