import YMEYM.HiddenZerosEightVertices

namespace PionProjection.HiddenZeros.Eight
open YMEYM ChiralAction CayleyTrees
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
def rotationTerm (t J L : Fin 8 → K) (j : Fin 8) : K :=
  (1 / 8 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2)), (t (j+3)), (t (j+4)), (t (j+5)), (t (j+6)), (t (j+7))]) +
  (1 / 6 : K) * (Vlist [(t (j+0) + t (j+1) + t (j+2)), (t (j+3)), (t (j+4)), (t (j+5)), (t (j+6)), (t (j+7))]) * J (j+0) +
  (1 / 6 : K) * (Vlist [(t (j+0)), (t (j+1) + t (j+2) + t (j+3)), (t (j+4)), (t (j+5)), (t (j+6)), (t (j+7))]) * J (j+1) +
  (1 / 6 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2) + t (j+3) + t (j+4)), (t (j+5)), (t (j+6)), (t (j+7))]) * J (j+2) +
  (1 / 4 : K) * (Vlist [(t (j+0) + t (j+1) + t (j+2) + t (j+3) + t (j+4)), (t (j+5)), (t (j+6)), (t (j+7))]) * L (j+0) +
  (1 / 6 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2)), (t (j+3) + t (j+4) + t (j+5)), (t (j+6)), (t (j+7))]) * J (j+3) +
  (1 / 4 : K) * (Vlist [(t (j+0) + t (j+1) + t (j+2)), (t (j+3) + t (j+4) + t (j+5)), (t (j+6)), (t (j+7))]) * J (j+0) * J (j+3) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1) + t (j+2) + t (j+3) + t (j+4) + t (j+5)), (t (j+6)), (t (j+7))]) * L (j+1) +
  (1 / 6 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2)), (t (j+3)), (t (j+4) + t (j+5) + t (j+6)), (t (j+7))]) * J (j+4) +
  (1 / 4 : K) * (Vlist [(t (j+0) + t (j+1) + t (j+2)), (t (j+3)), (t (j+4) + t (j+5) + t (j+6)), (t (j+7))]) * J (j+0) * J (j+4) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1) + t (j+2) + t (j+3)), (t (j+4) + t (j+5) + t (j+6)), (t (j+7))]) * J (j+1) * J (j+4) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2) + t (j+3) + t (j+4) + t (j+5) + t (j+6)), (t (j+7))]) * L (j+2) +
  (1 / 6 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2)), (t (j+3)), (t (j+4)), (t (j+5) + t (j+6) + t (j+7))]) * J (j+5) +
  (1 / 4 : K) * (Vlist [(t (j+0) + t (j+1) + t (j+2)), (t (j+3)), (t (j+4)), (t (j+5) + t (j+6) + t (j+7))]) * J (j+0) * J (j+5) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1) + t (j+2) + t (j+3)), (t (j+4)), (t (j+5) + t (j+6) + t (j+7))]) * J (j+1) * J (j+5) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2) + t (j+3) + t (j+4)), (t (j+5) + t (j+6) + t (j+7))]) * J (j+2) * J (j+5) +
  (1 / 4 : K) * (Vlist [(t (j+0)), (t (j+1)), (t (j+2)), (t (j+3) + t (j+4) + t (j+5) + t (j+6) + t (j+7))]) * L (j+3)

def cyclicSum (t J L : Fin 8 → K) : K :=
  rotationTerm t J L 0 + rotationTerm t J L 1 + rotationTerm t J L 2 + rotationTerm t J L 3 + rotationTerm t J L 4 + rotationTerm t J L 5 + rotationTerm t J L 6 + rotationTerm t J L 7

variable {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (P : V)
def localTree (w : List V) : K := ((srcSplits w).map fun p =>
  (1 / (p.length : K)) * Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod).sum

private theorem blockCharge (b : List V) : tBlock B P b = (b.map (fun v => tBlock B P [v])).sum := by
  induction b with
  | nil => simp [tBlock, total]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [tBlock, total, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply]
    ring

def triples (w : Fin 8 → V) (j : Fin 8) := j3 B (w j) (w (j+1)) (w (j+2))
def quints (w : Fin 8 → V) (j : Fin 8) := j5 B (w j) (w (j+1)) (w (j+2)) (w (j+3)) (w (j+4))
def charges (w : Fin 8 → V) (j : Fin 8) := tBlock B P [w j]

set_option maxHeartbeats 1500000 in
private theorem local_eq (w : Fin 8 → V) (j : Fin 8) :
    localTree B P [w (j+0), w (j+1), w (j+2), w (j+3), w (j+4), w (j+5), w (j+6), w (j+7)] = rotationTerm (charges B P w) (triples B w) (quints B w) j := by
  rw [localTree, sourceSplits, rotationTerm]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    curr_singleton, mul_one, one_mul, add_zero, charges, triples, quints, j3, j5, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  simp only [blockCharge B P (_ :: _ :: _), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [add_assoc, Fin.reduceAdd]
  <;> ring

set_option maxHeartbeats 2500000 in
theorem source_cyclic (w : Fin 8 → V) : treeSum B P [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7] = cyclicSum (charges B P w) (triples B w) (quints B w) := by
  change ([0, 1, 2, 3, 4, 5, 6, 7].map (fun j : ℕ => localTree B P (([w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]).rotate j))).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold cyclicSum
  have h0 := local_eq B P w 0
  have h1 := local_eq B P w 1
  have h2 := local_eq B P w 2
  have h3 := local_eq B P w 3
  have h4 := local_eq B P w 4
  have h5 := local_eq B P w 5
  have h6 := local_eq B P w 6
  have h7 := local_eq B P w 7
  simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7
  change localTree B P [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7] + (localTree B P [w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 0] + (localTree B P [w 2, w 3, w 4, w 5, w 6, w 7, w 0, w 1] + (localTree B P [w 3, w 4, w 5, w 6, w 7, w 0, w 1, w 2] + (localTree B P [w 4, w 5, w 6, w 7, w 0, w 1, w 2, w 3] + (localTree B P [w 5, w 6, w 7, w 0, w 1, w 2, w 3, w 4] + (localTree B P [w 6, w 7, w 0, w 1, w 2, w 3, w 4, w 5] + (localTree B P [w 7, w 0, w 1, w 2, w 3, w 4, w 5, w 6]))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

end
end PionProjection.HiddenZeros.Eight
