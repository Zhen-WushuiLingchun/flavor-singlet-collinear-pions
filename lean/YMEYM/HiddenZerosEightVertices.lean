import YMEYM.HiddenZerosSeven
import YMEYM.SourceCutCyclic

namespace PionProjection.HiddenZeros.Eight
open YMEYM ChiralAction CayleyTrees
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem eightGaps : ChiralAction.oddGapSets 8 = {(0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 6, 7), (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 6, 7), (0, 5, 6, 7), (1, 2, 3, 4), (1, 2, 3, 6), (1, 2, 5, 6), (1, 4, 5, 6), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 6, 7), (2, 5, 6, 7), (3, 4, 5, 6), (4, 5, 6, 7)} := by
  decide

theorem weights6 (t0 t1 t2 t3 t4 t5 : K) :
    Vlist [t0, t1, t2, t3, t4, t5] = -(t0 * t1 * t2 * t3 + t0 * t1 * t2 * t5 + t0 * t1 * t4 * t5 + t0 * t3 * t4 * t5 + t1 * t2 * t3 * t4 + t2 * t3 * t4 * t5) / 12 := by
  change Vphi 6 (fun i : Fin 6 => ([t0, t1, t2, t3, t4, t5] : List K).getD i 0) = _
  rw [Vphi_six, Fin.sum_univ_six]
  norm_num [Fin.reduceAdd] <;> ring

theorem weights8 (t0 t1 t2 t3 t4 t5 t6 t7 : K) :
    Vlist [t0, t1, t2, t3, t4, t5, t6, t7] = (t0 * t1 * t2 * t3 + t0 * t1 * t2 * t5 + t0 * t1 * t2 * t7 + t0 * t1 * t4 * t5 + t0 * t1 * t4 * t7 + t0 * t1 * t6 * t7 + t0 * t3 * t4 * t5 + t0 * t3 * t4 * t7 + t0 * t3 * t6 * t7 + t0 * t5 * t6 * t7 + t1 * t2 * t3 * t4 + t1 * t2 * t3 * t6 + t1 * t2 * t5 * t6 + t1 * t4 * t5 * t6 + t2 * t3 * t4 * t5 + t2 * t3 * t4 * t7 + t2 * t3 * t6 * t7 + t2 * t5 * t6 * t7 + t3 * t4 * t5 * t6 + t4 * t5 * t6 * t7) / 12 := by
  change Vphi 8 (fun i : Fin 8 => ([t0, t1, t2, t3, t4, t5, t6, t7] : List K).getD i 0) = _
  rw [Vphi, oddGapSum, eightGaps]
  norm_num [Finset.sum_insert] <;> ring

set_option maxHeartbeats 2000000 in
theorem sourceSplits {α : Type*} (a b c d e f g h : α) :
    srcSplits [a, b, c, d, e, f, g, h] =
    [[[a], [b], [c], [d], [e], [f], [g], [h]],
     [[a, b, c], [d], [e], [f], [g], [h]],
     [[a], [b, c, d], [e], [f], [g], [h]],
     [[a], [b], [c, d, e], [f], [g], [h]],
     [[a, b, c, d, e], [f], [g], [h]],
     [[a], [b], [c], [d, e, f], [g], [h]],
     [[a, b, c], [d, e, f], [g], [h]],
     [[a], [b, c, d, e, f], [g], [h]],
     [[a], [b], [c], [d], [e, f, g], [h]],
     [[a, b, c], [d], [e, f, g], [h]],
     [[a], [b, c, d], [e, f, g], [h]],
     [[a], [b], [c, d, e, f, g], [h]],
     [[a], [b], [c], [d], [e], [f, g, h]],
     [[a, b, c], [d], [e], [f, g, h]],
     [[a], [b, c, d], [e], [f, g, h]],
     [[a], [b], [c, d, e], [f, g, h]],
     [[a], [b], [c], [d, e, f, g, h]]] := by
  simp [srcSplits, splits]

variable {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)
def mass (b : List V) := B b.sum b.sum
def j3 (a b c : V) := curr B [a,b,c]
def j5 (a b c d e : V) := curr B [a,b,c,d,e]
theorem j5_expansion (a b c d e : V) :
    j5 B a b c d e = (mass B [a,b,c,e] * j3 B a b c + mass B [a,e] * j3 B b c d +
      mass B [a,c,d,e] * j3 B c d e - mass B [a,c,e]) / mass B [a,b,c,d,e] := by
  rw [j5, curr_of_length_ne_one B (by simp), numer_eq, oddSplits_five]
  simp only [vertex, oddSum, alt, total, mass, prop, j3, curr_singleton,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
    List.nil_append, List.cons_append, List.append_nil, add_zero, mul_one, one_mul]
  norm_num <;> ring

end
end PionProjection.HiddenZeros.Eight
