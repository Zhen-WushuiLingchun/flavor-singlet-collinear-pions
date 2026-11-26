import YMEYM.HiddenZerosEightDiagrams
namespace PionProjection.HiddenZeros.Eight
open YMEYM
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 3000000 in
theorem group3 (t J L : Fin 8 → K)
    (hz0 : t 0 = 0) (hz1 : t 1 = 0) (hz2 : t 2 = 0) :
    cyclicSum t J L = (
      t 3 * t 4 * t 5 * t 6 * (0 + 1 - J 1 - J 0 - J 6 + J 1 * J 6 - J 7 + L 6 + L 7)
      + t 4 * t 5 * t 6 * t 7 * (0 + 1 - J 2 - J 1 - J 0 + L 0 - J 7 + J 2 * J 7 + L 7)
      + t 3 * t 5 * t 6 * t 7 * (0 - J 2 + L 0 + J 2 * J 7)
      + t 3 * t 4 * t 5 * t 7 * (0 - J 6 + J 1 * J 6 + L 6)
    ) / 12 := by
  simp only [cyclicSum, rotationTerm, weights8, weights6, DiskSource.Vlist_four,
    Fin.reduceAdd, hz0, hz1, hz2, add_zero, zero_add, mul_zero, zero_mul, zero_div, neg_zero, one_mul, mul_one]
  ring

set_option maxHeartbeats 3000000 in
theorem group4 (t J L : Fin 8 → K)
    (hz0 : t 0 = 0) (hz1 : t 1 = 0) (hz2 : t 2 = 0) (hz3 : t 3 = 0) :
    cyclicSum t J L = (
      t 4 * t 5 * t 6 * t 7 * (0 + 1 - J 2 - J 1 - J 0 + L 0 - J 7 + J 2 * J 7 + L 7)
    ) / 12 := by
  simp only [cyclicSum, rotationTerm, weights8, weights6, DiskSource.Vlist_four,
    Fin.reduceAdd, hz0, hz1, hz2, hz3, add_zero, zero_add, mul_zero, zero_mul, zero_div, neg_zero, one_mul, mul_one]
  ring

end PionProjection.HiddenZeros.Eight
