import YMEYM.HiddenZerosFrozen

/-! Finite coefficient tables for the odd-gap vertex, certified against the literal `Vphi`. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace PionProjection.HiddenZeros

open YMEYM.ChiralAction

noncomputable section

private def vertexPattern {m : ℕ} (entries : List (Tup m)) (ts : List ℚ) : ℚ :=
  (-1 : ℚ) ^ (m / 2 - 2) / 12 * (entries.map (quad fun (i : Fin m) => ts.getD i 0)).sum

private theorem vertexPattern_eq {m : ℕ} (entries : List (Tup m))
    (hn : entries.Nodup) (hset : entries.toFinset = oddGapSets m)
    (ts : List ℚ) (h : ts.length = m) : vertexPattern entries ts = Vlist ts := by
  unfold vertexPattern Vlist
  rw [Vphi_cast h.symm, Vphi, oddGapSum_eq, ← hset, List.sum_toFinset _ hn]
  simp only [Fin.val_cast]

private def marks4 : List (Tup 4) := [
  (0, 1, 2, 3)
]

private theorem marks4_nodup : marks4.Nodup := by decide +kernel
private theorem marks4_exact : marks4.toFinset = oddGapSets 4 := by decide +kernel

private def marks6 : List (Tup 6) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 4, 5), (0, 3, 4, 5), (1, 2, 3, 4), (2, 3, 4, 5)
]

private theorem marks6_nodup : marks6.Nodup := by decide +kernel
private theorem marks6_exact : marks6.toFinset = oddGapSets 6 := by decide +kernel

private def marks8 : List (Tup 8) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 6, 7),
  (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 6, 7), (0, 5, 6, 7), (1, 2, 3, 4), (1, 2, 3, 6),
  (1, 2, 5, 6), (1, 4, 5, 6), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 6, 7), (2, 5, 6, 7),
  (3, 4, 5, 6), (4, 5, 6, 7)
]

private theorem marks8_nodup : marks8.Nodup := by decide +kernel
private theorem marks8_exact : marks8.toFinset = oddGapSets 8 := by decide +kernel

private def marks10 : List (Tup 10) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 4, 5), (0, 1, 4, 7),
  (0, 1, 4, 9), (0, 1, 6, 7), (0, 1, 6, 9), (0, 1, 8, 9), (0, 3, 4, 5), (0, 3, 4, 7),
  (0, 3, 4, 9), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 8, 9), (0, 5, 6, 7), (0, 5, 6, 9),
  (0, 5, 8, 9), (0, 7, 8, 9), (1, 2, 3, 4), (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 5, 6),
  (1, 2, 5, 8), (1, 2, 7, 8), (1, 4, 5, 6), (1, 4, 5, 8), (1, 4, 7, 8), (1, 6, 7, 8),
  (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 6, 7), (2, 3, 6, 9), (2, 3, 8, 9),
  (2, 5, 6, 7), (2, 5, 6, 9), (2, 5, 8, 9), (2, 7, 8, 9), (3, 4, 5, 6), (3, 4, 5, 8),
  (3, 4, 7, 8), (3, 6, 7, 8), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 8, 9), (4, 7, 8, 9),
  (5, 6, 7, 8), (6, 7, 8, 9)
]

private theorem marks10_nodup : marks10.Nodup := by decide +kernel
private theorem marks10_exact : marks10.toFinset = oddGapSets 10 := by decide +kernel

private def marks12 : List (Tup 12) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 2, 11), (0, 1, 4, 5),
  (0, 1, 4, 7), (0, 1, 4, 9), (0, 1, 4, 11), (0, 1, 6, 7), (0, 1, 6, 9), (0, 1, 6, 11),
  (0, 1, 8, 9), (0, 1, 8, 11), (0, 1, 10, 11), (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 4, 9),
  (0, 3, 4, 11), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 6, 11), (0, 3, 8, 9), (0, 3, 8, 11),
  (0, 3, 10, 11), (0, 5, 6, 7), (0, 5, 6, 9), (0, 5, 6, 11), (0, 5, 8, 9), (0, 5, 8, 11),
  (0, 5, 10, 11), (0, 7, 8, 9), (0, 7, 8, 11), (0, 7, 10, 11), (0, 9, 10, 11), (1, 2, 3, 4),
  (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 3, 10), (1, 2, 5, 6), (1, 2, 5, 8), (1, 2, 5, 10),
  (1, 2, 7, 8), (1, 2, 7, 10), (1, 2, 9, 10), (1, 4, 5, 6), (1, 4, 5, 8), (1, 4, 5, 10),
  (1, 4, 7, 8), (1, 4, 7, 10), (1, 4, 9, 10), (1, 6, 7, 8), (1, 6, 7, 10), (1, 6, 9, 10),
  (1, 8, 9, 10), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 4, 11), (2, 3, 6, 7),
  (2, 3, 6, 9), (2, 3, 6, 11), (2, 3, 8, 9), (2, 3, 8, 11), (2, 3, 10, 11), (2, 5, 6, 7),
  (2, 5, 6, 9), (2, 5, 6, 11), (2, 5, 8, 9), (2, 5, 8, 11), (2, 5, 10, 11), (2, 7, 8, 9),
  (2, 7, 8, 11), (2, 7, 10, 11), (2, 9, 10, 11), (3, 4, 5, 6), (3, 4, 5, 8), (3, 4, 5, 10),
  (3, 4, 7, 8), (3, 4, 7, 10), (3, 4, 9, 10), (3, 6, 7, 8), (3, 6, 7, 10), (3, 6, 9, 10),
  (3, 8, 9, 10), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 6, 11), (4, 5, 8, 9), (4, 5, 8, 11),
  (4, 5, 10, 11), (4, 7, 8, 9), (4, 7, 8, 11), (4, 7, 10, 11), (4, 9, 10, 11), (5, 6, 7, 8),
  (5, 6, 7, 10), (5, 6, 9, 10), (5, 8, 9, 10), (6, 7, 8, 9), (6, 7, 8, 11), (6, 7, 10, 11),
  (6, 9, 10, 11), (7, 8, 9, 10), (8, 9, 10, 11)
]

private theorem marks12_nodup : marks12.Nodup := by decide +kernel
private theorem marks12_exact : marks12.toFinset = oddGapSets 12 := by decide +kernel

private def marks14 : List (Tup 14) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 2, 11), (0, 1, 2, 13),
  (0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 4, 9), (0, 1, 4, 11), (0, 1, 4, 13), (0, 1, 6, 7),
  (0, 1, 6, 9), (0, 1, 6, 11), (0, 1, 6, 13), (0, 1, 8, 9), (0, 1, 8, 11), (0, 1, 8, 13),
  (0, 1, 10, 11), (0, 1, 10, 13), (0, 1, 12, 13), (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 4, 9),
  (0, 3, 4, 11), (0, 3, 4, 13), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 6, 11), (0, 3, 6, 13),
  (0, 3, 8, 9), (0, 3, 8, 11), (0, 3, 8, 13), (0, 3, 10, 11), (0, 3, 10, 13), (0, 3, 12, 13),
  (0, 5, 6, 7), (0, 5, 6, 9), (0, 5, 6, 11), (0, 5, 6, 13), (0, 5, 8, 9), (0, 5, 8, 11),
  (0, 5, 8, 13), (0, 5, 10, 11), (0, 5, 10, 13), (0, 5, 12, 13), (0, 7, 8, 9), (0, 7, 8, 11),
  (0, 7, 8, 13), (0, 7, 10, 11), (0, 7, 10, 13), (0, 7, 12, 13), (0, 9, 10, 11), (0, 9, 10, 13),
  (0, 9, 12, 13), (0, 11, 12, 13), (1, 2, 3, 4), (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 3, 10),
  (1, 2, 3, 12), (1, 2, 5, 6), (1, 2, 5, 8), (1, 2, 5, 10), (1, 2, 5, 12), (1, 2, 7, 8),
  (1, 2, 7, 10), (1, 2, 7, 12), (1, 2, 9, 10), (1, 2, 9, 12), (1, 2, 11, 12), (1, 4, 5, 6),
  (1, 4, 5, 8), (1, 4, 5, 10), (1, 4, 5, 12), (1, 4, 7, 8), (1, 4, 7, 10), (1, 4, 7, 12),
  (1, 4, 9, 10), (1, 4, 9, 12), (1, 4, 11, 12), (1, 6, 7, 8), (1, 6, 7, 10), (1, 6, 7, 12),
  (1, 6, 9, 10), (1, 6, 9, 12), (1, 6, 11, 12), (1, 8, 9, 10), (1, 8, 9, 12), (1, 8, 11, 12),
  (1, 10, 11, 12), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 4, 11), (2, 3, 4, 13),
  (2, 3, 6, 7), (2, 3, 6, 9), (2, 3, 6, 11), (2, 3, 6, 13), (2, 3, 8, 9), (2, 3, 8, 11),
  (2, 3, 8, 13), (2, 3, 10, 11), (2, 3, 10, 13), (2, 3, 12, 13), (2, 5, 6, 7), (2, 5, 6, 9),
  (2, 5, 6, 11), (2, 5, 6, 13), (2, 5, 8, 9), (2, 5, 8, 11), (2, 5, 8, 13), (2, 5, 10, 11),
  (2, 5, 10, 13), (2, 5, 12, 13), (2, 7, 8, 9), (2, 7, 8, 11), (2, 7, 8, 13), (2, 7, 10, 11),
  (2, 7, 10, 13), (2, 7, 12, 13), (2, 9, 10, 11), (2, 9, 10, 13), (2, 9, 12, 13), (2, 11, 12, 13),
  (3, 4, 5, 6), (3, 4, 5, 8), (3, 4, 5, 10), (3, 4, 5, 12), (3, 4, 7, 8), (3, 4, 7, 10),
  (3, 4, 7, 12), (3, 4, 9, 10), (3, 4, 9, 12), (3, 4, 11, 12), (3, 6, 7, 8), (3, 6, 7, 10),
  (3, 6, 7, 12), (3, 6, 9, 10), (3, 6, 9, 12), (3, 6, 11, 12), (3, 8, 9, 10), (3, 8, 9, 12),
  (3, 8, 11, 12), (3, 10, 11, 12), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 6, 11), (4, 5, 6, 13),
  (4, 5, 8, 9), (4, 5, 8, 11), (4, 5, 8, 13), (4, 5, 10, 11), (4, 5, 10, 13), (4, 5, 12, 13),
  (4, 7, 8, 9), (4, 7, 8, 11), (4, 7, 8, 13), (4, 7, 10, 11), (4, 7, 10, 13), (4, 7, 12, 13),
  (4, 9, 10, 11), (4, 9, 10, 13), (4, 9, 12, 13), (4, 11, 12, 13), (5, 6, 7, 8), (5, 6, 7, 10),
  (5, 6, 7, 12), (5, 6, 9, 10), (5, 6, 9, 12), (5, 6, 11, 12), (5, 8, 9, 10), (5, 8, 9, 12),
  (5, 8, 11, 12), (5, 10, 11, 12), (6, 7, 8, 9), (6, 7, 8, 11), (6, 7, 8, 13), (6, 7, 10, 11),
  (6, 7, 10, 13), (6, 7, 12, 13), (6, 9, 10, 11), (6, 9, 10, 13), (6, 9, 12, 13), (6, 11, 12, 13),
  (7, 8, 9, 10), (7, 8, 9, 12), (7, 8, 11, 12), (7, 10, 11, 12), (8, 9, 10, 11), (8, 9, 10, 13),
  (8, 9, 12, 13), (8, 11, 12, 13), (9, 10, 11, 12), (10, 11, 12, 13)
]

private theorem marks14_nodup : marks14.Nodup := by decide +kernel
private theorem marks14_exact : marks14.toFinset = oddGapSets 14 := by decide +kernel

def fixtureVertex (ts : List ℚ) : ℚ :=
  match ts.length with
  | 4 => vertexPattern marks4 ts
  | 6 => vertexPattern marks6 ts
  | 8 => vertexPattern marks8 ts
  | 10 => vertexPattern marks10 ts
  | 12 => vertexPattern marks12 ts
  | 14 => vertexPattern marks14 ts
  | _ => Vlist ts

theorem fixtureVertex_eq (ts : List ℚ) : fixtureVertex ts = Vlist ts := by
  unfold fixtureVertex
  split
  · exact vertexPattern_eq marks4 marks4_nodup marks4_exact ts (by assumption)
  · exact vertexPattern_eq marks6 marks6_nodup marks6_exact ts (by assumption)
  · exact vertexPattern_eq marks8 marks8_nodup marks8_exact ts (by assumption)
  · exact vertexPattern_eq marks10 marks10_nodup marks10_exact ts (by assumption)
  · exact vertexPattern_eq marks12 marks12_nodup marks12_exact ts (by assumption)
  · exact vertexPattern_eq marks14 marks14_nodup marks14_exact ts (by assumption)
  · rfl

end
end PionProjection.HiddenZeros

