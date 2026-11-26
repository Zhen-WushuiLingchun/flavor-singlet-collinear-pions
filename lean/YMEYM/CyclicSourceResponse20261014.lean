import YMEYM.CyclicSourceCounting20261014

/-! One square-zero response. The source coefficient and every lower-current
coefficient are both retained. Block indices, rather than block values, mark
the insertion, so equal block labels still contribute at every position. -/
set_option maxHeartbeats 0
set_option autoImplicit false
open scoped BigOperators

namespace YMEYM.CyclicSourceCounting20261014

variable {h b : ℕ} {K : Type*}

/-- A named square-zero element keeps the extension's algebra instances visible. -/
def dualValue (a c : K) : TrivSqZeroExt K K := (a, c)

@[simp] theorem dualValue_fst (a c : K) : TrivSqZeroExt.fst (dualValue a c) = a := rfl

@[simp] theorem dualValue_snd (a c : K) : TrivSqZeroExt.snd (dualValue a c) = c := rfl

/-- The explicit sum of one current response at each block position. -/
def currentResponse [CommSemiring K] (J0 J2 : List (ZMod h) → K)
    (B : List (List (ZMod h))) : K :=
  (B.zipIdx.map fun p =>
    blockProduct J0 (B.take p.2) * J2 p.1 * blockProduct J0 (B.drop (p.2 + 1))).sum

theorem dual_blockProduct_fst [CommSemiring K] (J0 J2 : List (ZMod h) → K)
    (B : List (List (ZMod h))) :
    TrivSqZeroExt.fst (blockProduct (fun T => dualValue (J0 T) (J2 T)) B) =
      blockProduct J0 B := by
  change TrivSqZeroExt.fst ((B.map (fun T => dualValue (J0 T) (J2 T))).prod) = _
  rw [TrivSqZeroExt.fst_list_prod]
  simp [blockProduct, List.map_map, Function.comp_def]

theorem dual_blockProduct_snd [CommSemiring K] (J0 J2 : List (ZMod h) → K)
    (B : List (List (ZMod h))) :
    TrivSqZeroExt.snd (blockProduct (fun T => dualValue (J0 T) (J2 T)) B) =
      currentResponse J0 J2 B := by
  change TrivSqZeroExt.snd ((B.map (fun T => dualValue (J0 T) (J2 T))).prod) = _
  rw [TrivSqZeroExt.snd_list_prod]
  simp [currentResponse, blockProduct, List.zipIdx_map, List.map_map,
    Function.comp_def, smul_eq_mul]

theorem dual_vertex_fst [CommSemiring K] (l0 l2 : List (List (ZMod h)) → K)
    (B : List (List (ZMod h))) :
    TrivSqZeroExt.fst (cyclicVertex b (fun T => dualValue (l0 T) (l2 T)) B) =
      cyclicVertex b l0 B := by
  simp [cyclicVertex, TrivSqZeroExt.fst_sum]

theorem dual_vertex_snd [CommSemiring K] (l0 l2 : List (List (ZMod h)) → K)
    (B : List (List (ZMod h))) :
    TrivSqZeroExt.snd (cyclicVertex b (fun T => dualValue (l0 T) (l2 T)) B) =
      cyclicVertex b l2 B := by
  simp [cyclicVertex, TrivSqZeroExt.snd_sum]

/-- Natural-b equality for the complete first square-zero response. -/
theorem natural_b_source_response [CommSemiring K] [NeZero h] (hb : 0 < b)
    (l0 l2 : List (List (ZMod h)) → K) (J0 J2 : List (ZMod h) → K) :
    (b : K) *
      (∑ x : Index h b,
        (l2 (blocks x) * blockProduct J0 (blocks x) +
          l0 (blocks x) * currentResponse J0 J2 (blocks x))) =
      ∑ x : Index h b,
        (cyclicVertex b l2 (blocks x) * blockProduct J0 (blocks x) +
          cyclicVertex b l0 (blocks x) * currentResponse J0 J2 (blocks x)) := by
  classical
  have eq := natural_b_source_counting hb
    (fun T => dualValue (l0 T) (l2 T))
    (fun T => dualValue (J0 T) (J2 T))
  have eq2 := congrArg (fun t : TrivSqZeroExt K K => TrivSqZeroExt.snd t) eq
  simpa [rawSource, cyclicSource, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.snd_mul, dual_blockProduct_fst, dual_blockProduct_snd,
    dual_vertex_fst, dual_vertex_snd, smul_eq_mul, op_smul_eq_smul,
    add_comm] using eq2

/-- Division by b after taking the complete square-zero coefficient. -/
theorem one_div_b_source_response [Field K] [CharZero K] [NeZero h] (hb : 0 < b)
    (l0 l2 : List (List (ZMod h)) → K) (J0 J2 : List (ZMod h) → K) :
    (∑ x : Index h b,
        (l2 (blocks x) * blockProduct J0 (blocks x) +
          l0 (blocks x) * currentResponse J0 J2 (blocks x))) =
      (1 / (b : K)) *
        ∑ x : Index h b,
          (cyclicVertex b l2 (blocks x) * blockProduct J0 (blocks x) +
            cyclicVertex b l0 (blocks x) * currentResponse J0 J2 (blocks x)) := by
  have hbn : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← natural_b_source_response hb l0 l2 J0 J2, one_div, ← mul_assoc,
    inv_mul_cancel₀ hbn, one_mul]

end YMEYM.CyclicSourceCounting20261014
