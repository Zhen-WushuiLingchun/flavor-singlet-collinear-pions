import YMEYM.CyclicIntervalIndex20261014

/-! Finite source counting for actual consecutive cyclic blocks. The raw
vertex is completely arbitrary; no cyclic-invariance hypothesis is present. -/
set_option maxHeartbeats 0
set_option autoImplicit false
open scoped BigOperators

namespace YMEYM.CyclicSourceCounting20261014

variable {h b : ℕ} {K : Type*}

/-- Scalar current product, with one factor per block position. -/
def blockProduct [CommMonoid K] (J : List (ZMod h) → K)
    (B : List (List (ZMod h))) : K := (B.map J).prod

theorem blockProduct_rotate [CommMonoid K] (J : List (ZMod h) → K)
    (B : List (List (ZMod h))) (a : ℕ) :
    blockProduct J (B.rotate a) = blockProduct J B :=
  ((List.rotate_perm B a).map J).prod_eq

theorem blockProduct_rhoPower [CommMonoid K] (hb : 0 < b)
    (J : List (ZMod h) → K) (a : ℕ) (x : Index h b) :
    blockProduct J (blocks (rhoPower hb a x)) = blockProduct J (blocks x) := by
  rw [blocks_rhoPower, blockProduct_rotate]

/-- The actual b cyclic placements of an arbitrary raw ordered vertex. -/
def cyclicVertex [AddCommMonoid K] (b : ℕ)
    (l : List (List (ZMod h)) → K) (B : List (List (ZMod h))) : K :=
  ∑ a : Fin b, l (B.rotate a.val)

/-- Original finite trace-source reading, without a 1/h factor. -/
noncomputable def rawSource [CommSemiring K] [NeZero h]
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) : K :=
  ∑ x : Index h b, l (blocks x) * blockProduct J (blocks x)

/-- Source reading with the complete cyclic vertex and before division by b. -/
noncomputable def cyclicSource [CommSemiring K] [NeZero h]
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) : K :=
  ∑ x : Index h b, cyclicVertex b l (blocks x) * blockProduct J (blocks x)

theorem rotated_rawSource [CommSemiring K] [NeZero h] (hb : 0 < b)
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) (a : ℕ) :
    (∑ x : Index h b, l ((blocks x).rotate a) * blockProduct J (blocks x)) =
      rawSource (b := b) l J := by
  classical
  calc
    _ = ∑ x : Index h b,
        l (blocks (rhoPower hb a x)) * blockProduct J (blocks (rhoPower hb a x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [blocks_rhoPower, blockProduct_rotate]
    _ = rawSource (b := b) l J := by
      simpa [rawSource] using (rhoPower hb a).sum_comp
        (fun x => l (blocks x) * blockProduct J (blocks x))

/-- Natural-b equality over an arbitrary commutative semiring. -/
theorem natural_b_source_counting [CommSemiring K] [NeZero h] (hb : 0 < b)
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) :
    (b : K) * rawSource (b := b) l J = cyclicSource (b := b) l J := by
  classical
  unfold cyclicSource cyclicVertex
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [rotated_rawSource hb l J]
  simp [nsmul_eq_mul]

/-- Source 1/b, derived only after the natural-b equality. -/
theorem one_div_b_source_counting [Field K] [CharZero K] [NeZero h] (hb : 0 < b)
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) :
    rawSource (b := b) l J = (1 / (b : K)) * cyclicSource (b := b) l J := by
  have hbn : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← natural_b_source_counting hb l J, one_div, ← mul_assoc,
    inv_mul_cancel₀ hbn, one_mul]

/-- The concrete summation form, exposing every index and block definition. -/
theorem explicit_one_div_b [Field K] [CharZero K] [NeZero h] (hb : 0 < b)
    (l : List (List (ZMod h)) → K) (J : List (ZMod h) → K) :
    (∑ x : ZMod h × {c : Composition h // c.length = b},
        l (intervalLists x.1 x.2.val.blocks) *
          ((intervalLists x.1 x.2.val.blocks).map J).prod) =
      (1 / (b : K)) *
        ∑ x : ZMod h × {c : Composition h // c.length = b},
          (∑ a : Fin b, l ((intervalLists x.1 x.2.val.blocks).rotate a.val)) *
            ((intervalLists x.1 x.2.val.blocks).map J).prod :=
  one_div_b_source_counting hb l J

end YMEYM.CyclicSourceCounting20261014
