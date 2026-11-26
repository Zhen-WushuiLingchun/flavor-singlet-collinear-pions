import YMEYM.InteriorGenericCutRing20261003
import YMEYM.ActualGapWordSets20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-generic-divisor-locality-20261003/ActualGenericHalfDivisor20261003.lean`.
Original SHA-256 `278633f153a09368ac905b210c967738b19da45c7e1ad94328af9970dd745a70`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option synthInstance.maxHeartbeats 100000

namespace YMEYM.ActualGenericHalfDivisor20261003

open MvPolynomial YMEYM.InteriorGenericCutRing20261003 YMEYM.ActualGapWordSets20261003

open scoped BigOperators

noncomputable section

variable {h L : ℕ}

section NullTransport

variable {K : Type*} [Field K] [CharZero K]

end NullTransport

variable {k τ : Type*} [Field k] [CharZero k] [Fintype τ]

variable [Fact (2 ≤ (cutHardSet h L).card)] [Fact (2 ≤ (cutHardSet h L)ᶜ.card)]

def halfDivisor : Conserved k h τ :=
  Ideal.Quotient.mk _ (C (-1/2 : k)) * conservedCross k τ (cutHardSet h L)

omit [CharZero k] [Fact (2 ≤ (cutHardSet h L).card)] [Fact (2 ≤ (cutHardSet h L)ᶜ.card)] in
theorem halfDivisor_polynomial_dictionary :
    Ideal.Quotient.mk (Ideal.span {totalPoly (k := k) (h := h) (τ := τ)})
      (C (1/4 : k)*totalPoly-C (1/2 : k)*crossPoly (cutHardSet h L)) =
        halfDivisor (k := k) (τ := τ) (h := h) (L := L) := by
  have hc : Ideal.Quotient.mk (Ideal.span {totalPoly (k := k) (h := h) (τ := τ)})
      totalPoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [halfDivisor,conservedCross,map_sub,map_mul,map_mul,hc,mul_zero,zero_sub,
    show (-1/2 : k) = -(1/2 : k) by ring,map_neg,map_neg]
  ring

omit [Fact (2 ≤ (cutHardSet h L).card)] [Fact (2 ≤ (cutHardSet h L)ᶜ.card)] in
theorem ker_conservedGenericMap_half :
    RingHom.ker (conservedGenericMap k τ (cutHardSet h L)) =
      Ideal.span {halfDivisor (k := k) (τ := τ) (h := h) (L := L)} := by
  rw [ker_conservedGenericMap,halfDivisor]
  have hu : IsUnit ((Ideal.Quotient.mk (Ideal.span {totalPoly (k := k) (h := h) (τ := τ)}))
      (C (-1/2 : k))) := by
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (-1/2 : k) ≠ 0)).map
      ((Ideal.Quotient.mk (Ideal.span {totalPoly (k := k) (h := h) (τ := τ)})).comp
        (MvPolynomial.C : k →+* Ambient k h τ))
  rw [Ideal.span_singleton_mul_left_unit hu]

theorem halfDivisor_isPrime :
    (Ideal.span {halfDivisor (k := k) (τ := τ) (h := h) (L := L)}).IsPrime := by
  rw [← ker_conservedGenericMap_half]
  exact RingHom.ker_isPrime (conservedGenericMap k τ (cutHardSet h L))

end

end YMEYM.ActualGenericHalfDivisor20261003

