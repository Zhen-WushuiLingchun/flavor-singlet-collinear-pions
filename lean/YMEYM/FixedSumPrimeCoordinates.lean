import YMEYM.FixedSumCoordinateTransfer
import YMEYM.FixedSumPrime
import YMEYM.GenericCutCancellation

/-!+# Primeness of the original fixed-sum ideal in general coordinates

The coordinate isometry is constructed from the metric. Every original
mass-shell generator and the total momentum are transported before primeness
is applied. The final theorem assumes neither irreducibility nor density.
-/

namespace YMEYM.FixedSumPrimeCoordinates
set_option autoImplicit false
noncomputable section
open MvPolynomial YMEYM.FixedSumCoordinateTransfer

theorem prime_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (hI : I.IsPrime) :
    (Ideal.map e.toRingHom I).IsPrime := by
  rw [RingEquiv.toRingHom_eq_coe, Ideal.map_comap_of_equiv]
  letI := hI
  exact Ideal.comap_isPrime _ _

variable {K ι σ τ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι]
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem prime_transfer (G : Matrix σ σ K) (H : Matrix τ τ K)
    (e : (σ → K) ≃ₗ[K] (τ → K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p) = Matrix.toBilin' G p p)
    (k : σ → K) (hH : (FixedSumJacobian.ideal (ι:=ι) H (e k)).IsPrime) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsPrime := by
  have h := prime_map_equiv (polynomialEquiv (ι:=ι) e).toRingEquiv _ hH
  rw [ideal_map G H e he k] at h
  exact h

omit [Fintype τ] [DecidableEq τ] in
/-- Actual fixed-sum mass-shell primeness, with no restriction on the total
momentum, for at least three cut momenta in dimension at least five. -/
theorem actual_ideal_isPrime [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hD : 5 ≤ Fintype.card σ)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (k : σ → K) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsPrime := by
  obtain ⟨e,he⟩ := exists_canonical_isometry G hs hG (by omega)
  letI : Nonempty (Fin (Fintype.card σ - 4)) := ⟨⟨0,by omega⟩⟩
  exact prime_transfer G _ e he k (FixedSumPrime.actual_ideal_isPrime i₀ i₁ hi (e k))

omit [Fintype τ] [DecidableEq τ] in
theorem actual_ideal_isPrime_of_card [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hD : 5 ≤ Fintype.card σ)
    (ha : 3 ≤ Fintype.card ι + 1) (k : σ → K) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsPrime := by
  obtain ⟨i₀,i₁,hi⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  exact actual_ideal_isPrime G hs hG hD i₀ i₁ hi k

omit [Fintype τ] [DecidableEq τ] in
theorem actual_quotient_isDomain [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hD : 5 ≤ Fintype.card σ)
    (ha : 3 ≤ Fintype.card ι + 1) (k : σ → K) :
    IsDomain (MvPolynomial (ι × σ) K ⧸ FixedSumJacobian.ideal (ι:=ι) G k) := by
  letI := actual_ideal_isPrime_of_card G hs hG hD ha k
  exact Ideal.Quotient.isDomain _

end
end YMEYM.FixedSumPrimeCoordinates
