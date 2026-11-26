import YMEYM.FixedSumThirdLeg
import YMEYM.FixedSumPrimeCoordinates

/-! # Four-dimensional fixed-sum primeness with at least four cut momenta -/

namespace YMEYM.FixedSumThirdLegCoordinates
set_option autoImplicit false
noncomputable section

variable {K ι σ : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]

/-- The original ideal is prime already at D>=4 when a>=4. Neither a
transverse coordinate nor a nonzero total momentum is assumed. -/
theorem actual_ideal_isPrime (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hD : 4≤Fintype.card σ)
    (ha : 4≤Fintype.card ι+1) (k : σ→K) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsPrime := by
  obtain ⟨e,he⟩ := FixedSumCoordinateTransfer.exists_canonical_isometry G hs hG hD
  exact FixedSumPrimeCoordinates.prime_transfer G _ e he k
    (FixedSumThirdLeg.actual_ideal_isPrime_of_card ha (e k))

/-- Combined proved ranges, kept explicit at the dimension/multiplicity boundary. -/
theorem actual_ideal_isPrime_of_ranges (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hr : (5≤Fintype.card σ ∧ 3≤Fintype.card ι+1) ∨
      (4≤Fintype.card σ ∧ 4≤Fintype.card ι+1)) (k : σ→K) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsPrime := by
  rcases hr with ⟨hD,ha⟩ | ⟨hD,ha⟩
  · exact FixedSumPrimeCoordinates.actual_ideal_isPrime_of_card G hs hG hD ha k
  · exact actual_ideal_isPrime G hs hG hD ha k

/-- Regular-chart polynomial vanishing has the same ideal in both proved
dimension/multiplicity ranges. The actual physical residue remains an input. -/
theorem regular_chart_vanishingIdeal (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hr : (5≤Fintype.card σ ∧ 3≤Fintype.card ι+1) ∨
      (4≤Fintype.card σ ∧ 4≤Fintype.card ι+1)) (k : σ→K)
    {g : MvPolynomial (ι×σ) K} (hg : g ∉ FixedSumJacobian.ideal (ι:=ι) G k) :
    MvPolynomial.vanishingIdeal K (GenericCutCancellation.regularLocus
      (FixedSumJacobian.ideal (ι:=ι) G k) g) = FixedSumJacobian.ideal (ι:=ι) G k := by
  letI := actual_ideal_isPrime_of_ranges G hs hG hr k
  ext f
  constructor
  · exact GenericCutCancellation.mem_of_mem_vanishingIdeal_regularLocus _ hg
  · intro hf x hx
    exact hx.1 f hf

end
end YMEYM.FixedSumThirdLegCoordinates
