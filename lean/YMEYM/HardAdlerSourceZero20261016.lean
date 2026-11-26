import YMEYM.ActionArcList20261016
import YMEYM.HardAdlerIdentification20261016
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.JetFourierNoether20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerSquarefreeBridge20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-action-hard-adler-20261016/HardAdlerSourceZero20261016.lean`.
Original SHA-256 `11a6a238c36d37f6edd76be7d5c73caf58cb5e8e27487d1d1d3f3b89cc481368`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ActionHardAdler20261016

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.JetFourierEvaluation20261014
open YMEYM.CyclicColorEvaluation20261014 (Variables allDegree allDegree_apply)
open YMEYM.PolynomialProperOrder20261014 (degree degree_add degree_single degree_zero degree_eq_zero)
open YMEYM.ProperEulerCurrentStep20261014 (SquarefreePosition)
open YMEYM.CyclicEulerUniqueness20261015 (AdmittedCyclicJet)
open YMEYM.CayleyFiniteEulerWard20261014 (finiteCayleyAction)
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyKineticQuadratic20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyCurrentWords20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)
open YMEYM.RegularDomainWitness20261015 (InvertedArc)
open YMEYM.ConcreteOddArcField20261015 (physicalField)
open YMEYM.MinkowskiMomentCurve20261016 (V4 B)

noncomputable section

section Bridge

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

end Bridge

section Words

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

variable (ii half : R) (hii : ii * ii = -1) (hhalf : 2 * half = 1) (T : Matrix c c R)

end Words

section Lengths

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

end Lengths

section TopZero

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

local notation "AEC" => YMEYM.ProperEulerFourierModes20261014.actualEulerCoefficient

theorem degree_allDegree : degree (allDegree h) = h := by
  rw [YMEYM.ProperEulerSquarefreeBridge20261014.actual_position_degree,
    YMEYM.JetFourierNoether20261014.positionDegree_all]

theorem below_top {e : Fin h →₀ ℕ} (he : e ≤ allDegree h) (hne : e ≠ allDegree h) :
    SquarefreePosition e ∧ degree e < h := by
  refine ⟨fun j => by have := Finsupp.le_def.mp he j; rwa [allDegree_apply] at this, ?_⟩
  obtain ⟨f, hf⟩ := exists_add_of_le he
  have h1 : degree (allDegree h) = degree e + degree f := by rw [hf, degree_add]
  rw [degree_allDegree] at h1
  by_contra hcon
  have hf0 : degree f = 0 := by omega
  rw [degree_eq_zero] at hf0
  rw [hf0, add_zero] at hf
  exact hne hf.symm

end TopZero

section Physical

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

variable (ii half third : K) (hii : ii * ii = -1) (hhalf : 2 * half = 1)
  (eta g : Matrix ι ι K) (hinverse : g * eta = 1) (hg : ∀ mu nu, g mu nu = g nu mu)
  (v : ι → K) (hv : metricSquare (fun mu nu => g mu nu) v ≠ 0) (cutoff : ℕ)
  (kPhys : ι → Fin h → K) (pPhys qPhys : ι → K)
  (hodd : ∀ d, InvertedArc d →
    metricSquare (fun mu nu => g mu nu) (fun mu => ∑ i, (d i : K) * kPhys mu i) ≠ 0)

include hii in
theorem inl_ii : (TrivSqZeroExt.inl ii : TrivSqZeroExt K K) * TrivSqZeroExt.inl ii = -1 := by
  rw [← TrivSqZeroExt.inl_mul, hii, TrivSqZeroExt.inl_neg, TrivSqZeroExt.inl_one]

include hhalf in
theorem inl_half : (2 : TrivSqZeroExt K K) * TrivSqZeroExt.inl half = 1 := by
  have he := congrArg (TrivSqZeroExt.inlHom K K) hhalf
  simpa only [map_mul, map_ofNat, map_one, TrivSqZeroExt.inlHom_apply] using he

end Physical

section H0

end H0

end

end YMEYM.ActionHardAdler20261016

