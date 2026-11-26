import YMEYM.HardAdlerEvaluation20261016
import YMEYM.HardAdlerLowCovariance20261016
import YMEYM.HardAdlerSeriesInvariance20261016
import YMEYM.LeafShellEulerJet20261015
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyDensityHomogeneous20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.HardAdlerJetProlongation20261016
import YMEYM.JetFactorDegree20261014
import YMEYM.JetFourierEvaluation20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-action-hard-adler-20261016/HardAdlerIdentification20261016.lean`.
Original SHA-256 `fe82dc03ab066870dcd5773251778eaefc3acf4ec5aa7abc25e1fb6c4f0e5f3f`. -/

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
open YMEYM.CyclicColorEvaluation20261014 (Variables)
open YMEYM.PolynomialProperOrder20261014 (degree degree_add degree_single degree_zero)
open YMEYM.CycleChargePolynomial20261014 (Charged endpoint incidence charged_add charged_sum charged_mul
  charged_zero charged_C charged_monomial endpoint_telescope incidence_single)
open YMEYM.CayleyCurrentCharge20261014 (cyclicWave)
open YMEYM.ProperEulerCurrentStep20261014 (SquarefreePosition ProperPosition)
open YMEYM.CyclicEulerUniqueness20261015 (AdmittedCyclicJet SolvesProperEuler)
open YMEYM.CayleyFiniteEulerWard20261014 (finiteCayleyAction actual_finite_Cayley_literal_density)

noncomputable section

section Invariance

variable {R c ι : Type*} [CommRing R] [Fintype c]

local notation "FJ" => FieldJet (R := R) (c := c) (ι := ι)

def TeleS (T : Matrix c c R) (S : PowerSeries FJ) : Prop :=
  TeleF (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 (ι := ι) T)) (fun n => PowerSeries.coeff n S)

theorem teleS_add (T : Matrix c c R) {S S' : PowerSeries FJ} (hS : TeleS T S) (hS' : TeleS T S') :
    TeleS T (S + S') := by
  have h := teleF_add _ _ hS hS'
  unfold TeleS; simpa only [map_add] using h

theorem teleS_smul (T : Matrix c c R) (r : R) {S : PowerSeries FJ} (hS : TeleS T S) : TeleS T (r • S) := by
  have h := teleF_smul _ _ r hS
  unfold TeleS; simpa only [PowerSeries.coeff_smul] using h

theorem teleS_nsmul (T : Matrix c c R) (k : ℕ) {S : PowerSeries FJ} (hS : TeleS T S) : TeleS T (k • S) := by
  have h := teleF_nsmul _ _ k hS
  unfold TeleS; simpa only [map_nsmul] using h

theorem teleS_sub (T : Matrix c c R) {S S' : PowerSeries FJ} (hS : TeleS T S) (hS' : TeleS T S') :
    TeleS T (S - S') := by
  have h := teleF_sub _ _ hS hS'
  unfold TeleS; simpa only [map_sub] using h

theorem teleS_sum (T : Matrix c c R) {β : Type*} (s : Finset β) (F : β → PowerSeries FJ)
    (hF : ∀ b ∈ s, TeleS T (F b)) : TeleS T (∑ b ∈ s, F b) := by
  have h := teleF_sum _ _ s (fun b n => PowerSeries.coeff n (F b)) hF
  unfold TeleS; simpa only [map_sum] using h

theorem teleS_trace (ii : R) (T : Matrix c c R) {Y : FieldSeries (R := R) (c := c) (ι := ι)}
    (hY : Cov (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) ii T Y) : TeleS T (traceSeries Y) :=
  teleF_trace _ _ ii T hY

theorem cov_j (ii half : R) (hii : ii * ii = -1) (T : Matrix c c R) (mu : ι) :
    Cov (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) ii T (actualCurrent (R := R) (c := c) ii half mu) :=
  cov_actualCurrent _ _ ii half hii T mu (prolong_total _ mu) (prolong_total _ mu) (dser_pion T)

theorem cov_Dj (ii half : R) (hii : ii * ii = -1) (T : Matrix c c R) (mu nu : ι) :
    Cov (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) ii T
      (actualCovariantCurrent (R := R) (c := c) ii half mu nu) :=
  cov_actualCovariantCurrent _ _ ii half hii T mu nu (fun rho => prolong_total _ rho)
    (fun rho => prolong_total _ rho) (dser_pion T)

variable [Fintype ι]

theorem teleS_literalKinetic (ii half : R) (hii : ii * ii = -1) (g : ι → ι → R) (T : Matrix c c R) :
    TeleS T (literalKinetic (c := c) ii half g) := by
  unfold literalKinetic
  exact teleS_smul T half (teleS_sum T _ _ fun mu _ => teleS_sum T _ _ fun nu _ =>
    teleS_smul T (g mu nu) (teleS_trace ii T (cov_mul _ _ ii T (cov_j ii half hii T mu) (cov_j ii half hii T nu))))

theorem teleS_six (ii : R) (g : ι → ι → R) (T : Matrix c c R)
    (f : ι → ι → ι → ι → ι → ι → FieldSeries (R := R) (c := c) (ι := ι))
    (hf : ∀ mu alpha nu beta rho gamma,
      Cov (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) ii T (f mu alpha nu beta rho gamma)) :
    TeleS T (contractedSixSlots g f) := by
  unfold contractedSixSlots
  exact teleS_sum T _ _ fun mu _ => teleS_sum T _ _ fun alpha _ => teleS_sum T _ _ fun nu _ =>
    teleS_sum T _ _ fun beta _ => teleS_sum T _ _ fun rho _ => teleS_sum T _ _ fun gamma _ =>
      teleS_smul T _ (teleS_trace ii T (hf mu alpha nu beta rho gamma))

theorem teleS_literalL6 (ii half third : R) (hii : ii * ii = -1) (g : ι → ι → R) (T : Matrix c c R) :
    TeleS T (literalL6 (c := c) ii half third g) := by
  have hj := cov_j (c := c) (ι := ι) ii half hii T
  have hD := cov_Dj (c := c) (ι := ι) ii half hii T
  have hC1 : TeleS T (literalC1 (c := c) ii half g) := by
    unfold literalC1
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hD mu nu) (hD alpha beta)) (hj rho)) (hj gamma)
  have hC2 : TeleS T (literalC2 (c := c) ii half g) := by
    unfold literalC2
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hD mu nu) (hD alpha rho)) (hj beta)) (hj gamma)
  have hT2 : TeleS T (literalT2 (c := c) ii half g) := by
    unfold literalT2
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hj mu) (hj alpha))
        (hj nu)) (hj rho)) (hj beta)) (hj gamma)
  have hT3 : TeleS T (literalT3 (c := c) ii half g) := by
    unfold literalT3
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hj mu) (hj alpha))
        (hj nu)) (hj rho)) (hj gamma)) (hj beta)
  have hT4 : TeleS T (literalT4 (c := c) ii half g) := by
    unfold literalT4
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hj mu) (hj nu))
        (hj alpha)) (hj rho)) (hj beta)) (hj gamma)
  have hT5 : TeleS T (literalT5 (c := c) ii half g) := by
    unfold literalT5
    exact teleS_six ii g T _ fun mu alpha nu beta rho gamma =>
      cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (cov_mul _ _ ii T (hj mu) (hj nu))
        (hj rho)) (hj alpha)) (hj beta)) (hj gamma)
  unfold literalL6
  refine teleS_sub T (teleS_add T (teleS_add T (teleS_sub T (teleS_smul T _ (teleS_sub T hC1 hC2)) ?_)
    (teleS_smul T _ hT3)) (teleS_smul T _ hT4)) (teleS_smul T _ hT5)
  exact teleS_nsmul T 4 hT2

theorem kinetic_graded (g : ι → ι → R) (ii half : R) (hii : ii * ii = -1) (hhalf : 2 * half = 1) (n : ℕ) :
    AtLeast n (PowerSeries.coeff n (literalKinetic (c := c) ii half g)) := by
  rw [← YMEYM.CayleyDensityContractions20261014.actual_kinetic_density_evaluation g ii half hii hhalf n]
  exact actual_embed_atLeast (homogeneous_atLeast
    (YMEYM.CayleyDensityHomogeneous20261014.actual_kinetic_Taylor_homogeneous g ii half n) le_rfl)

theorem l6_graded (g : ι → ι → R) (ii half third : R) (hii : ii * ii = -1) (hhalf : 2 * half = 1) (n : ℕ) :
    AtLeast n (PowerSeries.coeff n (literalL6 (c := c) ii half third g)) := by
  rw [← YMEYM.CayleyDensityContractions20261014.actual_l6_density_evaluation g ii half third hii hhalf n]
  exact actual_embed_atLeast (homogeneous_atLeast
    (YMEYM.CayleyDensityHomogeneous20261014.actual_l6_Taylor_homogeneous g ii third n) le_rfl)

theorem finiteCayley_shift_atLeast (g : ι → ι → R) (ii half third coupling : R) (hii : ii * ii = -1)
    (hhalf : 2 * half = 1) (cutoff : ℕ) (T : Matrix c c R) :
    AtLeast cutoff (prolong (shiftQ0 (ι := ι) T + shiftQ2 T)
      (embed (finiteCayleyAction (c := c) g ii half third coupling cutoff))) := by
  rw [actual_finite_Cayley_literal_density g ii half third coupling hii hhalf cutoff, map_add, prolong_C_mul]
  exact atLeast_add
    (atLeast_shift_partial T _ (teleS_literalKinetic ii half hii g T) (kinetic_graded g ii half hii hhalf) cutoff)
    (atLeast_scale coupling
      (atLeast_shift_partial T _ (teleS_literalL6 ii half third hii g T) (l6_graded g ii half third hii hhalf) cutoff))

end Invariance

section Shift

variable {R c ι : Type*} [CommRing R] [Fintype c]

local notation "LL" => Low (R := R) (A := c×c) (ι := ι)

end Shift

section Expo

variable {h : ℕ}

end Expo

section Field

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

local notation "Pos" => MvPolynomial (Fin h) R

variable (i : Fin h) (x : Fin h × Fin h → MvPolynomial (Fin h) R)

variable {i x}

local notation "AEC" => YMEYM.ProperEulerFourierModes20261014.actualEulerCoefficient

theorem actualEuler_eq (half : R) (L : Low (R := R) (A := Fin h × Fin h) (ι := ι)) (ω : ι → Fin h → R)
    (y : Fin h × Fin h → Pos) (a : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    AEC half L ω y a d = (evaluateJet ω y (euler half L a)).coeff d := by
  rw [YMEYM.ProperEulerFourierModes20261014.actualEulerCoefficient,
    YMEYM.CycleChargePolynomial20261014.actual_modes_agree]

end Field

end

end YMEYM.ActionHardAdler20261016

