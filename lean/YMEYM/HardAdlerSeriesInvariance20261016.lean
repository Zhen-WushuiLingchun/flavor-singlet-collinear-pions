import YMEYM.CayleyContractedDensity20261014
import YMEYM.HardAdlerJetProlongation20261016
import YMEYM.JetFactorDegree20261014
import YMEYM.QTDSLocalAlgebra119
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-action-hard-adler-20261016/HardAdlerSeriesInvariance20261016.lean`.
Original SHA-256 `7510e6b5cae41c794c00eff8efe1f55f63eed454151bac4ac25083fba9d9bdce`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace YMEYM.ActionHardAdler20261016

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.QTDSLocalAlgebra119

noncomputable section

section Series

variable {R c ι : Type*} [CommRing R] [Fintype c]

local instance : DecidableEq c := Classical.decEq c

local notation "FJ" => FieldJet (R := R) (c := c) (ι := ι)

local notation "FM" => FieldMatrix (R := R) (c := c) (ι := ι)

local notation "FS" => FieldSeries (R := R) (c := c) (ι := ι)

def matD (δ : Derivation R FJ FJ) : NCDerivation FM where
  toAdd :=
    { toFun := fun m => Matrix.of fun a b => δ (m a b)
      map_zero' := by ext a b; simp
      map_add' := by intro m n; ext a b; simp }
  leibniz := by
    intro m n
    apply Matrix.ext
    intro a b
    change δ (∑ k, m a k * n k b) = (∑ k, δ (m a k) * n k b) + (∑ k, m a k * δ (n k b))
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

theorem matD_apply (δ : Derivation R FJ FJ) (m : FM) (a b : c) : (matD δ).apply m a b = δ (m a b) := rfl

theorem matD_smul (δ : Derivation R FJ FJ) (r : R) (m : FM) : (matD δ).apply (r • m) = r • (matD δ).apply m := by
  apply Matrix.ext; intro a b
  change δ (r • m a b) = r • δ (m a b)
  exact δ.map_smul r (m a b)

theorem matD_trace (δ : Derivation R FJ FJ) (m : FM) : Matrix.trace ((matD δ).apply m) = δ (Matrix.trace m) := by
  simp only [Matrix.trace, Matrix.diag, matD_apply, map_sum]

theorem matD_comm (δ : Derivation R FJ FJ) (mu : ι) (hδ : ∀ G : FJ, δ (total mu G) = total mu (δ G)) (m : FM) :
    (matD δ).apply ((matrixDerivative mu).apply m) = (matrixDerivative mu).apply ((matD δ).apply m) := by
  apply Matrix.ext; intro a b
  exact hδ (m a b)

theorem seriesDerivative_smul (d : NCDerivation FM) (hd : ∀ (r : R) (m : FM), d.apply (r • m) = r • d.apply m)
    (r : R) (Y : FS) : (seriesDerivative d).apply (r • Y) = r • (seriesDerivative d).apply Y := by
  refine PowerSeries.ext fun n => ?_
  rw [seriesDerivative_coeff, PowerSeries.coeff_smul, PowerSeries.coeff_smul, seriesDerivative_coeff, hd]

theorem seriesDerivative_X_pow_mul (d : NCDerivation FM) (k : ℕ) (Y : FS) :
    (seriesDerivative d).apply (PowerSeries.X ^ k * Y) = PowerSeries.X ^ k * (seriesDerivative d).apply Y := by
  refine PowerSeries.ext fun n => ?_
  rw [seriesDerivative_coeff, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [seriesDerivative_coeff]
  · exact d.toAdd.map_zero

theorem seriesDerivative_comm (d e : NCDerivation FM) (hde : ∀ m, d.apply (e.apply m) = e.apply (d.apply m)) (Y : FS) :
    (seriesDerivative d).apply ((seriesDerivative e).apply Y) = (seriesDerivative e).apply ((seriesDerivative d).apply Y) := by
  refine PowerSeries.ext fun n => ?_
  simp only [seriesDerivative_coeff, hde]

def serD (δ0 δ2 : Derivation R FJ FJ) : NCDerivation FS where
  toAdd :=
    { toFun := fun Y => (seriesDerivative (matD δ0)).apply Y +
        PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply Y
      map_zero' := by
        change (seriesDerivative (matD δ0)).toAdd 0 + PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).toAdd 0 = 0
        simp
      map_add' := by
        intro Y Z
        simp only [NCDerivation.map_add, mul_add]
        abel }
  leibniz := by
    intro Y Z
    change (seriesDerivative (matD δ0)).apply (Y * Z) + PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply (Y * Z) =
      ((seriesDerivative (matD δ0)).apply Y + PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply Y) * Z +
        Y * ((seriesDerivative (matD δ0)).apply Z + PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply Z)
    rw [NCDerivation.map_mul, NCDerivation.map_mul]
    have hc : Y * PowerSeries.X ^ 2 = PowerSeries.X ^ 2 * Y := ((PowerSeries.commute_X Y).pow_right 2).eq
    have e1 : Y * (PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply Z) =
        PowerSeries.X ^ 2 * (Y * (seriesDerivative (matD δ2)).apply Z) := by
      rw [← mul_assoc, hc, mul_assoc]
    rw [mul_add (PowerSeries.X ^ 2), add_mul, mul_add Y, e1, mul_assoc (PowerSeries.X ^ 2)]
    abel

theorem serD_apply (δ0 δ2 : Derivation R FJ FJ) (Y : FS) :
    (serD δ0 δ2).apply Y = (seriesDerivative (matD δ0)).apply Y +
      PowerSeries.X ^ 2 * (seriesDerivative (matD δ2)).apply Y := rfl

theorem serD_coeff (δ0 δ2 : Derivation R FJ FJ) (Y : FS) (n : ℕ) :
    PowerSeries.coeff n ((serD δ0 δ2).apply Y) = (matD δ0).apply (PowerSeries.coeff n Y) +
      (if 2 ≤ n then (matD δ2).apply (PowerSeries.coeff (n - 2) Y) else 0) := by
  rw [serD_apply, map_add, seriesDerivative_coeff, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp [seriesDerivative_coeff]

theorem serD_smul (δ0 δ2 : Derivation R FJ FJ) (r : R) (Y : FS) :
    (serD δ0 δ2).apply (r • Y) = r • (serD δ0 δ2).apply Y := by
  rw [serD_apply, serD_apply, seriesDerivative_smul _ (matD_smul δ0), seriesDerivative_smul _ (matD_smul δ2),
    mul_smul_comm, smul_add]

def constMat (T : Matrix c c R) : FM := Matrix.of fun a b => C (T a b)

def Tser (T : Matrix c c R) : FS := PowerSeries.C (constMat T)

def kap (ii : R) : FS := ii • PowerSeries.X

theorem kap_comm (ii : R) (W : FS) : kap ii * W = W * kap ii := by
  rw [kap, smul_mul_assoc, mul_smul_comm, (PowerSeries.commute_X W).eq]

def Cov (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) (Y : FS) : Prop :=
  (serD δ0 δ2).apply Y = kap ii * (Y * Tser T - Tser T * Y)

section CovClosure

theorem cov_add (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) {Y Z : FS}
    (hY : Cov δ0 δ2 ii T Y) (hZ : Cov δ0 δ2 ii T Z) : Cov δ0 δ2 ii T (Y + Z) := by
  unfold Cov at *
  rw [NCDerivation.map_add, hY, hZ]; noncomm_ring

theorem cov_neg (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) {Y : FS}
    (hY : Cov δ0 δ2 ii T Y) : Cov δ0 δ2 ii T (-Y) := by
  unfold Cov at *
  have h := (serD δ0 δ2).toAdd.map_neg Y
  change (serD δ0 δ2).apply (-Y) = -(serD δ0 δ2).apply Y at h
  rw [h, hY]; noncomm_ring

theorem cov_sub (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) {Y Z : FS}
    (hY : Cov δ0 δ2 ii T Y) (hZ : Cov δ0 δ2 ii T Z) : Cov δ0 δ2 ii T (Y - Z) := by
  rw [sub_eq_add_neg]; exact cov_add δ0 δ2 ii T hY (cov_neg δ0 δ2 ii T hZ)

theorem cov_smul (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) (r : R) {Y : FS}
    (hY : Cov δ0 δ2 ii T Y) : Cov δ0 δ2 ii T (r • Y) := by
  unfold Cov at *
  rw [serD_smul, hY, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_smul_comm]

theorem cov_mul (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) {Y Z : FS}
    (hY : Cov δ0 δ2 ii T Y) (hZ : Cov δ0 δ2 ii T Z) : Cov δ0 δ2 ii T (Y * Z) := by
  unfold Cov at *
  rw [NCDerivation.map_mul, hY, hZ]
  have e : Y * (kap ii * (Z * Tser T - Tser T * Z)) = kap ii * (Y * (Z * Tser T - Tser T * Z)) := by
    rw [← mul_assoc, ← kap_comm, mul_assoc]
  rw [e, mul_assoc, ← mul_add]
  congr 1
  noncomm_ring

end CovClosure

def shiftQ0 (T : Matrix c c R) : c × c → FJ := fun ab => C (T ab.1 ab.2)

def shiftQ2 (T : Matrix c c R) : c × c → FJ :=
  fun ab => ((pionMatrix (R := R) (c := c) (ι := ι) * constMat T * pionMatrix : FM) ab.1 ab.2)

theorem matD_prolong_pion (Q : c × c → FJ) :
    (matD (prolong Q)).apply (pionMatrix (R := R) (c := c) (ι := ι)) = Matrix.of fun a b => Q (a, b) := by
  apply Matrix.ext; intro a b
  change prolong Q (phi (a, b)) = Q (a, b)
  rw [phi, prolong_X, totalIdx_zero]

theorem matrixDerivative_constMat (mu : ι) (T : Matrix c c R) :
    (matrixDerivative (R := R) (c := c) mu).apply (constMat T) = 0 := by
  apply Matrix.ext; intro a b
  change total mu (C (T a b)) = 0
  exact MvPolynomial.derivation_C _ _

theorem del0_pion (T : Matrix c c R) :
    (matD (prolong (shiftQ0 (ι := ι) T))).apply pionMatrix = constMat T := by
  rw [matD_prolong_pion]; rfl

theorem del2_pion (T : Matrix c c R) :
    (matD (prolong (shiftQ2 (ι := ι) T))).apply pionMatrix = pionMatrix * constMat T * pionMatrix := by
  rw [matD_prolong_pion]; rfl

theorem shiftQ2_atLeast (T : Matrix c c R) (ab : c × c) : AtLeast 2 (shiftQ2 (ι := ι) T ab) := by
  change AtLeast 2 ((pionMatrix (R := R) (c := c) (ι := ι) * constMat T * pionMatrix : FM) ab.1 ab.2)
  simp only [Matrix.mul_apply]
  apply atLeast_sum; intro k _
  apply atLeast_mul (a := 1) (b := 1)
  · apply atLeast_sum; intro l _
    have h := atLeast_mul (atLeast_X (R := R) ((ab.1, l), (0 : ι →₀ ℕ))) (atLeast_C_zero (T l k))
    simpa [pionMatrix, constMat, phi] using h
  · simpa [pionMatrix, phi] using atLeast_X (R := R) ((k, ab.2), (0 : ι →₀ ℕ))

theorem linear_monomial (x : FM) : linear x = PowerSeries.monomial 1 x := by
  rw [linear, ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_eq, PowerSeries.monomial_mul_monomial, mul_one,
    zero_add]

theorem linear_neg' (x : FM) : linear (-x) = -linear x := by
  rw [linear_monomial, linear_monomial, map_neg]

theorem dser_linear (δ0 δ2 : Derivation R FJ FJ) (x : FM) :
    (serD δ0 δ2).apply (linear x) = linear ((matD δ0).apply x) + PowerSeries.X ^ 2 * linear ((matD δ2).apply x) := by
  rw [serD_apply, seriesDerivative_linear, seriesDerivative_linear]

theorem dser_pion (T : Matrix c c R) :
    (serD (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T))).apply (linear pionMatrix) =
      PowerSeries.X * (Tser T + linear pionMatrix * Tser T * linear pionMatrix) := by
  rw [dser_linear, del0_pion, del2_pion]
  simp only [linear_monomial, Tser, ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_eq, pow_two,
    PowerSeries.monomial_mul_monomial, mul_add, mul_one, one_mul, mul_assoc]

theorem cayleyU_eq (ii : R) : cayleyU (R := R) (c := c) (ι := ι) ii =
    (1 + ii • linear pionMatrix) * geometric (ii • pionMatrix) := by
  rw [cayleyU, cayleyUnit, Units.val_mul, denominatorUnit_val, denominatorUnit_inv, linear_neg', linear_smul,
    sub_neg_eq_add]

theorem geom_left' (ii : R) :
    (1 - ii • linear (pionMatrix (R := R) (c := c) (ι := ι))) * geometric (ii • pionMatrix) = 1 := by
  rw [← linear_smul]; exact geometric_left _

theorem geom_right' (ii : R) :
    geometric (ii • pionMatrix (R := R) (c := c) (ι := ι)) * (1 - ii • linear pionMatrix) = 1 := by
  rw [← linear_smul]; exact geometric_right _

theorem dser_geom (δ0 δ2 : Derivation R FJ FJ) (ii : R) :
    (serD δ0 δ2).apply (geometric (ii • pionMatrix (R := R) (c := c) (ι := ι))) =
      geometric (ii • pionMatrix) * (ii • (serD δ0 δ2).apply (linear pionMatrix)) * geometric (ii • pionMatrix) := by
  have h := nc_derivative_inverse (serD δ0 δ2) (denominatorUnit (ii • (pionMatrix (R := R) (c := c) (ι := ι))))
  rw [denominatorUnit_inv, denominatorUnit_val] at h
  rw [h]
  have hn := (serD δ0 δ2).toAdd.map_neg (ii • linear (pionMatrix (R := R) (c := c) (ι := ι)))
  change (serD δ0 δ2).apply (-(ii • linear pionMatrix)) = -(serD δ0 δ2).apply (ii • linear pionMatrix) at hn
  have hd : (serD δ0 δ2).apply (1 - linear (ii • pionMatrix (R := R) (c := c) (ι := ι))) =
      -(ii • (serD δ0 δ2).apply (linear pionMatrix)) := by
    rw [sub_eq_add_neg, NCDerivation.map_add, NCDerivation.map_one, zero_add, linear_smul, hn, serD_smul]
  rw [hd, mul_neg, neg_mul, neg_neg]

theorem dser_cayleyU (δ0 δ2 : Derivation R FJ FJ) (ii : R) (hii : ii * ii = -1) (T : Matrix c c R)
    (hP : (serD δ0 δ2).apply (linear (pionMatrix (R := R) (c := c) (ι := ι))) =
      PowerSeries.X * (Tser T + linear pionMatrix * Tser T * linear pionMatrix)) :
    (serD δ0 δ2).apply (cayleyU (R := R) (c := c) (ι := ι) ii) =
      kap ii * (Tser T * cayleyU ii + cayleyU ii * Tser T) := by
  set P : FS := linear (pionMatrix (R := R) (c := c) (ι := ι)) with hPdef
  set B : FS := geometric (ii • (pionMatrix (R := R) (c := c) (ι := ι))) with hBdef
  set Tm : FS := Tser T with hTm
  set a : FS := ii • P with ha
  have hNB : (1 - a) * B = 1 := geom_left' ii
  have hBN : B * (1 - a) = 1 := geom_right' ii
  have hcomm : a * B = B * a := by
    have h1 : (1 - a) * B = B * (1 - a) := by rw [hNB, hBN]
    have h2 : B - a * B = B - B * a := by
      have := h1; rw [sub_mul, mul_sub, one_mul, mul_one] at this; exact this
    exact sub_right_injective h2
  have haa : a * Tm * a = -(P * Tm * P) := by
    rw [ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hii, neg_one_smul]
  have hU : cayleyU (R := R) (c := c) (ι := ι) ii = (1 + a) * B := cayleyU_eq ii
  have hdB : (serD δ0 δ2).apply B = B * (ii • (serD δ0 δ2).apply P) * B := dser_geom δ0 δ2 ii
  have hdM : (serD δ0 δ2).apply (1 + a) = ii • (serD δ0 δ2).apply P := by
    rw [NCDerivation.map_add, NCDerivation.map_one, zero_add, ha, serD_smul]
  have hX : ∀ W : FS, PowerSeries.X * W = W * PowerSeries.X := fun W => (PowerSeries.commute_X W).eq.symm
  have hmid : ∀ Y Z : FS, Y * (PowerSeries.X * Z) = PowerSeries.X * (Y * Z) := by
    intro Y Z; rw [← mul_assoc, ← hX Y, mul_assoc]
  -- the identity `2 (T + P T P) = (1 - a) T (1 + a) + (1 + a) T (1 - a)`
  have hI1 : (1 - a) * Tm * (1 + a) + (1 + a) * Tm * (1 - a) = 2 * (Tm + P * Tm * P) := by
    have e : (1 - a) * Tm * (1 + a) + (1 + a) * Tm * (1 - a) = 2 * Tm - 2 * (a * Tm * a) := by noncomm_ring
    rw [e, haa]; noncomm_ring
  have hBa : B * (1 + a) = (1 + a) * B := by rw [mul_add, add_mul, mul_one, one_mul, hcomm]
  have hI2 : 2 * (B * (Tm + P * Tm * P) * B) = Tm * ((1 + a) * B) + (1 + a) * B * Tm := by
    have h2c : (2 : FS) * B = B * 2 := ((Commute.ofNat_left 2 B)).eq
    calc 2 * (B * (Tm + P * Tm * P) * B) = B * (2 * (Tm + P * Tm * P)) * B := by
            rw [← mul_assoc, ← mul_assoc, h2c, mul_assoc B, mul_assoc]
      _ = B * ((1 - a) * Tm * (1 + a) + (1 + a) * Tm * (1 - a)) * B := by rw [hI1]
      _ = (B * (1 - a)) * Tm * ((1 + a) * B) + (B * (1 + a)) * Tm * ((1 - a) * B) := by noncomm_ring
      _ = Tm * ((1 + a) * B) + (1 + a) * B * Tm := by rw [hBN, hNB, hBa]; noncomm_ring
  rw [hU, NCDerivation.map_mul, hdM, hdB, hP]
  -- rewrite `(ii • (X * W)) * B = ii • (X * ((1 - a) * B * W * B))` using `(1 - a) B = 1`
  have hL1 : ii • (PowerSeries.X * (Tm + P * Tm * P)) * B =
      ii • (PowerSeries.X * ((1 - a) * B * (Tm + P * Tm * P) * B)) := by
    rw [hNB, one_mul, smul_mul_assoc, mul_assoc]
  have hL2 : (1 + a) * (B * (ii • (PowerSeries.X * (Tm + P * Tm * P))) * B) =
      ii • (PowerSeries.X * ((1 + a) * B * (Tm + P * Tm * P) * B)) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    refine congrArg (fun W => ii • W) ?_
    simp only [mul_assoc]
    rw [hmid B, hmid (1 + a)]
  rw [hL1, hL2, ← smul_add, ← mul_add, kap, smul_mul_assoc]
  refine congrArg (fun W => ii • (PowerSeries.X * W)) ?_
  calc (1 - a) * B * (Tm + P * Tm * P) * B + (1 + a) * B * (Tm + P * Tm * P) * B
        = ((1 - a) * B + (1 + a) * B) * ((Tm + P * Tm * P) * B) := by noncomm_ring
    _ = (2 * B) * ((Tm + P * Tm * P) * B) := by rw [show (1 - a) * B + (1 + a) * B = 2 * B by noncomm_ring]
    _ = 2 * (B * (Tm + P * Tm * P) * B) := by noncomm_ring
    _ = Tm * ((1 + a) * B) + (1 + a) * B * Tm := hI2

theorem serD_comm_deriv (δ0 δ2 : Derivation R FJ FJ) (mu : ι)
    (h0 : ∀ G : FJ, δ0 (total mu G) = total mu (δ0 G)) (h2 : ∀ G : FJ, δ2 (total mu G) = total mu (δ2 G))
    (Y : FS) :
    (serD δ0 δ2).apply ((seriesDerivative (matrixDerivative mu)).apply Y) =
      (seriesDerivative (matrixDerivative mu)).apply ((serD δ0 δ2).apply Y) := by
  rw [serD_apply, serD_apply, NCDerivation.map_add, seriesDerivative_X_pow_mul,
    seriesDerivative_comm _ _ (matD_comm δ0 mu h0), seriesDerivative_comm _ _ (matD_comm δ2 mu h2)]

theorem deriv_X (mu : ι) : (seriesDerivative (matrixDerivative (R := R) (c := c) mu)).apply (PowerSeries.X : FS) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [seriesDerivative_coeff, PowerSeries.coeff_X, map_zero]
  split_ifs
  · exact NCDerivation.map_one _
  · exact (matrixDerivative mu).toAdd.map_zero

theorem deriv_kap_mul (mu : ι) (ii : R) (W : FS) :
    (seriesDerivative (matrixDerivative (R := R) (c := c) mu)).apply (kap ii * W) =
      kap ii * (seriesDerivative (matrixDerivative mu)).apply W := by
  rw [NCDerivation.map_mul, kap, seriesDerivative_smul _ (matrixDerivative_smul mu), deriv_X, smul_zero, zero_mul,
    zero_add]

theorem deriv_Tser (mu : ι) (T : Matrix c c R) :
    (seriesDerivative (matrixDerivative (R := R) (c := c) mu)).apply (Tser T) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [seriesDerivative_coeff, Tser, PowerSeries.coeff_C, map_zero]
  split_ifs
  · exact matrixDerivative_constMat mu T
  · exact (matrixDerivative mu).toAdd.map_zero

theorem cov_deriv (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) (mu : ι)
    (h0 : ∀ G : FJ, δ0 (total mu G) = total mu (δ0 G)) (h2 : ∀ G : FJ, δ2 (total mu G) = total mu (δ2 G))
    {Y : FS} (hY : Cov δ0 δ2 ii T Y) : Cov δ0 δ2 ii T ((seriesDerivative (matrixDerivative mu)).apply Y) := by
  unfold Cov at *
  rw [serD_comm_deriv δ0 δ2 mu h0 h2, hY, deriv_kap_mul]
  refine congrArg (fun W => kap ii * W) ?_
  have hs := (seriesDerivative (matrixDerivative (R := R) (c := c) mu)).toAdd.map_sub (Y * Tser T) (Tser T * Y)
  change (seriesDerivative (matrixDerivative mu)).apply (Y * Tser T - Tser T * Y) =
    (seriesDerivative (matrixDerivative mu)).apply (Y * Tser T) -
      (seriesDerivative (matrixDerivative mu)).apply (Tser T * Y) at hs
  rw [hs, NCDerivation.map_mul, NCDerivation.map_mul, deriv_Tser]
  noncomm_ring

theorem cov_actualCurrent (δ0 δ2 : Derivation R FJ FJ) (ii half : R) (hii : ii * ii = -1) (T : Matrix c c R)
    (mu : ι) (h0 : ∀ G : FJ, δ0 (total mu G) = total mu (δ0 G)) (h2 : ∀ G : FJ, δ2 (total mu G) = total mu (δ2 G))
    (hP : (serD δ0 δ2).apply (linear (pionMatrix (R := R) (c := c) (ι := ι))) =
      PowerSeries.X * (Tser T + linear pionMatrix * Tser T * linear pionMatrix)) :
    Cov δ0 δ2 ii T (actualCurrent (R := R) (c := c) ii half mu) := by
  have hU := dser_cayleyU δ0 δ2 ii hii T hP
  set U : FS := cayleyU (R := R) (c := c) (ι := ι) ii with hUdef
  set Ui : FS := ((cayleyUnit (R := R) (c := c) (ι := ι) ii)⁻¹).val with hUi
  set Tm : FS := Tser T with hTm
  set dU : FS := (seriesDerivative (matrixDerivative mu)).apply U with hdU
  have h1 : Ui * U = 1 := Units.inv_mul (cayleyUnit ii)
  have h2u : U * Ui = 1 := Units.mul_inv (cayleyUnit ii)
  have hdUi : (serD δ0 δ2).apply Ui = -(kap ii * (Ui * Tm + Tm * Ui)) := by
    rw [hUi, nc_derivative_inverse]
    change -(Ui * (serD δ0 δ2).apply U * Ui) = _
    rw [hU]
    have e1 : Ui * (kap ii * (Tm * U + U * Tm)) * Ui = kap ii * (Ui * (Tm * U + U * Tm) * Ui) := by
      rw [← mul_assoc Ui (kap ii), ← kap_comm]; simp only [mul_assoc]
    have e2 : Ui * (Tm * U + U * Tm) * Ui = Ui * Tm * (U * Ui) + (Ui * U) * Tm * Ui := by noncomm_ring
    rw [e1, e2, h2u, h1, mul_one, one_mul]
  have hddU : (serD δ0 δ2).apply dU = kap ii * (Tm * dU + dU * Tm) := by
    rw [hdU, serD_comm_deriv δ0 δ2 mu h0 h2, hU, deriv_kap_mul]
    refine congrArg (fun W => kap ii * W) ?_
    rw [NCDerivation.map_add, NCDerivation.map_mul, NCDerivation.map_mul, deriv_Tser]; noncomm_ring
  have hcov : Cov δ0 δ2 ii T (Ui * dU) := by
    unfold Cov
    rw [NCDerivation.map_mul, hdUi, hddU]
    have e : Ui * (kap ii * (Tm * dU + dU * Tm)) = kap ii * (Ui * (Tm * dU + dU * Tm)) := by
      rw [← mul_assoc, ← kap_comm, mul_assoc]
    rw [e, neg_mul, mul_assoc, ← mul_neg, ← mul_add]
    refine congrArg (fun W => kap ii * W) ?_
    noncomm_ring
  unfold actualCurrent
  exact cov_smul δ0 δ2 ii T (-half * ii) hcov

theorem cov_actualCovariantCurrent (δ0 δ2 : Derivation R FJ FJ) (ii half : R) (hii : ii * ii = -1)
    (T : Matrix c c R) (mu nu : ι)
    (h0 : ∀ (rho : ι) (G : FJ), δ0 (total rho G) = total rho (δ0 G))
    (h2 : ∀ (rho : ι) (G : FJ), δ2 (total rho G) = total rho (δ2 G))
    (hP : (serD δ0 δ2).apply (linear (pionMatrix (R := R) (c := c) (ι := ι))) =
      PowerSeries.X * (Tser T + linear pionMatrix * Tser T * linear pionMatrix)) :
    Cov δ0 δ2 ii T (actualCovariantCurrent (R := R) (c := c) ii half mu nu) := by
  have hj : ∀ rho : ι, Cov δ0 δ2 ii T (actualCurrent (R := R) (c := c) ii half rho) :=
    fun rho => cov_actualCurrent δ0 δ2 ii half hii T rho (h0 rho) (h2 rho) hP
  unfold actualCovariantCurrent
  exact cov_add δ0 δ2 ii T (cov_deriv δ0 δ2 ii T mu (h0 mu) (h2 mu) (hj nu))
    (cov_smul δ0 δ2 ii T ii (cov_sub δ0 δ2 ii T (cov_mul δ0 δ2 ii T (hj mu) (hj nu))
      (cov_mul δ0 δ2 ii T (hj nu) (hj mu))))

def TeleF (δ0 δ2 : Derivation R FJ FJ) (G : ℕ → FJ) : Prop :=
  ∀ n, δ0 (G n) + (if 2 ≤ n then δ2 (G (n - 2)) else 0) = 0

theorem teleF_add (δ0 δ2 : Derivation R FJ FJ) {F G : ℕ → FJ} (hF : TeleF δ0 δ2 F) (hG : TeleF δ0 δ2 G) :
    TeleF δ0 δ2 (fun n => F n + G n) := by
  intro n
  have h1 := hF n; have h2 := hG n
  simp only [map_add]
  split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2

theorem teleF_smul (δ0 δ2 : Derivation R FJ FJ) (r : R) {F : ℕ → FJ} (hF : TeleF δ0 δ2 F) :
    TeleF δ0 δ2 (fun n => r • F n) := by
  intro n
  have h1 := hF n
  simp only [Derivation.map_smul]
  split_ifs at h1 ⊢
  · rw [← smul_add, h1, smul_zero]
  · rw [add_zero] at h1 ⊢; rw [h1, smul_zero]

theorem teleF_zero (δ0 δ2 : Derivation R FJ FJ) : TeleF δ0 δ2 (fun _ => (0 : FJ)) := by
  intro n; simp

theorem teleF_neg (δ0 δ2 : Derivation R FJ FJ) {F : ℕ → FJ} (hF : TeleF δ0 δ2 F) :
    TeleF δ0 δ2 (fun n => -F n) := by
  have h := teleF_smul δ0 δ2 (-1) hF
  simpa only [neg_one_smul] using h

theorem teleF_sub (δ0 δ2 : Derivation R FJ FJ) {F G : ℕ → FJ} (hF : TeleF δ0 δ2 F) (hG : TeleF δ0 δ2 G) :
    TeleF δ0 δ2 (fun n => F n - G n) := by
  have h := teleF_add δ0 δ2 hF (teleF_neg δ0 δ2 hG)
  simpa only [← sub_eq_add_neg] using h

theorem teleF_nsmul (δ0 δ2 : Derivation R FJ FJ) (k : ℕ) {F : ℕ → FJ} (hF : TeleF δ0 δ2 F) :
    TeleF δ0 δ2 (fun n => k • F n) := by
  have h := teleF_smul δ0 δ2 (k : R) hF
  simpa only [Nat.cast_smul_eq_nsmul] using h

theorem teleF_sum (δ0 δ2 : Derivation R FJ FJ) {β : Type*} (s : Finset β) (F : β → ℕ → FJ)
    (hF : ∀ b ∈ s, TeleF δ0 δ2 (F b)) : TeleF δ0 δ2 (fun n => ∑ b ∈ s, F b n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using teleF_zero δ0 δ2
  | insert b s hb ih =>
    have h := teleF_add δ0 δ2 (hF b (Finset.mem_insert_self b s)) (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))
    simpa only [Finset.sum_insert hb] using h

theorem kap_coeff_trace (ii : R) (T : Matrix c c R) (Y : FS) (n : ℕ) :
    Matrix.trace (PowerSeries.coeff n (kap ii * (Y * Tser T - Tser T * Y))) = 0 := by
  rw [kap, smul_mul_assoc, PowerSeries.coeff_smul, Matrix.trace_smul]
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, Matrix.trace_zero, smul_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, Tser, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
      Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

theorem teleF_trace (δ0 δ2 : Derivation R FJ FJ) (ii : R) (T : Matrix c c R) {Y : FS}
    (hY : Cov δ0 δ2 ii T Y) : TeleF δ0 δ2 (fun n => PowerSeries.coeff n (traceSeries Y)) := by
  intro n
  have h := congrArg (fun W => Matrix.trace (PowerSeries.coeff n W)) hY
  simp only [serD_coeff, kap_coeff_trace] at h
  simp only [traceSeries_coeff]
  split_ifs at h ⊢ with hn
  · rw [Matrix.trace_add, matD_trace, matD_trace] at h; exact h
  · rw [add_zero] at h ⊢; rw [matD_trace] at h; exact h

theorem prolong_shift_partial (T : Matrix c c R) (G : ℕ → FJ)
    (hG : TeleF (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) G) (m : ℕ) :
    prolong (shiftQ0 (ι := ι) T + shiftQ2 T) (∑ n ∈ Finset.range (m + 1), G n) =
      prolong (shiftQ2 T) (G m) + (if 1 ≤ m then prolong (shiftQ2 T) (G (m - 1)) else 0) := by
  rw [prolong_add]
  induction m with
  | zero =>
    have h := hG 0
    simp only [show ¬ (2 ≤ 0) by omega, if_false, add_zero] at h
    simp [Derivation.add_apply, h]
  | succ m ih =>
    rw [Finset.sum_range_succ, map_add, ih, Derivation.add_apply]
    have h := hG (m + 1)
    by_cases hm : 1 ≤ m
    · simp only [show 2 ≤ m + 1 by omega, if_true, show m + 1 - 2 = m - 1 by omega] at h
      simp only [hm, if_true, show 1 ≤ m + 1 by omega, show m + 1 - 1 = m by omega]
      linear_combination h
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [show ¬ (2 ≤ 0 + 1) by omega, if_false, add_zero] at h
      simp only [show ¬ (1 ≤ 0) by omega, if_false, add_zero, show 1 ≤ 0 + 1 by omega, if_true,
        show 0 + 1 - 1 = 0 by omega]
      linear_combination h

theorem atLeast_shift_partial (T : Matrix c c R) (G : ℕ → FJ)
    (hG : TeleF (prolong (shiftQ0 (ι := ι) T)) (prolong (shiftQ2 T)) G) (hgr : ∀ n, AtLeast n (G n)) (m : ℕ) :
    AtLeast m (prolong (shiftQ0 (ι := ι) T + shiftQ2 T) (∑ n ∈ Finset.range (m + 1), G n)) := by
  rw [prolong_shift_partial T G hG m]
  have h2 : ∀ k (F : FJ), AtLeast k F → AtLeast (k + 1) (prolong (shiftQ2 (ι := ι) T) F) :=
    fun k F hF => prolong_atLeast _ 1 (fun b => shiftQ2_atLeast T b) k F hF
  apply atLeast_add
  · exact atLeast_mono (by omega) (h2 m (G m) (hgr m))
  · split_ifs with hm
    · exact atLeast_mono (by omega) (h2 (m - 1) (G (m - 1)) (hgr (m - 1)))
    · exact atLeast_zero _

end Series

end

end YMEYM.ActionHardAdler20261016

