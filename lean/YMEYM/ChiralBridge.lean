import YMEYM.ChiralAction
import YMEYM.SixPointPhysical

/-!
# Derivative normalization and the actual five-state seed

The plane-wave derivation in `ChiralAction` has weights `t_i`. In the paper,
`t_i = 2 P·k_i`, so the Fourier-stripped derivative `P·∂` has weights `t_i/2`.
The four common Fourier factors have product one. We compare ordered matrix
coefficients after stripping the Cayley factor `a^n`; we do not identify a
bare Lagrangian coupling independently of the paper's seed convention.

The seed theorem below connects the actual recursive six-input amplitudes
to the vertex obtained from the Maurer–Cartan action. The final scaling
theorem holds with the hard word fixed. Applying it to a conserved physical
soft path also requires regularity of the hard currents along that path.
-/

namespace YMEYM.ChiralBridge

noncomputable section

open ChiralAction

variable {K : Type*} [Field K] [CharZero K]

/-- The physical derivative weights give 48, whereas `t` weights give 768. -/
theorem half_weight_coefficient {n : ℕ} [NeZero n] (t : Fin n → K) (c a : K)
    (hca : c^2 = -a^2) (hn : Even n) (h4 : 4 ≤ n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM (fun i => t i/2) c hn ^ 4)) =
      48 * a^n * Vphi n t := by
  rw [coeff_sqf_trace_LM_pow_four_eq_Vphi _ c a hca hn h4]
  have hweights : (fun i => t i/2) = (fun i => (1/2:K)*t i) := by
    funext i
    ring
  rw [hweights, Vphi_mul]
  ring

/-- Division by the seed-fixed common coefficient recovers every even vertex. -/
theorem normalized_half_weight_coefficient {n : ℕ} [NeZero n]
    (t : Fin n → K) (c a : K) (hca : c^2 = -a^2) (ha : a ≠ 0)
    (hn : Even n) (h4 : 4 ≤ n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM (fun i => t i/2) c hn ^ 4)) /
      (48 * a^n) = Vphi n t := by
  rw [half_weight_coefficient t c a hca hn h4]
  have hden : (48:K)*a^n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  field_simp

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The normalized cubic row of the actual Cayley amplitudes equals the action vertex. -/
theorem recursive_seed_eq_action_vertex (d : SixPointPhysical.Endpoint K V) :
    let a := SixPointPhysical.invariantCoordinates d
    (SixPointScalar.cubicRow (a 0) (a 1) (a 2) (a 3) (a 4) ⬝ᵥ
      SixPointPhysical.finiteAmplitudes d)/6 =
      Vphi 4 (SixPointPhysical.parentCharges d) := by
  rw [Vphi_four]
  exact SixPointPhysical.normalized_scalar_seed d

/-- Direct equality of the recursive seed and the normalized matrix-action coefficient. -/
theorem recursive_seed_eq_matrix_action (d : SixPointPhysical.Endpoint K V)
    (c a : K) (hca : c^2 = -a^2) (ha : a ≠ 0) :
    let s := SixPointPhysical.invariantCoordinates d
    (SixPointScalar.cubicRow (s 0) (s 1) (s 2) (s 3) (s 4) ⬝ᵥ
      SixPointPhysical.finiteAmplitudes d)/6 =
      MvPowerSeries.coeff (sqf 4)
        (Matrix.trace (LM (fun i => SixPointPhysical.parentCharges d i/2) c (by decide) ^ 4)) /
        (48 * a^4) := by
  rw [normalized_half_weight_coefficient _ c a hca ha (by decide) (by norm_num)]
  exact recursive_seed_eq_action_vertex d

variable (B : V →ₗ[K] V →ₗ[K] K)

omit [CharZero K] in
theorem tBlock_singlet_scale (a : K) (P : V) (b : List V) :
    tBlock B (a • P) b = a * tBlock B P b := by
  simp only [tBlock, map_smul, smul_eq_mul]
  ring

omit [CharZero K] in
/-- Exact all-length homogeneity in the singlet momentum with the hard word fixed. -/
theorem treeSum_singlet_scale (a : K) (P : V) (w : List V) :
    treeSum B (a • P) w = a^4 * treeSum B P w := by
  unfold treeSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hf : tBlock B (a • P) = fun b => a * tBlock B P b := by
    funext b
    exact tBlock_singlet_scale B a P b
  rw [hf, Vlist_map_mul]
  ring

omit [CharZero K] in
theorem treeSum_zero_singlet (w : List V) : treeSum B 0 w = 0 := by
  have h := treeSum_singlet_scale B (0:K) (0:V) w
  simpa using h

end

end YMEYM.ChiralBridge
