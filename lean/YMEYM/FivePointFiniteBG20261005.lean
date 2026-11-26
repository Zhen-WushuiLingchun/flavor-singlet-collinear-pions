import YMEYM.FivePointFinite20261005
import YMEYM.DiskPeriodBG

namespace YMEYM.FivePointFiniteBG20261005

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open YMEYM.DiskPeriodBG YMEYM.FivePointFinite20261005
noncomputable section

/-- Actual recursion, with no channel exclusions or inferred target coefficients. -/
theorem numer_2413 (q : ℕ → ℕ → ℂ) : numer q [1,2,3,4] [2,4,1,3] = (0,-1) := by
  simp (config := { decide := true }) only [numer, numerAux, quadPart, cubPart, quartPart,
    decomp2, decomp3, decomp4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, phi_single,
    phi_zero_of_not_perm, kdot, sp]
  norm_num
  simp (config := { decide := true }) [phi, phiFuel]

/-- The literal positive PT integral and the existing BG recursion disagree in this seed. -/
theorem integral_BG_residual (q : ℕ → ℕ → ℂ) :
    (J0 : ℂ) - riemannZeta 2 * (numer q [1,2,3,4] [2,4,1,3]).2 =
      2 * riemannZeta 2 := by
  rw [numer_2413, J0_complex_eq_zeta]
  ring

theorem integral_BG_mismatch (q : ℕ → ℕ → ℂ) :
    (J0 : ℂ) ≠ riemannZeta 2 * (numer q [1,2,3,4] [2,4,1,3]).2 := by
  rw [numer_2413, ← J0_complex_eq_zeta]
  have hJ : (J0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J0_pos.ne'
  intro h
  apply hJ
  linear_combination (1/2:ℂ) * h

theorem normalization_factor_two (a : ℂ) (q : ℕ → ℕ → ℂ) :
    (1/4:ℂ) * (2*a)^2 *
      (numer (fun i j => q i j / 2) [1,2,3,4] [2,4,1,3]).2 = -a^2 := by
  rw [numer_2413]
  norm_num
  ring

end
end YMEYM.FivePointFiniteBG20261005
