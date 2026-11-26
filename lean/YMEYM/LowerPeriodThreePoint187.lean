import YMEYM.DiskActualPeriodSpecialization

/-! The literal three-point values needed at the lower marked-cut boundary. -/
set_option autoImplicit false

namespace YMEYM.LowerPeriodThreePoint187

variable {K : Type*} [Field K]

/-- The second-order two-letter BG numerator vanishes, including coincident labels. -/
theorem numer_two_snd_zero (s : ℕ → ℕ → K) (q : ℕ) :
    (DiskPeriodBG.numer s [1, q] [q, 1]).2 = 0 := by
  simp [DiskPeriodBG.numer, DiskPeriodBG.numerAux, DiskPeriodBG.quadPart,
    DiskPeriodBG.cubPart, DiskPeriodBG.quartPart, DiskPeriodBG.decomp2,
    DiskPeriodBG.decomp3, DiskPeriodBG.decomp4, DiskPeriodBG.phi_single]

variable [CharZero K]

/-- The frozen actual polynomial period is zero at its three-point empty basis entry. -/
theorem actual_period_three_empty_zero (s : ℕ → ℕ → K) :
    DiskActualPeriodSpecialization.actualPeriod K 3 s [] [] = 0 := by
  simp [DiskActualPeriodSpecialization.actualPeriod, DiskShiftFamily.P2of,
    DiskActualPeriodFamily.family, DiskActualPeriodRepresentative.representative,
    DiskCorrectionRepresentative.representative_nil_col,
    DiskBoundaryRepresentative.representative, DiskPeriodBG.decomp2]

end YMEYM.LowerPeriodThreePoint187
