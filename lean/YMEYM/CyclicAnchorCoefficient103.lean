import YMEYM.CyclicAnchorMarks103

/-! The quartic positional Cauchy coefficient is four times the sum of
marked cuts whose final segment contains the distinguished position zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.CyclicGradient103

noncomputable section

variable {α K : Type*} [CommSemiring K]

theorem cyclicCoeff_four_eq_four_anchorMarks (L : List α → K)
    (H : List α) [NeZero H.length] :
    cyclicCoeff 4 L H =
      4 * ∑ p ∈ anchorMarks H.length, markedWeight H L p := by
  rw [cyclicCoeff_four_eq_marks]
  exact sum_positiveMarks_eq_four_anchor H.length
    (markedWeight H L) (markedWeight_rotate H L)

end
end YMEYM.CyclicGradient103
