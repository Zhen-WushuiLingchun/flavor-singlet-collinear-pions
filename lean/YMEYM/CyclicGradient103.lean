import YMEYM.CyclicGradientSum103

/-! The scalar cyclic-gradient counting identity of route-package
`formal/continuations/cubic-prefix-moment-088/DERIVATION.md` Eq. (19) (a route-package
equation number, not a paper equation label), stated for nonempty positional
Cauchy cuts and proved independently of any current or Hopf-algebra hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.CyclicGradient103

noncomputable section

variable {α K : Type*} [CommSemiring K]

/-- For the literal fourfold nonempty consecutive Cauchy coefficient,
cycling a word marked at its first position gives four copies of the
anchor-last decomposition into a prefix, a three-factor middle and a
suffix. Letters may repeat: all cuts are indexed by positions.

The proof never rewrites the word length under the `NeZero`-dependent mark
encoding: the anchor-mark reindexing and the weight identification both live
on `anchorLengths (a::S).length`, which is definitionally
`anchorLengths (S.length+1)` (`List.length_cons` is `rfl`). -/
theorem cyclicCoeff_four_eq_four_anchorGradient (L : List α → K)
    (a : α) (S : List α) :
    cyclicCoeff 4 L (a::S) = 4 * anchorGradient L a S := by
  have : NeZero (a::S).length := ⟨by simp⟩
  rw [cyclicCoeff_four_eq_four_anchorMarks, sum_anchorMarks_eq_lengths,
    anchorGradient_eq_anchorLengthSum]
  congr 1
  exact Finset.sum_congr rfl fun k hk =>
    markedWeight_anchor_eq_lengthWeight L a S hk

end
end YMEYM.CyclicGradient103
