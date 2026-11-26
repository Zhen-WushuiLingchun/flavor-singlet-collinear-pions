import YMEYM.PionProjection
import YMEYM.DRCyclicAnchors20261018

/-! The ordered-tree equality in the independently frozen regular-domain contract. -/

set_option autoImplicit false

namespace PionProjection

open YMEYM Matrix
open YMEYM.PureDRTransport20261018

private theorem projectedTree_eq_twoAnchorYM
    {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    (g : σ → K) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ) :
    projectedTree (diagonal g) k i j W = twoAnchorYM g k i j W := by
  have hWave :
      (fun r => if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)) =
        Function.update (PureYMDR20261018.PureAmplitude.copyPol k i) j DRFrame.anchor := by
    funext r
    by_cases hr : r = j
    · subst r
      simp
    · simp [PureYMDR20261018.PureAmplitude.copyPol, hr]
  simp only [projectedTree, twoAnchorYM, hWave] <;> rfl

theorem regularContract : RegularContract := by
  intro K _ _ σ _ _ g k i j W hmin hnd hi hj hij heven hn hcons hr
  have h := actual_two_anchors_eq_cayley g k i j W hmin hnd hi hj hij heven hn hcons hr
  have hp : (-(1 : K)) ^ (W.length / 2) * (-(1 : K)) ^ (W.length / 2) = 1 := by
    rw [← mul_pow]
    simp
  rw [projectedTree_eq_twoAnchorYM]
  calc
    twoAnchorYM g k i j W =
        (-(1 : K)) ^ (W.length / 2) *
          ((-(1 : K)) ^ (W.length / 2) * twoAnchorYM g k i j W) := by
      rw [← mul_assoc, hp, one_mul]
    _ = _ := by
      rw [← show PureYMDR20261018.PureAmplitude.fn (K := K) W.length =
        (-(1 : K)) ^ (W.length / 2) from rfl, h]
      simp only [cayleyAmp, CayleyTrees.amplitude, List.map_dropLast] <;> rfl

end PionProjection
