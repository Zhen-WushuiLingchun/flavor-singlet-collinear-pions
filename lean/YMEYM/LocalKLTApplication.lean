import YMEYM.LocalKLT

/-!
# The residue of the actual local inverse pairing

This assembles the regular-inverse existence, exact inverse identities and
Laurent-coefficient theorem from `LocalKLT`. The final statement contains the
ordinary matrix inverse of the meromorphic matrix, not merely its proposed
block formula. The only invertibility inputs are the two constant-block
determinants. Physical BCJ and disk inputs remain outside this algebraic theorem.
-/

namespace YMEYM.LocalKLTApplication

noncomputable section

open Matrix PowerSeries

variable {K : Type*} [Field K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Paper v1.14 `eq:klt-one-propagator`, for arbitrary regular aligned blocks.
The inverses and residue formula are derived from nonsingular constant blocks. -/
theorem residue_of_inverse_pairing
    (N : Matrix ι ι K⟦X⟧) (B : Matrix ι κ K⟦X⟧)
    (C : Matrix κ ι K⟦X⟧) (M : Matrix κ κ K⟦X⟧)
    (aMinus aReg zMinus zReg : ι → K⟦X⟧) (aLower zLower : κ → K⟦X⟧)
    (hN : (LocalKLT.const N).det ≠ 0) (hM : (LocalKLT.const M).det ≠ 0) :
    (LocalKLT.zF (HahnSeries.ofPowerSeries ℤ K) X zMinus zReg zLower ⬝ᵥ
      ((LocalKLT.mF (HahnSeries.ofPowerSeries ℤ K) X N B C M)⁻¹ *ᵥ
        LocalKLT.aF (HahnSeries.ofPowerSeries ℤ K) X aMinus aReg aLower)).coeff (-1) =
      (constantCoeff ∘ zMinus) ⬝ᵥ ((LocalKLT.const N)⁻¹ *ᵥ (constantCoeff ∘ aMinus)) := by
  obtain ⟨U, H, hNU, _, hMH, _⟩ := LocalKLT.exists_regular_inverses N B C M hN hM
  have ht : HahnSeries.ofPowerSeries ℤ K (X : K⟦X⟧) ≠ 0 := by
    rw [← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact HahnSeries.ofPowerSeries_injective.ne PowerSeries.X_ne_zero
  have hinv : (LocalKLT.mF (HahnSeries.ofPowerSeries ℤ K) X N B C M)⁻¹ =
      (LocalKLT.Sinv X B C U H).map (HahnSeries.ofPowerSeries ℤ K) :=
    Matrix.inv_eq_right_inv (LocalKLT.mF_mul_SinvF (HahnSeries.ofPowerSeries ℤ K) X ht hNU hMH)
  rw [hinv]
  exact LocalKLT.residue_pairing B C U H aMinus aReg zMinus zReg aLower zLower hNU

end

end YMEYM.LocalKLTApplication
