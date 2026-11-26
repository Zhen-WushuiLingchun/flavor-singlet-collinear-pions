/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-laurent-residue-20261003/ActualF4LaurentResidue20261003.lean`.
Original SHA-256 `47bab5cefd4f3ea27afa483e13d76c27e9267e998b71e1cd19ce6299b77a923f`. -/
import YMEYM.ActualF4TwoSidedCut
import YMEYM.CayleyLaurentResidue

/-!
# Laurent residue of the literal one-F4 amplitude

The channel is an actual Laurent-series mass `D = X * U`, with `U(0) != 0`.
The scaled cut theorem then determines the coefficient of `X^-1`, including
the factor `1 / U(0)`, and excludes every higher-order pole.  The simple-zero
condition is geometric input on the chosen path; no residue identity is an
input.  This does not prove locality of the separated-word disk sum.
-/

set_option autoImplicit false

namespace YMEYM.ActualF4LaurentResidue20261003

open TensorGenerators275 TensorSpecialization281 ActualVectorCutLocal
  ActualVectorCutCollapsed ActualF4CarrierContribution283 ActualF4TwoSidedCut
  ChiralSoftRegular

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

/-- A scaled specialization along a simple channel gives the Laurent residue
with its Jacobian. This is a general conversion, not an amplitude assumption. -/
theorem residue_of_scaled_rel (f D : LaurentSeries K) (U : PowerSeries K) (a : K)
    (hD : D = inclusion (PowerSeries.X * U))
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (h : (powerSeriesSpec (K := K)).Rel (D * f) a) :
    f.coeff (-1) = a / PowerSeries.constantCoeff U ∧
      ∀ k : ℤ, k < -1 → f.coeff k = 0 := by
  rw [hD] at h
  exact (CayleyLaurentResidue.residue_of_specializes f U a hU
    ((powerSeriesSpec_rel_iff _ _).mp h)).2

/-- The actual two-sided F4 cut, now read as a Laurent coefficient. Both lower
terms are literal F4 amplitudes, with the other side's YM numerator at the
node. No current is evaluated by an assumed `0/0` limit. -/
theorem f4Amp_two_sided_residue
    {GF : Matrix σ σ (LaurentSeries K)} {GK : Matrix σ σ K}
    {pF eF : ℕ → σ → LaurentSeries K} {pK eK : ℕ → σ → K}
    (hG : (powerSeriesSpec (K := K)).RelM GF GK)
    (hp : ∀ i, (powerSeriesSpec (K := K)).RelV (pF i) (pK i))
    (he : ∀ i, (powerSeriesSpec (K := K)).RelV (eF i) (eK i))
    {I J : List ℕ} {node : ℕ}
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF I) (mom pF I) ≠ 0)
    (hcut : dot GK (mom pK I) (mom pK I) = 0)
    (hconsF : mom pF (I ++ J) = 0) (hconsK : mom pK (I ++ J) = 0)
    (h4 : (4 : K) ≠ 0) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hreg : CycCutReg GK pK I J) (U : PowerSeries K)
    (hD : dot GF (mom pF I) (mom pF I) = inclusion (PowerSeries.X * U))
    (hU : PowerSeries.constantCoeff U ≠ 0) :
    (f4Amp GF pF eF (I ++ J)).coeff (-1) =
      (f4Amp GK (cutMom pK I node) (cutPol GK pK eK I node) (node :: J) +
       f4Amp GK (cutMom pK J node) (cutPol GK pK eK J node) (node :: I)) /
        PowerSeries.constantCoeff U ∧
      ∀ k : ℤ, k < -1 → (f4Amp GF pF eF (I ++ J)).coeff k = 0 := by
  exact residue_of_scaled_rel _ _ U _ hD hU
    (f4Amp_two_sided_cut hG hp he hI hJ hden hcut hconsF hconsK h4 hn hnode hreg)

/-- The same coefficient normalized by the channel Jacobian equals the cut
numerator. It is distinct from the unnormalized coefficient in the path variable. -/
theorem channel_normalized_residue (f D : LaurentSeries K) (U : PowerSeries K) (a : K)
    (hD : D = inclusion (PowerSeries.X * U))
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (h : (powerSeriesSpec (K := K)).Rel (D * f) a) :
    PowerSeries.constantCoeff U * f.coeff (-1) = a := by
  rw [(residue_of_scaled_rel f D U a hD hU h).1]
  exact mul_div_cancel₀ a hU

end
end YMEYM.ActualF4LaurentResidue20261003
