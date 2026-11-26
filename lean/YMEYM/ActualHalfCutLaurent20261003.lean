import YMEYM.SepwordHalfCutSums20261003
import YMEYM.ActualVectorCutLocal

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-half-cut-laurent-20261003/ActualHalfCutLaurent20261003.lean`.
Original SHA-256 `20e63a3980fcacf30ba26541c0e880147badb0e390f4066a7dfd9b4f88fce902`. -/

set_option autoImplicit false

namespace YMEYM.ActualHalfCutLaurent20261003

open YMEYM.TensorGenerators275 YMEYM.TensorSpecialization281 YMEYM.SepwordHalfCutSums20261003 YMEYM.ActualVectorCutLocal YMEYM.ChiralSoftRegular

noncomputable section

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
  {GF : Matrix σ σ (LaurentSeries K)} {GK : Matrix σ σ K}
  {pF eF : ℕ → σ → LaurentSeries K} {pK eK : ℕ → σ → K}

theorem halfMass_simple_zero_kinematics (h L : ℕ)
    (hG : (powerSeriesSpec (K := K)).RelM GF GK)
    (hp : ∀ i, (powerSeriesSpec (K := K)).RelV (pF i) (pK i))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hD : halfMass GF (splitMom h pF (Pdisk h pF)) h L =
      inclusion (PowerSeries.X * U)) :
    halfMass GF (splitMom h pF (Pdisk h pF)) h L ≠ 0 ∧
      halfMass GK (splitMom h pK (Pdisk h pK)) h L = 0 := by
  constructor
  · rw [hD]
    intro hz
    have h0 : PowerSeries.X * U = 0 :=
      (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp hz
    rcases mul_eq_zero.mp h0 with hx | hu
    · exact PowerSeries.X_ne_zero hx
    · exact hU (by rw [hu, map_zero])
  · have hpS := splitMom_rel hp (Pdisk_rel hp h) (by norm_num) h
    have hm := rel_dot hG (relV_mom hpS (sideL h L 0)) (relV_mom hpS (sideL h L 0))
    change (powerSeriesSpec (K := K)).Rel
      (halfMass GF (splitMom h pF (Pdisk h pF)) h L)
      (halfMass GK (splitMom h pK (Pdisk h pK)) h L) at hm
    obtain ⟨B, hB, h0⟩ := hm
    change inclusion B = halfMass GF (splitMom h pF (Pdisk h pF)) h L at hB
    change PowerSeries.constantCoeff B = halfMass GK (splitMom h pK (Pdisk h pK)) h L at h0
    have hBU : B = PowerSeries.X * U := HahnSeries.ofPowerSeries_injective (hB.trans hD)
    rw [← h0, hBU, map_mul, PowerSeries.constantCoeff_X, zero_mul]

end

end YMEYM.ActualHalfCutLaurent20261003

