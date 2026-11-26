import YMEYM.ActualFourierArcCoefficients20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.JetFourierEvaluation20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualJetTraceWords20261014.lean`.
Original SHA-256 `0bc3d13493a9c751336a65f007c14edb48c8a56a10044a5d04d538cb4be6aad5`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.ActualCurrentTraceBridge20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicSourceCounting20261014

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

def slotIndex : Slot ι → (ι →₀ ℕ)
  | .field => 0
  | .first mu => Finsupp.single mu 1
  | .second mu nu => Finsupp.single mu 1+Finsupp.single nu 1

variable (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))

local notation "current" => actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave

theorem actual_evaluated_jet_slot (s : Slot ι) :
    evaluateMatrix omega current (jetMatrix (R := R) (c := Fin h) s)=
      actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s) := by
  apply Matrix.ext
  intro a b
  cases s <;> simp only [evaluateMatrix,jetMatrix,actualFourierMatrix,Matrix.of_apply,
    phi,v,w,modeEvaluation,eval₂Hom_X',actual_mode_value_agrees,slotIndex]

theorem actual_evaluated_jet_word (ss : List (Slot ι)) :
    evaluateMatrix omega current (jetProduct (R := R) (c := Fin h) ss)=
      (ss.map (fun s => actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s))).prod := by
  induction ss with
  | nil =>
    apply Matrix.ext
    intro a b
    simp [evaluateMatrix,jetProduct,Matrix.one_apply,modeEvaluation]
  | cons s ss ih =>
    rw [jetProduct,evaluateMatrix_mul,actual_evaluated_jet_slot,ih]
    rfl

end

end YMEYM.ActualCurrentTraceBridge20261014

