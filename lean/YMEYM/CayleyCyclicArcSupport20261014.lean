import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyOddProperCurrent20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyCyclicArcSupport20261014.lean`.
Original SHA-256 `d8252df23be8239e1f4826476d3fbdbacd8ccb6230f93f95953549ceb046aa3b`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyCyclicArcSupport20261014

open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyOddProperCurrent20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CycleArcCombinatorics20261014

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem actual_Cayley_nonzero_proper_coefficient_arc (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (a b : Fin h) (d : Fin h →₀ ℕ) (hpos : 0<degree d) (hproper : degree d<h)
    (hsq : SquarefreePosition d)
    (hd : (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (a,b)).coeff d≠0) :
    a≠b ∧ d=pathDegree a (degree d) ∧ b=advance a (degree d) :=
  squarefree_proper_charge_is_arc d a b hpos hproper hsq
    (actual_Cayley_current_coefficient_charge g ii half third coupling hhalf cutoff omega hreg a b d hd)

end

end YMEYM.CayleyCyclicArcSupport20261014

