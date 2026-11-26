import YMEYM.PureSoftActionArcDomain20261019
import YMEYM.PureTreeInverseCongruence20261019
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.MinkowskiMomentCurve20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-action-soft-shift-assembly-20261019/PureActionSoftTuple20261019.lean`.
Original SHA-256 `2d802636eb1fe246134af949898d29a06a222063e0481ca26293ce9dac084a1e`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.PureActionSoftShiftAssembly20261019

open MinkowskiMomentCurve20261016 (V4 B eta)
open PureSoftShiftDomain20261019
open ActualArcEulerOddSplits20261015 (metricSquare)
open ActualPlanarBG20261015 PureCayleyKernelBridge20261018
open CyclicColorEvaluation20261014 (pathWord advance)
open PureTreeInverseCongruence20261019

noncomputable section

def fixedSpatialVector : V4 := ![0,1,0,0]

theorem fixedSpatialVector_square : metricSquare eta fixedSpatialVector≠0 := by
  rw [metricSquare_eta]
  norm_num [fixedSpatialVector,MinkowskiMomentCurve20261016.B_apply]

end

end YMEYM.PureActionSoftShiftAssembly20261019

