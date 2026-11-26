import YMEYM.MinkowskiMomentCurve20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-opposite-quartet-pair-removal-20261021/PairVertexDictionary20261021.lean`.
Original SHA-256 `c4a3ab0826b5fb696cbd353b8392ee2c41186f0b15ad93e1ca6a6e9525b98727`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option backward.isDefEq.respectTransparency false

namespace YMEYM.OppositeQuartetPairRemoval20261021

open MinkowskiMomentCurve20261016 (V4 B)

noncomputable section

open scoped Classical BigOperators

def tokenVector {α : Type*} (k : Fin 4→α→ℂ) (x : α) : V4 := fun μ=>k μ x

end

end YMEYM.OppositeQuartetPairRemoval20261021

