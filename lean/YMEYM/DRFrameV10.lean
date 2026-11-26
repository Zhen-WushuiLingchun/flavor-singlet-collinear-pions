import YMEYM.TensorGenerators275
import YMEYM.ActualDiskSoftGermDefs20261016

/-! The bilinear form and matrix contraction agree in the literal V10 frame. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace YMEYM.DRFrameV10

open Matrix YMEYM.TensorGenerators275
open YMEYM.ActualDiskSoftGerm20261016 (V10 B10 eta10)

theorem dot_eta10 (x y : V10) : dot eta10 x y = B10 x y := by
  simp only [dot, B10, Matrix.toBilin'_apply']

end YMEYM.DRFrameV10

/- The original name resolves to the same declaration in existing proofs. -/
namespace YMEYM.H2DiskV10Frame20261018

export YMEYM.DRFrameV10 (dot_eta10)

end YMEYM.H2DiskV10Frame20261018
