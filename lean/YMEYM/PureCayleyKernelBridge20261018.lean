import YMEYM.ActualPlanarBG20261015
import YMEYM.CayleyTrees
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-family-adapter-20261018/PureCayleyKernelBridge20261018.lean`.
Original SHA-256 `361265f96d93286cd39dac5307a4918e6e7361194bf47b6c3135633211203df3`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option maxRecDepth 100000

open scoped BigOperators

namespace YMEYM.PureCayleyKernelBridge20261018

open Matrix
open YMEYM.ActualArcOrderedBG20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)

noncomputable section

variable {K α ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def quadraticInverse (g : Matrix ι ι K) (k : ι → α → K) (w : List α) : K :=
  (metricSquare g (blockMomentum k w))⁻¹

theorem splits_compat (w : List α) :
    ArcOddSplits20261015.splits w = CayleyTrees.splits w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [ArcOddSplits20261015.splits, CayleyTrees.splits, ih]
    rfl

theorem oddSplits_compat (w : List α) :
    ArcOddSplits20261015.oddSplits w = CayleyTrees.oddSplits w := by
  simp only [ArcOddSplits20261015.oddSplits, CayleyTrees.oddSplits, splits_compat]

end

end YMEYM.PureCayleyKernelBridge20261018

