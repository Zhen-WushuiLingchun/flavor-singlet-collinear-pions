import YMEYM.SepwordHalfCutAssembly20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-cut-assembly-20261003/SepwordHalfCutSums20261003.lean`.
Original SHA-256 `0dceb3b3ace6d26fdf43206960e7d3bb28b18f108e5b4abeca37bec7d902078a`. -/

set_option autoImplicit false

namespace YMEYM.SepwordHalfCutSums20261003

open YMEYM.TensorGenerators275 YMEYM.SepwordHalfCutAssembly20261003

noncomputable section

def hardI (L : ℕ) : List ℕ := List.range' 1 L

def hardJ (h L : ℕ) : List ℕ := List.range' (L + 1) (h - L)

def sideL (h L i : ℕ) : List ℕ := parentSide (hardI L) (h + 2) i

def sideR (h L j : ℕ) : List ℕ := parentSide (hardJ h L) (h + 1) j

def halfMass {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p : ℕ → σ → K) (h L : ℕ) : K :=
  dot G (mom p (sideL h L 0)) (mom p (sideL h L 0))

end

end YMEYM.SepwordHalfCutSums20261003

