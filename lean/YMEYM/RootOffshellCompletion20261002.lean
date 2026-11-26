import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/root-offshell-completion-20261002/RootOffshellCompletion20261002.lean`.
Original SHA-256 `becebc4c50a0f777e4fa7f419d493f585bf52ef0ede2f968ad69c0949c571937`. -/

set_option autoImplicit false

namespace YMEYM.RootOffshellCompletion20261002

open TensorGenerators275 RootVectorInsertion20261002
open DiskWeightedInsertion DiskWordConvolution
open Matrix

variable {K σ : Type*} [Field K] [Fintype σ]

def phase (G : Matrix σ σ K) (p : ℕ → σ → K) (a : ℕ) (W : List ℕ) : K :=
  2 * dot G (p a) (mom p W)

end YMEYM.RootOffshellCompletion20261002

