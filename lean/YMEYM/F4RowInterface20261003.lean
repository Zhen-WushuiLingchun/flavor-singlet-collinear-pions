import YMEYM.RootOffshellCompletion20261002
import YMEYM.CayleyRowIdentity
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/f4-row-interface-20261003/F4RowInterface20261003.lean`.
Original SHA-256 `ead7b561c0abf8cd63a455f528cce6c98ba2a0c69147de6398b5d0fa88398e41`. -/

set_option autoImplicit false

namespace YMEYM.F4RowInterface20261003

open TensorGenerators275 RootOffshellCompletion20261002 CayleyRowIdentity

variable {K σ : Type*} [Field K] [Fintype σ]

def RowRegular (G : Matrix σ σ K) (p : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : Prop :=
  ∀ xy ∈ cuts W, ∀ (r : ℕ) (v : List ℕ),
    v <:+: (xy.1 ++ a :: xy.2 ++ [b]).rotate r →
      2 ≤ v.length → v.length ≤ W.length → dot G (mom p v) (mom p v) ≠ 0

def RowHypotheses (G : Matrix σ σ K) (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : Prop :=
  G.IsSymm ∧ 2 ≤ W.length ∧
    (∀ i ∈ a :: b :: W, dot G (p i) (p i) = 0) ∧
    (∀ i ∈ a :: b :: W, dot G (p i) (e i) = 0) ∧
    mom p (a :: b :: W) = 0 ∧ RowRegular G p a b W

def threeSum (G : Matrix σ σ K) (p e : ℕ → σ → K) (a : ℕ) (w : List ℕ) : K :=
  ((compositions w.length 3).map fun sizes =>
    let bs := blocksOf w sizes
    t8 (field G p e [a]) (field G p e (bs.getD 0 []))
      (field G p e (bs.getD 1 [])) (field G p e (bs.getD 2 []))).sum

def rowS0 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : K :=
  ((List.range (W ++ [b]).length).map fun r =>
    threeSum G p e a (rotateWord (W ++ [b]) r)).sum

def rowS1 (G : Matrix σ σ K) (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : K :=
  ((List.range (W ++ [b]).length).map fun r =>
    phase G p a ((W ++ [b]).take r) * threeSum G p e a (rotateWord (W ++ [b]) r)).sum
  + ((fourBlockings (W ++ [b])).map fun bs =>
      (2 * dot G (p a) (current G p e (blockAt bs 0))) *
        t8 (field G p e [a]) (field G p e (blockAt bs 1))
          (field G p e (blockAt bs 2)) (field G p e (blockAt bs 3))).sum

def ymRowMoment (degree : ℕ) (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (a b : ℕ) (W : List ℕ) : K :=
  ((cuts W).map fun xy => phase G p a xy.1 ^ degree *
    ymAmp G p e (xy.1 ++ a :: xy.2 ++ [b])).sum

def G2Second (G : Matrix σ σ K) (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : Prop :=
  6 * ymRowMoment 2 G p e a b W = rowS0 G p e a b W

def G2Third (G : Matrix σ σ K) (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) : Prop :=
  2 * ymRowMoment 3 G p e a b W = rowS1 G p e a b W

end YMEYM.F4RowInterface20261003

