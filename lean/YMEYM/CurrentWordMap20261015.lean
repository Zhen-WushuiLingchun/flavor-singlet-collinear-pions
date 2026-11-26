import Mathlib

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CurrentWordMap20261015.lean`.
Original SHA-256 `b2f2238af328c63d110f8f3c8f46f898af92ec8031fdf39be570ff659afafd06`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.CurrentWordMap20261015

open MvPolynomial

noncomputable section

variable {A R ι c : Type*} [CommRing A] [CommRing R] [Fintype ι]
  [Fintype c] {n h : ℕ}

def mapField (φ : A →+* R) (J : (c × c) → MvPolynomial (Fin n) A) :
    (c × c) → MvPolynomial (Fin n) R := fun ab => MvPolynomial.map φ (J ab)

end

end YMEYM.CurrentWordMap20261015

