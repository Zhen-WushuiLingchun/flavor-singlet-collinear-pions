import YMEYM.TensorWardYM282
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/tensor-ward-f4-285/TensorWardF4285Field.lean`.
Original SHA-256 `8683000eaad00c6559f5e27ecab0d7682ac718dc038ce1608b9382bbe0fd0cf5`. -/

set_option autoImplicit false

namespace YMEYM.TensorWardF4285

open Matrix YMEYM.TensorGenerators275 YMEYM.TensorWardYM282

section GenSums

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

theorem smul_sum2_gen (r : R) (u : List ℕ) (f : List ℕ → List ℕ → M) :
    r • sum2 u f = sum2 u fun x y => r • f x y :=
  sum2_map_hom (AddMonoidHom.mk' (fun v : M => r • v) (smul_add r)) u f

omit [Semiring R] in
theorem sum2_neg_gen (u : List ℕ) (f : List ℕ → List ℕ → M) :
    (sum2 u fun x y => -f x y) = -sum2 u f := by
  have h := sum2_sub u (fun _ _ => (0 : M)) f
  simp only [zero_sub, sum2_zero] at h
  exact h

end GenSums

section Wedge

variable {K σ : Type*} [Field K]

def fieldRawWith (p : ℕ → σ → K) (J : List ℕ → σ → K) (v : List ℕ) : Matrix σ σ K :=
  wedge (mom p v) (J v) - sum2 v fun x y => wedge (J x) (J y)

end Wedge

section Covariance

end Covariance

end YMEYM.TensorWardF4285

