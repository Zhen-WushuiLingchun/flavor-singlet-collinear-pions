import YMEYM.TensorWardYM282Gauge

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-ward-ym-282/TensorWardYM282.lean`.
Original SHA-256 `a1bf09b13bc3261b86ad37a051690fdade822145af174fa0dfb3567c956c9ffc`. -/

set_option autoImplicit false

namespace YMEYM.TensorWardYM282

open YMEYM.TensorGenerators275

variable {K σ : Type*} [Field K] [Fintype σ]

theorem ymAmp_ward_body {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (w : List ℕ) (l j : ℕ)
    (hj : w.count j = 1) (hjl : j ≠ l)
    (hk : ∀ i ∈ w, dot G (p i) (p i) = 0) (hkl : dot G (p l) (p l) = 0) (hel : dot G (p l) (e l) = 0)
    (hcons : mom p (w ++ [l]) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) :
    ymAmp G p (Function.update e j (p j)) (w ++ [l]) = 0 := by
  have hw : mom p w = -p l := by
    rw [mom_append, mom_singleton] at hcons
    exact eq_neg_of_add_eq_zero_left hcons
  rw [ymAmp_append_singleton, numer_update_eq hG p e j hj hk hreg, Function.update_of_ne (Ne.symm hjl),
    hw, dot_neg_left, dot_neg_right, neg_neg, hkl, zero_smul, sub_zero, dot_smul_left, dot_neg_left, hel,
    neg_zero, mul_zero]

end YMEYM.TensorWardYM282
