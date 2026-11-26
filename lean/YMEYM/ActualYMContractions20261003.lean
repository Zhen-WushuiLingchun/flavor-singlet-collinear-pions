import YMEYM.ActualYMFiniteWilson20261003
import YMEYM.ActualYMRowReroot20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMWordDifferential20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.F4RowInterface20261003
import YMEYM.RootOffshellCompletion20261002
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMContractions20261003.lean`.
Original SHA-256 `51ac169ea8c48f3fec2b444642e35ecdb4cea51046b2a8ba319d63a98f3ae388`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMContractions20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMWordDifferential20261003
open ActualYMFiniteWilson20261003 ActualYMRowReroot20261003
open RootVectorInsertion20261002 RootOffshellCompletion20261002
open DiskShufflePrimitive DiskWordConvolution F4RowInterface20261003

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Field K] [Fintype σ] in
theorem sum2_neg {M : Type*} [AddCommGroup M] (w : List ℕ)
    (f : List ℕ → List ℕ → M) :
    sum2 w (fun x y => -f x y) = -sum2 w f := by
  have h := sum2_sub w (fun _ _ => (0 : M)) f
  simpa only [zero_sub, sum2_zero] using h

theorem wordWeight_dot (G : Matrix σ σ K) (p : ℕ → σ → K)
    (n : σ → K) (w : List ℕ) :
    wordWeight (fun i => dot G n (p i)) w = dot G n (mom p w) := by
  induction w with
  | nil => simp [wordWeight, mom_nil, dot_zero_right]
  | cons i w ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mom_cons, dot_add_right]

theorem phase_eq_wordWeight (G : Matrix σ σ K) (p : ℕ → σ → K)
    (a : ℕ) (w : List ℕ) :
    phase G p a w = wordWeight (fun i => 2 * dot G (p a) (p i)) w := by
  rw [wordWeight_smul, wordWeight_dot]
  rfl

theorem wedge_pairing (G : Matrix σ σ K) (u v a b : σ → K) :
    dot G a (wedge u v *ᵥ (G *ᵥ b)) =
      dot G v b * dot G a u - dot G u b * dot G a v := by
  rw [wedge_action, dot_sub_right, dot_smul_right, dot_smul_right]

theorem wedge_pairing_skew {G : Matrix σ σ K} (hG : G.IsSymm)
    (u v a b : σ → K) :
    dot G a (wedge u v *ᵥ (G *ᵥ b)) =
      -dot G b (wedge u v *ᵥ (G *ᵥ a)) := by
  rw [wedge_pairing, wedge_pairing,
    dot_comm hG v b, dot_comm hG u b, dot_comm hG v a, dot_comm hG u a]
  ring

theorem fieldWith_pairing_skew {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (w : List ℕ) (a b : σ → K) :
    dot G a (fieldWith G p J w *ᵥ b) =
      -dot G b (fieldWith G p J w *ᵥ a) := by
  rw [fieldWith_action, fieldWith_action, dot_sub_right, dot_sub_right,
    dot_sum2_right, dot_sum2_right]
  rw [wedge_pairing_skew hG (mom p w) (J w) a b]
  have hs : (sum2 w fun x y => dot G a (wedge (J x) (J y) *ᵥ (G *ᵥ b))) =
      -(sum2 w fun x y => dot G b (wedge (J x) (J y) *ᵥ (G *ᵥ a))) := by
    rw [← sum2_neg]
    apply sum2_congr
    intro x y _ _ _
    exact wedge_pairing_skew hG (J x) (J y) a b
  rw [hs]
  ring

def connection (G : Matrix σ σ K) (J : List ℕ → σ → K) (n : σ → K) : List ℕ → K :=
  fun w => dot G n (J w)

theorem connection_fun (G : Matrix σ σ K) (J : List ℕ → σ → K) (n : σ → K) :
    connection G J n = (fun w => dot G n (J w)) := rfl

theorem curvature_fieldWith {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (m n : σ → K) (w : List ℕ) :
    curvature (fun i => dot G m (p i)) (fun i => dot G n (p i))
      (connection G J m) (connection G J n) w = dot G m (fieldWith G p J w *ᵥ n) := by
  simp only [curvature, wordDeriv, wordWeight_dot, connection_fun]
  rw [commutator_splits2 (fun u => dot G m (J u)) (fun u => dot G n (J u))
    (by rw [hJ, dot_zero_right]) (by rw [hJ, dot_zero_right]),
    fieldWith_action, dot_sub_right, dot_sum2_right, wedge_pairing,
    dot_comm hG (J w) n, dot_comm hG (mom p w) n]
  congr 1
  · ring
  · change sum2 w (fun x y => dot G m (J x) * dot G n (J y) -
        dot G n (J x) * dot G m (J y)) = _
    apply sum2_congr
    intro x y _ _ _
    rw [wedge_pairing, dot_comm hG (J y) n, dot_comm hG (J x) n]
    ring

def response (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (n : σ → K) : List ℕ → σ → K :=
  fun w => -(fieldWith G p J w *ᵥ n)

theorem response_pairing {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (n v : σ → K) (w : List ℕ) :
    dot G v (response G p J n w) = dot G n (fieldWith G p J w *ᵥ v) := by
  rw [response, dot_neg_right, fieldWith_pairing_skew hG p J w v n, neg_neg]

theorem curvature_response {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (hJ : J [] = 0)
    (k n : σ → K) (w : List ℕ) :
    curvature (fun i => dot G k (p i)) (fun i => dot G n (p i))
      (connection G J k) (connection G J n) w = dot G n (response G p J k w) := by
  rw [curvature_fieldWith hG p J hJ, response_pairing hG]

theorem response_exchange {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (k eps : σ → K) (w : List ℕ) :
    dot G k (response G p J eps w) = -dot G eps (response G p J k w) := by
  simp only [response, dot_neg_right]
  exact congrArg Neg.neg (fieldWith_pairing_skew hG p J w k eps)

def contractedDiv (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (n : σ → K) (w : List ℕ) : K :=
  dot G (mom p w) (response G p J n w) -
    sum2 w (fun x y => dot G (J x) (response G p J n y) -
      dot G (J y) (response G p J n x))

theorem contractedDiv_eq {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (n : σ → K) (w : List ℕ) :
    contractedDiv G p J n w = dot G n (divergenceWith G p J w) := by
  simp only [contractedDiv, response_pairing hG, divergenceWith,
    dot_add_right, dot_sum2_right, dot_sub_right, sum2_sub]
  ring

theorem actual_contractedDiv_proper {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) {v : List ℕ}
    (hv : v <:+: rotateWord (W ++ [b]) r) (hne : v ≠ [])
    (hvlen : v.length ≤ W.length) (n : σ → K) :
    contractedDiv G p (current G p e) n v = 0 := by
  rw [contractedDiv_eq h.1, actual_hard_block_eom h hr hv hne hvlen, dot_zero_right]

end YMEYM.ActualYMContractions20261003

