import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMT8Dictionary20261003.lean`.
Original SHA-256 `2281a2e0acba305d2f78c7b6ef7a39bf64b64c1d51e78fd5e731dd451376452d`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMT8Dictionary20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMCovariant20261003 ActualYMContractions20261003

variable {K σ : Type*} [Field K] [Fintype σ]

def metricSkew (G F : Matrix σ σ K) : Prop :=
  ∀ u v : σ → K, dot G u (F *ᵥ v) = -dot G v (F *ᵥ u)

def B (F : Matrix σ σ K) (k : σ → K) : σ → K := -(F *ᵥ k)

def tripleBE (G F1 F2 F3 : Matrix σ σ K) (k eps : σ → K) : K :=
  dot G (B F1 k) (F2 *ᵥ B F3 eps)

theorem rankOne_trace (u v : σ → K) (M : Matrix σ σ K) :
    trace (vecMulVec u v * M) = v ⬝ᵥ (M *ᵥ u) := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

theorem wedge_trace (G M : Matrix σ σ K) (k eps : σ → K) :
    trace (wedge k eps * G * M) =
      dot G eps (M *ᵥ k) - dot G k (M *ᵥ eps) := by
  rw [mul_assoc, wedge, Matrix.sub_mul, trace_sub, rankOne_trace, rankOne_trace]
  simp only [← Matrix.mulVec_mulVec, dot]

theorem trace_single {G F : Matrix σ σ K} (hF : metricSkew G F) (k eps : σ → K) :
    trace (wedge k eps * G * F) = -2 * dot G eps (B F k) := by
  rw [wedge_trace, hF k eps]
  simp only [B, dot_neg_right]
  ring

theorem trace_three {G F1 F2 F3 : Matrix σ σ K} (hG : G.IsSymm)
    (hF1 : metricSkew G F1) (hF2 : metricSkew G F2) (k eps : σ → K) :
    trace (wedge k eps * G * F1 * F2 * F3) =
      tripleBE G F3 F2 F1 k eps + tripleBE G F1 F2 F3 k eps := by
  rw [mul_assoc (wedge k eps * G) F1 F2, mul_assoc (wedge k eps * G) (F1 * F2) F3,
    wedge_trace]
  simp only [← Matrix.mulVec_mulVec]
  rw [hF1 eps (F2 *ᵥ (F3 *ᵥ k)), hF1 k (F2 *ᵥ (F3 *ᵥ eps)),
    dot_comm hG (F2 *ᵥ (F3 *ᵥ k)) (F1 *ᵥ eps),
    hF2 (F1 *ᵥ eps) (F3 *ᵥ k),
    dot_comm hG (F2 *ᵥ (F3 *ᵥ eps)) (F1 *ᵥ k)]
  simp only [tripleBE, B, Matrix.mulVec_neg, dot_neg_left, dot_neg_right]
  ring

theorem t8_dictionary {G F1 F2 F3 : Matrix σ σ K} (hG : G.IsSymm)
    (hF1 : metricSkew G F1) (hF2 : metricSkew G F2) (hF3 : metricSkew G F3)
    (k eps : σ → K) :
    t8 (wedge k eps * G) F1 F2 F3 =
      8 * (tripleBE G F1 F2 F3 k eps + tripleBE G F1 F3 F2 k eps +
        tripleBE G F2 F1 F3 k eps + tripleBE G F2 F3 F1 k eps +
        tripleBE G F3 F1 F2 k eps + tripleBE G F3 F2 F1 k eps) +
      4 * (dot G eps (B F1 k) * trace (F2 * F3) +
        dot G eps (B F2 k) * trace (F1 * F3) +
        dot G eps (B F3 k) * trace (F1 * F2)) := by
  rw [t8, trace_add, trace_add,
    trace_three hG hF1 hF2, trace_three hG hF2 hF1,
    trace_three hG hF2 hF3,
    trace_single hF1, trace_single hF2, trace_single hF3]
  ring

theorem fieldWith_metricSkew {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (w : List ℕ) :
    metricSkew G (fieldWith G p J w) := fieldWith_pairing_skew hG p J w

theorem actual_t8_dictionary {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (u v w : List ℕ) :
    t8 (field G p e [a]) (field G p e u) (field G p e v) (field G p e w) =
      8 * (tripleBE G (field G p e u) (field G p e v) (field G p e w) (p a) (e a) +
        tripleBE G (field G p e u) (field G p e w) (field G p e v) (p a) (e a) +
        tripleBE G (field G p e v) (field G p e u) (field G p e w) (p a) (e a) +
        tripleBE G (field G p e v) (field G p e w) (field G p e u) (p a) (e a) +
        tripleBE G (field G p e w) (field G p e u) (field G p e v) (p a) (e a) +
        tripleBE G (field G p e w) (field G p e v) (field G p e u) (p a) (e a)) +
      4 * (dot G (e a) (B (field G p e u) (p a)) * trace (field G p e v * field G p e w) +
        dot G (e a) (B (field G p e v) (p a)) * trace (field G p e u * field G p e w) +
        dot G (e a) (B (field G p e w) (p a)) * trace (field G p e u * field G p e v)) := by
  rw [field_singleton]
  apply t8_dictionary hG
  · simpa only [← fieldWith_actual] using fieldWith_metricSkew hG p (current G p e) u
  · simpa only [← fieldWith_actual] using fieldWith_metricSkew hG p (current G p e) v
  · simpa only [← fieldWith_actual] using fieldWith_metricSkew hG p (current G p e) w

end YMEYM.ActualYMT8Dictionary20261003

