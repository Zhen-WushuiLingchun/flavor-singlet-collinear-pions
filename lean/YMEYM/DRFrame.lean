import YMEYM.TensorGenerators275

/-! Doubled vector frame with the physical, copy, and anchor components. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace YMEYM.DRFrame

open Matrix YMEYM.TensorGenerators275

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

abbrev DRIndex (σ : Type*) := Sum σ (Sum σ Unit)

def drMetric (g : Matrix σ σ K) : Matrix (DRIndex σ) (DRIndex σ) K := fun i j =>
  match i,j with
  | .inl a, .inl b => g a b
  | .inr (.inl a), .inr (.inl b) => -g a b
  | .inr (.inr _), .inr (.inr _) => 1
  | _,_ => 0

def phys (v : σ → K) : DRIndex σ → K
  | .inl i => v i
  | _ => 0

def copy (v : σ → K) : DRIndex σ → K
  | .inr (.inl i) => v i
  | _ => 0

def anchor : DRIndex σ → K
  | .inr (.inr _) => 1
  | _ => 0

theorem dot_dr (g : Matrix σ σ K) (a b : DRIndex σ → K) :
    dot (drMetric g) a b =
      dot g (fun i => a (.inl i)) (fun i => b (.inl i)) -
      dot g (fun i => a (.inr (.inl i))) (fun i => b (.inr (.inl i))) +
      a (.inr (.inr ())) * b (.inr (.inr ())) := by
  simp [dot, drMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.mul_sum, Finset.sum_mul]
  ring

end YMEYM.DRFrame
