import YMEYM.CayleyRowBCJ152
import YMEYM.DiskWeightedInsertion
import YMEYM.TensorGenerators275
import YMEYM.CayleyRowIdentity
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskPeriodBG
import YMEYM.DiskShufflePrimitive
import YMEYM.DiskWordConvolution

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/root-vector-insertion-20261002/RootVectorInsertion20261002.lean`.
Original SHA-256 `c814431fb56589081786f595616cd9c7b78469696fa76b56d886a288c87a42e8`. -/

set_option autoImplicit false

namespace YMEYM.RootVectorInsertion20261002

open TensorGenerators275 DiskShufflePrimitive DiskWordConvolution
open DiskWeightedInsertion DiskKernelRows CayleyRowIdentity
open CayleyShuffleSplits

variable {K σ : Type*} [Field K] [Fintype σ]

theorem splits2_eq_decomp2 : ∀ w : List ℕ,
    splits2 w = DiskPeriodBG.decomp2 w
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    rw [DiskPeriodBG.decomp2, ← splits2_eq_decomp2 (b :: w)]
    simp only [splits2, List.length_cons, Nat.add_sub_cancel,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero]

def momentumComponent (p : ℕ → σ → K) (μ : σ) (f : List ℕ → K)
    (w : List ℕ) : K := mom p w μ * f w

theorem dot_components (G : Matrix σ σ K) (a b : σ → K) :
    dot G a b = ∑ i, ∑ j, G i j * a i * b j := by
  simp only [dot, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem list_sum_finset_sum {α ι : Type*} (l : List α) (S : Finset ι)
    (f : α → ι → K) :
    (l.map fun a => ∑ i ∈ S, f a i).sum = ∑ i ∈ S, (l.map fun a => f a i).sum := by
  classical
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_apply {ι V : Type*} [AddCommMonoid V] (l : List (ι → V)) (i : ι) :
    l.sum i = (l.map fun f => f i).sum := by
  induction l with
  | nil => rfl
  | cons f l ih => simp only [List.sum_cons, Pi.add_apply, ih, List.map_cons]

omit [Fintype σ] in
theorem list_sum_matrix_apply (l : List (Matrix σ σ K)) (μ ν : σ) :
    l.sum μ ν = (l.map fun M => M μ ν).sum := by
  induction l with
  | nil => rfl
  | cons M l ih => simp only [List.sum_cons, Matrix.add_apply, ih, List.map_cons]

theorem convolution_splits2 (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0)
    (w : List ℕ) : convolution f g w =
      ((splits2 w).map fun ab => f ab.1 * g ab.2).sum := by
  rw [convolution_decomp f g hf hg, splits2_eq_decomp2]

theorem commutator_splits2 (f g : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (w : List ℕ) :
    commutator f g w = ((splits2 w).map fun xy =>
      f xy.1 * g xy.2 - g xy.1 * f xy.2).sum := by
  change convolution f g w - convolution g f w = _
  rw [convolution_splits2 f g hf hg,
    convolution_splits2 g f hg hf, sum_map_sub]

theorem ymAmp_append_root (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (w : List ℕ) (node : ℕ) :
    ymAmp G p e (w ++ [node]) = dot G (numer G p e w) (e node) := by
  simp [ymAmp]

theorem cuts_eq_positions : ∀ W : List ℕ,
    cuts W = (List.range (W.length + 1)).map fun i => (W.take i, W.drop i)
  | [] => rfl
  | a :: W => by
    simp only [cuts_cons, cuts_eq_positions W, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]

end YMEYM.RootVectorInsertion20261002

