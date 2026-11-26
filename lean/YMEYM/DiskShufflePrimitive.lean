import YMEYM.CayleyShuffleSplits
import YMEYM.DiskPeriodBG

/-! Shuffle-primitive word functions and the leading BG commutator.
This module proves identities of the actual ordered-word recursion; no disk
factorization, period polynomiality, or amplitude identity is assumed. -/

namespace YMEYM.DiskShufflePrimitive

open YMEYM.CayleyRowIdentity YMEYM.CayleyShuffleSplits YMEYM.DiskKernelRows

variable {α K : Type*} [CommRing K]

def shuffleSum (f : List α → K) (u v : List α) : K :=
  ((shuffles u v).map f).sum

def Primitive (f : List α → K) : Prop :=
  f [] = 0 ∧ ∀ u v, u ≠ [] → v ≠ [] → shuffleSum f u v = 0

def convolution (f g : List α → K) (w : List α) : K :=
  cutSum (fun a b => f a * g b) w

theorem primitive_shuffle (f : List α → K) (hf : Primitive f) (u v : List α) :
    shuffleSum f u v = (if u = [] then f v else 0) +
      (if v = [] then f u else 0) := by
  classical
  by_cases hu : u = []
  · subst u
    simp [shuffleSum, hf.1]
  · by_cases hv : v = []
    · subst v; simp [shuffleSum, hu]
    · simp [hu, hv, hf.2 u v hu hv]

theorem shPair_mul (f g : List α → K) (u₁ u₂ v₁ v₂ : List α) :
    shPair (fun a b => f a * g b) u₁ u₂ v₁ v₂ =
      shuffleSum f u₁ v₁ * shuffleSum g u₂ v₂ := by
  simp [shPair, shuffleSum, List.sum_map_mul_left, List.sum_map_mul_right]

theorem convolution_shuffle (f g : List α → K) (u v : List α) :
    shuffleSum (convolution f g) u v =
      ((cuts u).map fun ac => ((cuts v).map fun bc =>
        shuffleSum f ac.1 bc.1 * shuffleSum g ac.2 bc.2).sum).sum := by
  change lhsSum (fun a b => f a * g b) u v = _
  rw [lhsSum_eq_rhsSum]
  simp only [rhsSum, innerSum, shPair_mul]

theorem convolution_shuffle_primitive (f g : List α → K)
    (hf : Primitive f) (hg : Primitive g) (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) :
    shuffleSum (convolution f g) u v = f v * g u + f u * g v := by
  classical
  rw [convolution_shuffle]
  have term : ∀ ac ∈ cuts u, ∀ bc ∈ cuts v,
      shuffleSum f ac.1 bc.1 * shuffleSum g ac.2 bc.2 =
        (if ac.1 = [] then if bc.2 = [] then f bc.1 * g ac.2 else 0 else 0) +
        (if ac.2 = [] then if bc.1 = [] then f ac.1 * g bc.2 else 0 else 0) := by
    intro ac hac bc hbc
    have ha := mem_cuts.mp hac
    have hb := mem_cuts.mp hbc
    rw [primitive_shuffle f hf, primitive_shuffle g hg]
    split_ifs <;> simp_all
  have rewrite_terms : ((cuts u).map fun ac => ((cuts v).map fun bc =>
      shuffleSum f ac.1 bc.1 * shuffleSum g ac.2 bc.2).sum).sum =
      ((cuts u).map fun ac => ((cuts v).map fun bc =>
        (if ac.1 = [] then if bc.2 = [] then f bc.1 * g ac.2 else 0 else 0) +
        (if ac.2 = [] then if bc.1 = [] then f ac.1 * g bc.2 else 0 else 0)).sum).sum := by
    congr 1
    apply List.map_congr_left
    intro ac hac
    congr 1
    exact List.map_congr_left fun bc hbc => term ac hac bc hbc
  rw [rewrite_terms]
  simp only [sum_map_add]
  have inner : ∀ ac : List α × List α,
      ((cuts v).map fun bc =>
        if ac.1 = [] then if bc.2 = [] then f bc.1 * g ac.2 else 0 else 0).sum =
        (if ac.1 = [] then f v * g ac.2 else 0) := by
    intro ac
    by_cases h : ac.1 = []
    · simp only [h, if_true]
      exact sum_cuts_ite_nil_right v (fun bc => f bc.1 * g ac.2)
    · simp [h]
  have inner' : ∀ ac : List α × List α,
      ((cuts v).map fun bc =>
        if ac.2 = [] then if bc.1 = [] then f ac.1 * g bc.2 else 0 else 0).sum =
        (if ac.2 = [] then f ac.1 * g v else 0) := by
    intro ac
    by_cases h : ac.2 = []
    · simp only [h, if_true]
      exact sum_cuts_ite_nil_left v (fun bc => f ac.1 * g bc.2)
    · simp [h]
  simp only [inner, inner']
  rw [sum_cuts_ite_nil_left, sum_cuts_ite_nil_right]

theorem primitive_commutator (f g : List α → K)
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun w => convolution f g w - convolution g f w) := by
  constructor
  · simp [convolution, cutSum, cuts_nil, hf.1, hg.1]
  · intro u v hu hv
    simp only [shuffleSum, sum_map_sub]
    change shuffleSum (convolution f g) u v - shuffleSum (convolution g f) u v = 0
    rw [convolution_shuffle_primitive f g hf hg u v hu hv,
      convolution_shuffle_primitive g f hg hf u v hu hv]
    ring

end YMEYM.DiskShufflePrimitive
