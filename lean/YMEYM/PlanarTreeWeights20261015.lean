import YMEYM.PlanarTreeEnumeration20261015

/-! Feynman weights on independent inductive trees and exact finite Cartesian
factorization. The source, current, and BG recurrence are not used as definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical

namespace YMEYM.PlanarTreeWeights20261015
noncomputable section
open YMEYM.ArcOddSplits20261015
open YMEYM.PlanarTreeCore20261015
open YMEYM.PlanarTreeEnumeration20261015
variable {A α : Type*} [CommRing A]

mutual
def treeWeight (V : List (List α) → A) (P : List α → A) : PlanarTree α → A
  | .leaf _ => 1
  | .node f => P (forestWord f)*V (childWords f)*forestWeight V P f
def forestWeight (V : List (List α) → A) (P : List α → A) : PlanarForest α → A
  | .nil => 1
  | .cons t f => treeWeight V P t*forestWeight V P f
end

/-- Remove the root edge propagator before evaluating: no division at the root. -/
def rootWeight (V : List (List α) → A) (P : List α → A) : PlanarTree α → A
  | .leaf _ => 0
  | .node f => V (childWords f)*forestWeight V P f

def treeSumFuel (V : List (List α) → A) (P : List α → A) (fuel : ℕ) (w : List α) : A :=
  ((enumerateTrees fuel w).map (treeWeight V P)).sum
def rootSumFuel (V : List (List α) → A) (P : List α → A) (fuel : ℕ) (w : List α) : A :=
  ((enumerateTrees fuel w).map (rootWeight V P)).sum
def treeSum (V : List (List α) → A) (P : List α → A) (w : List α) : A :=
  ((completeTrees w).map (treeWeight V P)).sum
def rootSum (V : List (List α) → A) (P : List α → A) (w : List α) : A :=
  ((completeTrees w).map (rootWeight V P)).sum

theorem forestChoices_sum (V : List (List α) → A) (P : List α → A)
    (buckets : List (List (PlanarTree α))) :
    ((forestChoices buckets).map (forestWeight V P)).sum =
      (buckets.map (fun ts => (ts.map (treeWeight V P)).sum)).prod := by
  induction buckets with
  | nil => simp [forestChoices,forestWeight]
  | cons ts rest ih =>
    rw [forestChoices,sum_map_flatMap]
    have he : ∀ t : PlanarTree α,
        (((forestChoices rest).map (PlanarForest.cons t)).map (forestWeight V P)).sum =
          treeWeight V P t*((forestChoices rest).map (forestWeight V P)).sum := by
      intro t
      simp only [List.map_map,Function.comp_def,forestWeight]
      exact List.sum_map_mul_left _ _ _
    simp_rw [he]
    rw [List.sum_map_mul_right,ih]
    rfl

theorem nodeBucket_sum (V : List (List α) → A) (P : List α → A)
    (n : ℕ) (w : List α) (p : List (List α)) (hp : p ∈ oddSplits w) :
    (((forestChoices (p.map (enumerateTrees n))).map PlanarTree.node).map
      (treeWeight V P)).sum =
      P w*V p*(p.map (treeSumFuel V P n)).prod := by
  have he : ∀ f ∈ forestChoices (p.map (enumerateTrees n)),
      treeWeight V P (.node f) = P w*V p*forestWeight V P f := by
    intro f hf
    have hw := forestChoices_words (enumerateTrees n) p
      (fun b _ t ht => (enumerateTrees_sound n b t ht).2.1) f hf
    have hfword : forestWord f=w := by
      rw [← forestWord_flatten,hw,(mem_oddSplits_iff_forward hp).1]
    simp only [treeWeight,hfword,hw]
  rw [List.map_map]
  change ((forestChoices (p.map (enumerateTrees n))).map
    (fun f => treeWeight V P (.node f))).sum = _
  rw [List.map_congr_left he,List.sum_map_mul_left,forestChoices_sum]
  simp only [List.map_map,Function.comp_def]
  rfl

theorem rootBucket_sum (V : List (List α) → A) (P : List α → A)
    (n : ℕ) (p : List (List α)) :
    (((forestChoices (p.map (enumerateTrees n))).map PlanarTree.node).map
      (rootWeight V P)).sum = V p*(p.map (treeSumFuel V P n)).prod := by
  have he : ∀ f ∈ forestChoices (p.map (enumerateTrees n)),
      rootWeight V P (.node f)=V p*forestWeight V P f := by
    intro f hf
    have hw := forestChoices_words (enumerateTrees n) p
      (fun b _ t ht => (enumerateTrees_sound n b t ht).2.1) f hf
    simp only [rootWeight,hw]
  rw [List.map_map]
  change ((forestChoices (p.map (enumerateTrees n))).map
    (fun f => rootWeight V P (.node f))).sum = _
  rw [List.map_congr_left he,List.sum_map_mul_left,forestChoices_sum]
  simp only [List.map_map,Function.comp_def]
  rfl

theorem treeSumFuel_zero (V : List (List α) → A) (P : List α → A) (w : List α) :
    treeSumFuel V P 0 w=0 := by simp [treeSumFuel,enumerateTrees]

theorem treeSumFuel_succ (V : List (List α) → A) (P : List α → A) (n : ℕ) (w : List α) :
    treeSumFuel V P (n+1) w = if w.length=1 then 1 else P w*
      ((oddSplits w).map (fun p => V p*(p.map (treeSumFuel V P n)).prod)).sum := by
  unfold treeSumFuel
  rw [enumerateTrees]
  split_ifs with hw
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
    simp [treeWeight]
  · rw [sum_map_flatMap,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [nodeBucket_sum V P n w p hp]
    simp only [mul_assoc]
    rfl

theorem rootSumFuel_succ (V : List (List α) → A) (P : List α → A) (n : ℕ) (w : List α) :
    rootSumFuel V P (n+1) w =
      ((oddSplits w).map (fun p => V p*(p.map (treeSumFuel V P n)).prod)).sum := by
  unfold rootSumFuel
  rw [enumerateTrees]
  split_ifs with hw
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
    simp [rootWeight,oddSplits,splits]
  · rw [sum_map_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact rootBucket_sum V P n p

section Naturality
variable {B : Type*} [CommRing B]
mutual
theorem treeWeight_map (f : A →+* B) (V : List (List α) → A) (P : List α → A) :
    ∀ t : PlanarTree α, f (treeWeight V P t)=
      treeWeight (fun p => f (V p)) (fun w => f (P w)) t
  | .leaf a => by simp [treeWeight]
  | .node ts => by simp only [treeWeight,map_mul,forestWeight_map f V P ts]
theorem forestWeight_map (f : A →+* B) (V : List (List α) → A) (P : List α → A) :
    ∀ ts : PlanarForest α, f (forestWeight V P ts)=
      forestWeight (fun p => f (V p)) (fun w => f (P w)) ts
  | .nil => by simp [forestWeight]
  | .cons t ts => by simp only [forestWeight,map_mul,treeWeight_map f V P t,forestWeight_map f V P ts]
end
end Naturality

end
end YMEYM.PlanarTreeWeights20261015
