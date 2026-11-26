import YMEYM.CayleyTrees

/-! # The actual Cayley root graph responsible for the pion/collinear overlap.

For `(x, r, c P, (1-c) P)`, the partition `[[x],r,[c P]]` cancels
its propagator *before* specialization and equals `c * numer r`.
The statement is arbitrary-length and uses the literal recursive current.
It does not assert that the sum of the remaining graphs has a soft zero.
-/
set_option autoImplicit false
namespace YMEYM.CayleySoftOverlap
noncomputable section
open CayleyTrees
open scoped BigOperators Classical
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def rootPartition (x a : V) (r : List V) : List (List V) := [[x],r,[a]]

def graphTerm (B : LinearMap.BilinForm K V) (p : List (List V)) : K :=
  vertex B p * (p.map (curr B)).prod

theorem rootPartition_mem (x a : V) (r : List V) (ho : r.length % 2 = 1) :
    rootPartition x a r ∈ oddSplits (x :: (r ++ [a])) := by
  have hr : r ≠ [] := by intro h; simp [h] at ho
  apply mem_oddSplits_iff.mpr
  simp [rootPartition, hr, ho]

theorem graphTerm_root (B : LinearMap.BilinForm K V) (x a : V) (r : List V) :
    graphTerm B (rootPartition x a r) = -B (x+a) (x+a) * curr B r := by
  simp [graphTerm, rootPartition, vertex, oddSum, alt, curr_singleton]

theorem overlap_prop (B : LinearMap.BilinForm K V) (x P : V) (r : List V)
    (hs : ∀ u v, B u v = B v u) (hx : B x x = 0) (hP : B P P = 0)
    (hc : x+r.sum+P=0) : prop B r = 2 * B x P := by
  have hr : r.sum = -(x+P) := by
    apply eq_neg_of_add_eq_zero_left
    calc r.sum + (x+P) = x+r.sum+P := by abel
         _ = 0 := hc
  simp only [prop, total, hr, map_neg, LinearMap.neg_apply, neg_neg,
    map_add, LinearMap.add_apply, hx, hP, hs P x]
  ring

/-- Exact cancellation on the punctured domain. No current is evaluated at a
zero denominator and no regularity of the lower numerator is assumed. -/
theorem graphTerm_root_split (B : LinearMap.BilinForm K V) (x P : V)
    (r : List V) (c : K) (hlen : r.length ≠ 1)
    (hs : ∀ u v, B u v = B v u) (hx : B x x = 0) (hP : B P P = 0)
    (hc : x+r.sum+P=0) (hne : B x P ≠ 0) :
    graphTerm B (rootPartition x (c • P) r) = c * numer B r := by
  rw [graphTerm_root, curr_of_length_ne_one B hlen,
    overlap_prop B x P r hs hx hP hc]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hx, hP, hs P x]
  field_simp [hne]
  <;> ring

/-- Sum of all actual root graphs except the unique overlap partition. -/
def rootRemainder (B : LinearMap.BilinForm K V) (x a : V) (r : List V) : K :=
  ∑ p ∈ (oddSplits (x :: (r ++ [a]))).toFinset.erase (rootPartition x a r), graphTerm B p

theorem numer_decompose (B : LinearMap.BilinForm K V) (x a : V)
    (r : List V) (ho : r.length % 2 = 1) :
    numer B (x :: (r ++ [a])) =
      graphTerm B (rootPartition x a r) + rootRemainder B x a r := by
  classical
  rw [numer_eq]
  change ((oddSplits (x :: (r ++ [a]))).map (graphTerm B)).sum = _
  rw [← List.sum_toFinset (graphTerm B) (nodup_oddSplits _)]
  exact (Finset.add_sum_erase _ (graphTerm B)
    (List.mem_toFinset.mpr (rootPartition_mem x a r ho))).symm

/-- An arbitrary-length decomposition of the actual amputated Cayley numerator.
At equal splitting the coefficient of the lower numerator is exactly one half. -/
theorem numer_split_overlap (B : LinearMap.BilinForm K V) (x P : V)
    (r : List V) (c : K) (h3 : 3 ≤ r.length) (ho : r.length % 2 = 1)
    (hs : ∀ u v, B u v = B v u) (hx : B x x = 0) (hP : B P P = 0)
    (hc : x+r.sum+P=0) (hne : B x P ≠ 0) :
    numer B (x :: (r ++ [c • P])) =
      c * numer B r + rootRemainder B x (c • P) r := by
  rw [numer_decompose B x (c • P) r ho,
    graphTerm_root_split B x P r c (by omega) hs hx hP hc hne]

end
end YMEYM.CayleySoftOverlap

