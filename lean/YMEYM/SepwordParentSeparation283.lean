import YMEYM.SepwordCyclicSupport283
import YMEYM.SepwordGapDictionary283
import YMEYM.SepwordHalfParentDomain283
import YMEYM.SepwordHalfParentSupport283

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-parent-cut-283-20261002/SepwordParentSeparation283.lean`.
Original SHA-256 `8abb746552bdfe41462fe86c19d25190f598af2162892313900d727d4e1b9803`. -/

set_option autoImplicit false

namespace YMEYM.SepwordParentSeparation283

open YMEYM.SepwordCyclicSupport283 YMEYM.SepwordGapDictionary283 YMEYM.SepwordHalfParentDomain283 YMEYM.SepwordHalfParentSupport283

def parentTag (r x : ℕ) : Bool := decide (x = r + 1 ∨ x = r + 2)

theorem parent_tags_hard (r s n : ℕ) (_hs : 1 ≤ s) (hn : s + n ≤ r + 1) :
    (List.range' s n).map (parentTag r) = List.replicate n false := by
  apply map_range'_constant
  intro x hx
  have h := (mem_range'_iff s n x).mp hx
  simp only [parentTag, decide_eq_false_iff_not]
  omega

theorem parent_tags (r p q : ℕ) (side : Bool)
    (hp : 1 ≤ p) (hpq : p < q) (hqr : q ≤ r) :
    (gapWord r side p q).map (parentTag r) =
      List.replicate p false ++ [true] ++ List.replicate (q - p) false ++
      [true] ++ List.replicate (r - q) false := by
  have ha : parentTag r (r + 1) = true := by simp [parentTag]
  have hb : parentTag r (r + 2) = true := by simp [parentTag]
  cases side <;> simp only [gapWord, reduceIte, Bool.false_eq_true,
    List.map_append, List.map_singleton, ha, hb]
  all_goals rw [parent_tags_hard r 1 p (by omega) (by omega),
    parent_tags_hard r (p + 1) (q - p) (by omega) (by omega),
    parent_tags_hard r (q + 1) (r - q) (by omega) (by omega)]

theorem parents_not_cyclicBlock (r p q : ℕ) (side : Bool)
    (hp : 1 ≤ p) (hpq : p < q) (hqr : q ≤ r) :
    ¬ CyclicBlock (parentTag r) (gapWord r side p q) := by
  intro hc
  have hh := hc.changes
  rw [parent_tags r p q side hp hpq hqr] at hh
  have heq : cyclicChanges
      (List.replicate p false ++ [true] ++ List.replicate (q - p) false ++
        [true] ++ List.replicate (r - q) false) =
      cyclicChanges ([true] ++ List.replicate (q - p) false ++
        [true] ++ List.replicate (r - q + p) false) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      cyclicChanges_append_comm]
    simp only [List.append_assoc, List.replicate_append_replicate]
  rw [heq] at hh
  have hfour := cyclicChanges_four_runs 1 (q - p) 1 (r - q + p)
    (by omega) (by omega) (by omega) (by omega)
  change cyclicChanges ([true] ++ List.replicate (q - p) false ++
    [true] ++ List.replicate (r - q + p) false) = 4 at hfour
  omega

end YMEYM.SepwordParentSeparation283

