import YMEYM.SepwordGapDictionary283

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-parent-cut-283-20261002/SepwordHalfParentDomain283.lean`.
Original SHA-256 `96c7cf31a9b418bc96702899a8b18cf1b2d457890c09d56c1746056cafba3e41`. -/

set_option autoImplicit false

namespace YMEYM.SepwordHalfParentDomain283

open YMEYM.SepwordGapDictionary283

theorem gapWord_length (r p q : ℕ) (side : Bool) (hpq : p ≤ q) (hqr : q ≤ r) :
    (gapWord r side p q).length = r + 2 := by
  simp only [gapWord, List.length_append, List.length_range', List.length_singleton]
  omega

theorem gapWord_nodup (r p q : ℕ) (side : Bool)
    (_hp : 1 ≤ p) (hpq : p < q) (hqr : q ≤ r) :
    (gapWord r side p q).Nodup := by
  have h1 : (List.range' 1 p).Nodup := List.nodup_range'
  have h2 : (List.range' (p + 1) (q - p)).Nodup := List.nodup_range'
  have h3 : (List.range' (q + 1) (r - q)).Nodup := List.nodup_range'
  cases side <;> simp only [gapWord, reduceIte, Bool.false_eq_true,
    List.nodup_append, h1, h2, h3, List.nodup_singleton, true_and]
  all_goals repeat' apply And.intro
  all_goals
    repeat' intro
    simp_all
  all_goals omega

end YMEYM.SepwordHalfParentDomain283

