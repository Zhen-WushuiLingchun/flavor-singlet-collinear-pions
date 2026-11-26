import YMEYM.CyclicPositiveMarks103
import YMEYM.CyclicCauchyData094

/-! Literal nonempty consecutive Cauchy coefficients and the positive-mark
quartic weight. All sums preserve positions even for repeated letter values. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.CyclicGradient103
noncomputable section
open CayleyTrees ChiralAction CyclicCauchyData094

variable {α K : Type*} [CommSemiring K]

def cutWords (r : ℕ) (w : List α) : List (List (List α)) :=
  (splits w).filter fun q => q.length = r

theorem mem_cutWords_iff {r : ℕ} {w : List α} {q : List (List α)} :
    q ∈ cutWords r w ↔
      q.flatten = w ∧ (∀ b ∈ q, b ≠ []) ∧ q.length = r := by
  simp only [cutWords, List.mem_filter, mem_splits_iff, decide_eq_true_eq]
  tauto

theorem nodup_cutWords (r : ℕ) (w : List α) : (cutWords r w).Nodup :=
  (nodup_splits w).filter _

/-- The actual `r`-fold nonempty consecutive Cauchy coefficient. -/
def cauchyCoeff (r : ℕ) (L : List α → K) (w : List α) : K :=
  ((cutWords r w).map fun q => (q.map L).prod).sum

theorem cutWords_four_eq_094 (w : List α) :
    cutWords 4 w = CyclicCauchyData094.fourWords w := rfl

theorem cauchyCoeff_four_eq_094 (L : List α → K) (w : List α) :
    cauchyCoeff 4 L w =
      ((CyclicCauchyData094.fourWords w).map fun q => (q.map L).prod).sum := rfl

def cyclicCoeff (r : ℕ) (L : List α → K) (w : List α) : K :=
  ((List.range w.length).map fun j => cauchyCoeff r L (w.rotate j)).sum

/-- Literal two cuts of `S=P++V++Q`; `V` is expanded into three positive
consecutive Cauchy factors by `cauchyCoeff 3`. -/
def anchorGradient (L : List α → K) (a : α) (S : List α) : K :=
  ((List.range (S.length + 1)).map fun p =>
    ((List.range (S.length - p + 1)).map fun q =>
      L (S.drop (S.length - q) ++ [a] ++ S.take p) *
        cauchyCoeff 3 L ((S.drop p).take (S.length - p - q))).sum).sum

variable (H : List α) [NeZero H.length]

def markSegment (i j : Fin H.length) : List α :=
  (H.rotate i.val).take (gap H.length i j)

def markedWeight (L : List α → K) (p : Tup H.length) : K :=
  L (markSegment H p.1 p.2.1) *
    L (markSegment H p.2.1 p.2.2.1) *
      L (markSegment H p.2.2.1 p.2.2.2) *
        L (markSegment H p.2.2.2 p.1)

theorem markedWeight_rotate (L : List α → K) (p : Tup H.length) :
    markedWeight H L (rot H.length p) = markedWeight H L p := by
  simp only [markedWeight, rot]
  ring

theorem markedWeight_fourfold (L : List α → K) :
    ∑ p ∈ positiveMarks H.length, markedWeight H L p =
      4 * ∑ p ∈ sortedMarks H.length, markedWeight H L p :=
  sum_positiveMarks_eq_four_sorted H.length (markedWeight H L)
    (markedWeight_rotate H L)

end
end YMEYM.CyclicGradient103
