import YMEYM.BGSecondWordVertices20261008

/-! Exact grouping of the original ordered second-word deconcatenation sums.
Only zero terms are removed; signs, occurrences and multiplicities are literal. -/
noncomputable section
namespace YMEYM.BGSecondWordGrouping20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorVertexCut20261008 BGSecondWordVertices20261008
variable {K : Type*} [Field K]

theorem sum_eq_selectedSum_of_zero_off {α M : Type*} [AddCommMonoid M]
    (P : α → Prop) (l : List α) (f : α → M)
    (hz : ∀ a ∈ l, ¬ P a → f a = 0) :
    (l.map f).sum = selectedSum P l f := by
  classical
  unfold selectedSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  by_cases hp : P a
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, hz a ha hp]

theorem selectedSum_congr_on {α M : Type*} [AddCommMonoid M]
    (P : α → Prop) (l : List α) (f g : α → M)
    (he : ∀ a ∈ l, P a → f a = g a) :
    selectedSum P l f = selectedSum P l g := by
  classical
  unfold selectedSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  by_cases hp : P a
  · simp only [ite_eq_left hp, he a ha hp]
  · simp only [ite_eq_right hp]

/-- Original binary second-word sum grouped by its complete J child. -/
theorem quad_second_word_grouping
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hcut : hasCut2 I a) :
    ((decomp2 (U ++ J ++ V)).map (quadTerm (phi s) a)).sum =
      selectedSum (hasCut2 J) (decomp2 (U ++ J ++ V)) (quadTerm (phi s) a) := by
  apply sum_eq_selectedSum_of_zero_off
  intro b hb hsplit
  exact quadTerm_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit

/-- Original cubic grouping retains its complete signed kdot expression. -/
theorem cubic_second_word_grouping
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hcut : hasCut3 I a) (t : ℕ → ℕ → K) :
    ((decomp3 (U ++ J ++ V)).map (actualVertex3 t (phi s) a)).sum =
      selectedSum (hasCut3 J) (decomp3 (U ++ J ++ V)) (actualVertex3 t (phi s) a) := by
  apply sum_eq_selectedSum_of_zero_off
  intro b hb hsplit
  exact actualVertex3_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit t

/-- Original quartic grouping retains all sixteen signed monomials. -/
theorem quartic_second_word_grouping
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hcut : hasCut4 I a) :
    ((decomp4 (U ++ J ++ V)).map (actualVertex4 (phi s) a)).sum =
      selectedSum (hasCut4 J) (decomp4 (U ++ J ++ V)) (actualVertex4 (phi s) a) := by
  apply sum_eq_selectedSum_of_zero_off
  intro b hb hsplit
  exact actualVertex4_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit

/-- The frozen actual marked source retains precisely the original second
partitions with a complete J child. No factorized residue is supplied. -/
theorem markedNumer_second_word_grouping
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I) :
    markedNumer s (phi s) I (X ++ I ++ Z) (U ++ J ++ V) =
      selectedSum (hasCut2 I) (decomp2 (X ++ I ++ Z)) (fun a =>
        selectedSum (hasCut2 J) (decomp2 (U ++ J ++ V)) (quadTerm (phi s) a)) +
      selectedSum (hasCut3 I) (decomp3 (X ++ I ++ Z)) (fun a =>
        selectedSum (hasCut3 J) (decomp3 (U ++ J ++ V)) (actualVertex3 s (phi s) a)) +
      selectedSum (hasCut4 I) (decomp4 (X ++ I ++ Z)) (fun a =>
        selectedSum (hasCut4 J) (decomp4 (U ++ J ++ V)) (actualVertex4 (phi s) a)) := by
  unfold markedNumer
  have h₂ := selectedSum_congr_on (hasCut2 I) (decomp2 (X ++ I ++ Z))
    (fun a => ((decomp2 (U ++ J ++ V)).map (quadTerm (phi s) a)).sum)
    (fun a => selectedSum (hasCut2 J) (decomp2 (U ++ J ++ V)) (quadTerm (phi s) a))
    (fun a ha hcut => quad_second_word_grouping s X I Z U J V hA hJI a ha hcut)
  have h₃ := selectedSum_congr_on (hasCut3 I) (decomp3 (X ++ I ++ Z))
    (fun a => ((decomp3 (U ++ J ++ V)).map (actualVertex3 s (phi s) a)).sum)
    (fun a => selectedSum (hasCut3 J) (decomp3 (U ++ J ++ V)) (actualVertex3 s (phi s) a))
    (fun a ha hcut => cubic_second_word_grouping s X I Z U J V hA hJI a ha hcut s)
  have h₄ := selectedSum_congr_on (hasCut4 I) (decomp4 (X ++ I ++ Z))
    (fun a => ((decomp4 (U ++ J ++ V)).map (actualVertex4 (phi s) a)).sum)
    (fun a => selectedSum (hasCut4 J) (decomp4 (U ++ J ++ V)) (actualVertex4 (phi s) a))
    (fun a ha hcut => quartic_second_word_grouping s X I Z U J V hA hJI a ha hcut)
  rw [h₂,h₃,h₄]

end YMEYM.BGSecondWordGrouping20261008
