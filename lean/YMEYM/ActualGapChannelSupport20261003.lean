import YMEYM.ActualGapWordSets20261003
import YMEYM.SepwordParentSeparation283

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-interior-gap-domain-20261003/ActualGapChannelSupport20261003.lean`.
Original SHA-256 `4ed5f57ad3ba0b85d42e80c8db41b4f8fdbe626af59a5a11985275cd87eb3428`. -/

set_option autoImplicit false

namespace YMEYM.ActualGapChannelSupport20261003

open YMEYM.ActualSplitMomWord20261003 YMEYM.ActualGapWordSets20261003 YMEYM.SepwordGapDictionary283 YMEYM.SepwordHalfParentDomain283 YMEYM.SepwordParentSeparation283 YMEYM.CyclicInfixExact20261003

noncomputable section

theorem hardRange_hardSet (h : ℕ) : wordHardSet h (List.range' 1 h) = Finset.univ := by
  ext i
  simp only [mem_wordHardSet, mem_range'_iff, Finset.mem_univ, iff_true]
  have := i.isLt
  omega

theorem gap_hard_channel_bounds {h p q : ℕ} {left : Bool} {u : List ℕ}
    (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ h)
    (hu : CyclicInfix u (gapWord h left p q)) (hu2 : 2 ≤ u.length) (hul : u.length ≤ h) :
    (parentCount h u = 0 → 2 ≤ (wordHardSet h u).card ∧ (wordHardSet h u).card < h) ∧
    (parentCount h u = 2 → 2 ≤ (wordHardSet h u)ᶜ.card ∧ (wordHardSet h u)ᶜ.card < h) := by
  have hw := gapWord_nodup h p q left hp hpq hq
  have hn := hu.nodup hw
  have hl := gap_cyclic_labels hpq.le hq hu
  have hlen := word_length_eq_card_add_parents h u hn hl
  have hWlen := gapWord_length h p q left hpq.le hq
  have hnot := parents_not_cyclicBlock h p q left hp hpq hq
  constructor
  · intro hc
    have hh : 2 ≤ (wordHardSet h u).card ∧ (wordHardSet h u).card ≤ h := by omega
    refine ⟨hh.1, ?_⟩
    by_contra hlt
    have hcard : (wordHardSet h u).card = h := by omega
    have hs : wordHardSet h u = Finset.univ := by
      apply (Finset.card_eq_iff_eq_univ _).mp
      simpa using hcard
    have ha := (parentCount_zero_iff h u).mp hc
    have hm := word_mem_ext h u (List.range' 1 h) hl
      (hard_range_labels h 1 h (by omega) (by omega)) (hs.trans (hardRange_hardSet h).symm)
      (by simp only [ha.1, false_iff, mem_range'_iff]; omega)
      (by simp only [ha.2, false_iff, mem_range'_iff]; omega)
    have ht : ∀ n ∈ gapWord h left p q, (!(parentTag h n)) = true ↔ n ∈ u := by
      intro n hnn
      have hnl := gapWord_labels h p q left hpq.le hq n hnn
      rw [hm n, mem_range'_iff]
      by_cases hp' : n = h + 1 ∨ n = h + 2
      all_goals (simp [parentTag, hp']; omega)
    have hb := cyclicBlock_of_mem_tags (fun n => !(parentTag h n)) hu hw
      (by omega) (by omega) ht
    apply hnot
    simpa using CyclicInfixExact20261003.CyclicBlock.negate hb
  · intro hc
    have hcomp : (wordHardSet h u)ᶜ.card = h - (wordHardSet h u).card := by
      rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨by omega, ?_⟩
    by_contra hlt
    have hcard : (wordHardSet h u).card = 0 := by omega
    have hs : wordHardSet h u = ∅ := Finset.card_eq_zero.mp hcard
    have ha := (parentCount_two_iff h u hn).mp hc
    have ht : ∀ n ∈ gapWord h left p q, parentTag h n = true ↔ n ∈ u := by
      intro n _
      simp only [parentTag, decide_eq_true_eq]
      constructor
      · intro hn'
        rcases hn' with rfl | rfl
        · exact ha.1
        · exact ha.2
      · intro hn'
        have hnl := hl n hn'
        by_contra hnp
        have nh : n ≤ h := by omega
        let i : Fin h := ⟨n-1, by omega⟩
        have hi : i.val + 1 = n := by dsimp [i]; omega
        have him : i ∈ wordHardSet h u := by simpa only [mem_wordHardSet, hi] using hn'
        simp [hs] at him
    exact hnot (cyclicBlock_of_mem_tags (parentTag h) hu hw (by omega) (by omega) ht)

theorem gap_half_channel_bounds {h p q : ℕ} {left : Bool} {u : List ℕ}
    (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ h)
    (hu : CyclicInfix u (gapWord h left p q)) (hu2 : 2 ≤ u.length) (hul : u.length ≤ h)
    (hc : parentCount h u = 1) :
    0 < (wordHardSet h u).card ∧ (wordHardSet h u).card < h := by
  have hn := hu.nodup (gapWord_nodup h p q left hp hpq hq)
  have hl := gap_cyclic_labels hpq.le hq hu
  have hh := word_length_eq_card_add_parents h u hn hl
  omega

end

end YMEYM.ActualGapChannelSupport20261003

