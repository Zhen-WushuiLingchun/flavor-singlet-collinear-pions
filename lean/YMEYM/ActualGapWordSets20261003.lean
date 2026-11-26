import YMEYM.ActualSplitMomWord20261003
import YMEYM.SepwordGapDictionary283
import YMEYM.CyclicInfixExact20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-interior-gap-domain-20261003/ActualGapWordSets20261003.lean`.
Original SHA-256 `b63dbe7c7e21506213ab6214d432e0a95c19a53c0a81621f03d41d0d04b82ea5`. -/

set_option autoImplicit false

namespace YMEYM.ActualGapWordSets20261003

open YMEYM.ActualSplitMomWord20261003 YMEYM.SepwordGapDictionary283 YMEYM.CyclicInfixExact20261003

noncomputable section

def cutHardSet (h L : ℕ) : Finset (Fin h) := wordHardSet h (List.range' 1 L)

theorem mem_cutHardSet (h L : ℕ) (i : Fin h) :
    i ∈ cutHardSet h L ↔ i.val < L := by
  rw [cutHardSet, mem_wordHardSet, mem_range'_iff]
  omega

theorem count_of_nodup (v : List ℕ) (hv : v.Nodup) (n : ℕ) :
    v.count n = if n ∈ v then 1 else 0 := by
  by_cases hn : n ∈ v
  · rw [ite_eq_left hn]
    exact List.nodup_iff_count_eq_one.mp hv n hn
  · rw [ite_eq_right hn]
    exact List.count_eq_zero.mpr hn

theorem parentCount_zero_iff (h : ℕ) (v : List ℕ) :
    parentCount h v = 0 ↔ h + 1 ∉ v ∧ h + 2 ∉ v := by
  simp only [parentCount, Nat.add_eq_zero_iff, List.count_eq_zero]

theorem parentCount_two_iff (h : ℕ) (v : List ℕ) (hv : v.Nodup) :
    parentCount h v = 2 ↔ h + 1 ∈ v ∧ h + 2 ∈ v := by
  rw [parentCount, count_of_nodup v hv, count_of_nodup v hv]
  by_cases ha : h + 1 ∈ v <;> by_cases hb : h + 2 ∈ v <;> simp [ha, hb]

theorem word_length_eq_card_add_parents (h : ℕ) (v : List ℕ)
    (hv : v.Nodup) (hl : WordLabels h v) :
    v.length = (wordHardSet h v).card + parentCount h v := by
  induction v with
  | nil => simp [wordHardSet_nil, parentCount_nil]
  | cons n v ih =>
    have hv' := List.nodup_cons.mp hv
    have hlv : WordLabels h v := fun j hj => hl j (List.mem_cons_of_mem n hj)
    have hln := hl n List.mem_cons_self
    have hh := ih hv'.2 hlv
    by_cases hn : n ≤ h
    · let i : Fin h := ⟨n - 1, by omega⟩
      have hi : n = i.val + 1 := by dsimp [i]; omega
      have hin : i ∉ wordHardSet h v := by simpa only [mem_wordHardSet, ← hi] using hv'.1
      rw [hi, wordHardSet_cons_hard, parentCount_cons_hard, Finset.card_insert_of_notMem hin]
      simp only [List.length_cons]
      omega
    · have hp : n = h + 1 ∨ n = h + 2 := by omega
      rcases hp with rfl | rfl
      · rw [wordHardSet_cons_parent_one, parentCount_cons_parent_one]
        simp only [List.length_cons]
        omega
      · rw [wordHardSet_cons_parent_two, parentCount_cons_parent_two]
        simp only [List.length_cons]
        omega

theorem hard_range_labels (h s n : ℕ) (hs : 1 ≤ s) (hn : s + n ≤ h + 1) :
    WordLabels h (List.range' s n) := by
  intro x hx
  have hh := (mem_range'_iff s n x).mp hx
  omega

theorem hard_range_parentCount (h s n : ℕ) (hn : s + n ≤ h + 1) :
    parentCount h (List.range' s n) = 0 := by
  rw [parentCount_zero_iff]
  constructor <;> intro hx <;> rw [mem_range'_iff] at hx <;> omega

theorem cutHardSet_card (h L : ℕ) (hL : L ≤ h) : (cutHardSet h L).card = L := by
  have hh := word_length_eq_card_add_parents h (List.range' 1 L) List.nodup_range'
    (hard_range_labels h 1 L (by omega) (by omega))
  simpa only [cutHardSet, hard_range_parentCount h 1 L (by omega), Nat.add_zero,
    List.length_range'] using hh.symm

theorem cutHardSet_compl_card (h L : ℕ) (hL : L ≤ h) :
    (cutHardSet h L)ᶜ.card = h - L := by
  rw [Finset.card_compl, cutHardSet_card h L hL, Fintype.card_fin]

theorem word_mem_ext (h : ℕ) (u v : List ℕ) (hu : WordLabels h u) (hv : WordLabels h v)
    (hs : wordHardSet h u = wordHardSet h v)
    (ha : h + 1 ∈ u ↔ h + 1 ∈ v) (hb : h + 2 ∈ u ↔ h + 2 ∈ v) :
    ∀ n : ℕ, n ∈ u ↔ n ∈ v := by
  intro n
  by_cases hn : 1 ≤ n ∧ n ≤ h
  · let i : Fin h := ⟨n - 1, by omega⟩
    have hi : i.val + 1 = n := by dsimp [i]; omega
    have hh := Finset.ext_iff.mp hs i
    simpa only [mem_wordHardSet, hi] using hh
  · by_cases hn1 : n = h + 1
    · simpa only [hn1] using ha
    · by_cases hn2 : n = h + 2
      · simpa only [hn2] using hb
      · have hnu : n ∉ u := by intro hh; have := hu n hh; omega
        have hnv : n ∉ v := by intro hh; have := hv n hh; omega
        simp [hnu, hnv]

theorem gapWord_labels (h p q : ℕ) (left : Bool) (hpq : p ≤ q) (hq : q ≤ h) :
    WordLabels h (gapWord h left p q) := by
  intro n hn
  cases left <;> simp only [gapWord, Bool.false_eq_true, reduceIte,
    List.append_assoc, List.mem_append, List.mem_singleton] at hn
  all_goals rcases hn with hn | hn | hn | hn | hn
  all_goals first | omega | have hh := (mem_range'_iff _ _ _).mp hn; omega

theorem gap_cyclic_labels {h p q : ℕ} {left : Bool} {u : List ℕ}
    (hpq : p ≤ q) (hq : q ≤ h) (hu : CyclicInfix u (gapWord h left p q)) :
    WordLabels h u := fun n hn => gapWord_labels h p q left hpq hq n (hu.subset n hn)

end

end YMEYM.ActualGapWordSets20261003

