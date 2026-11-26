/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-splitmom-gram-dictionary-20261003/ActualSplitMomWord20261003.lean`.
Original SHA-256 `708ce4145a6309178836139bcb2543815c2a5543628c1166bac4656bfa06842e`. -/
import YMEYM.TensorGenerators275

/-! Exact label and multiplicity dictionary for the literal 275 split momentum.
Hard labels are 1,...,h; the distinct parent labels h+1,h+2 both carry P/2.
No nullness, metric symmetry or propagator condition is used here. -/

set_option autoImplicit false

namespace YMEYM.ActualSplitMomWord20261003

open YMEYM.TensorGenerators275
open scoped BigOperators

noncomputable section

variable {h : ℕ} {K σ : Type*} [Field K]

/-- The finite hard labels of an actual word, with the shift i ↦ i+1. -/
def wordHardSet (h : ℕ) (v : List ℕ) : Finset (Fin h) :=
  Finset.univ.filter (fun i => i.val + 1 ∈ v)

/-- Literal multiplicity of the two parent labels, rather than a presence flag. -/
def parentCount (h : ℕ) (v : List ℕ) : ℕ :=
  v.count (h + 1) + v.count (h + 2)

/-- Allowed actual split-momentum labels. -/
def WordLabels (h : ℕ) (v : List ℕ) : Prop :=
  ∀ n ∈ v, 1 ≤ n ∧ n ≤ h + 2

/-- Sum of the actual 1-based hard momenta selected by a finite 0-based set. -/
def hardVectorSum (p : ℕ → σ → K) (U : Finset (Fin h)) : σ → K :=
  ∑ i ∈ U, p (i.val + 1)

theorem mem_wordHardSet (v : List ℕ) (i : Fin h) :
    i ∈ wordHardSet h v ↔ i.val + 1 ∈ v := by
  simp [wordHardSet]

theorem wordHardSet_nil (h : ℕ) : wordHardSet h [] = ∅ := by
  simp [wordHardSet]

theorem wordHardSet_cons_hard (i : Fin h) (v : List ℕ) :
    wordHardSet h ((i.val + 1) :: v) = insert i (wordHardSet h v) := by
  ext j
  simp [wordHardSet, Fin.ext_iff]

theorem wordHardSet_cons_parent_one (h : ℕ) (v : List ℕ) :
    wordHardSet h ((h + 1) :: v) = wordHardSet h v := by
  ext i
  have hn : i.val + 1 ≠ h + 1 := by have := i.isLt; omega
  simp only [mem_wordHardSet, List.mem_cons, hn, false_or]

theorem wordHardSet_cons_parent_two (h : ℕ) (v : List ℕ) :
    wordHardSet h ((h + 2) :: v) = wordHardSet h v := by
  ext i
  have hn : i.val + 1 ≠ h + 2 := by have := i.isLt; omega
  simp only [mem_wordHardSet, List.mem_cons, hn, false_or]

theorem parentCount_nil (h : ℕ) : parentCount h [] = 0 := by
  simp [parentCount]

theorem parentCount_cons_hard (i : Fin h) (v : List ℕ) :
    parentCount h ((i.val + 1) :: v) = parentCount h v := by
  have hn1 : i.val + 1 ≠ h + 1 := by have := i.isLt; omega
  have hn2 : i.val + 1 ≠ h + 2 := by have := i.isLt; omega
  simp only [parentCount, List.count_cons_of_ne hn1, List.count_cons_of_ne hn2]

theorem parentCount_cons_parent_one (h : ℕ) (v : List ℕ) :
    parentCount h ((h + 1) :: v) = parentCount h v + 1 := by
  have hn : h + 1 ≠ h + 2 := by omega
  simp only [parentCount, List.count_cons_self, List.count_cons_of_ne hn]
  omega

theorem parentCount_cons_parent_two (h : ℕ) (v : List ℕ) :
    parentCount h ((h + 2) :: v) = parentCount h v + 1 := by
  have hn : h + 1 ≠ h + 2 := by omega
  simp only [parentCount, List.count_cons_self, List.count_cons_of_ne hn.symm]
  omega

/-- Nodup words cannot contain more than the two distinct parent labels. -/
theorem parentCount_le_two (v : List ℕ) (hv : v.Nodup) : parentCount h v ≤ 2 := by
  have hc : ∀ n : ℕ, v.count n ≤ 1 := List.nodup_iff_count_le_one.mp hv
  unfold parentCount
  have := hc (h + 1)
  have := hc (h + 2)
  omega

/-- The finite split-label classes exhaust every legal word. -/
theorem parentCount_trichotomy (v : List ℕ) (hv : v.Nodup) :
    parentCount h v = 0 ∨ parentCount h v = 1 ∨ parentCount h v = 2 := by
  have := parentCount_le_two (h := h) v hv
  omega

/-- Reuses the range/Fin summation argument of component 279, without its
formal on-shell Gram specialization or its amplitude dependencies. -/
theorem sum_actual_hard_range (p : ℕ → σ → K) (h : ℕ) :
    ((List.range' 1 h).map p).sum = ∑ i : Fin h, p (i.val + 1) := by
  rw [List.range'_eq_map_range, List.map_map]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.sum_range_succ, ih, Fin.sum_univ_castSucc]
    simp [add_comm]

theorem Pdisk_eq_neg_hardVectorSum (p : ℕ → σ → K) (h : ℕ) :
    Pdisk h p = -hardVectorSum p (Finset.univ : Finset (Fin h)) := by
  simp only [Pdisk, hardVectorSum, sum_actual_hard_range]

theorem hardVectorSum_add_compl (p : ℕ → σ → K) (U : Finset (Fin h)) :
    hardVectorSum p U + hardVectorSum p Uᶜ = hardVectorSum p (Finset.univ : Finset (Fin h)) := by
  exact Finset.sum_add_sum_compl U (fun i => p (i.val + 1))

/-- Actual list momentum, including both parent occurrences with their literal
275 normalization. Nodup is used only for the hard-set representation. -/
theorem mom_splitMom_eq_hardVectorSum_add_parents
    (p : ℕ → σ → K) (P : σ → K) (v : List ℕ)
    (hv : v.Nodup) (hl : WordLabels h v) :
    mom (splitMom h p P) v = hardVectorSum p (wordHardSet h v) +
      (parentCount h v : K) • ((2 : K)⁻¹ • P) := by
  induction v with
  | nil => simp [mom_nil, wordHardSet_nil, parentCount_nil, hardVectorSum]
  | cons n v ih =>
    have hv' := List.nodup_cons.mp hv
    have hlv : WordLabels h v := fun j hj => hl j (List.mem_cons_of_mem n hj)
    have hln := hl n (List.mem_cons_self)
    rw [mom_cons, ih hv'.2 hlv]
    by_cases hn : n ≤ h
    · let i : Fin h := ⟨n - 1, by omega⟩
      have hi : n = i.val + 1 := by dsimp [i]; omega
      have hn1 : i.val + 1 ≠ h + 1 := by have := i.isLt; omega
      have hn2 : i.val + 1 ≠ h + 2 := by have := i.isLt; omega
      have hin : i ∉ wordHardSet h v := by
        simpa only [mem_wordHardSet, ← hi] using hv'.1
      rw [hi, wordHardSet_cons_hard, parentCount_cons_hard]
      simp only [hardVectorSum, Finset.sum_insert hin, splitMom, hn1, hn2,
        false_or, ite_false]
      abel
    · have hp : n = h + 1 ∨ n = h + 2 := by omega
      rcases hp with rfl | rfl
      · rw [wordHardSet_cons_parent_one, parentCount_cons_parent_one]
        simp only [splitMom, true_or, ite_true, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      · rw [wordHardSet_cons_parent_two, parentCount_cons_parent_two]
        simp only [splitMom, or_true, ite_true, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel

end

end YMEYM.ActualSplitMomWord20261003
