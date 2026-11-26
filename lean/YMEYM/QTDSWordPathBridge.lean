import YMEYM.QTDSMatrixRootBridge

/-! Positions are kept distinct even for repeated momenta. This module proves
the finite-matrix / 131 positional triple dictionary rather than assuming it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.QTDSWordPathBridge
open YMEYM.CayleyTrees YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSMatrixRootBridge
  YMEYM.QTDSFourierMatrix YMEYM.QTDSMatrixVariation
noncomputable section

section
variable {α β : Type*} [AddCommMonoid β]

def positionCuts (w : List α) : Finset (Fin (w.length + 1) × Fin (w.length + 1)) :=
  Finset.univ.filter fun t => 0 < t.1.val ∧ t.1.val < t.2.val ∧ t.2.val < w.length

def positionTriple (w : List α) (t : Fin (w.length + 1) × Fin (w.length + 1)) :
    List α × List α × List α :=
  (w.take t.1.val, (w.drop t.1.val).take (t.2.val - t.1.val), w.drop t.2.val)

theorem triple_length_budget {w : List α} {t : List α × List α × List α} (ht : t ∈ triples w) :
    t.1.length + t.2.1.length + t.2.2.length = w.length := by
  have h := congrArg List.length (mem_triples_iff.mp ht).2.2.2
  simpa only [List.length_append] using h

def triplePosition (w : List α) (t : List α × List α × List α) (ht : t ∈ triples w) :
    Fin (w.length + 1) × Fin (w.length + 1) :=
  (⟨t.1.length, by have hb := triple_length_budget ht; omega⟩,
   ⟨t.1.length + t.2.1.length, by have hb := triple_length_budget ht; omega⟩)

theorem triplePosition_mem {w : List α} {t : List α × List α × List α} (ht : t ∈ triples w) :
    triplePosition w t ht ∈ positionCuts w := by
  have hb := triple_length_budget ht
  obtain ⟨h1, h2, h3, _⟩ := mem_triples_iff.mp ht
  have hl1 := List.length_pos_of_ne_nil h1
  have hl2 := List.length_pos_of_ne_nil h2
  have hl3 := List.length_pos_of_ne_nil h3
  simp only [positionCuts, Finset.mem_filter, Finset.mem_univ, true_and, triplePosition]
  omega

theorem positionTriple_mem {w : List α} {t : Fin (w.length + 1) × Fin (w.length + 1)}
    (ht : t ∈ positionCuts w) : positionTriple w t ∈ triples w := by
  have ht' : 0 < t.1.val ∧ t.1.val < t.2.val ∧ t.2.val < w.length := by
    simpa only [positionCuts, Finset.mem_filter, Finset.mem_univ, true_and] using ht
  rw [mem_triples_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.ne_nil_of_length_pos
    simp only [positionTriple, List.length_take]
    omega
  · apply List.ne_nil_of_length_pos
    simp only [positionTriple, List.length_take, List.length_drop]
    omega
  · apply List.ne_nil_of_length_pos
    simp only [positionTriple, List.length_drop]
    omega
  · simp only [positionTriple]
    have hd : w.drop t.2.val = (w.drop t.1.val).drop (t.2.val - t.1.val) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [hd, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem positionTriple_triplePosition {w : List α} {t : List α × List α × List α}
    (ht : t ∈ triples w) : positionTriple w (triplePosition w t ht) = t := by
  obtain ⟨u, v, z⟩ := t
  have hcat := (mem_triples_iff.mp ht).2.2.2
  simp only at hcat
  simp only [positionTriple, triplePosition, Nat.add_sub_cancel_left]
  rw [← hcat]
  simp only [List.append_assoc, List.take_left, List.drop_left]
  have hd : (u ++ v ++ z).drop (u.length + v.length) = z := by
    exact List.drop_left' (by simp)
  simp only [List.append_assoc] at hd
  rw [hd]

theorem triplePosition_positionTriple {w : List α} {t : Fin (w.length + 1) × Fin (w.length + 1)}
    (ht : t ∈ positionCuts w) : triplePosition w (positionTriple w t) (positionTriple_mem ht) = t := by
  have ht' : 0 < t.1.val ∧ t.1.val < t.2.val ∧ t.2.val < w.length := by
    simpa only [positionCuts, Finset.mem_filter, Finset.mem_univ, true_and] using ht
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [triplePosition, positionTriple, List.length_take, List.length_drop] <;> omega

/-- The complete positional triple sum in 131 is exactly the matrix-path sum. -/
theorem sum_triples_eq_positionCuts (w : List α) (F : List α × List α × List α → β) :
    ((triples w).map F).sum = ∑ t ∈ positionCuts w, F (positionTriple w t) := by
  classical
  rw [← List.sum_toFinset F (nodup_triples w)]
  apply Finset.sum_bij' (fun t ht => triplePosition w t (List.mem_toFinset.mp ht))
    (fun t _ => positionTriple w t)
  · intro t ht
    exact triplePosition_mem (List.mem_toFinset.mp ht)
  · intro t ht
    exact positionTriple_triplePosition (List.mem_toFinset.mp ht)
  · intro t ht
    exact triplePosition_positionTriple ht
  · intro t ht
    rw [positionTriple_triplePosition]
  · intro t ht
    exact List.mem_toFinset.mpr (positionTriple_mem ht)

end

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

def firstPosition (w : List (q → K)) : Fin (w.length + 1) := 0
def lastPosition (w : List (q → K)) : Fin (w.length + 1) := ⟨w.length, by omega⟩

def intervalWord (w : List (q → K)) (i j : Fin (w.length + 1)) : List (q → K) :=
  (w.drop i.val).take (j.val - i.val)

def wordPotential (w : List (q → K)) (i : Fin (w.length + 1)) : q → K := total (w.take i.val)

/-- Two independent coefficient tables; polarity projection is a separate operation. -/
def tableField (w : List (q → K)) (A : List (q → K) → K) :
    Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) K :=
  fun i j => if i.val < j.val then A (intervalWord w i j) else 0

theorem edgeMomentum_wordPotential (w : List (q → K)) (i j : Fin (w.length + 1))
    (hij : i.val ≤ j.val) : edgeMomentum (wordPotential w) i j = total (intervalWord w i j) := by
  have hp : w.take j.val = w.take i.val ++ (w.drop i.val).take (j.val - i.val) := by
    rw [← List.take_add]
    congr 1
    omega
  rw [edgeMomentum, wordPotential, wordPotential, hp]
  simp [total, List.sum_append, intervalWord]

theorem interval_first (w : List (q → K)) (a : Fin (w.length + 1)) :
    intervalWord w (firstPosition w) a = w.take a.val := by simp [intervalWord, firstPosition]

theorem interval_last (w : List (q → K)) (b : Fin (w.length + 1)) :
    intervalWord w b (lastPosition w) = w.drop b.val := by
  simp [intervalWord, lastPosition, ← List.length_drop]

theorem interval_full (w : List (q → K)) : intervalWord w (firstPosition w) (lastPosition w) = w := by
  simp [interval_first, lastPosition]

theorem tableField_root (w : List (q → K)) (hw : 0 < w.length) (A : List (q → K) → K) :
    tableField w A (firstPosition w) (lastPosition w) = A w := by
  simp [tableField, firstPosition, lastPosition, hw, intervalWord]

theorem sum_pair {s : Type*} [Fintype s] (f : s → s → K) :
    (∑ a, ∑ b, f a b) = ∑ t : s × s, f t.1 t.2 :=
  (Fintype.sum_prod_type (fun t : s × s => f t.1 t.2)).symm

/-- Any pair of independent coefficient tables reproduces the literal 131 triples. -/
theorem plusPath_tableField (g : Matrix q q K) (w : List (q → K))
    (A C : List (q → K) → K) :
    plusPath g (wordPotential w) (tableField w A) (tableField w C) (firstPosition w) (lastPosition w) =
      ((triples w).map fun t => Matrix.toBilin' g (total t.1) (total t.2.2) * A t.1 * C t.2.1 * A t.2.2).sum := by
  rw [sum_triples_eq_positionCuts]
  unfold plusPath
  rw [sum_pair]
  simp only [positionCuts, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨a,b⟩ := t
  by_cases h1 : 0 < a.val
  · by_cases h2 : a.val < b.val
    · by_cases h3 : b.val < w.length
      · simp only [tableField, show (firstPosition w).val = 0 from rfl,
          show (lastPosition w).val = w.length from rfl, h1, h2, h3, and_self, ↓reduceIte]
        rw [edgeMomentum_wordPotential w (firstPosition w) a (by change 0 ≤ a.val; omega),
          edgeMomentum_wordPotential w b (lastPosition w) (by change b.val ≤ w.length; omega)]
        rw [interval_first, interval_last]
        rfl
      · simp [h3, tableField, firstPosition, lastPosition]
    · simp [h2, tableField]
  · simp [h1, tableField, firstPosition]

theorem minusPath_tableField (g : Matrix q q K) (w : List (q → K))
    (A C : List (q → K) → K) :
    minusPath g (wordPotential w) (tableField w A) (tableField w C) (firstPosition w) (lastPosition w) =
      ((triples w).map fun t => Matrix.toBilin' g (total t.2.1) (total w) * C t.1 * A t.2.1 * C t.2.2).sum := by
  rw [sum_triples_eq_positionCuts]
  unfold minusPath
  rw [sum_pair]
  simp only [positionCuts, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨a,b⟩ := t
  by_cases h1 : 0 < a.val
  · by_cases h2 : a.val < b.val
    · by_cases h3 : b.val < w.length
      · simp only [tableField, show (firstPosition w).val = 0 from rfl,
          show (lastPosition w).val = w.length from rfl, h1, h2, h3, and_self, ↓reduceIte]
        rw [edgeMomentum_wordPotential w a b (by omega),
          edgeMomentum_wordPotential w (firstPosition w) (lastPosition w) (by change 0 ≤ w.length; omega)]
        rw [interval_full, interval_first, interval_last]
        rfl
      · simp [h3, tableField, firstPosition, lastPosition]
    · simp [h2, tableField]
  · simp [h1, tableField, firstPosition]

theorem eulerB_tableField (g : Matrix q q K) (im : K) (w : List (q → K)) (hw : 0 < w.length)
    (A C : List (q → K) → K) :
    eulerB g (fourierInner im (wordPotential w)) (tableField w A) (tableField w C)
      (firstPosition w) (lastPosition w) = im ^ 2 *
        (-prop (Matrix.toBilin' g) w * A w + 2 * ((triples w).map fun t =>
          Matrix.toBilin' g (total t.1) (total t.2.2) * A t.1 * C t.2.1 * A t.2.2).sum) := by
  rw [eulerB_entry, plusPath_tableField, tableField_root w hw,
    edgeMomentum_wordPotential w (firstPosition w) (lastPosition w) (by change 0 ≤ w.length; omega), interval_full]
  rfl

theorem eulerX_tableField (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : 0 < w.length) (A C : List (q → K) → K) :
    eulerX g (fourierInner im (wordPotential w)) (tableField w A) (tableField w C)
      (firstPosition w) (lastPosition w) = im ^ 2 *
        (-prop (Matrix.toBilin' g) w * C w - 2 * ((triples w).map fun t =>
          Matrix.toBilin' g (total t.2.1) (total w) * C t.1 * A t.2.1 * C t.2.2).sum) := by
  rw [eulerX_entry g hg, minusPath_tableField, tableField_root w hw,
    edgeMomentum_wordPotential w (firstPosition w) (lastPosition w) (by change 0 ≤ w.length; omega), interval_full]
  rfl

/-- Exact equality with 131's existing positive defect, with no mass-shell hypothesis. -/
theorem eulerB_eq_blockDefect131 (g : Matrix q q K) (im : K) (w : List (q → K)) (hw : 0 < w.length) :
    eulerB g (fourierInner im (wordPotential w))
      (tableField w (curr (Matrix.toBilin' g))) (tableField w (negCurrent (Matrix.toBilin' g)))
      (firstPosition w) (lastPosition w) = -(im ^ 2) * blockDefect (Matrix.toBilin' g) w := by
  rw [eulerB_tableField g im w hw, blockDefect_eq]
  ring

/-- The negative defect is the literal B2 word expression from 131, not an assumed EL interface. -/
theorem eulerX_eq_negativeDefect131 (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : 0 < w.length) :
    eulerX g (fourierInner im (wordPotential w))
      (tableField w (curr (Matrix.toBilin' g))) (tableField w (negCurrent (Matrix.toBilin' g)))
      (firstPosition w) (lastPosition w) = -(im ^ 2) *
        (prop (Matrix.toBilin' g) w * negCurrent (Matrix.toBilin' g) w +
          2 * ((triples w).map fun t => Matrix.toBilin' g (total t.2.1) (total w) *
            negCurrent (Matrix.toBilin' g) t.1 * curr (Matrix.toBilin' g) t.2.1 *
              negCurrent (Matrix.toBilin' g) t.2.2).sum) := by
  rw [eulerX_tableField g hg im w hw]
  ring

end
end
end YMEYM.QTDSWordPathBridge
