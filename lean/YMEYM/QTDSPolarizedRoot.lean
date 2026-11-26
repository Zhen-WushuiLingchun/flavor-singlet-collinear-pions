import YMEYM.QTDSWordPathBridge

/-! Actual global alternating fields. Unlike unpolarized coefficient tables,
each independent field is restricted to its own starting polarity. The
derivative and variation have already been proved for arbitrary matrices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace YMEYM.QTDSPolarizedRoot
open YMEYM.CayleyTrees YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSMatrixVariation
  YMEYM.QTDSFourierMatrix YMEYM.QTDSMatrixRootBridge YMEYM.QTDSWordPathBridge
  YMEYM.QTDSQuarticAction238
noncomputable section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- s=true selects even starts, s=false odd starts; current parity fixes the end. -/
def startField (w : List (q → K)) (A : List (q → K) → K) (s : Bool) :
    Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) K :=
  fun i j => if i.val % 2 = (if s then 0 else 1) then tableField w A i j else 0

theorem intervalWord_length (w : List (q → K)) (i j : Fin (w.length + 1))
    (hij : i.val ≤ j.val) : (intervalWord w i j).length = j.val - i.val := by
  have hj := j.isLt
  simp only [intervalWord, List.length_take, List.length_drop]
  omega

/-- Nonzero entries are precisely oriented forward odd intervals of the selected
global polarity. This support statement does not identify distinct positions. -/
theorem startField_support (w : List (q → K)) (A : List (q → K) → K)
    (hA : ∀ u, u.length % 2 = 0 → A u = 0) (s : Bool)
    (i j : Fin (w.length + 1)) (hne : startField w A s i j ≠ 0) :
    i.val < j.val ∧ i.val % 2 = (if s then 0 else 1) ∧ j.val % 2 = (if s then 1 else 0) := by
  have hi : i.val % 2 = (if s then 0 else 1) := by
    by_contra hi
    simp [startField, hi] at hne
  have ht : tableField w A i j ≠ 0 := by simpa [startField, hi] using hne
  have hij : i.val < j.val := by
    by_contra hij
    simp [tableField, hij] at ht
  have hodd : (j.val - i.val) % 2 = 1 := by
    by_contra hodd
    have he : (j.val - i.val) % 2 = 0 := by omega
    have he' : (intervalWord w i j).length % 2 = 0 := by
      rw [intervalWord_length w i j (by omega)]
      exact he
    have ha := hA (intervalWord w i j) he'
    simp [tableField, hij, ha] at ht
  refine ⟨hij, hi, ?_⟩
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> omega

theorem tableField_first_zero_even (w : List (q → K)) (A : List (q → K) → K)
    (hA : ∀ u, u.length % 2 = 0 → A u = 0) (a : Fin (w.length + 1)) (ha : a.val % 2 = 0) :
    tableField w A (firstPosition w) a = 0 := by
  have hal := a.isLt
  have he : (w.take a.val).length % 2 = 0 := by
    simp only [List.length_take]
    have hl : min a.val w.length = a.val := by omega
    rw [hl]
    exact ha
  simp [tableField, interval_first, hA (w.take a.val) he]

theorem tableField_last_zero_odd (w : List (q → K)) (hw : w.length % 2 = 1)
    (A : List (q → K) → K) (hA : ∀ u, u.length % 2 = 0 → A u = 0)
    (b : Fin (w.length + 1)) (hb : b.val % 2 = 1) :
    tableField w A b (lastPosition w) = 0 := by
  have hbl := b.isLt
  have he : (w.drop b.val).length % 2 = 0 := by simp only [List.length_drop]; omega
  simp [tableField, interval_last, hA (w.drop b.val) he]

theorem plusPath_startField (g : Matrix q q K) (w : List (q → K)) (hw : w.length % 2 = 1)
    (A C : List (q → K) → K) (hA : ∀ u, u.length % 2 = 0 → A u = 0) :
    plusPath g (wordPotential w) (startField w A true) (startField w C false)
      (firstPosition w) (lastPosition w) =
      plusPath g (wordPotential w) (tableField w A) (tableField w C) (firstPosition w) (lastPosition w) := by
  unfold plusPath
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : a.val % 2 = 1
  · by_cases hb : b.val % 2 = 0
    · simp [startField, firstPosition, ha, hb]
    · have hb' : b.val % 2 = 1 := by omega
      have hz := tableField_last_zero_odd w hw A hA b hb'
      simp [startField, firstPosition, ha, hb, hz]
  · have ha' : a.val % 2 = 0 := by omega
    have hz := tableField_first_zero_even w A hA a ha'
    simp only [firstPosition] at hz
    simp [startField, firstPosition, ha, hz]

theorem minusPath_startField (g : Matrix q q K) (w : List (q → K)) (hw : w.length % 2 = 1)
    (A C : List (q → K) → K) (hC : ∀ u, u.length % 2 = 0 → C u = 0) :
    minusPath g (wordPotential w) (startField w A false) (startField w C true)
      (firstPosition w) (lastPosition w) =
      minusPath g (wordPotential w) (tableField w A) (tableField w C) (firstPosition w) (lastPosition w) := by
  unfold minusPath
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : a.val % 2 = 1
  · by_cases hb : b.val % 2 = 0
    · simp [startField, firstPosition, ha, hb]
    · have hb' : b.val % 2 = 1 := by omega
      have hz := tableField_last_zero_odd w hw C hC b hb'
      simp [startField, firstPosition, ha, hb, hz]
  · have ha' : a.val % 2 = 0 := by omega
    have hz := tableField_first_zero_even w C hC a ha'
    simp only [firstPosition] at hz
    simp [startField, firstPosition, ha, hz]

theorem eulerB_startField (g : Matrix q q K) (im : K) (w : List (q → K)) (hw : w.length % 2 = 1)
    (A C : List (q → K) → K) (hA : ∀ u, u.length % 2 = 0 → A u = 0) :
    eulerB g (fourierInner im (wordPotential w)) (startField w A true) (startField w C false)
      (firstPosition w) (lastPosition w) =
    eulerB g (fourierInner im (wordPotential w)) (tableField w A) (tableField w C)
      (firstPosition w) (lastPosition w) := by
  rw [eulerB_entry, eulerB_entry, plusPath_startField g w hw A C hA]
  simp [startField, firstPosition]

theorem eulerX_startField (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1) (A C : List (q → K) → K)
    (hC : ∀ u, u.length % 2 = 0 → C u = 0) :
    eulerX g (fourierInner im (wordPotential w)) (startField w A false) (startField w C true)
      (firstPosition w) (lastPosition w) =
    eulerX g (fourierInner im (wordPotential w)) (tableField w A) (tableField w C)
      (firstPosition w) (lastPosition w) := by
  rw [eulerX_entry g hg, eulerX_entry g hg, minusPath_startField g w hw A C hC]
  simp [startField, firstPosition]

/-- Literal positive-polarity root variation equals the existing 131 block defect. -/
theorem rootVariation_eq_blockDefect131 (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1) :
    firstVariation g (fourierInner im (wordPotential w))
      (startField w (curr (Matrix.toBilin' g)) true) (startField w (negCurrent (Matrix.toBilin' g)) false)
      0 (Matrix.single (lastPosition w) (firstPosition w) (1 : K)) =
        -(im ^ 2) * blockDefect (Matrix.toBilin' g) w := by
  rw [rootProbe_plus g hg, eulerB_startField g im w hw]
  · exact eulerB_eq_blockDefect131 g im w (by omega)
  · intro u hu
    exact curr_of_even (Matrix.toBilin' g) hu

theorem rootVariation_eq_negativeDefect131 (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1) :
    firstVariation g (fourierInner im (wordPotential w))
      (startField w (curr (Matrix.toBilin' g)) false) (startField w (negCurrent (Matrix.toBilin' g)) true)
      (Matrix.single (lastPosition w) (firstPosition w) (1 : K)) 0 = -(im ^ 2) *
        (prop (Matrix.toBilin' g) w * negCurrent (Matrix.toBilin' g) w +
          2 * ((triples w).map fun t => Matrix.toBilin' g (total t.2.1) (total w) *
            negCurrent (Matrix.toBilin' g) t.1 * curr (Matrix.toBilin' g) t.2.1 *
              negCurrent (Matrix.toBilin' g) t.2.2).sum) := by
  rw [rootProbe_minus g hg, eulerX_startField g hg im w hw]
  · exact eulerX_eq_negativeDefect131 g hg im w (by omega)
  · intro u hu
    exact negCurrent_of_even (Matrix.toBilin' g) hu

def plusWordVariation (g : Matrix q q K) (im : K) (w : List (q → K))
    (A C : List (q → K) → K) : K :=
  firstVariation g (fourierInner im (wordPotential w)) (startField w A true) (startField w C false)
    0 (Matrix.single (lastPosition w) (firstPosition w) (1 : K))

def minusWordVariation (g : Matrix q q K) (im : K) (w : List (q → K))
    (A C : List (q → K) → K) : K :=
  firstVariation g (fourierInner im (wordPotential w)) (startField w A false) (startField w C true)
    (Matrix.single (lastPosition w) (firstPosition w) (1 : K)) 0

theorem plusWordVariation_eq (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1) (A C : List (q → K) → K)
    (hA : ∀ u, u.length % 2 = 0 → A u = 0) :
    plusWordVariation g im w A C = im ^ 2 *
      (-prop (Matrix.toBilin' g) w * A w + 2 * ((triples w).map fun t =>
        Matrix.toBilin' g (total t.1) (total t.2.2) * A t.1 * C t.2.1 * A t.2.2).sum) := by
  rw [plusWordVariation, rootProbe_plus g hg, eulerB_startField g im w hw A C hA]
  exact eulerB_tableField g im w (by omega) A C

theorem minusWordVariation_eq (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1) (A C : List (q → K) → K)
    (hC : ∀ u, u.length % 2 = 0 → C u = 0) :
    minusWordVariation g im w A C = im ^ 2 *
      (-prop (Matrix.toBilin' g) w * C w - 2 * ((triples w).map fun t =>
        Matrix.toBilin' g (total t.2.1) (total w) * C t.1 * A t.2.1 * C t.2.2).sum) := by
  rw [minusWordVariation, rootProbe_minus g hg, eulerX_startField g hg im w hw A C hC]
  exact eulerX_tableField g hg im w (by omega) A C

/-- The Fourier phase is cancelled only after proving the concrete variation identity. -/
theorem plusWordVariation_zero_iff (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (w : List (q → K)) (hw : w.length % 2 = 1) (A C : List (q → K) → K)
    (hA : ∀ u, u.length % 2 = 0 → A u = 0) :
    plusWordVariation g im w A C = 0 ↔ prop (Matrix.toBilin' g) w * A w =
      2 * ((triples w).map fun t => Matrix.toBilin' g (total t.1) (total t.2.2) *
        A t.1 * C t.2.1 * A t.2.2).sum := by
  rw [plusWordVariation_eq g hg im w hw A C hA]
  have hp : im ^ 2 ≠ 0 := pow_ne_zero 2 him
  rw [mul_eq_zero, or_iff_right hp]
  constructor <;> intro hh <;> linear_combination -hh

theorem minusWordVariation_zero_iff (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (w : List (q → K)) (hw : w.length % 2 = 1) (A C : List (q → K) → K)
    (hC : ∀ u, u.length % 2 = 0 → C u = 0) :
    minusWordVariation g im w A C = 0 ↔ prop (Matrix.toBilin' g) w * C w =
      -2 * ((triples w).map fun t => Matrix.toBilin' g (total t.2.1) (total w) *
        C t.1 * A t.2.1 * C t.2.2).sum := by
  rw [minusWordVariation_eq g hg im w hw A C hC]
  have hp : im ^ 2 ≠ 0 := pow_ne_zero 2 him
  rw [mul_eq_zero, or_iff_right hp]
  constructor <;> intro hh <;> linear_combination -hh

/-- Actual root-variation equations, singleton seeds and parity imply 134's
unique word currents on the stated infix domain. Stationarity is an explicit
mathematical input here, not a disguised equality with the desired currents. -/
theorem rootVariations_unique (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (w : List (q → K)) (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (q → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) (A C : List (q → K) → K)
    (hA1 : ∀ v, A [v] = 1) (hC1 : ∀ v, C [v] = 1)
    (hAe : ∀ u, u.length % 2 = 0 → A u = 0) (hCe : ∀ u, u.length % 2 = 0 → C u = 0)
    (hAV : ∀ u, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → plusWordVariation g im u A C = 0)
    (hCV : ∀ u, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → minusWordVariation g im u A C = 0) :
    ∀ u, u <:+: w → A u = curr (Matrix.toBilin' g) u ∧ C u = negCurrent (Matrix.toBilin' g) u := by
  apply YMEYM.QTDSQuarticUniqueness134.quartic_recursion_unique (Matrix.toBilin' g) w
    (metric_bilin_symm hg) hmass hprop A C hA1 hC1 hAe hCe
  · intro u hu h3 ho
    exact (plusWordVariation_zero_iff g hg im him u ho A C hAe).mp (hAV u hu h3 ho)
  · intro u hu h3 ho
    exact (minusWordVariation_zero_iff g hg im him u ho A C hCe).mp (hCV u hu h3 ho)

/-- The unique solution of the concrete matrix-root variation equations is
the existing literal ordered-action current pair of 238. -/
theorem rootVariations_eq_quarticCurrents238 (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (w : List (q → K)) (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (q → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) (A C : List (q → K) → K)
    (hA1 : ∀ v, A [v] = 1) (hC1 : ∀ v, C [v] = 1)
    (hAe : ∀ u, u.length % 2 = 0 → A u = 0) (hCe : ∀ u, u.length % 2 = 0 → C u = 0)
    (hAV : ∀ u, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → plusWordVariation g im u A C = 0)
    (hCV : ∀ u, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → minusWordVariation g im u A C = 0) :
    ∀ u, u <:+: w → (A u, C u) = quarticCurrents g im u := by
  have huq := rootVariations_unique g hg im him w hmass hprop A C hA1 hC1 hAe hCe hAV hCV
  have h238 := quarticCurrents_eq_of_ne_zero hg him w hmass hprop
  intro u hu
  obtain ⟨hA, hC⟩ := huq u hu
  rw [h238 u hu, hA, hC]

/-- On-shell mapped Cayley currents actually satisfy the positive root variation. -/
theorem plusWordVariation_cayley_zero (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1)
    (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (q → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) :
    plusWordVariation g im w (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) = 0 := by
  rw [plusWordVariation, rootVariation_eq_blockDefect131 g hg im w hw,
    blockDefect_eq_zero (Matrix.toBilin' g) w (metric_bilin_symm hg) hmass hprop w (List.infix_refl w), mul_zero]

theorem minusWordVariation_cayley_zero (g : Matrix q q K) (hg : g.IsSymm) (im : K)
    (w : List (q → K)) (hw : w.length % 2 = 1)
    (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (q → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) :
    minusWordVariation g im w (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) = 0 := by
  rw [minusWordVariation, rootVariation_eq_negativeDefect131 g hg im w hw,
    quartic_minus_general (Matrix.toBilin' g) w (metric_bilin_symm hg) hmass hprop]
  ring

/-- The existing literal ordered-action currents satisfy the same matrix-root
variation equations. The generic denominator and on-shell domain is unchanged. -/
theorem quarticCurrents_rootVariations_zero (g : Matrix q q K) (hg : g.IsSymm) (im : K) (him : im ≠ 0)
    (w : List (q → K)) (hw : w.length % 2 = 1)
    (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (q → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) :
    plusWordVariation g im w (fun u => (quarticCurrents g im u).1) (fun u => (quarticCurrents g im u).2) = 0 ∧
    minusWordVariation g im w (fun u => (quarticCurrents g im u).1) (fun u => (quarticCurrents g im u).2) = 0 := by
  by_cases h1 : w.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [plusWordVariation_eq g hg im [v] (by simp)
        (fun u => (quarticCurrents g im u).1) (fun u => (quarticCurrents g im u).2)
        (fun u hu => by simp [quarticCurrents_even g im u hu]),
      minusWordVariation_eq g hg im [v] (by simp)
        (fun u => (quarticCurrents g im u).1) (fun u => (quarticCurrents g im u).2)
        (fun u hu => by simp [quarticCurrents_even g im u hu])]
    have hv := hmass v (by simp)
    simp [prop, total, hv, triples, cuts3, cuts2]
  · have h3 : 3 ≤ w.length := by omega
    exact ⟨(plusWordVariation_zero_iff g hg im him w hw _ _
        (fun u hu => by simp [quarticCurrents_even g im u hu])).mpr
        (quarticCurrents_branch_plus hg him w (by omega) (hprop w (List.infix_refl w) h3 hw)),
      (minusWordVariation_zero_iff g hg im him w hw _ _
        (fun u hu => by simp [quarticCurrents_even g im u hu])).mpr
        (quarticCurrents_branch_minus hg him w (by omega) (hprop w (List.infix_refl w) h3 hw))⟩

end
end YMEYM.QTDSPolarizedRoot
