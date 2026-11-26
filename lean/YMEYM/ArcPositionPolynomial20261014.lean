import YMEYM.CyclicIntervalIndex20261014

/-! Actual position monomials and matrix-unit proper-arc slots. No coefficient
or trace identity is imposed in a definition. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical

namespace YMEYM.CyclicCurrentTraceAssembly20261014
open Matrix MvPolynomial
open YMEYM.CyclicSourceCounting20261014

noncomputable section
variable {K : Type*} [CommRing K] {h : ℕ} [NeZero h]

abbrev PosPoly (K : Type*) [CommRing K] (h : ℕ) := MvPolynomial (ZMod h) K
abbrev ColorMatrix (K : Type*) [CommRing K] (h : ℕ) :=
  Matrix (ZMod h) (ZMod h) (PosPoly K h)
abbrev ProperLen (h : ℕ) := {n : Fin h // 0 < n.val}
abbrev SlotCoeff (K : Type*) (h : ℕ) := ZMod h → ℕ → K

def pathDegree (s : ZMod h) (n : ℕ) : ZMod h →₀ ℕ :=
  ∑ k : Fin n, Finsupp.single (s + (k.val : ZMod h)) 1

def topDegree (h : ℕ) [NeZero h] : ZMod h →₀ ℕ :=
  ∑ i : ZMod h, Finsupp.single i 1

@[simp] theorem pathDegree_zero (s : ZMod h) : pathDegree s 0 = 0 := by
  simp [pathDegree]

theorem pathDegree_succ (s : ZMod h) (n : ℕ) :
    pathDegree s (n + 1) = Finsupp.single s 1 + pathDegree (s + 1) n := by
  simp only [pathDegree, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero,
    add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  abel

theorem pathDegree_add (s : ZMod h) (m n : ℕ) :
    pathDegree s (m + n) = pathDegree s m + pathDegree (s + (m : ZMod h)) n := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pathDegree_succ, ih, pathDegree_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hs : s + 1 + (m : ZMod h) = s + ((m : ZMod h) + 1) := by abel
    rw [hs]
    abel

theorem pathDegree_total (s : ZMod h) (n : ℕ) :
    ∑ i : ZMod h, pathDegree s n i = n := by
  simp only [pathDegree, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

@[simp] theorem topDegree_apply (i : ZMod h) : topDegree h i = 1 := by
  simp [topDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem topDegree_total : ∑ i : ZMod h, topDegree h i = h := by
  simp [topDegree_apply]

/-- Casting the explicit finite interval 0,...,h-1 onto its cycle. -/
def positionEquiv (h : ℕ) [NeZero h] : Fin h ≃ ZMod h where
  toFun k := (k.val : ZMod h)
  invFun i := ⟨i.val, ZMod.val_lt i⟩
  left_inv k := by
    apply Fin.ext
    exact ZMod.val_natCast_of_lt k.isLt
  right_inv i := ZMod.natCast_zmod_val i

theorem pathDegree_full (s : ZMod h) : pathDegree s h = topDegree h := by
  unfold pathDegree topDegree
  calc
    (∑ k : Fin h, Finsupp.single (s + (k.val : ZMod h)) 1) =
        ∑ i : ZMod h, Finsupp.single (s + i) 1 := by
          simpa [positionEquiv] using Equiv.sum_comp (positionEquiv h)
            (fun i : ZMod h => Finsupp.single (s + i) (1 : ℕ))
    _ = ∑ i : ZMod h, Finsupp.single i 1 :=
      Equiv.sum_comp (Equiv.addLeft s) (fun i : ZMod h => Finsupp.single i (1 : ℕ))

theorem pathDegree_eq_top_iff (s : ZMod h) (n : ℕ) :
    pathDegree s n = topDegree h ↔ n = h := by
  constructor
  · intro he
    have hs := congrArg (fun d : ZMod h →₀ ℕ => ∑ i : ZMod h, d i) he
    simpa [pathDegree_total, topDegree_total] using hs
  · rintro rfl
    exact pathDegree_full s

/-- The literal product of position variables on an actual consecutive list. -/
def arcVariableProduct (s : ZMod h) (n : ℕ) : PosPoly K h :=
  ((consecutive s n).map (fun i => (X i : PosPoly K h))).prod

theorem arcVariableProduct_monomial (s : ZMod h) (n : ℕ) :
    arcVariableProduct (K := K) s n = monomial (pathDegree s n) 1 := by
  have he : consecutive s n = List.ofFn (fun k : Fin n => s + (k.val : ZMod h)) := by
    simp only [consecutive, List.ofFn_eq_pmap, List.pmap_eq_map,
      List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def]
  rw [arcVariableProduct, he, List.map_ofFn, List.prod_ofFn]
  simpa [pathDegree, MvPolynomial.X] using
    (MvPolynomial.monomial_sum_one (R := K) Finset.univ
      (fun k : Fin n => Finsupp.single (s + (k.val : ZMod h)) 1)).symm

/-- Actual finite matrix polynomial with arbitrary, ordered slot weights. -/
def arcSlot (c : SlotCoeff K h) : ColorMatrix K h :=
  ∑ s : ZMod h, ∑ n : ProperLen h,
    Matrix.single s (s + (n.val.val : ZMod h))
      (monomial (pathDegree s n.val.val) (c s n.val.val))

/-- Match the literal product-of-X constructor in the root card. -/
theorem arcSlot_literal (c : SlotCoeff K h) :
    arcSlot c = ∑ s : ZMod h, ∑ n : ProperLen h,
      Matrix.single s (s + (n.val.val : ZMod h))
        (C (c s n.val.val) * arcVariableProduct s n.val.val) := by
  unfold arcSlot
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro n hn
  rw [arcVariableProduct_monomial, MvPolynomial.C_mul_monomial, mul_one]

/-- Actual matrix-unit multiplication forces the unique next color index. -/
theorem arcSlot_mul_entry (c : SlotCoeff K h) (A : ColorMatrix K h)
    (s t : ZMod h) :
    (arcSlot c * A) s t = ∑ n : ProperLen h,
      monomial (pathDegree s n.val.val) (c s n.val.val) *
        A (s + (n.val.val : ZMod h)) t := by
  unfold arcSlot
  rw [Matrix.sum_mul]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [Matrix.sum_mul]
    simp only [Matrix.sum_apply, Matrix.single_mul_apply_same]
  · intro i hi his
    rw [Matrix.sum_mul]
    simp only [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro n hn
    exact Matrix.single_mul_apply_of_ne _ i _ s t (Ne.symm his) A
  · simp

theorem arcSlot_zero_constant (c : SlotCoeff K h) (s t : ZMod h) :
    (arcSlot c s t).coeff 0 = 0 := by
  unfold arcSlot
  simp only [Matrix.sum_apply, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro n hn
  have hnz : pathDegree i n.val.val ≠ 0 := by
    intro he
    have hz := congrArg (fun d : ZMod h →₀ ℕ => ∑ j : ZMod h, d j) he
    have : n.val.val = 0 := by simpa [pathDegree_total] using hz
    exact (Nat.ne_of_gt n.property) this
  by_cases hs : s = i
  · by_cases ht : t = i + (n.val.val : ZMod h)
    · simp [Matrix.single, hs, ht, MvPolynomial.coeff_monomial, hnz]
    · simp [Matrix.single, hs, ht, eq_comm]
  · simp [Matrix.single, hs, eq_comm]

end
end YMEYM.CyclicCurrentTraceAssembly20261014
