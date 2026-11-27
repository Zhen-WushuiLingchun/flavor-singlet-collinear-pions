import LinearContact
import YMEYM.Round8ContactDivisibility

/-! Apply the frozen linear contact result to a degree-one polynomial in the
independent Mandelstam entries. -/
set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open YMEYM TensorGenerators275
open PionProjection.FiniteEdges
open scoped BigOperators

private theorem homogeneous_eval {n : ℕ} (A : Base n) (hA : A.IsHomogeneous 1)
    (x : Edge n → ℚ) :
    MvPolynomial.eval x A = ∑ e, A.coeff (Finsupp.single e 1) * x e := by
  classical
  have hform : A = ∑ e : Edge n,
      MvPolynomial.monomial (Finsupp.single e 1) (A.coeff (Finsupp.single e 1)) := by
    ext d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : A.coeff d = 0
    · rw [hd]
      symm
      apply Finset.sum_eq_zero
      intro e _
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · rw [h, hd]
      · rfl
    · have hm := (hA.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hd)).symm
      obtain ⟨e, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hm
      rw [Finset.sum_eq_single e]
      · simp
      · intro f _ hne
        simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), hne]
      · simp
  conv_lhs => rw [hform]
  simp [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_single_index]

private def firstLeg {n : ℕ} (e : Edge n) : Fin n :=
  ⟨e.val.1.val, by have := e.val.1.isLt; omega⟩

private def secondLeg {n : ℕ} (e : Edge n) : Fin n :=
  ⟨e.val.2.val, by have := e.val.2.isLt; omega⟩

private def tableOfFin {n : ℕ} (s : Fin n → Fin n → ℚ) (a b : ℕ) : ℚ :=
  if ha : 1 ≤ a ∧ a ≤ n then
    if hb : 1 ≤ b ∧ b ≤ n then s ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ else 0
  else 0

private theorem tableOfFin_labels {n : ℕ} (s : Fin n → Fin n → ℚ) (a b : Fin n) :
    tableOfFin s (a.val + 1) (b.val + 1) = s a b := by
  have ha : 1 ≤ a.val+1 ∧ a.val+1 ≤ n := ⟨by omega, a.isLt⟩
  have hb : 1 ≤ b.val+1 ∧ b.val+1 ≤ n := ⟨by omega, b.isLt⟩
  simp [tableOfFin, ha, hb]

private theorem tableOfFin_symm {n : ℕ} (s : Fin n → Fin n → ℚ)
    (hs : ∀ a b, s a b = s b a) (a b : ℕ) : tableOfFin s a b = tableOfFin s b a := by
  by_cases ha : 1 ≤ a ∧ a ≤ n <;> by_cases hb : 1 ≤ b ∧ b ≤ n <;> simp [tableOfFin, ha, hb]
  exact hs _ _

private theorem tableOfFin_diag {n : ℕ} (s : Fin n → Fin n → ℚ)
    (hd : ∀ a, s a a = 0) (a : ℕ) : tableOfFin s a a = 0 := by
  by_cases ha : 1 ≤ a ∧ a ≤ n <;> simp [tableOfFin, ha, hd]

private theorem tableOfFin_row {n : ℕ} (s : Fin n → Fin n → ℚ)
    (hr : ∀ a, ∑ b, s a b = 0) (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    ∑ b ∈ Finset.Icc 1 n, tableOfFin s a b = 0 := by
  let A : Fin n := ⟨a - 1, by omega⟩
  have hA : A.val + 1 = a := by dsimp [A]; omega
  calc
    _ = ∑ b : Fin n, tableOfFin s a (b.val + 1) :=
      (sum_axis_labels (n + 1) (tableOfFin s a)).symm
    _ = ∑ b : Fin n, s A b := Finset.sum_congr rfl fun b _ => by
      simpa only [hA] using tableOfFin_labels s A b
    _ = 0 := hr A

private theorem tableOfFin_soft {n : ℕ} (s : Fin n → Fin n → ℚ)
    (a : Fin n) (hzero : ∀ b, s a b = 0) (b : ℕ) :
    tableOfFin s (a.val + 1) b = 0 := by
  by_cases hb : 1 ≤ b ∧ b ≤ n
  · let B : Fin n := ⟨b - 1, by omega⟩
    have hB : B.val + 1 = b := by dsimp [B]; omega
    rw [← hB, tableOfFin_labels, hzero]
  · simp [tableOfFin, hb]

private theorem double_sum_edge {n : ℕ} (s : Fin n → Fin n → ℚ) (p q : Fin n) :
    ∑ a, ∑ b, s a b * edge p q a b = s p q + s q p := by
  simp only [edge, mul_add, ← mul_assoc, Finset.sum_add_distrib, indicator_sum]

/-- A linear polynomial that vanishes on every single-soft face is zero in
the chart polynomial ring. Four-survivor tables are on one such face. -/
theorem linear_eq_zero_of_all_soft {n : ℕ} (hn : 6 ≤ n) (A : Base n)
    (hA : A.IsHomogeneous 1)
    (hsoft : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → ∀ s : ℕ → ℕ → ℚ,
      (∀ a b, s a b = s b a) → (∀ a, s a a = 0) →
      (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) →
      (∀ a, s ℓ a = 0) →
      MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1)) A = 0) :
    A = 0 := by
  let coeff (e : Edge n) := A.coeff (Finsupp.single e 1)
  let weight (a b : Fin n) := ∑ e : Edge n, (coeff e / 2) * edge (firstLeg e) (secondLeg e) a b
  have hweight (a b : Fin n) : weight a b = weight b a := by
    exact Finset.sum_congr rfl fun e _ => by rw [edge_symm (firstLeg e) (secondLeg e) a b]
  have hEval (s : Fin n → Fin n → ℚ) (hs : ∀ a b, s a b = s b a) :
      (∑ a, ∑ b, weight a b * s a b) =
        MvPolynomial.eval (fun e : Edge n => s (firstLeg e) (secondLeg e)) A := by
    rw [homogeneous_eval A hA]
    calc
      _ = ∑ a, ∑ b, ∑ e : Edge n,
          (coeff e / 2) * (s a b * edge (firstLeg e) (secondLeg e) a b) := by
        simp only [weight, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = ∑ a, ∑ e : Edge n, ∑ b,
          (coeff e / 2) * (s a b * edge (firstLeg e) (secondLeg e) a b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e : Edge n, ∑ a, ∑ b,
          (coeff e / 2) * (s a b * edge (firstLeg e) (secondLeg e) a b) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        change (∑ a, ∑ b, (coeff e / 2) * (s a b * edge (firstLeg e) (secondLeg e) a b)) =
          coeff e * s (firstLeg e) (secondLeg e)
        calc
          _ = (coeff e / 2) * (∑ a, ∑ b, s a b * edge (firstLeg e) (secondLeg e) a b) := by
            simp only [Finset.mul_sum]
          _ = _ := by rw [double_sum_edge, hs (secondLeg e) (firstLeg e)]; ring
  have hTest (s : Fin n → Fin n → ℚ) (Q : Finset (Fin n)) (hQ : Q.card = 4)
      (hm : LinearContact.Massless n s)
      (hsupp : ∀ a b, (a ∉ Q ∨ b ∉ Q) → s a b = 0) :
      ∑ a, ∑ b, weight a b * s a b = 0 := by
    have hproper : ∃ a : Fin n, a ∉ Q := by
      by_contra! h
      have hfull : Q = Finset.univ := Finset.eq_univ_of_forall h
      simp [hfull] at hQ
      omega
    obtain ⟨a, ha⟩ := hproper
    let t := tableOfFin s
    have htn := hsoft (a.val + 1) (by omega) a.isLt t
      (tableOfFin_symm s hm.1) (tableOfFin_diag s hm.2.1) (tableOfFin_row s hm.2.2)
      (tableOfFin_soft s a (fun b => hsupp a b (Or.inl ha)))
    rw [hEval s hm.1]
    have heval : (fun e : Edge n => t (e.val.1.val + 1) (e.val.2.val + 1)) =
        fun e : Edge n => s (firstLeg e) (secondLeg e) := by
      funext e
      exact tableOfFin_labels s (firstLeg e) (secondLeg e)
    rwa [heval] at htn
  have hAll := (LinearContact.linear_contact ℚ n weight (by omega) hweight hTest).2
  apply hA.eq_zero_of_forall_eval_eq_zero
  intro x
  let G := mappedGram (MvPolynomial.eval x)
  let k := chartLeg ℚ n
  let s (a b : Fin n) := 2 * dot G (k (a.val + 1)) (k (b.val + 1))
  have hsymm : G.IsSymm := mappedGram_symm _
  have hs (a b : Fin n) : s a b = s b a := by
    simp only [s, dot_comm hsymm (k (a.val + 1)) (k (b.val + 1))]
  have hd (a : Fin n) : s a a = 0 := by
    simp only [s, dot_eq_bilin, k, G, chartLeg_null _ (by omega : 4 ≤ n) _ (by omega : 1 ≤ a.val+1)
      (a.isLt : a.val + 1 ≤ n), mul_zero]
  have hsum0 : ∑ b : Fin n, k (b.val + 1) = 0 := by
    have hz := chartLeg_sum_word_zero ℚ (n := n) (W := List.range' 1 n) List.nodup_range'
      (fun d => List.mem_range'_1.mpr ⟨by omega, by have := d.isLt; omega⟩)
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have hset : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
      ext a
      simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
      omega
    rw [← List.sum_toFinset _ List.nodup_range', hset] at hz
    exact (sum_axis_labels (n + 1) k).trans hz
  have hRow (a : Fin n) : ∑ b, s a b = 0 := by
    simp only [s, dot_eq_bilin, ← Finset.mul_sum, ← map_sum, hsum0, map_zero, mul_zero]
  have hrs : MvPolynomial.eval (fun e : Edge n => s (firstLeg e) (secondLeg e)) A = 0 :=
    (hEval s hs).symm.trans (hAll s ⟨hs, hd, hRow⟩)
  have hev (e : Edge n) : s (firstLeg e) (secondLeg e) = x e := by
    have he := congrArg (fun f : Base n →+* ℚ => f (MvPolynomial.X e)) (pointEval_chart n x)
    simpa only [Residues.pointEval, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
      s, firstLeg, secondLeg, G, k] using he
  simpa only [hev] using hrs

end
end PionProjection.Contact
