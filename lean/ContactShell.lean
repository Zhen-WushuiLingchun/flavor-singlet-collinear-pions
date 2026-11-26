import ContactCharge
import FiniteEdges
import YMEYM.PionProjectionKinematics
import YMEYM.LinearDivisorCriterion255
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open FiniteEdges (edge edge_sum)
open MvPolynomial YMEYM.LinearDivisorCriterion255
open scoped BigOperators

noncomputable section

/-- Construct an on-shell table from the independent pair coordinates. -/
def shellRealize (r : ℕ) (x : Pair r → ℚ) (a b : Fin r) : ℚ :=
  MvPolynomial.eval x (shellS r a b)

theorem shellRealize_table (r : ℕ) (x : Pair r → ℚ) : IsTable r (shellRealize r x) := by
  refine ⟨?_, ?_⟩
  · intro a b
    have h : shellS r a b = shellS r b a := smallS_symm (r + 1) a b
    simp only [shellRealize, h]
  · intro a
    have h : shellS r a a = 0 := smallS_diag (r + 1) a
    simp only [shellRealize, h, map_zero]

theorem shellRealize_virtuality (r : ℕ) (hr : 3 ≤ r) (x : Pair r → ℚ) :
    virtuality r (shellRealize r x) = 0 := by
  have hsum : (∑ a, ∑ b, shellS r a b) = 0 := smallS_total (n := r+1) (by omega)
  simp_rw [virtuality, shellRealize, ← Finset.sum_div, ← map_sum, hsum, map_zero, zero_div]

theorem shellRealize_free (r : ℕ) (x : Pair r → ℚ) (e : Pair r) :
    shellRealize r x e.val.1 e.val.2 = x e := by
  have h : shellS r e.val.1 e.val.2 = X e := smallS_free (n := r+1) e.property.1 e.property.2
  simp [shellRealize, h]

theorem shellEval_realize (r : ℕ) (x : Pair r → ℚ) (p : ShellRing r) :
    shellEval r (shellRealize r x) p = MvPolynomial.eval x p := by
  simp only [shellEval, shellRealize_free]

theorem shellRealize_charge (r : ℕ) (x : Pair r → ℚ) (i : Fin r) :
    MvPolynomial.eval x (chargePoly r i) = charge r (shellRealize r x) i := by
  simp [chargePoly, charge, shellRealize]

/-- The omitted edge is fixed uniquely once the other pair values and the virtuality are fixed. -/
theorem shellRealize_from_table (r : ℕ) (hr : 3 ≤ r) (s : Fin r → Fin r → ℚ)
    (hs : IsTable r s) (hv : virtuality r s = 0) :
    shellRealize r (fun e => s e.val.1 e.val.2) = s := by
  let x (e : Pair r) := s e.val.1 e.val.2
  let u := shellRealize r x
  let z : Fin r := ⟨0, by omega⟩
  let o : Fin r := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  have hu : IsTable r u := shellRealize_table r x
  have huv : virtuality r u = 0 := shellRealize_virtuality r hr x
  have hn (a b : Fin r) (hab : a < b) (hfree : ¬ (a.val = 0 ∧ b.val = 1)) : u a b = s a b :=
    shellRealize_free r x ⟨(a,b), hab, hfree⟩
  have hp (a b : Fin r) : s a b - u a b = (s z o - u z o) * edge z o a b := by
    by_cases hzo' : a = z ∧ b = o
    · obtain ⟨rfl,rfl⟩ := hzo'
      simp [edge, FiniteEdges.indicator, hzo, Ne.symm hzo]
    by_cases hoz' : a = o ∧ b = z
    · obtain ⟨rfl,rfl⟩ := hoz'
      rw [hs.1 o z, hu.1 o z]
      simp [edge, FiniteEdges.indicator, hzo, Ne.symm hzo]
    have hsame : u a b = s a b := by
      rcases lt_trichotomy a b with hab | hab | hba
      · exact hn a b hab (by simpa [z, o, Fin.ext_iff] using hzo')
      · rw [hab, hu.2, hs.2]
      · rw [hu.1 a b, hs.1 a b]
        exact hn b a hba (by simpa [z, o, Fin.ext_iff, and_comm] using hoz')
    have hd : (edge z o a b : ℚ) = 0 := by
      rw [edge, FiniteEdges.indicator, FiniteEdges.indicator, FiniteEdges.indicator, FiniteEdges.indicator]
      split_ifs with h₁ h₂ h₃ h₄ <;> simp_all
    rw [hsame, hd, mul_zero, sub_self]
  have hv0 : ∑ a, ∑ b, (s a b - u a b) = 0 := by
    simp only [virtuality, ← Finset.sum_div] at hv huv
    have hs0 : ∑ a, ∑ b, s a b = 0 := (div_eq_zero_iff.mp hv).resolve_right (by norm_num)
    have hu0 : ∑ a, ∑ b, u a b = 0 :=
      (div_eq_zero_iff.mp huv).resolve_right (by norm_num)
    simp only [Finset.sum_sub_distrib, hs0, hu0, sub_zero]
  have hexp : (∑ a, ∑ b, (s a b - u a b)) = ∑ a, ∑ b, (s z o - u z o) * edge z o a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hp a b
  rw [hexp] at hv0
  simp_rw [← Finset.mul_sum, edge_sum] at hv0
  simp only [Finset.sum_add_distrib,
    show ∑ a, (FiniteEdges.indicator z a : ℚ) = 1 by simp [FiniteEdges.indicator],
    show ∑ a, (FiniteEdges.indicator o a : ℚ) = 1 by simp [FiniteEdges.indicator]] at hv0
  have heq : s z o - u z o = 0 := by linarith
  funext a b
  have h := hp a b
  rw [heq, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem chargePoly_linear (r : ℕ) (i : Fin r) :
    (chargePoly r i).totalDegree ≤ 1 ∧ constantCoeff (chargePoly r i) = 0 := by
  have hlin (a b : Fin r) : (shellS r a b).totalDegree ≤ 1 ∧ constantCoeff (shellS r a b) = 0 := by
    unfold shellS
    split
    · rw [← zero_sub]
      exact lin_sub lin_zero (lin_sum _ _ fun e _ => lin_X e)
    · apply lin_sum
      intro e _
      split
      · exact lin_X e
      · exact lin_zero
  unfold chargePoly
  rw [← zero_sub]
  exact lin_sub lin_zero (lin_sum _ _ fun j _ => hlin i j)

private theorem charges_separate {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) (hij : i ≠ j) :
    ∃ x : Pair r → ℚ, (MvPolynomial.eval x (chargePoly r i) = 1) ∧
      MvPolynomial.eval x (chargePoly r j) = 0 := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ : Finset (Fin r)) \ {i,j}).card by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hij]; omega)
  have hne : k ≠ i ∧ k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
  let t (a : Fin r) : ℚ := FiniteEdges.indicator i a - FiniteEdges.indicator k a
  have ht : ∑ a, t a = 0 := by simp [t, Finset.sum_sub_distrib, FiniteEdges.indicator]
  obtain ⟨s, hs, hv, hcharge⟩ := charge_map.{0}.2.2.1 r t hr ht
  let x (e : Pair r) := s e.val.1 e.val.2
  have hreal : shellRealize r x = s := shellRealize_from_table r hr s hs hv
  refine ⟨x, ?_, ?_⟩
  · rw [shellRealize_charge, hreal, hcharge]
    simp [t, FiniteEdges.indicator, Ne.symm hne.1]
  · rw [shellRealize_charge, hreal, hcharge]
    simp [t, FiniteEdges.indicator, Ne.symm hij, Ne.symm hne.2]

theorem chargePoly_ne_smul {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) (hne : i ≠ j) (a : ℚ) :
    chargePoly r i ≠ a • chargePoly r j := by
  obtain ⟨x, hi, hj⟩ := charges_separate hr i j hne
  intro h
  rw [h, smul_eq_C_mul, map_mul, eval_C, hj, mul_zero] at hi
  exact one_ne_zero hi.symm

theorem chargePoly_ne_zero {r : ℕ} (hr : 3 ≤ r) (i : Fin r) : chargePoly r i ≠ 0 := by
  have hcard : 1 < Fintype.card (Fin r) := by simpa using (show 1 < r by omega)
  have : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨j, hj⟩ := exists_ne i
  simpa using chargePoly_ne_smul hr i j (Ne.symm hj) 0

private theorem chargePoly_degree {r : ℕ} (hr : 3 ≤ r) (i : Fin r) : (chargePoly r i).totalDegree = 1 := by
  have hlin := chargePoly_linear r i
  by_contra hd
  have hz : (chargePoly r i).totalDegree = 0 := by have := hlin.1; omega
  have hc : chargePoly r i = C (constantCoeff (chargePoly r i)) := totalDegree_eq_zero_iff_eq_C.mp hz
  exact chargePoly_ne_zero hr i (by rw [hc, hlin.2, map_zero])

theorem contact_uniqueness_of_product (hprod : ContactProductContract) : ContactUniquenessContract := by
  intro r Δ hr he hdegree hbulk hskinny
  let T := ∏ i : Fin r, chargePoly r i
  have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => chargePoly_ne_zero (by omega) i
  have hTdeg : T.totalDegree = r := by
    have hproddeg (S : Finset (Fin r)) : (∏ i ∈ S, chargePoly r i).totalDegree = S.card := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi hS =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
          totalDegree_mul_of_isDomain (chargePoly_ne_zero (by omega) i)
            (Finset.prod_ne_zero_iff.mpr fun j _ => chargePoly_ne_zero (by omega) j),
          chargePoly_degree (by omega), hS, Nat.add_comm]
    simpa [T] using hproddeg Finset.univ
  obtain ⟨Q, hQ⟩ := hprod r Δ hr he hdegree hbulk hskinny
  change Δ = T * Q at hQ
  by_cases hzero : Q = 0
  · simp [hQ, hzero]
  have hd : r + Q.totalDegree ≤ 4 := by
    rwa [hQ, totalDegree_mul_of_isDomain hT hzero, hTdeg] at hdegree
  constructor
  · intro h6
    omega
  · intro h4
    have hz : Q.totalDegree = 0 := by omega
    have hc : Q = C (constantCoeff Q) := totalDegree_eq_zero_iff_eq_C.mp hz
    exact ⟨constantCoeff Q, (hQ.trans (congrArg (T * ·) hc)).trans (mul_comm _ _)⟩

end
end PionProjection.HiddenZeros
