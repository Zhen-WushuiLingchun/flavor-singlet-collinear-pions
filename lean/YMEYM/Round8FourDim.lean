import YMEYM.Round8Supplement
import YMEYM.Round8SoftAvoidance

/-! The principal open set of Appendix B and the degree-four lift to the
rational Mandelstam row quotient. -/
set_option autoImplicit false

namespace PionProjection.FourDim

open YMEYM EndgameFrame262 FourDChart268Chart
open scoped BigOperators

attribute [local instance] ConstrainedGramActual.optionLinearOrder

private theorem eval_quadruple_det {h : ℕ} (x : Fin h × Fin 4 → Kbar)
    (f : Fin 4 ↪ Option (Fin h)) :
    MvPolynomial.aeval x
      (Matrix.of fun a b => mom h (f a) b : Matrix (Fin 4) (Fin 4) (Comp h)).det =
      (Matrix.of fun a b => chartLeg x (f a) b : Matrix (Fin 4) (Fin 4) Kbar).det := by
  rw [AlgHom.map_det]
  congr 1
  ext a b
  exact congrFun (aeval_momentum_eq_chartLeg x (f a)) b

private theorem eval_pair {h : ℕ} (x : Fin h × Fin 4 → Kbar) (o o' : Option (Fin h)) :
    MvPolynomial.aeval x (Matrix.toBilin' (gramC h) (mom h o) (mom h o')) =
      splitForm (chartLeg x o) (chartLeg x o') := by
  have hm (t : Option (Fin h)) (b : Fin 4) : MvPolynomial.aeval x (mom h t b) = chartLeg x t b :=
    congrFun (aeval_momentum_eq_chartLeg x t) b
  have hg (a b : Fin 4) : MvPolynomial.aeval x (gramC h a b) = NullShiftDomain.gram a b := by
    simp [gramC]
  simp only [splitForm, Matrix.toBilin'_apply, map_sum, map_mul, hm, hg]

private theorem det_ne_zero_iff_independent {h : ℕ} (p : Option (Fin h) → Fin 4 → Kbar)
    (f : Fin 4 ↪ Option (Fin h)) :
    (Matrix.of fun a b => p (f a) b : Matrix (Fin 4) (Fin 4) Kbar).det ≠ 0 ↔
      LinearIndependent Kbar (fun a => p (f a)) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_rows_iff_isUnit.symm

theorem genericLocusContract : GenericLocusContract := by
  intro h x
  simp only [genericPoly, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies, eval_quadruple_det, det_ne_zero_iff_independent]
  constructor
  · rintro ⟨hquad, hpair⟩
    constructor
    · intro S hS
      let e := S.equivFinOfCardEq hS
      let f : Fin 4 ↪ Option (Fin h) := ⟨fun t => (e.symm t).1,
        Subtype.val_injective.comp e.symm.injective⟩
      exact (linearIndependent_equiv e.symm).mp (hquad f)
    · intro o o' hne
      simpa only [ite_eq_right hne, eval_pair] using hpair o o'
  · intro hgen
    constructor
    · intro f
      exact SoftShift.independent_four_of_injective hgen.1 f f.injective (Fintype.card_fin 4)
    · intro o o'
      by_cases heq : o = o'
      · simp [heq]
      · simpa only [ite_eq_right heq, eval_pair] using hgen.2 o o' heq

theorem genericNotInShellContract : GenericNotInShellContract := by
  intro h hh hmem
  obtain ⟨p₀, hnull₀, hcons₀, hgen₀⟩ := SoftShift.genericExistsContract Kbar (h + 1) (by omega)
  let e : Option (Fin h) ≃ Fin (h + 1) := Fintype.equivOfCardEq (by simp)
  let p (o : Option (Fin h)) := p₀ (e o)
  have hnull (o : Option (Fin h)) : splitForm (p o) (p o) = 0 := by
    change ConservedKinematicDomain.metric (p o) (p o) = 0
    rw [ConservedKinematicDomain.metric_eq_B]
    exact hnull₀ (e o)
  have hcons : ∑ o, p o = 0 :=
    (Fintype.sum_equiv e p p₀ (fun _ => rfl)).trans hcons₀
  have hgen : SoftShift.Generic splitForm p := by
    constructor
    · intro S hS
      exact SoftShift.independent_four_of_injective hgen₀.1 (fun t : ↥S => e t.1)
        (e.injective.comp Subtype.val_injective) (by simpa using hS)
    · intro i j hij
      exact hgen₀.2 (e i) (e j) (e.injective.ne hij)
  let x (i : Fin h × Fin 4) := p (some i.1) i.2
  have hfinal : -(∑ i : Fin h, p (some i)) = p none := by
    rw [Fintype.sum_option] at hcons
    exact (eq_neg_of_add_eq_zero_left hcons).symm
  have hchart : chartLeg x = p := by
    funext o
    cases o with
    | none => exact hfinal
    | some i => rfl
  have hx : x ∈ MvPolynomial.zeroLocus Kbar (shell h) := by
    apply (FixedSumJacobian.mem_zeroLocus (ι := Fin h) (NullShiftDomain.gram (K := Kbar)) 0
      (fun i => p (some i))).mpr
    have hlast : FixedSumJacobian.finalMomentum (0 : Fin 4 → Kbar) (fun i => p (some i)) =
        p none := by
      simpa only [FixedSumJacobian.finalMomentum, zero_sub] using hfinal
    exact ⟨by rw [hlast]; exact hnull none, fun i => hnull (some i)⟩
  apply (genericLocusContract h x).mpr (hchart.symm ▸ hgen)
  exact hx _ hmem

theorem fourDimLiftContract : FourDimLiftContract := by
  intro h pc hh hdeg hvan
  refine contact_lift h (by omega) pc hdeg ⟨genericPoly h, genericNotInShellContract h hh, ?_⟩
  intro x hx hnonzero
  obtain ⟨hnull, hcons⟩ := shell_point x hx
  rw [aeval_raw_eq_physTable]
  exact hvan (chartLeg x) hnull hcons ((genericLocusContract h x).mp hnonzero)

theorem shiftRouteContract : ShiftRouteContract := by
  intro h pc hh hdeg hvan
  refine fourDimLiftContract h pc (by omega) hdeg ?_
  intro p hnull hcons hgen
  have hrank : Module.finrank Kbar (Fin 4 → Kbar) = 4 := by simp
  have hcard : 7 ≤ Fintype.card (Option (Fin h)) := by
    simpa using Nat.add_le_add_right hh 1
  obtain ⟨a, ha⟩ := SoftShift.commonShiftContract Kbar (Fin 4 → Kbar) (Option (Fin h))
    splitForm p none hrank hcard gram_symm hnull hcons hgen
  let G := NullShiftDomain.gram (K := Kbar)
  have hdeg' : (MvPolynomial.aeval (shiftTable G p a) pc).natDegree ≤ 8 :=
    (natDegree_aeval_le _ 2 (natDegree_shiftTable_le G p a) pc).trans (by omega)
  have hzero := SoftShift.eq_zero_of_soft_factors a none _ hcard ha.2.1 ha.2.2.1
    (hvan p a hnull hcons hgen ha) hdeg'
  have h0 := congrArg (Polynomial.eval (0 : Kbar)) hzero
  simpa only [G, splitForm, aeval_shiftTable_eval_zero, Polynomial.eval_zero] using h0

end PionProjection.FourDim
