import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualFourierArcCoefficients20261014
import YMEYM.ActualJetTraceWords20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyOddProperCurrent20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.CurrentPositionDictionary20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualArcEulerOddSplits20261015.lean`.
Original SHA-256 `ac9079c64b9a8c1c8407a95ec2942ba1676f19c9f8aff52cac1ba3f144becaaa`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ActualArcEulerOddSplits20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.PolynomialOddComposition20261014
open YMEYM.CayleyOddProperCurrent20261014
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.ActualCurrentTraceBridge20261014
open YMEYM.ArcOddSplits20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcProductCoefficient20261015

noncomputable section

theorem sum_splits_eq_oddSplits {α M : Type*} [AddCommMonoid M] (w : List α)
    (X : List (List α) → M) (h : ∀ p ∈ splits w, p ∉ oddSplits w → X p = 0) :
    ((splits w).map X).sum = ((oddSplits w).map X).sum := by
  unfold oddSplits
  rw [sum_map_filter_of_zero]
  intro p hp hP
  apply h p hp
  intro hmem
  unfold oddSplits at hmem
  rw [List.mem_filter, hP] at hmem
  exact Bool.false_ne_true hmem.2

section Construction

variable {K F ι P : Type*} [CommRing K] [Fintype F] [Fintype ι] [Fintype P]

theorem currentAtStage_stable (swap : F → F) (half : K) (Lint : Low (R := K) (A := F) (ι := ι))
    (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) (t : ℕ) (e : P →₀ ℕ) (he : degree e ≤ t + 1) :
    ∀ s, t ≤ s → ∀ a, (currentAtStage swap half Lint g omega hreg wave s a).coeff e =
      (currentAtStage swap half Lint g omega hreg wave t a).coeff e := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => intro a; rfl
  | succ s hts ih =>
    intro a
    change (currentStep swap half Lint g omega hreg (s + 2)
      (currentAtStage swap half Lint g omega hreg wave s) a).coeff e = _
    rw [currentStep_belowEq swap half Lint g omega hreg (s + 2) _ a e (by omega), ih a]

theorem properCurrent_proper_coefficient (swap : F → F) (half : K)
    (Lint : Low (R := K) (A := F) (ι := ι)) (g : ι → ι → K) (omega : ι → P → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → F → K) (a : F) (d : P →₀ ℕ) (hd : ProperPosition d) :
    (properCurrent swap half Lint g omega hreg wave a).coeff d =
      -(nonlinearPolynomial swap half Lint omega
        (truncatedFields (degree d) (properCurrent swap half Lint g omega hreg wave)) a).coeff d *
          properInverse g omega hreg d := by
  have h2 : 2 ≤ degree d := hd.1
  have hlt : degree d < Fintype.card P := hd.2.1
  obtain ⟨t, ht⟩ : ∃ t, degree d = t + 2 := ⟨degree d - 2, by omega⟩
  have hstab := currentAtStage_stable swap half Lint g omega hreg wave (t + 1) d (by omega)
    (Fintype.card P - 2) (by omega) a
  have htr : truncatedFields (t + 2) (currentAtStage swap half Lint g omega hreg wave t) =
      truncatedFields (degree d) (properCurrent swap half Lint g omega hreg wave) := by
    funext b
    apply MvPolynomial.ext
    intro e
    change (truncate (t + 2) _).coeff e = (truncate (degree d) _).coeff e
    rw [coefficient_truncate, coefficient_truncate, ht]
    split_ifs with he
    · unfold properCurrent
      rw [currentAtStage_stable swap half Lint g omega hreg wave t e (by omega)
        (Fintype.card P - 2) (by omega) b]
    · rfl
  change (currentAtStage swap half Lint g omega hreg wave (Fintype.card P - 2) a).coeff d = _
  rw [hstab]
  change (currentStep swap half Lint g omega hreg (t + 2)
    (currentAtStage swap half Lint g omega hreg wave t) a).coeff d = _
  rw [coefficient_currentStep, ite_eq_right (by omega), ite_eq_left ⟨by omega, hd⟩, zero_add, htr]

end Construction

section Fourier

variable {R ι : Type*} [CommRing R] [Fintype ι]

def fourierFrequency {P : Type*} (ii : R) (k : ι → P → R) : ι → P → R := fun mu x => ii * k mu x

def metricSquare (g : ι → ι → R) (K : ι → R) : R := ∑ mu, ∑ nu, g mu nu * K mu * K nu

theorem kineticChannel_fourierFrequency (g : ι → ι → R) (ii : R) (hii : ii * ii = -1)
    {P : Type*} [Fintype P] (k : ι → P → R) (d : P →₀ ℕ) :
    kineticChannel g (fourierFrequency ii k) d = metricSquare g (fun mu => momentumWeight (k mu) d) := by
  simp only [kineticChannel, metricSquare, momentumWeight, fourierFrequency]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro mu _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro nu _
  have h1 (rho : ι) : ∑ x, ii * k rho x * (d x : R) = ii * ∑ x, k rho x * (d x : R) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h1 mu, h1 nu]
  linear_combination (-(g mu nu * (∑ x, k mu x * (d x : R)) * (∑ x, k nu x * (d x : R)))) * hii

theorem blockMomentum_fourierFrequency {P : Type*} (ii : R) (k : ι → P → R) (w : List P) :
    blockMomentum (fourierFrequency ii k) w = fourierMomentum ii (blockMomentum k w) := by
  funext mu
  simp only [blockMomentum, fourierMomentum]
  exact List.sum_map_mul_left _ _ _

theorem neg_fourierMomentum (ii : R) (K : ι → R) :
    -fourierMomentum ii K = fourierMomentum ii (-K) := by
  funext mu
  simp [fourierMomentum]

variable {h : ℕ} [NeZero h]

theorem arc_kineticChannel (g : ι → ι → R) (ii : R) (hii : ii * ii = -1) (k : ι → Fin h → R)
    (i : Fin h) (m : ℕ) :
    kineticChannel g (fourierFrequency ii k) (pathDegree i m) =
      metricSquare g (blockMomentum k (pathWord id i m)) := by
  rw [kineticChannel_fourierFrequency g ii hii]
  exact congrArg (metricSquare g) (blockMomentum_arc k i m).symm

end Fourier

section Expansion

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem coeff_list_sum {σ : Type*} (l : List (MvPolynomial σ R)) (d : σ →₀ ℕ) :
    l.sum.coeff d = (l.map fun p => p.coeff d).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

theorem matrix_list_sum_apply {n α : Type*} [AddCommMonoid α] (l : List (Matrix n n α)) (a b : n) :
    l.sum a b = (l.map fun M => M a b).sum := by
  induction l with
  | nil => simp
  | cons M l ih => simp [ih]

theorem mode_root_coefficient (omega : ι → Fin h → R) (x : (Fin h × Fin h) → MvPolynomial (Fin h) R)
    (r : Slot ι) (M : Matrix (Fin h) (Fin h) (Jet (R := R) (A := Fin h × Fin h) (ι := ι)))
    (a b : Fin h) (d : Fin h →₀ ℕ) :
    (modeEvaluation omega x (rootDerivative r M a b)).coeff d =
      slotFreq r (fun mu => -positionWeight (omega mu) d) * (modeEvaluation omega x (M a b)).coeff d := by
  cases r with
  | field => simp [rootDerivative, slotFreq]
  | first mu =>
    simp only [rootDerivative, Matrix.neg_apply, matrixTotal, Matrix.of_apply, map_neg,
      actual_mode_total, slotFreq]
    rw [MvPolynomial.coeff_neg, coefficient_positionDeriv]
    ring
  | second mu nu =>
    simp only [rootDerivative, matrixTotal, Matrix.of_apply, actual_mode_total, slotFreq]
    rw [coefficient_positionDeriv, coefficient_positionDeriv]
    ring

theorem root_blockProduct (Ω : List (Fin h) → ι → R) (j : List (Fin h) → R) (root : Slot ι)
    (rest : List (Slot ι)) (p : List (List (Fin h))) (Ω0 : ι → R) :
    slotFreq root Ω0 * blockProduct Ω j rest p = cutVertex root rest (p.map Ω) Ω0 * (p.map j).prod := by
  have hz : ∀ (rest : List (Slot ι)) (p : List (List (Fin h))), rest.length = p.length →
      (List.zipWith (fun s w => slotFreq s (Ω w) * j w) rest p).prod =
        (List.zipWith slotFreq rest (p.map Ω)).prod * (p.map j).prod := by
    intro rest
    induction rest with
    | nil => intro p hp; cases p <;> simp_all
    | cons s rest ih =>
      intro p hp
      cases p with
      | nil => simp at hp
      | cons w p =>
        simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons]
        rw [ih p (by simpa using hp)]
        ring
  unfold blockProduct cutVertex
  rw [List.length_map]
  by_cases hl : p.length = rest.length
  · rw [ite_eq_left hl, ite_eq_left hl.symm, hz rest p hl.symm]
    ring
  · rw [ite_eq_right hl, ite_eq_right (Ne.symm hl)]
    ring

theorem swap_word_split_sums (ws : Words R ι) (P : List (List (List (Fin h))))
    (Ωp : List (List (Fin h)) → List (ι → R)) (jp : List (List (Fin h)) → R) (Ω0 : ι → R) :
    (ws.map fun t => t.1 * ((cyclicCuts [] t.2).map fun cut =>
        (P.map fun p => cutVertex cut.1 cut.2 (Ωp p) Ω0 * jp p).sum).sum).sum =
      (P.map fun p => listVertex ws (Ωp p) Ω0 * jp p).sum := by
  calc _ = (ws.map fun t => (P.map fun p =>
          t.1 * ((cyclicCuts [] t.2).map fun cut => cutVertex cut.1 cut.2 (Ωp p) Ω0).sum * jp p).sum).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        rw [list_sum_comm, ← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [mul_assoc, ← List.sum_map_mul_right]
    _ = (P.map fun p => (ws.map fun t =>
          t.1 * ((cyclicCuts [] t.2).map fun cut => cutVertex cut.1 cut.2 (Ωp p) Ω0).sum * jp p).sum).sum :=
        list_sum_comm _ _ _
    _ = _ := by
        congr 1
        apply List.map_congr_left
        intro p _
        unfold listVertex wordVertex
        rw [← List.sum_map_mul_right]

variable (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))

local notation "current" => actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave

local notation "Lint" => finiteCayleyInteraction (c := Fin h) g ii half third coupling cutoff

theorem mode_openWord_coefficient (ss : List (Slot ι)) (i : Fin h) (m : ℕ) :
    (modeEvaluation omega current (openWordValue ss i (advance i m))).coeff (pathDegree i m) =
      ((cyclicCuts [] ss).map fun cut => slotFreq cut.1 (-blockMomentum omega (pathWord id i m)) *
        (((cut.2.map fun s => actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s)).prod)
          i (advance i m)).coeff (pathDegree i m)).sum := by
  unfold openWordValue
  rw [matrix_list_sum_apply, List.map_map, map_list_sum, coeff_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cut _
  have hneg : (fun mu => -positionWeight (omega mu) (pathDegree i m)) =
      -blockMomentum omega (pathWord id i m) := by
    funext mu
    simp only [Pi.neg_apply, blockMomentum_arc]
  simp only [Function.comp_apply]
  rw [mode_root_coefficient, hneg]
  congr 1
  exact congrArg (fun M => (M i (advance i m)).coeff (pathDegree i m))
    (actual_evaluated_jet_word g ii half third coupling cutoff omega hreg cut.2)

theorem actual_Euler_arc_expansion (hhalf : 2 * half = 1) (i : Fin h) (m : ℕ) :
    actualEulerCoefficient half Lint omega current (advance i m, i) (pathDegree i m) =
      ((interactionTraceWords g ii half third coupling cutoff).map fun t =>
        t.1 * (modeEvaluation omega current (openWordValue t.2 i (advance i m))).coeff (pathDegree i m)).sum := by
  unfold actualEulerCoefficient
  rw [actual_Cayley_interaction_trace_words, actual_finite_trace_Euler half hhalf,
    map_list_sum, coeff_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul]
  have hc : modeEvaluation omega current (C t.1 : Jet (R := R) (A := Fin h × Fin h) (ι := ι)) =
      (C t.1 : MvPolynomial (Fin h) R) := by simp [modeEvaluation]
  rw [hc, MvPolynomial.coeff_C_mul]
  exact congrArg (fun M : Matrix (Fin h) (Fin h) (Jet (R := R) (A := Fin h × Fin h) (ι := ι)) =>
    t.1 * (modeEvaluation omega current (M i (advance i m))).coeff (pathDegree i m))
    (openEuler_cyclic_cuts (R := R) (c := Fin h) [] t.2)

theorem actual_Euler_arc_splits (hhalf : 2 * half = 1) (i : Fin h) (m : ℕ) (hm : m < h) :
    actualEulerCoefficient half Lint omega current (advance i m, i) (pathDegree i m) =
      ((splits (pathWord id i m)).map fun p =>
        listVertex (interactionTraceWords g ii half third coupling cutoff) (p.map (blockMomentum omega))
          (-blockMomentum omega (pathWord id i m)) * (p.map (endpointCoefficient current)).prod).sum := by
  rw [actual_Euler_arc_expansion g ii half third coupling cutoff omega hreg hhalf i m]
  simp only [mode_openWord_coefficient,
    actual_fourier_product_splits g ii half third coupling cutoff omega hreg hhalf _ i m hm]
  have hcut : ∀ (root : Slot ι) (rest : List (Slot ι)),
      slotFreq root (-blockMomentum omega (pathWord id i m)) *
        ((splits (pathWord id i m)).map (blockProduct (blockMomentum omega) (endpointCoefficient current) rest)).sum =
      ((splits (pathWord id i m)).map fun p => cutVertex root rest (p.map (blockMomentum omega))
        (-blockMomentum omega (pathWord id i m)) * (p.map (endpointCoefficient current)).prod).sum := by
    intro root rest
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    exact root_blockProduct _ _ root rest p _
  simp only [hcut]
  exact swap_word_split_sums _ _ (fun p => p.map (blockMomentum omega))
    (fun p => (p.map (endpointCoefficient current)).prod) _

theorem nonlinear_truncated_eq (r : ℕ) (a : Fin h × Fin h) (d : Fin h →₀ ℕ) (hd : degree d ≤ r) :
    (nonlinearPolynomial Prod.swap half Lint omega (truncatedFields r current) a).coeff d =
      actualEulerCoefficient half Lint omega current (Prod.swap a) d :=
  actual_Euler_coefficient_strict half _ omega (truncatedFields r current) current
    (truncate_belowEq r current)
    (truncate_zeroConstant r current (properCurrent_zeroConstant Prod.swap half _ g omega hreg cyclicWave))
    (properCurrent_zeroConstant Prod.swap half _ g omega hreg cyclicWave) (Prod.swap a)
    (actual_finite_Cayley_Euler_support g ii half third coupling cutoff (Prod.swap a)) d hd

theorem nonlinear_even_zero (hii : ii * ii = -1) (hhalf : 2 * half = 1) (r : ℕ) (a : Fin h × Fin h)
    (d : Fin h →₀ ℕ) (hd : Even (degree d)) :
    (nonlinearPolynomial Prod.swap half Lint omega (truncatedFields r current) a).coeff d = 0 :=
  nonlinearPolynomial_odd Prod.swap half hhalf _ omega _
    (truncatedFields_odd r _ (actual_Cayley_current_odd g ii half third coupling hii hhalf cutoff omega hreg cyclicWave))
    (actual_finite_Cayley_nonlinear_Euler_sign g ii half third coupling hii hhalf cutoff) a d hd

theorem endpointCoefficient_even_zero (hii : ii * ii = -1) (hhalf : 2 * half = 1) (u : List (Fin h))
    (hu : u.length % 2 = 0) : endpointCoefficient current u = 0 := by
  cases u with
  | nil => rfl
  | cons s w =>
    simp only [List.length_cons] at hu
    simp only [endpointCoefficient]
    exact actual_Cayley_current_even_coefficient_zero g ii half third coupling hii hhalf cutoff omega hreg
      cyclicWave _ _ (by rw [pathDegree_degree]; exact Nat.even_iff.mpr hu)

theorem actual_arc_interaction_Euler_oddSplits_frequency (hii : ii * ii = -1) (hhalf : 2 * half = 1)
    (hcutoff : h ≤ cutoff) (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m < h) :
    (nonlinearPolynomial Prod.swap half Lint omega (truncatedFields m current) (i, advance i m)).coeff
        (pathDegree i m) =
      ((oddSplits (pathWord id i m)).map fun p =>
        (kineticVertex g ii half (p.map (blockMomentum omega)) (-blockMomentum omega (pathWord id i m)) +
          coupling * l6Vertex g ii third (p.map (blockMomentum omega)) (-blockMomentum omega (pathWord id i m))) *
        (p.map (endpointCoefficient current)).prod).sum := by
  by_cases hodd : m % 2 = 1
  · rw [nonlinear_truncated_eq g ii half third coupling cutoff omega hreg m _ _
      (le_of_eq (pathDegree_degree i m))]
    change actualEulerCoefficient half Lint omega current (advance i m, i) (pathDegree i m) = _
    rw [actual_Euler_arc_splits g ii half third coupling cutoff omega hreg hhalf i m hmh,
      sum_splits_eq_oddSplits]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨hs, _, h3, _⟩ := mem_oddSplits.mp hp
      have hlen := splits_length_le hs
      rw [pathWord_length] at hlen
      rw [listVertex_interaction_proper _ _ _ _ _ _ _ _ (by rw [List.length_map]; exact h3)
        (by rw [List.length_map]; omega)]
    · intro p hp hnot
      show listVertex _ _ _ * _ = 0
      by_cases hall : ∀ b ∈ p, b.length % 2 = 1
      · have hpar := splits_parity hp hall
        rw [pathWord_length] at hpar
        have hne := ne_nil_of_mem_splits (pathWord_ne_nil id i (by omega)) hp
        have h3 : ¬ 3 ≤ p.length := fun h3 => hnot (mem_oddSplits.mpr ⟨hp, by omega, h3, hall⟩)
        rcases p with _ | ⟨u, _ | ⟨v, q⟩⟩
        · exact absurd rfl hne
        · simp only [List.map_cons, List.map_nil]
          rw [listVertex_interaction_single, zero_mul]
        · exfalso
          simp only [List.length_cons] at hpar h3
          omega
      · obtain ⟨b, hb, hbodd⟩ : ∃ b ∈ p, b.length % 2 ≠ 1 := by
          by_contra hcon
          apply hall
          intro b hb
          by_contra hne
          exact hcon ⟨b, hb, hne⟩
        have hz := endpointCoefficient_even_zero g ii half third coupling cutoff omega hreg hii hhalf b
          (by omega)
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, hz⟩), mul_zero]
  · rw [oddSplits_eq_nil_of_even (w := pathWord id i m) (by rw [pathWord_length]; omega),
      List.map_nil, List.sum_nil]
    exact nonlinear_even_zero g ii half third coupling cutoff omega hreg hii hhalf m _ _
      (by rw [pathDegree_degree]; exact Nat.even_iff.mpr (by omega))

end Expansion

section Momentum

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem actual_arc_interaction_Euler_oddSplits_momentum (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ) (hcutoff : h ≤ cutoff)
    (k : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g (fourierFrequency ii k) d))
    (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m < h) :
    (nonlinearPolynomial Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
        (fourierFrequency ii k)
        (truncatedFields m (actualCayleyCurrent g ii half third coupling cutoff
          (fourierFrequency ii k) hreg cyclicWave)) (i, advance i m)).coeff (pathDegree i m) =
      ((oddSplits (pathWord id i m)).map (fun p =>
        (V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) +
          coupling * V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m))) *
        (p.map (endpointCoefficient (actualCayleyCurrent g ii half third coupling cutoff
          (fourierFrequency ii k) hreg cyclicWave))).prod)).sum := by
  rw [actual_arc_interaction_Euler_oddSplits_frequency g ii half third coupling cutoff
    (fourierFrequency ii k) hreg hii hhalf hcutoff i m hm hmh]
  congr 1
  apply List.map_congr_left
  intro p _
  have hmap : p.map (blockMomentum (fourierFrequency ii k)) =
      (p.map (blockMomentum k)).map (fourierMomentum ii) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_fourierFrequency ii k u
  rw [hmap, blockMomentum_fourierFrequency, neg_fourierMomentum]
  rfl

theorem pathDegree_proper (i : Fin h) {m : ℕ} (h2 : 2 ≤ m) (hmh : m < h) :
    ProperPosition (pathDegree i m) := by
  refine ⟨by rw [pathDegree_degree]; exact h2, by rw [pathDegree_degree, Fintype.card_fin]; exact hmh, ?_⟩
  intro j
  have hle := Finsupp.le_def.mp (zpath_le_top (cycleEquiv h i) (m := m) (by omega)) (cycleEquiv h j)
  rw [← push_path, pushDegree_apply, Equiv.symm_apply_apply,
    YMEYM.CyclicCurrentTraceAssembly20261014.topDegree_apply] at hle
  exact hle

theorem actual_arc_current_BG_equation (g : ι → ι → R) (ii half third coupling : R)
    (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ) (hcutoff : h ≤ cutoff)
    (k : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g (fourierFrequency ii k) d))
    (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m < h) :
    metricSquare g (blockMomentum k (pathWord id i m)) *
        endpointCoefficient (actualCayleyCurrent g ii half third coupling cutoff
          (fourierFrequency ii k) hreg cyclicWave) (pathWord id i m) =
      -((oddSplits (pathWord id i m)).map (fun p =>
        (V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) +
          coupling * V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m))) *
        (p.map (endpointCoefficient (actualCayleyCurrent g ii half third coupling cutoff
          (fourierFrequency ii k) hreg cyclicWave))).prod)).sum := by
  have hd := pathDegree_proper i (m := m) (by omega) hmh
  have hinv := properInverse_channel g (fourierFrequency ii k) hreg _ hd
  rw [← actual_arc_interaction_Euler_oddSplits_momentum g ii half third coupling hii hhalf cutoff hcutoff
    k hreg i m hm hmh, endpointCoefficient_arc _ i (by omega : 0 < m), actualCayleyCurrent,
    properCurrent_proper_coefficient _ _ _ _ _ hreg _ _ _ hd, pathDegree_degree,
    ← arc_kineticChannel g ii hii k i m,
    show ∀ a b c : R, a * (-b * c) = -b * (a * c) from fun a b c => by ring, hinv, mul_one]

end Momentum

end

end YMEYM.ActualArcEulerOddSplits20261015

