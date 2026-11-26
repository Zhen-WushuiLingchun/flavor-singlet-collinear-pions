import YMEYM.BGActualPolynomialNumerator20261008
import YMEYM.FinitePairChannelDivisors20261008

/-! Homogeneous numerators and the SAME squarefree denominator after the sole
finite-total-pair-zero substitution. No row/Gram relations and no original
integral/BG comparison are added. The raw phase and zeta2 remain literal. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section
namespace YMEYM.BGCommonDenominator20261008
open scoped BigOperators
open MvPolynomial
open ActualPeriodTransport20261007 ActualSubtreeClusters20261008 ActualClusterDivisors20261008
open ActualPeriodCommonDenominator20261008 FinitePairQuotient20261008 FinitePairChannelDivisors20261008
open BGActualPolynomialNumerator20261008 BGActualReference20261008 BGRawPhase20261008

/-! Generic homogeneous-component extraction follows the accepted 267 pointwise
argument, now with arbitrary degree and ordinary nonzero scalars. -/
theorem eval_mul_homogeneous {σ : Type*} (P : MvPolynomial σ ℂ) (d : ℕ)
    (hP : P.IsHomogeneous d) (c : ℂ) (s : σ → ℂ) :
    eval (fun a => c*s a) P = c^d * eval s P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval_sum, eval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hdeg : n.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hn)
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ a ∈ n.support, n a = d from hdeg]
  ring

theorem eval_scaled_components {σ : Type*} (P : MvPolynomial σ ℂ) (s : σ → ℂ) (c : ℂ) :
    eval (fun a => c*s a) P = ∑ j ∈ Finset.range (P.totalDegree+1),
      c^j * eval s (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    eval_mul_homogeneous _ j (homogeneousComponent_isHomogeneous j P) c s)

/-- At a scaling-stable point, selecting the genuine degree-d homogeneous
component preserves the polynomial's value. -/
theorem eval_homogeneous_component_of_scaling {σ : Type*} (P : MvPolynomial σ ℂ)
    (s : σ → ℂ) (d : ℕ)
    (hscale : ∀ c : ℂ, c ≠ 0 → eval (fun a => c*s a) P = c^d * eval s P) :
    eval s (homogeneousComponent d P) = eval s P := by
  let F : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree+1),
    Polynomial.C (eval s (homogeneousComponent j P)) * Polynomial.X^j -
      Polynomial.C (eval s P) * Polynomial.X^d
  have hroot : ∀ c : ℂ, c ≠ 0 → Polynomial.IsRoot F c := by
    intro c hc
    have hs := hscale c hc
    rw [eval_scaled_components] at hs
    change Polynomial.eval c F = 0
    simp only [F, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hm : (∑ j ∈ Finset.range (P.totalDegree+1),
        eval s (homogeneousComponent j P) * c^j) =
        ∑ j ∈ Finset.range (P.totalDegree+1), c^j * eval s (homogeneousComponent j P) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hm, hs, mul_comm]
    exact sub_self _
  have hinfinite : {c : ℂ | Polynomial.IsRoot F c}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n:ℂ)+1) ?_ ?_
    · intro n m h
      exact Nat.cast_injective (add_right_cancel h)
    · intro n
      exact hroot _ (Nat.cast_add_one_ne_zero n)
  have hz := Polynomial.eq_zero_of_infinite_isRoot F hinfinite
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff d) hz
  simp only [F, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, Finset.sum_ite_eq,
    ite_true] at hc
  by_cases hd : d < P.totalDegree+1
  · simpa only [Finset.mem_range, hd, ite_true, sub_eq_zero] using hc
  · have hproj : homogeneousComponent d P = 0 := homogeneousComponent_eq_zero d P (by omega)
    rw [hproj, map_zero]
    have hP : eval s P = 0 := by
      simpa only [Finset.mem_range, hd, ite_false, zero_sub, neg_eq_zero] using hc
    exact hP.symm

def numeratorDegree (m : ℕ) (w : Fin 3) : ℕ := w.val + (Fintype.card (ProperCluster m)-m)

theorem original_delta_scaling (m : ℕ) (c : ℂ) (s : CommonParameter m) :
    eval (c • s) (commonDenominator m) =
      c^(Fintype.card (ProperCluster m)) * eval s (commonDenominator m) := by
  exact eval_mul_homogeneous _ _ (commonDenominator_homogeneous m) c s

theorem original_delta_scaled_ne_zero {m : ℕ} (c : ℂ) (hc : c ≠ 0) (s : CommonParameter m)
    (hs : eval s (commonDenominator m) ≠ 0) :
    eval (c • s) (commonDenominator m) ≠ 0 := by
  rw [original_delta_scaling]
  exact mul_ne_zero (pow_ne_zero _ hc) hs

theorem cleared_weight_power {m : ℕ} (w : Fin 3) (c : ℂ) (hc : c ≠ 0) :
    c^((w.val:ℤ)-(m:ℤ)) * c^(Fintype.card (ProperCluster m)) = c^(numeratorDegree m w) := by
  have hm := dimension_le_all_cluster_card m
  rw [← zpow_natCast c (Fintype.card (ProperCluster m)), ← zpow_add₀ hc,
    ← zpow_natCast c (numeratorDegree m w)]
  congr 1
  dsimp [numeratorDegree]
  omega

/-- A genuine rational reference with proved scaling and a proved polynomial
presentation can be represented by its correctly graded homogeneous component. -/
theorem homogeneous_numerator_of_actual_scaling {m : ℕ} (w : Fin 3) (f : CommonParameter m → ℂ)
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ s, f (c • s) = c^((w.val:ℤ)-(m:ℤ)) * f s)
    (hpoly : ∃ P : PairPolynomial m, ∀ s, eval s (commonDenominator m) ≠ 0 →
      eval s P = f s * eval s (commonDenominator m)) : ∃ N : PairPolynomial m,
      N.IsHomogeneous (numeratorDegree m w) ∧ ∀ s : CommonParameter m,
        eval s (commonDenominator m) ≠ 0 →
        eval s N = f s * eval s (commonDenominator m) := by
  obtain ⟨P,hP⟩ := hpoly
  refine ⟨homogeneousComponent (numeratorDegree m w) P,
    homogeneousComponent_isHomogeneous _ _,?_⟩
  intro s hs
  have hproj := eval_homogeneous_component_of_scaling P s (numeratorDegree m w) (fun c hc => ?_)
  · rw [hproj]
    exact hP s hs
  · change eval (c • s) P = c^(numeratorDegree m w) * eval s P
    rw [hP (c • s) (original_delta_scaled_ne_zero c hc s hs), hP s hs,
      hscale c hc s, original_delta_scaling]
    rw [show c^((w.val:ℤ)-(m:ℤ)) * f s *
          (c^(Fintype.card (ProperCluster m))*eval s (commonDenominator m)) =
        (c^((w.val:ℤ)-(m:ℤ)) * c^(Fintype.card (ProperCluster m))) *
          (f s * eval s (commonDenominator m)) by ring,
      cleared_weight_power w c hc]


/-- Arbitrary second words, with j=0 the field-theory component and j=1
its weight-two component. This is the literal amputated numerator, before phase/zeta. -/
def literalComponent {m : ℕ} (B : List ℕ) (j : Fin 2) (s : CommonParameter m) : ℂ :=
  if j.val=0 then (YMEYM.DiskPeriodBG.numer (BGCommonPairDictionary20261008.bgTable s)
    (BGCommonPairDictionary20261008.domainWord m) B).1 else
    (YMEYM.DiskPeriodBG.numer (BGCommonPairDictionary20261008.bgTable s)
      (BGCommonPairDictionary20261008.domainWord m) B).2

def literalWeight (j : Fin 2) : Fin 3 := ⟨2*j.val,by have h := j.isLt; omega⟩

theorem literalComponent_scaling {m : ℕ} (B : List ℕ) (j : Fin 2) (c : ℂ) (hc : c ≠ 0)
    (s : CommonParameter m) :
    literalComponent B j (c • s) = c^(((literalWeight j).val:ℤ)-(m:ℤ)) * literalComponent B j s := by
  open BGCommonPairDictionary20261008 YMEYM.DiskPeriodBG in
  have hn := YMEYM.DiskPeriodHomogeneity.numer_scale c hc (bgTable s) (domainWord m) B
  have h0 : 2-((BGCommonPairDictionary20261008.domainWord m).length:ℤ) = -(m:ℤ) := by
    simp only [BGCommonPairDictionary20261008.domainWord,List.length_range',Nat.cast_add,Nat.cast_ofNat]
    omega
  have h2 : 4-((BGCommonPairDictionary20261008.domainWord m).length:ℤ) = 2-(m:ℤ) := by
    simp only [BGCommonPairDictionary20261008.domainWord,List.length_range',Nat.cast_add,Nat.cast_ofNat]
    omega
  rw [h0,h2,← BGCommonPairDictionary20261008.bgTable_smul] at hn
  fin_cases j <;> simp [literalComponent,literalWeight,hn]

/-- BOTH literal components have homogeneous polynomial numerators over Δ,
for any second word B. The root may vanish: it is amputated in `numer`. -/
theorem literal_BG_homogeneous_numerator_exists (m : ℕ) (B : List ℕ) (j : Fin 2) :
    ∃ N : PairPolynomial m, N.IsHomogeneous (numeratorDegree m (literalWeight j)) ∧
      ∀ s, eval s (commonDenominator m) ≠ 0 →
        eval s N = literalComponent B j s * eval s (commonDenominator m) := by
  apply homogeneous_numerator_of_actual_scaling (literalWeight j) (literalComponent B j)
    (literalComponent_scaling B j)
  obtain ⟨N₀,N₂,hN⟩ := literal_BG_polynomial_numerators m B
  by_cases hj : j.val=0
  · exact ⟨N₀,fun s hs => by simpa only [literalComponent,hj,ite_true] using (hN s hs).1⟩
  · exact ⟨N₂,fun s hs => by simpa only [literalComponent,hj,ite_false] using (hN s hs).2⟩

/-- Same literal components after the sole total-pair-zero substitution;
the actual free Δ is squarefree by the accepted channel-prime dictionary. -/
theorem literal_BG_total_zero_homogeneous_numerator_exists (m : ℕ) (B : List ℕ) (j : Fin 2) :
    ∃ N : FreePolynomial m, N.IsHomogeneous (numeratorDegree m (literalWeight j)) ∧
      ∀ q, eval q (freeDenominator m) ≠ 0 →
        literalComponent B j (totalZeroTableMap m q) = eval q N / eval q (freeDenominator m) := by
  obtain ⟨N,hN,hEval⟩ := literal_BG_homogeneous_numerator_exists m B j
  refine ⟨totalSubstitution m N,totalSubstitution_homogeneous N hN,?_⟩
  intro q hq
  have hD : eval (totalZeroTableMap m q) (commonDenominator m) ≠ 0 := by
    rw [← totalSubstitution_eval,totalSubstitution_commonDenominator]
    exact hq
  rw [totalSubstitution_eval]
  have hd : eval q (freeDenominator m) = eval (totalZeroTableMap m q) (commonDenominator m) := by
    rw [← totalSubstitution_eval,totalSubstitution_commonDenominator]
  rw [hd]
  exact (eq_div_iff hD).mpr (hEval _ hD).symm

/-- The raw phase and actual zeta2 factors are retained for all original Hamilton orders. -/
theorem raw_BG_homogeneous_numerator_exists {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (w : Fin 3) : ∃ N : PairPolynomial m,
      N.IsHomogeneous (numeratorDegree m w) ∧ ∀ s : CommonParameter m,
        eval s (commonDenominator m) ≠ 0 →
        eval s N = rawBGCoefficient s Q w * eval s (commonDenominator m) :=
  homogeneous_numerator_of_actual_scaling w (fun s => rawBGCoefficient s Q w)
    (fun c hc s => rawBGCoefficient_smul c hc s Q w) (raw_BG_polynomial_numerator_exists Q w)

/-- A fixed representative, derived from the finite actual recursion. -/
def bgNumerator {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) : PairPolynomial m :=
  (raw_BG_homogeneous_numerator_exists Q w).choose

theorem bgNumerator_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    (bgNumerator Q w).IsHomogeneous (numeratorDegree m w) :=
  (raw_BG_homogeneous_numerator_exists Q w).choose_spec.1

theorem bgNumerator_eval {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3)
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    eval s (bgNumerator Q w) = rawBGCoefficient s Q w * eval s (commonDenominator m) :=
  (raw_BG_homogeneous_numerator_exists Q w).choose_spec.2 s hs

theorem actual_BG_common_denominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3)
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    rawBGCoefficient s Q w = eval s (bgNumerator Q w) / eval s (commonDenominator m) := by
  exact (eq_div_iff hs).mpr (bgNumerator_eval Q w s hs).symm

def freeBGNumerator {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) : FreePolynomial m :=
  totalSubstitution m (bgNumerator Q w)

theorem freeBGNumerator_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    (freeBGNumerator Q w).IsHomogeneous (numeratorDegree m w) :=
  totalSubstitution_homogeneous _ (bgNumerator_homogeneous Q w)

/-- SAME squarefree Δ in the coordinate ring imposing ONLY total finite pair sum zero. -/
theorem actual_BG_total_zero_common_denominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (w : Fin 3) (q : FreeParameter m) (hq : eval q (freeDenominator m) ≠ 0) :
    rawBGCoefficient (totalZeroTableMap m q) Q w =
      eval q (freeBGNumerator Q w) / eval q (freeDenominator m) := by
  have hD : eval (totalZeroTableMap m q) (commonDenominator m) ≠ 0 := by
    rw [← totalSubstitution_eval, totalSubstitution_commonDenominator]
    exact hq
  rw [actual_BG_common_denominator Q w _ hD]
  rw [freeBGNumerator, totalSubstitution_eval]
  congr 1
  rw [← totalSubstitution_eval, totalSubstitution_commonDenominator]

/-- The chosen ambient and quotient denominators are proved squarefree, not assumed. -/
theorem actual_BG_denominators_squarefree (m : ℕ) :
    Squarefree (commonDenominator m) ∧ Squarefree (freeDenominator m) :=
  ⟨commonDenominator_squarefree m, freeDenominator_squarefree m⟩

end YMEYM.BGCommonDenominator20261008
