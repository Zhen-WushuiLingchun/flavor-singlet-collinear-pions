import YMEYM.FiniteCornerPeano20261005
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial blocks of the actual finite-corner Peano jet. Coefficients
are obtained by evaluating the genuine complex continuous linear maps on
the standard coordinate basis. All actual Mellin origin integrals remain. -/
noncomputable section
namespace YMEYM.CornerPolynomialBlocks20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
open MvPolynomial
open YMEYM.FiniteCornerParameters20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerPeano20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m l : ℕ}

def standardVector (j : Fin m) : ParameterSpace m := Pi.single j 1

theorem standardVector_decomposition (q : ParameterSpace m) :
    q = ∑ j : Fin m, q j • standardVector j := by
  ext k
  simp [standardVector, Pi.single_apply]

def linearPolynomial (L : ParameterSpace m →L[ℂ] ℂ) : MvPolynomial (Fin m) ℂ :=
  ∑ j : Fin m, C (L (standardVector j)) * X j

theorem eval_linearPolynomial (L : ParameterSpace m →L[ℂ] ℂ) (q : ParameterSpace m) :
    eval q (linearPolynomial L) = L q := by
  conv_rhs => rw [standardVector_decomposition q]
  simp [linearPolynomial, map_sum, map_smul, mul_comm]

theorem linearPolynomial_homogeneous (L : ParameterSpace m →L[ℂ] ℂ) :
    (linearPolynomial L).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X _ _)

def bilinearPolynomial (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    MvPolynomial (Fin m) ℂ :=
  ∑ j : Fin m, ∑ k : Fin m,
    C (B (standardVector j) (standardVector k)) * X j * X k

theorem eval_bilinearPolynomial
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) (q : ParameterSpace m) :
    eval q (bilinearPolynomial B) = B q q := by
  conv_rhs => rw [standardVector_decomposition q]
  simp [bilinearPolynomial, map_sum, map_smul, Finset.mul_sum,
    mul_left_comm, mul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem bilinearPolynomial_homogeneous
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    (bilinearPolynomial B).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  exact (isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X ℂ k)

def exponentPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (i : ι) :
    MvPolynomial (Fin m) ℂ :=
  linearPolynomial ((ContinuousLinearMap.proj i).comp σ)

omit [Fintype ι] [DecidableEq ι] in
theorem eval_exponentPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (i : ι)
    (q : ParameterSpace m) : eval q (exponentPolynomial σ i) = σ q i := by
  simpa [exponentPolynomial] using
    eval_linearPolynomial ((ContinuousLinearMap.proj i).comp σ) q

omit [Fintype ι] [DecidableEq ι] in
theorem exponentPolynomial_homogeneous (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (i : ι) :
    (exponentPolynomial σ i).IsHomogeneous 1 :=
  linearPolynomial_homogeneous _

def block0 (f : ParameterSpace m → (ι → ℝ) → ℂ) : MvPolynomial (Fin m) ℂ :=
  C (f 0 (fun _ => 0))

def block1 (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (L : ParameterSpace m →L[ℂ] ℂ) :
    MvPolynomial (Fin m) ℂ :=
  linearPolynomial L + ∑ i : ι,
    C (subsetMellinIntegral {i} (f 0) (σ 0)) * exponentPolynomial σ i

def block2 (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    MvPolynomial (Fin m) ℂ :=
  bilinearPolynomial B +
    (∑ i : ι, exponentPolynomial σ i * linearPolynomial (actualSingletonDerivative σ f Fq i)) +
    ∑ S ∈ Finset.univ.powersetCard 2,
      C (subsetMellinIntegral S (f 0) (σ 0)) * ∏ i ∈ S, exponentPolynomial σ i

omit [Fintype ι] [DecidableEq ι] in
theorem block0_homogeneous (f : ParameterSpace m → (ι → ℝ) → ℂ) :
    (block0 f).IsHomogeneous 0 := isHomogeneous_C _ _

theorem block1_homogeneous (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (L : ParameterSpace m →L[ℂ] ℂ) :
    (block1 σ f L).IsHomogeneous 1 := by
  exact (linearPolynomial_homogeneous L).add
    (IsHomogeneous.sum _ _ _ (fun i _ => (exponentPolynomial_homogeneous σ i).C_mul _))

theorem block2_homogeneous (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    (block2 σ f Fq B).IsHomogeneous 2 := by
  unfold block2
  apply IsHomogeneous.add
  · exact (bilinearPolynomial_homogeneous B).add
      (IsHomogeneous.sum _ _ _ (fun i _ =>
        (exponentPolynomial_homogeneous σ i).mul (linearPolynomial_homogeneous _)))
  · apply IsHomogeneous.sum
    intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hp := IsHomogeneous.prod S (exponentPolynomial σ) (fun _ => 1)
      (fun i _ => exponentPolynomial_homogeneous σ i)
    simpa [hcard] using hp.C_mul (subsetMellinIntegral S (f 0) (σ 0))

theorem actualPolynomial_eq_blocks (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) (q : ParameterSpace m) :
    actualCornerPeanoPolynomial σ f Fq L B q =
      eval q (block0 f) + eval q (block1 σ f L) + eval q (block2 σ f Fq B) := by
  rw [actualCornerPeanoPolynomial_eq]
  simp only [block0, block1, block2, map_add, map_sum, map_mul, eval_C,
    eval_linearPolynomial, eval_bilinearPolynomial, eval_exponentPolynomial, map_prod]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp_rw [mul_comm (subsetMellinIntegral _ _ _)]
  ring

theorem block_evaluation_scaling (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (a : ℂ) (s : ParameterSpace m) :
    eval (a • s) (block0 f) = eval s (block0 f) ∧
    eval (a • s) (block1 σ f L) = a * eval s (block1 σ f L) ∧
    eval (a • s) (block2 σ f Fq B) = a ^ 2 * eval s (block2 σ f Fq B) := by
  have hp (S : Finset ι) :
      (∏ i ∈ S, σ (a • s) i) = a ^ S.card * ∏ i ∈ S, σ s i := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const]
  refine ⟨by simp [block0], ?_, ?_⟩
  · simp only [block1, map_add, map_sum, map_mul, eval_C,
      eval_linearPolynomial, eval_exponentPolynomial, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [block2, map_add, map_sum, map_mul, eval_C, map_prod,
      eval_bilinearPolynomial, eval_linearPolynomial, eval_exponentPolynomial]
    simp_rw [hp]
    simp only [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul]
    have hpair : (∑ S ∈ Finset.univ.powersetCard 2,
        subsetMellinIntegral S (f 0) (σ 0) * (a ^ S.card * ∏ i ∈ S, σ s i)) =
        a ^ 2 * ∑ S ∈ Finset.univ.powersetCard 2,
          subsetMellinIntegral S (f 0) (σ 0) * ∏ i ∈ S, σ s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
      ring
    have hs : (∑ i : ι, (a * σ s i) * (a * actualSingletonDerivative σ f Fq i s)) =
        a ^ 2 * ∑ i : ι, σ s i * actualSingletonDerivative σ f Fq i s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hpair, hs]
    ring

theorem actualPolynomial_on_line (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ))
    (a : ℂ) (s : ParameterSpace m) :
    actualCornerPeanoPolynomial σ f Fq L B (a • s) =
      eval s (block0 f) + a * eval s (block1 σ f L) +
        a ^ 2 * eval s (block2 σ f Fq B) := by
  rw [actualPolynomial_eq_blocks]
  obtain ⟨h0,h1,h2⟩ := block_evaluation_scaling σ f Fq L B a s
  rw [h0,h1,h2]

def cornerPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    MvPolynomial (Fin m) ℂ := block0 f + block1 σ f L + block2 σ f Fq B

theorem eval_cornerPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) (q : ParameterSpace m) :
    eval q (cornerPolynomial σ f Fq L B) = actualCornerPeanoPolynomial σ f Fq L B q := by
  simpa only [cornerPolynomial,map_add] using (actualPolynomial_eq_blocks σ f Fq L B q).symm

theorem cornerPolynomial_components (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (Fq : ι → ParameterSpace m → ℝ → ParameterSpace m →L[ℂ] ℂ)
    (L : ParameterSpace m →L[ℂ] ℂ)
    (B : ParameterSpace m →L[ℂ] (ParameterSpace m →L[ℂ] ℂ)) :
    homogeneousComponent 0 (cornerPolynomial σ f Fq L B) = block0 f ∧
    homogeneousComponent 1 (cornerPolynomial σ f Fq L B) = block1 σ f L ∧
    homogeneousComponent 2 (cornerPolynomial σ f Fq L B) = block2 σ f Fq B := by
  simp only [cornerPolynomial,map_add,
    homogeneousComponent_of_mem (block0_homogeneous f),
    homogeneousComponent_of_mem (block1_homogeneous σ f L),
    homogeneousComponent_of_mem (block2_homogeneous σ f Fq B)]
  norm_num

def exponentDenominator (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) : MvPolynomial (Fin m) ℂ :=
  ∏ i : ι, exponentPolynomial σ i

omit [DecidableEq ι] in
theorem eval_exponentDenominator (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (s : ParameterSpace m) :
    eval s (exponentDenominator σ) = ∏ i : ι, σ s i := by
  simp [exponentDenominator, eval_exponentPolynomial]

omit [DecidableEq ι] in
theorem exponentDenominator_homogeneous (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) :
    (exponentDenominator σ).IsHomogeneous (Fintype.card ι) := by
  simpa [exponentDenominator] using
    IsHomogeneous.prod (Finset.univ : Finset ι) (exponentPolynomial σ) (fun _ => 1)
      (fun i _ => exponentPolynomial_homogeneous σ i)

def linearPullback (A : ParameterSpace l →L[ℂ] ParameterSpace m)
    (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin l) ℂ :=
  eval₂ C (fun j => linearPolynomial ((ContinuousLinearMap.proj j).comp A)) p

theorem eval_linearPullback (A : ParameterSpace l →L[ℂ] ParameterSpace m)
    (p : MvPolynomial (Fin m) ℂ) (s : ParameterSpace l) :
    eval s (linearPullback A p) = eval (A s) p := by
  simp only [linearPullback, eval_eval₂, eval_linearPolynomial,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hc : (eval s).comp (C : ℂ →+* MvPolynomial (Fin l) ℂ) = RingHom.id ℂ := by
    ext c
    simp
  rw [hc]
  rfl

theorem linearPullback_homogeneous (A : ParameterSpace l →L[ℂ] ParameterSpace m)
    (p : MvPolynomial (Fin m) ℂ) (w : ℕ) (hp : p.IsHomogeneous w) :
    (linearPullback A p).IsHomogeneous w := by
  simpa only [linearPullback, one_mul] using
    hp.eval₂ C (fun j => linearPolynomial ((ContinuousLinearMap.proj j).comp A))
      (fun c => isHomogeneous_C _ c) (fun j => linearPolynomial_homogeneous _)

omit [Fintype ι] [DecidableEq ι] in
theorem linearPullback_exponentPolynomial (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) (i : ι) :
    linearPullback A (exponentPolynomial σ i) = exponentPolynomial (σ.comp A) i := by
  apply MvPolynomial.funext
  intro s
  simp only [eval_linearPullback,eval_exponentPolynomial,ContinuousLinearMap.comp_apply]

omit [DecidableEq ι] in
theorem linearPullback_exponentDenominator (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (A : ParameterSpace l →L[ℂ] ParameterSpace m) :
    linearPullback A (exponentDenominator σ) = exponentDenominator (σ.comp A) := by
  apply MvPolynomial.funext
  intro s
  simp only [eval_linearPullback,eval_exponentDenominator,ContinuousLinearMap.comp_apply]

end YMEYM.CornerPolynomialBlocks20261005
