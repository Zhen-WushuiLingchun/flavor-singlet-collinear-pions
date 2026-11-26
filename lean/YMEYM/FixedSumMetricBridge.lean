import YMEYM.FixedSumJacobian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import YMEYM.FixedSumGroebner

namespace YMEYM.FixedSumMetricBridge
set_option autoImplicit false
noncomputable section
open MvPolynomial
open YMEYM.FixedSumGroebner

variable {K ι δ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

/-- Two Witt planes and a transverse diagonal block. Its norm is twice
`FixedSumGroebner.quadratic`. -/
def metric : Matrix (Coord δ) (Coord δ) K := fun a b =>
  match a,b with
  | Sum.inl a, Sum.inl b =>
      if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) then 1 else 0
  | Sum.inr a, Sum.inr b => if a=b then 1 else 0
  | _,_ => 0

omit [CharZero K] [Fintype ι] [LinearOrder ι] in
theorem bilinear_over {R : Type*} [CommRing R] [Algebra K R]
    (p t : Coord δ → R) :
    Matrix.toBilin' ((metric (K:=K) (δ:=δ)).map (algebraMap K R)) p t =
      p (Sum.inl 0)*t (Sum.inl 1)+p (Sum.inl 1)*t (Sum.inl 0)+
      p (Sum.inl 2)*t (Sum.inl 3)+p (Sum.inl 3)*t (Sum.inl 2)+
      (∑ a:δ,p (Sum.inr a)*t (Sum.inr a)) := by
  classical
  have hc (a b : δ) : (algebraMap K R) (if a=b then (1:K) else 0) =
      if a=b then (1:R) else 0 := by split_ifs <;> norm_num
  simp [metric, Matrix.toBilin'_apply, Fintype.sum_sum_type, Fin.sum_univ_succ,
    hc, mul_ite, ite_mul]
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem norm_over {R : Type*} [CommRing R] [Algebra K R] (p : Coord δ → R) :
    FixedSumJacobian.normOver (metric (K:=K) (δ:=δ)) p =
      2*quadratic (algebraMap K R (1/2:K)) p := by
  rw [FixedSumJacobian.normOver, bilinear_over]
  simp only [quadratic, pow_two]
  have hh : (2:R)*algebraMap K R (1/2:K)=1 := by
    have h := congrArg (algebraMap K R) (show (2:K)*(1/2)=1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using h
  linear_combination -(∑ a:δ,p (Sum.inr a)*p (Sum.inr a))*hh

omit [CharZero K] [Fintype ι] [LinearOrder ι] in
theorem metric_separatingLeft :
    (Matrix.toBilin' (metric (K:=K) (δ:=δ))).SeparatingLeft := by
  intro p hp
  let e (a : Coord δ) : Coord δ → K := Pi.single a 1
  have hmap : (metric (K:=K) (δ:=δ)).map (algebraMap K K) = metric := by ext a b; simp
  have hh (a : Coord δ) := hp (e a)
  have hpair (a : Coord δ) :
      p (Sum.inl 0)*(e a (Sum.inl 1))+
      p (Sum.inl 1)*(e a (Sum.inl 0))+
      p (Sum.inl 2)*(e a (Sum.inl 3))+
      p (Sum.inl 3)*(e a (Sum.inl 2))+
      (∑ b:δ,p (Sum.inr b)*(e a (Sum.inr b))) = 0 := by
    rw [← bilinear_over (K:=K), hmap]
    exact hh a
  ext a
  rcases a with a|a
  · fin_cases a
    · simpa [e,Pi.single_apply] using hpair (Sum.inl 1)
    · simpa [e,Pi.single_apply] using hpair (Sum.inl 0)
    · simpa [e,Pi.single_apply] using hpair (Sum.inl 3)
    · simpa [e,Pi.single_apply] using hpair (Sum.inl 2)
  · simpa [e,Pi.single_apply] using hpair (Sum.inr a)

omit [CharZero K] [Fintype ι] [LinearOrder ι] in
theorem metric_nondegenerate :
    (Matrix.toBilin' (metric (K:=K) (δ:=δ))).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft metric_separatingLeft

omit [LinearOrder ι] in
theorem constraint_eq_twice_shell (k : Coord δ → K) (j : Option ι) :
    FixedSumJacobian.constraint (metric (K:=K) (δ:=δ)) k j =
      2*shellGenerator (ι:=ι) k j := by
  cases j with
  | none =>
    rw [FixedSumJacobian.constraint, norm_over]
    rfl
  | some i =>
    rw [FixedSumJacobian.constraint, norm_over]
    simp [quadratic, shellGenerator, shell, u, v, r, s, z, pow_two]

omit [LinearOrder ι] in
theorem original_ideal_eq (k : Coord δ → K) :
    FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k = shellIdeal k := by
  classical
  have hhalf : (2 : MvPolynomial (Var ι δ) K)*C (1/2:K)=1 := by
    have h := congrArg (C : K →+* MvPolynomial (Var ι δ) K)
      (show (2:K)*(1/2)=1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using h
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [constraint_eq_twice_shell]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : FixedSumJacobian.constraint (metric (K:=K) (δ:=δ)) k j ∈
        FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k :=
      Ideal.subset_span ⟨j,rfl⟩
    have h := Ideal.mul_mem_left _ (C (1/2:K)) hj
    rw [constraint_eq_twice_shell] at h
    have he : C (1/2:K)*(2*shellGenerator (ι:=ι) k j) = shellGenerator k j := by
      linear_combination (shellGenerator k j)*hhalf
    rw [he] at h
    exact h

/-- Radicality of the actual fixed-sum ideal for this nondegenerate metric,
at arbitrary total momentum and any finite number of transverse coordinates.
No ideal-identification, radicality, or Groebner premise is assumed. -/
theorem actual_ideal_isRadical (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    (FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k).IsRadical := by
  rw [original_ideal_eq]
  exact shellIdeal_isRadical i₀ i₁ hne k

theorem actual_ideal_ne_top (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k ≠ ⊤ := by
  rw [original_ideal_eq, ← ideal_eq_shellIdeal i₀ i₁ hne k]
  exact ideal_ne_top i₀ i₁ hne k

theorem actual_no_nontrivial_idempotents (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (k : Coord δ → K) (f : MvPolynomial (Var ι δ) K)
    (hf : f^2-f ∈ FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k) :
    f ∈ FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k ∨
      f-1 ∈ FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k := by
  rw [original_ideal_eq, ← ideal_eq_shellIdeal i₀ i₁ hne k] at hf ⊢
  exact no_nontrivial_idempotents i₀ i₁ hne k f hf

/-- Nullstellensatz for the actual mass shells. This applies to polynomial
functions vanishing on all points of the cut, not merely a sampled or dense
open subset. It supplies no claim that a rational amplitude has no poles. -/
theorem actual_vanishingIdeal [IsAlgClosed K] (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (k : Coord δ → K) :
    vanishingIdeal K (zeroLocus K
      (FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k)) =
      FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k := by
  rw [vanishingIdeal_zeroLocus_eq_radical]
  exact (actual_ideal_isRadical i₀ i₁ hne k).radical

/-- Polynomial ideal membership is equivalent to vanishing on every actual
on-shell fixed-sum configuration over an algebraically closed field. -/
theorem actual_mem_iff_vanishes [IsAlgClosed K] (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (k : Coord δ → K) (f : MvPolynomial (Var ι δ) K) :
    f ∈ FixedSumJacobian.ideal (ι:=ι) (metric (K:=K) (δ:=δ)) k ↔
      ∀ p : ι → Coord δ → K,
        Matrix.toBilin' metric (FixedSumJacobian.finalMomentum k p)
          (FixedSumJacobian.finalMomentum k p) = 0 →
        (∀ i, Matrix.toBilin' metric (p i) (p i) = 0) →
        aeval (fun x : Var ι δ => p x.1 x.2) f = 0 := by
  rw [← actual_vanishingIdeal i₀ i₁ hne k, mem_vanishingIdeal_iff]
  constructor
  · intro hf p hfinal hhard
    exact hf _ ((FixedSumJacobian.mem_zeroLocus metric k p).mpr ⟨hfinal,hhard⟩)
  · intro hf x hx
    have hp := (FixedSumJacobian.mem_zeroLocus metric k
      (fun i a => x (i,a))).mp hx
    exact hf (fun i a => x (i,a)) hp.1 hp.2

end
end YMEYM.FixedSumMetricBridge
