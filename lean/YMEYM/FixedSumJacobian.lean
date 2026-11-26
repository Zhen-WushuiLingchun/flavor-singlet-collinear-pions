import YMEYM.NullPolarization
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Actual fixed-sum constraints and their Jacobian

After eliminating the final momentum, the polynomial generators are the
individual hard mass shells and the final mass shell. Their directional
derivatives are computed from the actual polynomials. Row independence is
proved on the explicit non-collinear chart, not assumed as a Jacobian rank.
This does not by itself establish density, a global component classification,
the full fixed-sum ideal's primeness, or a Krull dimension.
-/

namespace YMEYM.FixedSumJacobian

noncomputable section

open MvPolynomial

variable {K ι σ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

def finalMomentum (k : σ → K) (p : ι → σ → K) : σ → K := k-∑ i,p i

def normOver {R : Type*} [CommRing R] [Algebra K R] (G : Matrix σ σ K)
    (p : σ → R) : R := Matrix.toBilin' (G.map (algebraMap K R)) p p

def finalPolynomial (k : σ → K) : σ → MvPolynomial (ι × σ) K :=
  fun a => C (k a)-∑ i,X (i,a)

def constraint (G : Matrix σ σ K) (k : σ → K) : Option ι → MvPolynomial (ι × σ) K
  | none => normOver G (finalPolynomial k)
  | some i => normOver G (fun a => X (i,a))

def ideal (G : Matrix σ σ K) (k : σ → K) : Ideal (MvPolynomial (ι × σ) K) :=
  Ideal.span (Set.range (constraint G k))

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem aeval_normOver {τ R : Type*} [CommRing R] [Algebra K R]
    (G : Matrix σ σ K) (p : σ → MvPolynomial τ K) (x : τ → R) :
    aeval x (normOver G p) = normOver G (fun a => aeval x (p a)) := by
  simp [normOver,Matrix.toBilin'_apply]

omit [CharZero K] [DecidableEq ι] in
theorem eval_constraint (G : Matrix σ σ K) (k : σ → K) (p : ι → σ → K)
    (j : Option ι) :
    aeval (fun q : ι × σ => p q.1 q.2) (constraint G k j) =
      j.elim (Matrix.toBilin' G (finalMomentum k p) (finalMomentum k p))
        (fun i => Matrix.toBilin' G (p i) (p i)) := by
  have hmap : G.map (algebraMap K K) = G := by ext a b; simp
  cases j with
  | none =>
    change aeval _ (normOver G (finalPolynomial k)) = _
    rw [aeval_normOver]
    have hp : (fun a => aeval (fun q : ι × σ => p q.1 q.2) (finalPolynomial k a)) =
        finalMomentum k p := by
      funext a
      simp [finalPolynomial,finalMomentum,Finset.sum_apply]
    rw [hp]
    simp only [normOver,hmap,Option.elim_none]
  | some i =>
    change aeval _ (normOver G (fun a => X (i,a))) = _
    rw [aeval_normOver]
    simp only [aeval_X,normOver,hmap,Option.elim_some]

omit [CharZero K] [DecidableEq ι] in
theorem mem_zeroLocus (G : Matrix σ σ K) (k : σ → K) (p : ι → σ → K) :
    (fun q : ι × σ => p q.1 q.2) ∈ zeroLocus K (ideal G k) ↔
      Matrix.toBilin' G (finalMomentum k p) (finalMomentum k p)=0 ∧
        ∀ i,Matrix.toBilin' G (p i) (p i)=0 := by
  rw [ideal,zeroLocus_span]
  simp only [Set.mem_ofPred_eq,Set.forall_mem_range,eval_constraint]
  exact Option.forall

def path (p v : σ → K) : σ → Polynomial K :=
  fun a => Polynomial.C (p a)+Polynomial.X*Polynomial.C (v a)

omit [CharZero K] in
theorem lifted_metric_constants (G : Matrix σ σ K) (p v : σ → K) :
    Matrix.toBilin' (G.map (algebraMap K (Polynomial K)))
      (fun a => Polynomial.C (p a)) (fun a => Polynomial.C (v a)) =
      Polynomial.C (Matrix.toBilin' G p v) := by
  simp [Matrix.toBilin'_apply]

omit [CharZero K] in
theorem norm_path (G : Matrix σ σ K)
    (hs : ∀ x y,Matrix.toBilin' G x y=Matrix.toBilin' G y x) (p v : σ → K) :
    normOver G (path p v) =
      Polynomial.C (Matrix.toBilin' G v v)*Polynomial.X^2+
      Polynomial.C (2*Matrix.toBilin' G p v)*Polynomial.X+
      Polynomial.C (Matrix.toBilin' G p p) := by
  have he : path p v = (fun a => Polynomial.C (p a))+
      (Polynomial.X : Polynomial K) • (fun a => Polynomial.C (v a)) := by
    funext a
    simp only [path,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold normOver
  rw [he]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    lifted_metric_constants,hs v p,map_mul,map_ofNat]
  ring

omit [CharZero K] in
theorem coeff_one_norm_path (G : Matrix σ σ K)
    (hs : ∀ x y,Matrix.toBilin' G x y=Matrix.toBilin' G y x) (p v : σ → K) :
    (normOver G (path p v)).coeff 1 = 2*Matrix.toBilin' G p v := by
  rw [norm_path G hs]
  simp

def along (p v : ι → σ → K) : MvPolynomial (ι × σ) K →ₐ[K] Polynomial K :=
  aeval (fun q : ι × σ => path (p q.1) (v q.1) q.2)

omit [CharZero K] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem along_final (k : σ → K) (p v : ι → σ → K) :
    (fun a => along p v (finalPolynomial k a)) = path (finalMomentum k p) (-∑ i,v i) := by
  funext a
  simp only [along,finalPolynomial,map_sub,map_sum,aeval_C,aeval_X,path,finalMomentum,
    Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,map_neg,Finset.sum_add_distrib,
    Polynomial.algebraMap_eq,← Finset.mul_sum]
  ring

def row (G : Matrix σ σ K) (k : σ → K) (p : ι → σ → K) :
    Option ι → (ι → σ → K) →ₗ[K] K
  | none => (-2 • Matrix.toBilin' G (finalMomentum k p)).comp (∑ i,LinearMap.proj i)
  | some i => (2 • Matrix.toBilin' G (p i)).comp (LinearMap.proj i)

omit [CharZero K] [DecidableEq ι] in
/-- The rows are the actual coefficients of first-order variations of the
original mass-shell polynomials after eliminating the total momentum. -/
theorem coeff_one_constraint (G : Matrix σ σ K)
    (hs : ∀ x y,Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (k : σ → K) (p v : ι → σ → K) (j : Option ι) :
    (along p v (constraint G k j)).coeff 1 = row G k p j v := by
  cases j with
  | none =>
    change (aeval (fun q : ι × σ => path (p q.1) (v q.1) q.2)
      (normOver G (finalPolynomial k)) : Polynomial K).coeff 1 = _
    rw [aeval_normOver]
    change (normOver G (fun a => along p v (finalPolynomial k a))).coeff 1 = _
    rw [along_final,coeff_one_norm_path G hs]
    simp [row]
  | some i =>
    change (aeval (fun q : ι × σ => path (p q.1) (v q.1) q.2)
      (normOver G (fun a => X (i,a))) : Polynomial K).coeff 1 = _
    rw [aeval_normOver]
    simp only [aeval_X]
    rw [coeff_one_norm_path G hs]
    simp [row]

omit [CharZero K] in
theorem relation_at_block (G : Matrix σ σ K) (k : σ → K) (p : ι → σ → K)
    (lam : Option ι → K) (h : ∑ j,lam j • row G k p j=0) (i : ι) (x : σ → K) :
    2*(lam (some i)*Matrix.toBilin' G (p i) x -
      lam none*Matrix.toBilin' G (finalMomentum k p) x)=0 := by
  have he := congrArg (fun f : (ι → σ → K) →ₗ[K] K => f (Pi.single i x)) h
  simp [row,Fintype.sum_option,LinearMap.sum_apply,Pi.single_apply,apply_ite] at he
  linear_combination he

theorem relation_vectors (G : Matrix σ σ K) (hG : (Matrix.toBilin' G).SeparatingLeft)
    (k : σ → K) (p : ι → σ → K) (lam : Option ι → K)
    (h : ∑ j,lam j • row G k p j=0) (i : ι) :
    lam (some i) • p i = lam none • finalMomentum k p := by
  apply sub_eq_zero.mp
  apply hG
  intro x
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  have he := relation_at_block G k p lam h i x
  linear_combination (1/2:K)*he

/-- Row independence is deduced from nonzero momenta and one independent
pair containing the eliminated leg. It is not supplied as a rank premise. -/
theorem rows_independent (G : Matrix σ σ K) (hG : (Matrix.toBilin' G).SeparatingLeft)
    (k : σ → K) (p : ι → σ → K) (hp : ∀ i,p i≠0)
    (hnoncollinear : ∃ i,LinearIndependent K ![p i,finalMomentum k p]) :
    LinearIndependent K (row G k p) := by
  rw [Fintype.linearIndependent_iff]
  intro lam h
  obtain ⟨i,hi⟩ := hnoncollinear
  have hv := relation_vectors G hG k p lam h i
  have hz := LinearIndependent.pair_iff.mp hi (lam (some i)) (-lam none)
    (by simpa only [neg_smul,sub_eq_add_neg] using sub_eq_zero.mpr hv)
  have hnone : lam none=0 := by simpa using hz.2
  intro j
  cases j with
  | none => exact hnone
  | some i =>
    have he := relation_vectors G hG k p lam h i
    rw [hnone,zero_smul] at he
    exact (smul_eq_zero.mp he).resolve_right (hp i)

end

end YMEYM.FixedSumJacobian
