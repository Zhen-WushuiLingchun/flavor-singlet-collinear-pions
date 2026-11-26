import YMEYM.ConstrainedGramDegree
import YMEYM.FixedSumCoordinateTransfer

/-! # The actual Gram pullback in arbitrary metric coordinates -/
namespace YMEYM.ConstrainedGramMetric
set_option autoImplicit false
noncomputable section
open MvPolynomial ConstrainedGramActual ConstrainedGramExtraction FixedSumCoordinateTransfer

variable {K ι σ τ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι]
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem bilinear_preserved (G : Matrix σ σ K) (H : Matrix τ τ K)
    (hsG : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hsH : ∀ x y, Matrix.toBilin' H x y=Matrix.toBilin' H y x)
    (e : (σ→K) ≃ₗ[K] (τ→K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p)=Matrix.toBilin' G p p) (x y : σ→K) :
    Matrix.toBilin' H (e x) (e y)=Matrix.toBilin' G x y := by
  have h := he (x+y)
  simp only [map_add,LinearMap.add_apply] at h
  rw [hsG y x,hsH (e y) (e x),he x,he y] at h
  have h2 : (2:K)*(Matrix.toBilin' H (e x) (e y)-Matrix.toBilin' G x y)=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))

theorem eval_theta_X (G : Matrix σ σ K) (p : ι→σ→K) (a : UpperPair ι) :
    aeval (fun x : ι×σ => p x.1 x.2) (theta G (X a))=
      Matrix.toBilin' G (p a.1.1) (p a.1.2) := by
  simp [theta,componentBilin,hard,Matrix.toBilin'_apply]

theorem theta_pullback (G : Matrix σ σ K) (H : Matrix τ τ K)
    (hsG : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hsH : ∀ x y, Matrix.toBilin' H x y=Matrix.toBilin' H y x)
    (e : (σ→K) ≃ₗ[K] (τ→K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p)=Matrix.toBilin' G p p) :
    (polynomialEquiv (ι:=ι) e).toAlgHom.comp (theta H)=theta G := by
  ext a : 1
  change polynomialEquiv e (theta H (X a))=theta G (X a)
  apply MvPolynomial.funext
  intro x
  change aeval (fun q : ι×σ => x (q.1,q.2)) _ = aeval (fun q : ι×σ => x (q.1,q.2)) _
  rw [polynomialEquiv_aeval e (fun i j => x (i,j)),
    eval_theta_X H (fun i => e (fun j => x (i,j))),eval_theta_X G (fun i j => x (i,j))]
  exact bilinear_preserved G H hsG hsH e he _ _

theorem theta_shell_mem_iff (G : Matrix σ σ K) (H : Matrix τ τ K)
    (hsG : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hsH : ∀ x y, Matrix.toBilin' H x y=Matrix.toBilin' H y x)
    (e : (σ→K) ≃ₗ[K] (τ→K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p)=Matrix.toBilin' G p p)
    (f : Gram (K:=K) (ι:=ι)) :
    theta G f∈shellIdeal G ↔ theta H f∈shellIdeal H := by
  have hp : polynomialEquiv (ι:=ι) e (theta H f)=theta G f :=
    DFunLike.congr_fun (theta_pullback G H hsG hsH e he) f
  have hi := ideal_map (ι:=ι) G H e he (0 : σ→K)
  simp only [map_zero] at hi
  change theta G f∈FixedSumJacobian.ideal G 0 ↔ theta H f∈FixedSumJacobian.ideal H 0
  rw [←hp,←hi,Ideal.mem_map_iff_of_surjective
    (polynomialEquiv (ι:=ι) e).toRingHom (polynomialEquiv e).surjective]
  constructor
  · rintro ⟨g,hg,h⟩
    have h' := (polynomialEquiv e).injective h
    rwa [←h']
  · intro hf
    exact ⟨_,hf,rfl⟩

omit [Fintype ι] [LinearOrder ι] [Fintype τ] [DecidableEq τ] in
theorem exists_identity_isometry [IsAlgClosed K] (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) :
    ∃ e : (σ→K) ≃ₗ[K] (Fin (Fintype.card σ)→K),
      ∀ p, Matrix.toBilin' (1 : Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) K)
        (e p) (e p)=Matrix.toBilin' G p p := by
  letI : Invertible (2:K) := invertibleOfNonzero (by norm_num)
  have h := TwoMomentumGeometry.transverse_isometry (Matrix.toBilin' G) hs hG
  rw [Module.finrank_fintype_fun_eq_card] at h
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun p => ?_⟩
  simpa [Matrix.toBilin'_apply,Matrix.one_apply,pow_two] using he p

omit [Fintype τ] [DecidableEq τ] in
/-- Reduce actual shell membership to the standard Gram substitution, without
an assumed isometry and without changing the number of component columns. -/
theorem actual_to_identity [IsAlgClosed K] (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (f : Gram (K:=K) (ι:=ι)) :
    theta G f∈shellIdeal G ↔
      theta (1 : Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) K) f∈
        shellIdeal (1 : Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) K) := by
  obtain ⟨e,he⟩ := exists_identity_isometry G hs hG
  apply theta_shell_mem_iff G _ hs _ e he f
  intro x y
  simp only [Matrix.toBilin'_apply,Matrix.one_apply]
  simp [mul_comm]

end
end YMEYM.ConstrainedGramMetric
