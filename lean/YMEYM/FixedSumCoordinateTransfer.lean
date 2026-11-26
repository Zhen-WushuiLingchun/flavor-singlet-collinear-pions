import YMEYM.FixedSumMetricBridge
import YMEYM.TwoMomentumGeometry
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-!
# Coordinate-invariant fixed-sum mass-shell radicality

The polynomial substitution acts on every hard momentum and on the total
momentum. Equality of the actual constraint ideals is proved before any
geometric property is transported. The final theorem constructs its isometry
from a symmetric nondegenerate metric and a dimension bound.
-/

namespace YMEYM.FixedSumCoordinateTransfer
set_option autoImplicit false
noncomputable section
open MvPolynomial
open YMEYM.LinearPolynomialChange

variable {K ι σ τ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [DecidableEq ι]
variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- The same spacetime coordinate change is applied to each independent leg. -/
def blockEquiv (e : (σ → K) ≃ₗ[K] (τ → K)) :
    ((ι × σ) → K) ≃ₗ[K] ((ι × τ) → K) where
  toFun p x := e (fun a => p (x.1,a)) x.2
  invFun p x := e.symm (fun a => p (x.1,a)) x.2
  left_inv p := by funext x; exact congrFun (e.symm_apply_apply (fun a => p (x.1,a))) x.2
  right_inv p := by funext x; exact congrFun (e.apply_symm_apply (fun a => p (x.1,a))) x.2
  map_add' p q := by funext x; exact congrFun (e.map_add (fun a => p (x.1,a)) (fun a => q (x.1,a))) x.2
  map_smul' c p := by funext x; exact congrFun (e.map_smul c (fun a => p (x.1,a))) x.2

def polynomialEquiv (e : (σ → K) ≃ₗ[K] (τ → K)) :
    MvPolynomial (ι × τ) K ≃ₐ[K] MvPolynomial (ι × σ) K :=
  coordinateEquiv (blockEquiv e)

theorem polynomialEquiv_aeval (e : (σ → K) ≃ₗ[K] (τ → K))
    (p : ι → σ → K) (f : MvPolynomial (ι × τ) K) :
    aeval (fun x : ι × σ => p x.1 x.2) (polynomialEquiv e f) =
      aeval (fun x : ι × τ => e (p x.1) x.2) f :=
  coordinateEquiv_aeval (blockEquiv e) _ f

theorem constraint_pullback (G : Matrix σ σ K) (H : Matrix τ τ K)
    (e : (σ → K) ≃ₗ[K] (τ → K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p) = Matrix.toBilin' G p p)
    (k : σ → K) (j : Option ι) :
    polynomialEquiv e (FixedSumJacobian.constraint H (e k) j) =
      FixedSumJacobian.constraint G k j := by
  apply MvPolynomial.funext
  intro x
  change aeval (fun q : ι × σ => x (q.1,q.2)) _ =
    aeval (fun q : ι × σ => x (q.1,q.2)) _
  rw [polynomialEquiv_aeval e (fun i a => x (i,a)),
    FixedSumJacobian.eval_constraint H (e k) (fun i => e (fun a => x (i,a))),
    FixedSumJacobian.eval_constraint G k (fun i a => x (i,a))]
  have hf : FixedSumJacobian.finalMomentum (e k) (fun i => e (fun a => x (i,a))) =
      e (FixedSumJacobian.finalMomentum k (fun i a => x (i,a))) := by
    simp [FixedSumJacobian.finalMomentum]
  cases j <;> simp only [Option.elim_none, Option.elim_some, hf, he]

/-- Equality is for the original mass-shell generators, not a supplied ideal. -/
theorem ideal_map (G : Matrix σ σ K) (H : Matrix τ τ K)
    (e : (σ → K) ≃ₗ[K] (τ → K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p) = Matrix.toBilin' G p p)
    (k : σ → K) :
    Ideal.map (polynomialEquiv (ι:=ι) e).toRingHom (FixedSumJacobian.ideal H (e k)) =
      FixedSumJacobian.ideal G k := by
  rw [FixedSumJacobian.ideal, Ideal.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨g,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(constraint_pullback G H e he k j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨FixedSumJacobian.constraint H (e k) j,⟨j,rfl⟩,
      constraint_pullback G H e he k j⟩

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem radical_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (hI : I.IsRadical) :
    (Ideal.map e.toRingHom I).IsRadical := by
  rw [RingEquiv.toRingHom_eq_coe, Ideal.map_comap_of_equiv]
  exact hI.comap _

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem proper_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (hI : I ≠ ⊤) :
    Ideal.map e.toRingHom I ≠ ⊤ := by
  rw [RingEquiv.toRingHom_eq_coe, Ideal.map_comap_of_equiv]
  exact Ideal.comap_ne_top _ hI

theorem radical_transfer (G : Matrix σ σ K) (H : Matrix τ τ K)
    (e : (σ → K) ≃ₗ[K] (τ → K))
    (he : ∀ p, Matrix.toBilin' H (e p) (e p) = Matrix.toBilin' G p p)
    (k : σ → K) (hH : (FixedSumJacobian.ideal (ι:=ι) H (e k)).IsRadical) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsRadical := by
  have h := radical_map_equiv (polynomialEquiv (ι:=ι) e).toRingEquiv _ hH
  rw [ideal_map G H e he k] at h
  exact h

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
def reindex (b : σ ≃ τ) : (σ → K) ≃ₗ[K] (τ → K) where
  toFun p a := p (b.symm a)
  invFun p a := p (b a)
  left_inv p := by funext a; simp
  right_inv p := by funext a; simp
  map_add' p q := rfl
  map_smul' c p := rfl

omit [Fintype ι] [DecidableEq ι] [CharZero K] [DecidableEq σ] [DecidableEq τ] in
theorem reindex_sum_squares (b : σ ≃ τ) (p : σ → K) :
    (∑ a : τ, (reindex b p a)^2) = ∑ a : σ, (p a)^2 := by
  exact Fintype.sum_equiv b.symm _ _ (fun _ => rfl)

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem canonical_symmetric {δ : Type*} [Fintype δ] [LinearOrder δ] :
    ∀ p q : FixedSumGroebner.Coord δ → K,
      Matrix.toBilin' FixedSumMetricBridge.metric p q =
        Matrix.toBilin' FixedSumMetricBridge.metric q p := by
  intro p q
  have hmap : (FixedSumMetricBridge.metric (K:=K) (δ:=δ)).map (algebraMap K K) =
      FixedSumMetricBridge.metric := by ext a b; simp
  rw [← hmap, FixedSumMetricBridge.bilinear_over, FixedSumMetricBridge.bilinear_over]
  have hs : (∑ a:δ,p (Sum.inr a)*q (Sum.inr a)) = ∑ a:δ,q (Sum.inr a)*p (Sum.inr a) := by
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hs]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
/-- Construct the two-Witt-plane chart from the metric and dimension alone. -/
theorem exists_canonical_isometry [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hd : 4 ≤ Fintype.card σ) :
    ∃ e : (σ → K) ≃ₗ[K] (FixedSumGroebner.Coord (Fin (Fintype.card σ-4)) → K),
      ∀ p, Matrix.toBilin' FixedSumMetricBridge.metric (e p) (e p) =
        Matrix.toBilin' G p p := by
  let : Invertible (2:K) := invertibleOfNonzero (by norm_num)
  let δ := Fin (Fintype.card σ-4)
  obtain ⟨s,hsum⟩ := TwoMomentumGeometry.transverse_isometry (Matrix.toBilin' G) hs hG
  obtain ⟨t,ht⟩ := TwoMomentumGeometry.transverse_isometry
    (Matrix.toBilin' (FixedSumMetricBridge.metric (K:=K) (δ:=δ)))
    canonical_symmetric FixedSumMetricBridge.metric_separatingLeft
  have hc : Module.finrank K (σ → K) =
      Module.finrank K (FixedSumGroebner.Coord δ → K) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
    simp only [FixedSumGroebner.Coord, Fintype.card_sum, Fintype.card_fin, δ]
    omega
  let c := reindex (K:=K) (finCongr hc)
  refine ⟨s.trans (c.trans t.symm), fun p => ?_⟩
  change Matrix.toBilin' FixedSumMetricBridge.metric (t.symm (c (s p))) (t.symm (c (s p))) = _
  rw [← ht, t.apply_symm_apply]
  exact (reindex_sum_squares (finCongr hc) (s p)).trans (hsum p)

variable [LinearOrder ι]

/-- Radicality for any symmetric nondegenerate metric in dimension at least
four, any total momentum and at least three external cut momenta. -/
theorem actual_ideal_isRadical [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hd : 4 ≤ Fintype.card σ)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (k : σ → K) :
    (FixedSumJacobian.ideal (ι:=ι) G k).IsRadical := by
  obtain ⟨e,he⟩ := exists_canonical_isometry G hs hG hd
  exact radical_transfer G _ e he k (FixedSumMetricBridge.actual_ideal_isRadical i₀ i₁ hi (e k))

theorem actual_ideal_ne_top [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hd : 4 ≤ Fintype.card σ)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (k : σ → K) :
    FixedSumJacobian.ideal (ι:=ι) G k ≠ ⊤ := by
  obtain ⟨e,he⟩ := exists_canonical_isometry G hs hG hd
  have h := proper_map_equiv (polynomialEquiv (ι:=ι) e).toRingEquiv _
    (FixedSumMetricBridge.actual_ideal_ne_top i₀ i₁ hi (e k))
  rw [ideal_map G _ e he k] at h
  exact h

/-- This is polynomial vanishing on the entire actual cut variety. It does
not assume or prove density of a particular physical open chart. -/
theorem actual_mem_iff_vanishes [IsAlgClosed K]
    (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hd : 4 ≤ Fintype.card σ)
    (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (k : σ → K)
    (f : MvPolynomial (ι × σ) K) :
    f ∈ FixedSumJacobian.ideal (ι:=ι) G k ↔
      ∀ p : ι → σ → K,
        Matrix.toBilin' G (FixedSumJacobian.finalMomentum k p)
          (FixedSumJacobian.finalMomentum k p) = 0 →
        (∀ i, Matrix.toBilin' G (p i) (p i) = 0) →
        aeval (fun x : ι × σ => p x.1 x.2) f = 0 := by
  have hr := actual_ideal_isRadical G hs hG hd i₀ i₁ hi k
  have hv : vanishingIdeal K (zeroLocus K (FixedSumJacobian.ideal (ι:=ι) G k)) =
      FixedSumJacobian.ideal (ι:=ι) G k := by
    rw [vanishingIdeal_zeroLocus_eq_radical]
    exact hr.radical
  rw [← hv, mem_vanishingIdeal_iff]
  constructor
  · intro hf p hfinal hhard
    exact hf _ ((FixedSumJacobian.mem_zeroLocus G k p).mpr ⟨hfinal,hhard⟩)
  · intro hf x hx
    have hp := (FixedSumJacobian.mem_zeroLocus G k (fun i a => x (i,a))).mp hx
    exact hf (fun i a => x (i,a)) hp.1 hp.2

end
end YMEYM.FixedSumCoordinateTransfer
