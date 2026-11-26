import YMEYM.QuadraticCoordinates
import YMEYM.TwoMomentumCut
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Prime mass-shell ideals on the constructed hyperplane charts

These ideal identities use the actual equations, including the constant
and linear terms. No replacement of a defining ideal by its radical occurs.
-/

namespace YMEYM.QuadricHyperplane

noncomputable section

open MvPolynomial

variable {K σ : Type*} [Field K]

theorem prime_of_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (h : (I.map e).IsPrime) : I.IsPrime := by
  have := h
  have : ((I.map e).comap e).IsPrime := Ideal.IsPrime.comap e
  rwa [Ideal.comap_map_of_bijective _ e.bijective] at this

theorem optionEquiv_rename (P : MvPolynomial σ K) :
    optionEquivLeft K σ (rename Option.some P) = Polynomial.C P := by
  have he : ((optionEquivLeft K σ).toAlgHom.comp (rename Option.some)) =
      (IsScalarTower.toAlgHom K (MvPolynomial σ K) (Polynomial (MvPolynomial σ K))) := by
    apply algHom_ext
    intro i
    simp
  exact congrArg (fun f : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) => f P) he

theorem renamed_prime (P : MvPolynomial σ K)
    (hp : (Ideal.span ({P} : Set (MvPolynomial σ K))).IsPrime) :
    (Ideal.span ({rename Option.some P} : Set (MvPolynomial (Option σ) K))).IsPrime := by
  apply prime_of_map (optionEquivLeft K σ).toRingEquiv
  rw [Ideal.map_span, Set.image_singleton]
  change (Ideal.span ({optionEquivLeft K σ (rename Option.some P)} :
    Set (Polynomial (MvPolynomial σ K)))).IsPrime
  rw [optionEquiv_rename]
  have h := (Ideal.isPrime_map_C_iff_isPrime
    (Ideal.span ({P} : Set (MvPolynomial σ K)))).mpr hp
  simpa only [Ideal.map_span, Set.image_singleton] using h

variable [CharZero K]

theorem embedded_half : (2 : Polynomial (MvPolynomial σ K))*Polynomial.C (C (1/2:K))=1 := by
  have hm := congrArg (fun a : K => (Polynomial.C (C a) : Polynomial (MvPolynomial σ K)))
    (show (2:K)*(1/2)=1 by norm_num)
  simpa only [map_mul, map_one, map_ofNat] using hm

def nonnullFirst (q : K) (P : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  C q * X none ^ 2 + rename Option.some P

def nonnullSecond (q : K) (P : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  C q * (1-X none)^2 + rename Option.some P

theorem nonnull_polynomial_prime (q : K) (hq : q ≠ 0) (P : MvPolynomial σ K)
    (hp : (Ideal.span ({P+C (q/4)} : Set (MvPolynomial σ K))).IsPrime) :
    (Ideal.span ({nonnullFirst q P,nonnullSecond q P} :
      Set (MvPolynomial (Option σ) K))).IsPrime := by
  apply prime_of_map (optionEquivLeft K σ).toRingEquiv
  rw [Ideal.map_span, Set.image_pair]
  let F : Polynomial (MvPolynomial σ K) := Polynomial.C (C q)*Polynomial.X^2+Polynomial.C P
  have hf : optionEquivLeft K σ (nonnullFirst q P) = F := by
    simp [nonnullFirst, F, optionEquiv_rename]
  have hg : optionEquivLeft K σ (nonnullSecond q P) =
      F-(2*Polynomial.C (C q))*(Polynomial.X-Polynomial.C (C (1/2:K))) := by
    simp only [nonnullSecond, map_add, map_mul, map_pow, map_sub, map_one,
      optionEquivLeft_C, optionEquivLeft_X_none, optionEquiv_rename, F]
    have hh := embedded_half (K := K) (σ := σ)
    linear_combination -Polynomial.C (C q)*hh
  change (Ideal.span ({optionEquivLeft K σ (nonnullFirst q P),
    optionEquivLeft K σ (nonnullSecond q P)} : Set (Polynomial (MvPolynomial σ K)))).IsPrime
  rw [hf,hg]
  have hc : (2*Polynomial.C (C q) : Polynomial (MvPolynomial σ K))*
      Polynomial.C (C ((2*q)⁻¹)) = 1 := by
    have hm := congrArg (fun a : K => (Polynomial.C (C a) : Polynomial (MvPolynomial σ K)))
      (mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2:K)≠0) hq))
    simpa only [map_mul, map_one, map_ofNat] using hm
  rw [TwoMomentumCut.span_pair_linear_difference _ _ _ _ hc]
  apply LinearElimination.prime_span_pair
  have he : F.eval (C (1/2:K)) = P+C (q/4) := by
    simp only [F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, ← map_mul]
    rw [add_comm]
    congr 2
    ring
  rwa [he]

def nullFirst (P : MvPolynomial σ K) : MvPolynomial (Option (Option σ)) K :=
  2*X (some none)*X none + rename (fun i => some (some i)) P

def nullSecond (P : MvPolynomial σ K) : MvPolynomial (Option (Option σ)) K :=
  2*(X (some none)-1)*X none + rename (fun i => some (some i)) P

theorem null_polynomial_prime (P : MvPolynomial σ K)
    (hp : (Ideal.span ({P} : Set (MvPolynomial σ K))).IsPrime) :
    (Ideal.span ({nullFirst P,nullSecond P} :
      Set (MvPolynomial (Option (Option σ)) K))).IsPrime := by
  let T : MvPolynomial (Option σ) K := rename Option.some P
  have hr : rename (fun i => some (some i)) P = rename Option.some T := by
    simp only [T, rename_rename]
    rfl
  apply prime_of_map (optionEquivLeft K (Option σ)).toRingEquiv
  rw [Ideal.map_span, Set.image_pair]
  let F : Polynomial (MvPolynomial (Option σ) K) :=
    2*Polynomial.C (X none)*Polynomial.X+Polynomial.C T
  have hf : optionEquivLeft K (Option σ) (nullFirst P) = F := by
    simp only [nullFirst, hr, optionEquiv_rename, F, map_add, map_mul, map_ofNat,
      optionEquivLeft_X_some, optionEquivLeft_X_none]
  have hg : optionEquivLeft K (Option σ) (nullSecond P) = F-2*Polynomial.X := by
    simp only [nullSecond, hr, map_add, map_mul, map_sub, map_one, map_ofNat,
      optionEquivLeft_X_some, optionEquivLeft_X_none, optionEquiv_rename, F]
    ring
  change (Ideal.span ({optionEquivLeft K (Option σ) (nullFirst P),
    optionEquivLeft K (Option σ) (nullSecond P)} :
      Set (Polynomial (MvPolynomial (Option σ) K)))).IsPrime
  rw [hf,hg]
  have hc := embedded_half (K := K) (σ := Option σ)
  rw [TwoMomentumCut.span_pair_linear_difference _ _ _ _ hc]
  have h := LinearElimination.prime_span_pair (0 : MvPolynomial (Option σ) K) F
    (by simpa [F] using renamed_prime P hp)
  simpa using h

end

end YMEYM.QuadricHyperplane
