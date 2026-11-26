import YMEYM.QuadraticCoordinates
import YMEYM.WittCoordinates
import YMEYM.FixedSumConstraints
import YMEYM.QuadricHyperplane

/-!
# Adapted mass-shell coordinates constructed from the physical metric

The metric, total momentum and nondegeneracy determine the charts. No
isometry or transverse nondegeneracy is assumed in the public existence
theorems. All coordinates are over an algebraically closed characteristic-zero
field, without Gram relations or a choice of Lorentz signature.
-/

namespace YMEYM.TwoMomentumGeometry

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Invertible (2:K)]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [CharZero K] in
theorem transverse_isometry (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft) :
    ∃ e : V ≃ₗ[K] (Fin (Module.finrank K V) → K),
      ∀ v : V, (∑ i, (e v i)^2) = B v v := by
  have hQ : (QuadraticMap.associated B.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse K hs]
    exact hB
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed B.toQuadraticMap hQ
  refine ⟨e.toLinearEquiv, fun v => ?_⟩
  have he := e.map_app' v
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul,
    LinearMap.BilinMap.toQuadraticMap_apply] at he
  change (∑ i, e.toLinearEquiv v i * e.toLinearEquiv v i) = B v v at he
  simpa only [pow_two] using he

omit [CharZero K] in
theorem exists_nonnull_chart (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft)
    (k : V) (hk : B k k ≠ 0) :
    ∃ (d : ℕ) (e : V ≃ₗ[K] (Option (Fin d) → K)),
      Module.finrank K V = d+1 ∧
      e k = Pi.single none 1 ∧
      ∀ x : Option (Fin d) → K,
        B (e.symm x) (e.symm x) = B k k * (x none)^2 + ∑ i, (x (some i))^2 := by
  let T := NonNullCoordinates.transverse B k
  have hT := NonNullCoordinates.transverse_separatingLeft B hs hB k hk
  obtain ⟨t,ht⟩ := transverse_isometry (B.restrict T)
    (fun x y => hs x y) hT
  let f : V ≃ₗ[K] K × (Fin (Module.finrank K T) → K) :=
    (NonNullCoordinates.coordinateEquiv B k hk).trans ((LinearEquiv.refl K K).prodCongr t)
  let e : V ≃ₗ[K] (Option (Fin (Module.finrank K T)) → K) :=
    f.trans (LinearEquiv.piOptionEquivProd (M := fun _ : Option (Fin (Module.finrank K T)) => K) K).symm
  refine ⟨Module.finrank K T,e,?_,?_,?_⟩
  · simpa [T, Nat.add_comm] using NonNullCoordinates.finrank_transverse B k hk
  · funext i
    cases i <;> simp [e,f,NonNullCoordinates.coordinateEquiv,
      NonNullCoordinates.toCoordinates,NonNullCoordinates.transversePart,hk,
      LinearEquiv.piOptionEquivProd,Equiv.piOptionEquivProd]
    change t 0 _ = 0
    simp
  · intro x
    have h := NonNullCoordinates.norm_fromCoordinates B hs k
      (x none,t.symm (fun i => x (some i)))
    have ht' := ht (t.symm (fun i => x (some i)))
    simp only [LinearEquiv.apply_symm_apply] at ht'
    change (∑ i, (x (some i))^2) = B (t.symm (fun i => x (some i)))
      (t.symm (fun i => x (some i))) at ht'
    rw [← ht'] at h
    simpa [e,f,NonNullCoordinates.coordinateEquiv,NonNullCoordinates.fromCoordinates,
      LinearEquiv.piOptionEquivProd,Equiv.piOptionEquivProd,mul_comm] using h

theorem exists_null_chart (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft)
    (k : V) (hk : k ≠ 0) (hkk : B k k = 0) :
    ∃ (d : ℕ) (e : V ≃ₗ[K] (Option (Option (Fin d)) → K)),
      Module.finrank K V = d+2 ∧
      e k = Pi.single (some none) 1 ∧
      ∀ x : Option (Option (Fin d)) → K,
        B (e.symm x) (e.symm x) =
          2*x none*x (some none) + ∑ i, (x (some (some i)))^2 := by
  obtain ⟨l,hkl,hll⟩ := WittCoordinates.exists_null_partner B hs hB k hk hkk
  have hlk : B l k = 1 := by rw [hs,hkl]
  let T := WittCoordinates.transverse B k l
  have hT := WittCoordinates.transverse_separatingLeft B hs hB k l hkk hll hkl
  obtain ⟨t,ht⟩ := transverse_isometry (B.restrict T) (fun x y => hs x y) hT
  let d := Module.finrank K T
  let o₁ : (Option (Fin d) → K) ≃ₗ[K] K × (Fin d → K) :=
    LinearEquiv.piOptionEquivProd (M := fun _ : Option (Fin d) => K) K
  let o₂ : (Option (Option (Fin d)) → K) ≃ₗ[K] K × (Option (Fin d) → K) :=
    LinearEquiv.piOptionEquivProd (M := fun _ : Option (Option (Fin d)) => K) K
  let e : V ≃ₗ[K] (Option (Option (Fin d)) → K) :=
    (WittCoordinates.coordinateEquiv B hs k l hkk hll hkl).trans
      (((LinearEquiv.prodComm K K K).prodCongr t).trans
        ((LinearEquiv.prodAssoc K K K (Fin d → K)).trans
          (((LinearEquiv.refl K K).prodCongr o₁.symm).trans o₂.symm)))
  refine ⟨d,e,?_,?_,?_⟩
  · simpa [T,d,Nat.add_comm] using WittCoordinates.finrank_transverse B hs k l hkk hll hkl
  · funext i
    cases i with
    | none =>
      change B k k = 0
      exact hkk
    | some j =>
      cases j with
      | none =>
        change B l k = 1
        exact hlk
      | some i =>
        have hz : (⟨WittCoordinates.transversePart B k l k,
            WittCoordinates.transversePart_mem B hs k l hkk hll hkl k⟩ : T) = 0 := by
          apply Subtype.ext
          simp [WittCoordinates.transversePart,hlk,hkk]
        change t ⟨WittCoordinates.transversePart B k l k,
          WittCoordinates.transversePart_mem B hs k l hkk hll hkl k⟩ i = 0
        rw [hz]
        simp
  · intro x
    have h := WittCoordinates.norm_fromCoordinates B hs k l hkk hll hkl
      ((x (some none),x none),t.symm (fun i => x (some (some i))))
    have ht' := ht (t.symm (fun i => x (some (some i))))
    simp only [LinearEquiv.apply_symm_apply] at ht'
    change (∑ i, (x (some (some i)))^2) = B (t.symm (fun i => x (some (some i))))
      (t.symm (fun i => x (some (some i)))) at ht'
    rw [← ht'] at h
    simpa [e,o₁,o₂,WittCoordinates.coordinateEquiv,WittCoordinates.fromCoordinates,
      LinearEquiv.prodAssoc,LinearEquiv.prodComm,LinearEquiv.piOptionEquivProd,
      Equiv.piOptionEquivProd,mul_comm,mul_left_comm,mul_assoc] using h

end

end YMEYM.TwoMomentumGeometry

namespace YMEYM.TwoMomentumGeometry

noncomputable section

open MvPolynomial FixedSumConstraints QuadraticCoordinates LinearPolynomialChange

variable {K σ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Invertible (2:K)]
variable [Fintype σ] [DecidableEq σ]

omit [CharZero K] [IsAlgClosed K] [Invertible (2:K)] in
theorem aeval_polynomialMetric (G : Matrix σ σ K) (x : σ → K)
    (p q : σ → MvPolynomial σ K) :
    aeval x (polynomialMetric G p q) =
      Matrix.toBilin' G (fun i => aeval x (p i)) (fun i => aeval x (q i)) := by
  simp [polynomialMetric,Matrix.toBilin'_apply]

omit [CharZero K] [Invertible (2:K)] in
theorem coordinate_nonnull_pair (G : Matrix σ σ K) (k : σ → K) (d : ℕ)
    (e : (σ → K) ≃ₗ[K] (Option (Fin d) → K)) (hek : e k = Pi.single none 1)
    (he : ∀ x, Matrix.toBilin' G (e.symm x) (e.symm x) =
      Matrix.toBilin' G k k*(x none)^2+∑ i, (x (some i))^2) :
    Ideal.map (LinearPolynomialChange.coordinateEquiv e.symm).toRingHom (twoNullIdeal G k) =
      Ideal.span {QuadricHyperplane.nonnullFirst (Matrix.toBilin' G k k) (sumSquares (Fin d) 0),
        QuadricHyperplane.nonnullSecond (Matrix.toBilin' G k k) (sumSquares (Fin d) 0)} := by
  unfold twoNullIdeal
  rw [Ideal.map_span,Set.image_pair]
  congr 1
  congr 1
  · apply MvPolynomial.funext
    intro x
    change aeval x (LinearPolynomialChange.coordinateEquiv e.symm (polynomialMetric G X X)) =
      aeval x (QuadricHyperplane.nonnullFirst (Matrix.toBilin' G k k) (sumSquares (Fin d) 0))
    rw [coordinateEquiv_aeval,aeval_polynomialMetric]
    simp only [aeval_X]
    rw [he]
    simp [QuadricHyperplane.nonnullFirst,sumSquares]
  · congr 1
    apply MvPolynomial.funext
    intro x
    change aeval x (LinearPolynomialChange.coordinateEquiv e.symm
      (polynomialMetric G ((fun i => C (k i))-X) ((fun i => C (k i))-X))) =
      aeval x (QuadricHyperplane.nonnullSecond (Matrix.toBilin' G k k) (sumSquares (Fin d) 0))
    rw [coordinateEquiv_aeval,aeval_polynomialMetric]
    simp only [Pi.sub_apply,map_sub,aeval_C,aeval_X,Algebra.algebraMap_self_apply]
    have hx : (fun i => k i-e.symm x i) = e.symm (e k-x) := by
      ext i
      simp
    rw [hx,he,hek]
    simp [QuadricHyperplane.nonnullSecond,sumSquares]

/-- The actual eliminated two-particle mass-shell ideal is prime for non-null
total momentum. Dimension four is already sufficient for this case. -/
theorem nonnull_twoNullIdeal_isPrime (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (k : σ → K)
    (hk : Matrix.toBilin' G k k ≠ 0) (hD : 4≤Fintype.card σ) :
    (twoNullIdeal G k).IsPrime := by
  obtain ⟨d,e,hd,hek,he⟩ := exists_nonnull_chart (Matrix.toBilin' G) hs hG k hk
  have hd' : Fintype.card σ = d+1 := by simpa using hd
  have hd3 : 3≤Fintype.card (Fin d) := by
    simp only [Fintype.card_fin]
    omega
  apply QuadricHyperplane.prime_of_map (LinearPolynomialChange.coordinateEquiv e.symm).toRingEquiv
  change (Ideal.map (LinearPolynomialChange.coordinateEquiv e.symm).toRingHom (twoNullIdeal G k)).IsPrime
  rw [coordinate_nonnull_pair G k d e hek he]
  apply QuadricHyperplane.nonnull_polynomial_prime _ hk
  have hp := prime_sumSquares (K := K) hd3 (Matrix.toBilin' G k k/4)
  have hs' : sumSquares (Fin d) 0+C (Matrix.toBilin' G k k/4) =
      sumSquares (Fin d) (Matrix.toBilin' G k k/4) := by simp [sumSquares]
  rw [hs']
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

omit [CharZero K] [Invertible (2:K)] in
theorem coordinate_null_pair (G : Matrix σ σ K) (k : σ → K) (d : ℕ)
    (e : (σ → K) ≃ₗ[K] (Option (Option (Fin d)) → K))
    (hek : e k = Pi.single (some none) 1)
    (he : ∀ x, Matrix.toBilin' G (e.symm x) (e.symm x) =
      2*x none*x (some none)+∑ i, (x (some (some i)))^2) :
    Ideal.map (LinearPolynomialChange.coordinateEquiv e.symm).toRingHom (twoNullIdeal G k) =
      Ideal.span {QuadricHyperplane.nullFirst (sumSquares (Fin d) 0),
        QuadricHyperplane.nullSecond (sumSquares (Fin d) 0)} := by
  unfold twoNullIdeal
  rw [Ideal.map_span,Set.image_pair]
  congr 1
  congr 1
  · apply MvPolynomial.funext
    intro x
    change aeval x (LinearPolynomialChange.coordinateEquiv e.symm (polynomialMetric G X X)) =
      aeval x (QuadricHyperplane.nullFirst (sumSquares (Fin d) 0))
    rw [coordinateEquiv_aeval,aeval_polynomialMetric]
    simp only [aeval_X]
    rw [he]
    simp [QuadricHyperplane.nullFirst,sumSquares,mul_comm,mul_left_comm,mul_assoc]
  · congr 1
    apply MvPolynomial.funext
    intro x
    change aeval x (LinearPolynomialChange.coordinateEquiv e.symm
      (polynomialMetric G ((fun i => C (k i))-X) ((fun i => C (k i))-X))) =
      aeval x (QuadricHyperplane.nullSecond (sumSquares (Fin d) 0))
    rw [coordinateEquiv_aeval,aeval_polynomialMetric]
    simp only [Pi.sub_apply,map_sub,aeval_C,aeval_X,Algebra.algebraMap_self_apply]
    have hx : (fun i => k i-e.symm x i) = e.symm (e k-x) := by ext i; simp
    rw [hx,he,hek]
    simp [QuadricHyperplane.nullSecond,sumSquares]
    ring

/-- For nonzero null total momentum, dimension five gives a prime defining
ideal in the actual component polynomial ring. -/
theorem null_twoNullIdeal_isPrime (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (k : σ → K)
    (hk : k ≠ 0) (hkk : Matrix.toBilin' G k k = 0) (hD : 5≤Fintype.card σ) :
    (twoNullIdeal G k).IsPrime := by
  obtain ⟨d,e,hd,hek,he⟩ := exists_null_chart (Matrix.toBilin' G) hs hG k hk hkk
  have hd' : Fintype.card σ = d+2 := by simpa using hd
  have hd3 : 3≤Fintype.card (Fin d) := by simp only [Fintype.card_fin]; omega
  apply QuadricHyperplane.prime_of_map (LinearPolynomialChange.coordinateEquiv e.symm).toRingEquiv
  change (Ideal.map (LinearPolynomialChange.coordinateEquiv e.symm).toRingHom (twoNullIdeal G k)).IsPrime
  rw [coordinate_null_pair G k d e hek he]
  apply QuadricHyperplane.null_polynomial_prime
  have hp := prime_sumSquares (K := K) hd3 0
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

/-- The coincident constraints at zero total momentum give the prime null
cone in dimension at least three. -/
theorem zero_twoNullIdeal_isPrime (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hD : 3≤Fintype.card σ) :
    (twoNullIdeal G 0).IsPrime := by
  have hQ : (QuadraticMap.associated (Matrix.toBilin' G).toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse K hs]
    exact hG
  have hp := prime_formPolynomial_add_constant (Matrix.toBilin' G).toQuadraticMap hQ hD 0
  simp only [map_zero,add_zero] at hp
  have he : polynomialMetric G X X = formPolynomial (Matrix.toBilin' G).toQuadraticMap := by
    apply MvPolynomial.funext
    intro x
    change aeval x (polynomialMetric G X X) = aeval x (formPolynomial (Matrix.toBilin' G).toQuadraticMap)
    rw [aeval_polynomialMetric,aeval_formPolynomial]
    simp
  have hi : twoNullIdeal G 0 = Ideal.span ({polynomialMetric G X X} : Set (MvPolynomial σ K)) := by
    simp only [twoNullIdeal,Pi.zero_apply,map_zero]
    change Ideal.span ({polynomialMetric G X X,
      polynomialMetric G (0-X) (0-X)} : Set (MvPolynomial σ K)) = _
    simp only [zero_sub,map_neg,LinearMap.neg_apply,neg_neg]
    simp
  rw [hi,he]
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

/-- The paper's two-particle fixed-sum fiber: the full defining ideal is
prime for every total momentum in dimension at least five. -/
theorem twoNullIdeal_isPrime (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (k : σ → K) (hD : 5≤Fintype.card σ) :
    (twoNullIdeal G k).IsPrime := by
  by_cases hk : k=0
  · subst k
    exact zero_twoNullIdeal_isPrime G hs hG (by omega)
  · by_cases hkk : Matrix.toBilin' G k k = 0
    · exact null_twoNullIdeal_isPrime G hs hG k hk hkk hD
    · exact nonnull_twoNullIdeal_isPrime G hs hG k hkk (by omega)

end

end YMEYM.TwoMomentumGeometry
