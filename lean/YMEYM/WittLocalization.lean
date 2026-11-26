import Mathlib

/-!
# Two general algebra lemmas for the primeness of the fixed-sum ideal

* `isPrime_of_elimination`: an *elimination bridge*. Let `A` be a domain, `t ≠ 0`, `S` the
  localisation of `A` away from `t`, and `ψ : A →+* S` a ring map (a substitution). Suppose the
  ideal `I = J ⊔ (h)` satisfies: `ψ` kills `J`; `t·h ≡ h''` modulo `J` with `ψ h'' = h''`;
  every element `a` can be cleared of denominators (`tᴺ a ≡ b mod J` with `ψ b = b`); `I` is
  `t`-saturated; and `(h'')` is a prime ideal of `S`. Then `I` is prime. The proof identifies `I`
  with the kernel of `A → S → S/(h'')`.
* `irreducible_of_linear`: a polynomial `X x * a + b` with `a, b` free of the variable `x`,
  `a ≠ 0`, and `a, b` coprime (every common divisor is a unit) is irreducible in
  `MvPolynomial σ R` over a domain `R`. The proof uses only `pderiv x` and evaluation at `x = 0`.

Neither lemma assumes anything about the target primeness; they are instantiated in
`FixedSumPrime*`.
-/

set_option autoImplicit false

namespace YMEYM.WittLocalization

open MvPolynomial

/-! ### A. The elimination bridge -/

section Bridge

variable {A S : Type*} [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]

/-- **Elimination bridge.** `I = J ⊔ (h)` is prime if, after inverting `t` and substituting by
`ψ`, it becomes the prime ideal `(h'')`, provided `I` is `t`-saturated and every element clears
its denominators modulo `J`. -/
theorem isPrime_of_elimination (t : A) [IsLocalization.Away t S] (ht : t ≠ 0)
    (ψ : A →+* S) (I J : Ideal A) (h h'' : A) (hIJ : I = J ⊔ Ideal.span {h})
    (hψJ : ∀ a ∈ J, ψ a = 0) (hψt : ψ t = algebraMap A S t)
    (hψh : ψ h'' = algebraMap A S h'') (hth : t * h - h'' ∈ J)
    (hclear : ∀ a : A, ∃ N : ℕ, ∃ b : A, t ^ N * a - b ∈ J ∧ ψ b = algebraMap A S b)
    (hsat : ∀ (a : A) (n : ℕ), t ^ n * a ∈ I → a ∈ I)
    (hP : (Ideal.span {algebraMap A S h''}).IsPrime) : I.IsPrime := by
  set P : Ideal S := Ideal.span {algebraMap A S h''} with hPdef
  have : P.IsPrime := hP
  let φ : A →+* S ⧸ P := (Ideal.Quotient.mk P).comp ψ
  have hinj : Function.Injective (algebraMap A S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hh'' : h'' ∈ J ⊔ Ideal.span {h} := by
    have e : h'' = t * h - (t * h - h'') := by ring
    rw [e]
    exact Ideal.sub_mem _
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)))
      (Ideal.mem_sup_left hth)
  have hker : RingHom.ker φ = I := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨⟨c₀, m⟩, hm⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) c
      obtain ⟨M, hM⟩ := (Submonoid.mem_powers_iff _ _).mp m.2
      obtain ⟨N, b, hb, hψb⟩ := hclear a
      have h1 : algebraMap A S b = algebraMap A S (t ^ N) * ψ a := by
        have := hψJ _ hb
        rw [map_sub, sub_eq_zero] at this
        rw [← hψb, ← this, map_mul, map_pow, map_pow, hψt]
      have hspec := IsLocalization.mk'_spec S c₀ m
      simp only at hm
      rw [hm] at hspec
      have h2 : algebraMap A S (t ^ M * b) = algebraMap A S (t ^ N * h'' * c₀) := by
        rw [map_mul, h1, ← hc, hM, map_mul, map_mul, ← hspec]
        ring
      have h3 : t ^ M * b = t ^ N * h'' * c₀ := hinj h2
      have hmem : t ^ (M + N) * a ∈ I := by
        have e : t ^ (M + N) * a = t ^ M * (t ^ N * a - b) + t ^ N * h'' * c₀ := by
          rw [← h3]; ring
        rw [e, hIJ]
        refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb)) ?_
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hh'')
      exact hsat a (M + N) hmem
    · intro ha
      rw [hIJ] at ha
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
      rw [map_add, hψJ y hy, zero_add]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [map_mul]
      apply Ideal.mul_mem_left
      have hu : IsUnit (algebraMap A S t) := IsLocalization.Away.algebraMap_isUnit t
      have h1 : algebraMap A S t * ψ h = algebraMap A S h'' := by
        have := hψJ _ hth
        rw [map_sub, sub_eq_zero, map_mul, hψt, hψh] at this
        exact this
      have h2 : ψ h = ↑hu.unit⁻¹ * algebraMap A S h'' := by
        rw [← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rw [← hker]
  exact RingHom.ker_isPrime φ

end Bridge

/-! ### B. Irreducibility of a polynomial linear in one variable -/

section Linear

variable {σ R : Type*} [CommRing R] [IsDomain R] [DecidableEq σ]

/-- Evaluation at `x ↦ 0`, all other variables fixed. -/
noncomputable def evZero (x : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (fun y => if y = x then 0 else X y)

omit [IsDomain R] in
theorem evZero_X_self (x : σ) : evZero (R := R) x (X x) = 0 := by
  simp [evZero]

omit [IsDomain R] in
theorem evZero_eq_self (x : σ) {p : MvPolynomial σ R} (hp : x ∉ p.vars) : evZero x p = p := by
  have : evZero x p = aeval X p := by
    unfold evZero
    rw [aeval_def, aeval_def]
    exact eval₂Hom_congr' rfl
      (fun i hi _ => by simp [ne_of_mem_of_not_mem hi hp]) rfl
  rw [this, aeval_X_left_apply]

omit [IsDomain R] [DecidableEq σ] in
theorem notMem_vars_of_mem_supported {x : σ} {p : MvPolynomial σ R}
    (h : p ∈ supported R ({x}ᶜ : Set σ)) : x ∉ p.vars := by
  intro hx
  have := (mem_supported.mp h) hx
  simp at this

omit [IsDomain R] [DecidableEq σ] in
theorem C_mem_supported (s : Set σ) (c : R) : C c ∈ supported R s := by
  rw [← algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ _

omit [IsDomain R] [DecidableEq σ] in
theorem degreeOf_eq_zero_of_notMem_vars {x : σ} {p : MvPolynomial σ R} (h : x ∉ p.vars) :
    degreeOf x p = 0 := by
  rwa [mem_vars_iff_degreeOf_ne_zero, not_not] at h

omit [IsDomain R] in
theorem pderiv_linear (x : σ) (a b : MvPolynomial σ R) (ha : x ∉ a.vars) (hb : x ∉ b.vars) :
    pderiv x (X x * a + b) = a := by
  rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, one_mul,
    pderiv_eq_zero_of_notMem_vars ha, pderiv_eq_zero_of_notMem_vars hb]
  ring

omit [IsDomain R] in
theorem evZero_linear (x : σ) (a b : MvPolynomial σ R) (hb : x ∉ b.vars) :
    evZero x (X x * a + b) = b := by
  rw [map_add, map_mul, evZero_X_self, zero_mul, zero_add, evZero_eq_self x hb]

/-- **Linear irreducibility criterion.** `X x * a + b` with `a, b` free of `x`, `a ≠ 0` and
`a, b` coprime is irreducible. -/
theorem irreducible_of_linear (x : σ) (a b : MvPolynomial σ R) (ha : x ∉ a.vars)
    (hb : x ∉ b.vars) (ha0 : a ≠ 0) (hcop : ∀ d, d ∣ a → d ∣ b → IsUnit d) :
    Irreducible (X x * a + b) := by
  set p := X x * a + b with hp
  have hpd : pderiv x p = a := pderiv_linear x a b ha hb
  have hpe : evZero x p = b := evZero_linear x a b hb
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hpd, h, map_zero])
  have hdeg : degreeOf x p ≤ 1 := by
    have h1 : degreeOf x (X x * a) ≤ degreeOf x (X x) + degreeOf x a := degreeOf_mul_le _ _ _
    rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem_vars ha] at h1
    have h2 : degreeOf x p ≤ max (degreeOf x (X x * a)) (degreeOf x b) :=
      degreeOf_add_le x (X x * a) b
    rw [degreeOf_eq_zero_of_notMem_vars hb] at h2
    omega
  have key : ∀ P Q : MvPolynomial σ R, p = P * Q → x ∉ P.vars → IsUnit P := by
    intro P Q hPQ hP
    have h1 : P ∣ a := by
      refine ⟨pderiv x Q, ?_⟩
      rw [← hpd, hPQ, pderiv_mul, pderiv_eq_zero_of_notMem_vars hP, zero_mul, zero_add]
    have h2 : P ∣ b := ⟨evZero x Q, by rw [← hpe, hPQ, map_mul, evZero_eq_self x hP]⟩
    exact hcop P h1 h2
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    apply ha0
    rw [← hpd, hr, pderiv_C]
  · intro P Q hPQ
    have hP0 : P ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hPQ
      exact hp0 hPQ
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hPQ
      exact hp0 hPQ
    have hsum := degreeOf_mul_eq (n := x) hP0 hQ0
    rw [← hPQ] at hsum
    rcases Nat.eq_zero_or_pos (degreeOf x P) with h | h
    · left
      exact key P Q hPQ (by rwa [mem_vars_iff_degreeOf_ne_zero, not_not])
    · right
      have hQ : degreeOf x Q = 0 := by omega
      exact key Q P (by rw [hPQ, mul_comm]) (by rwa [mem_vars_iff_degreeOf_ne_zero, not_not])

omit [IsDomain R] [DecidableEq σ] in
/-- Coprimality from prime factors: if every irreducible divisor of `a` fails to divide `b`, then
every common divisor of `a` and `b` is a unit. -/
theorem coprime_of_irreducible_factors [UniqueFactorizationMonoid (MvPolynomial σ R)]
    (a b : MvPolynomial σ R) (ha0 : a ≠ 0)
    (h : ∀ q : MvPolynomial σ R, Irreducible q → q ∣ a → ¬ q ∣ b) :
    ∀ d, d ∣ a → d ∣ b → IsUnit d := by
  intro d hda hdb
  by_contra hd
  have hd0 : d ≠ 0 := by rintro rfl; exact ha0 (zero_dvd_iff.mp hda)
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  exact h q hq (hqd.trans hda) (hqd.trans hdb)

end Linear

end YMEYM.WittLocalization
