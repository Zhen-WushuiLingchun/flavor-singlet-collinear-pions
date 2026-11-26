import YMEYM.FixedSumMetricBridge
import YMEYM.WittLocalization

/-!
# Elimination data for the actual fixed-sum ideal

For the actual generators of `FixedSumGroebner` (`shell i = r_i s_i + g_i`, `finalShell k`) we
prove, from the Gröbner data only:

* every `r_i` (hence `t = ∏ r_i`) is a nonzero divisor modulo `shellIdeal k` (`mul_r_mem_iff`,
  `sat`), by `CoprimeLeading.mul_mem_iff` for a Gröbner pair `(i₀', i₁')` avoiding `r_i`
  (this uses `|ι| ≥ 2`, i.e. `a ≥ 3`);
* the substitution `ψ : A → A[1/t]`, `s_i ↦ −g_i / r_i`, kills the hard shells and every element
  clears its denominators modulo `J = (shell i)` (`clear`);
* the explicit `s`-free polynomial `hpp k` with `t · finalShell k ≡ hpp k (mod J)`;
* **conditional primeness**: `shellIdeal k` is prime as soon as `hpp k` is a prime element of the
  polynomial ring not dividing any `r_l` (`shellIdeal_isPrime_of_prime`), by the elimination
  bridge `WittLocalization.isPrime_of_elimination`.

The primality of `hpp k` itself is proved in `FixedSumPrimeIrreducible`.
-/

set_option autoImplicit false

namespace YMEYM.FixedSumPrimeSetup

noncomputable section

open MvPolynomial YMEYM.FixedSumGroebner YMEYM.WittLocalization YMEYM.CoprimeLeading

variable {K ι δ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

/-! ### A. The hard-shell remainder `g_i`, the product `t`, and the ideal `J` -/

/-- `g_i = u_i v_i + ½ Σ_α z_{iα}²`, so that `shell i = r_i s_i + g_i`. -/
def gp (i : ι) : MvPolynomial (Var ι δ) K := u i * v i + C (1/2 : K) * (∑ a : δ, z i a * z i a)

omit [CharZero K] [Fintype ι] [LinearOrder ι] [LinearOrder δ] in
theorem shell_eq (i : ι) : shell (K := K) (δ := δ) i = r i * s i + gp i := by
  unfold shell gp; ring

/-- `t = ∏ r_i`. -/
def tprod : MvPolynomial (Var ι δ) K := ∏ i : ι, r i

/-- `t_i = ∏_{l ≠ i} r_l`. -/
def tpart (i : ι) : MvPolynomial (Var ι δ) K := ∏ l ∈ Finset.univ.erase i, r l

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem tprod_eq (i : ι) : tprod (K := K) (ι := ι) (δ := δ) = tpart i * r i :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

omit [CharZero K] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem tprod_ne_zero : tprod (K := K) (ι := ι) (δ := δ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

/-- The ideal of the hard shells. -/
def J : Ideal (MvPolynomial (Var ι δ) K) := Ideal.span (Set.range (shell (K := K) (ι := ι) (δ := δ)))

omit [CharZero K] [LinearOrder ι] [LinearOrder δ] in
theorem shellIdeal_eq_sup (k : Coord δ → K) :
    shellIdeal (ι := ι) k = J ⊔ Ideal.span {finalShell (ι := ι) k} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    | some i => exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨some i, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ rfl
      exact Ideal.subset_span ⟨none, rfl⟩

/-! ### B. Saturation: the `r_i` are nonzero divisors modulo the ideal -/

/-- Every `r_i` is a nonzero divisor modulo the actual ideal. The Gröbner pair is chosen to avoid
`r_i`; this needs a second index, i.e. `a ≥ 3`. -/
theorem mul_r_mem_iff (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (i : ι)
    (f : MvPolynomial (Var ι δ) K) :
    f * r i ∈ shellIdeal (ι := ι) k ↔ f ∈ shellIdeal (ι := ι) k := by
  classical
  obtain ⟨a, b, hab, hai⟩ : ∃ a b : ι, a ≠ b ∧ a ≠ i := by
    by_cases h : i₀ = i
    · exact ⟨i₁, i₀, hne.symm, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨i₀, i₁, hne, h⟩
  rw [← ideal_eq_shellIdeal a b hab k]
  unfold ideal
  refine mul_mem_iff (order a b) (generator a b k) (generator_monic a b hab k) ?_
    (X (i, Sum.inl 2)) MonomialOrder.monic_X ?_ f
  · intro x y hxy
    simpa only [generator_degree a b hab k] using exponent_disjoint (δ := δ) a b x y hxy
  · intro j
    rw [generator_degree a b hab k, MonomialOrder.degree_X]
    intro x
    by_cases hx : x = (i, Sum.inl 2)
    · subst hx
      left
      cases j with
      | none => simp [exponent, crossExponent, hai]
      | some j => simp [exponent, hardExponent]
    · right
      simp [Ne.symm hx]

theorem mul_prod_mem (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (S : Finset ι)
    (f : MvPolynomial (Var ι δ) K) (h : f * ∏ l ∈ S, r l ∈ shellIdeal (ι := ι) k) :
    f ∈ shellIdeal (ι := ι) k := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using h
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc] at h
    exact (mul_r_mem_iff i₀ i₁ hne k a f).mp (ih _ h)

/-- `t`-saturation of the actual ideal. -/
theorem sat (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (f : MvPolynomial (Var ι δ) K)
    (n : ℕ) (h : tprod ^ n * f ∈ shellIdeal (ι := ι) k) : f ∈ shellIdeal (ι := ι) k := by
  induction n generalizing f with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, mul_assoc] at h
    have h2 := ih _ h
    unfold tprod at h2
    exact mul_prod_mem i₀ i₁ hne k Finset.univ f (by rwa [mul_comm])

/-! ### C. The substitution `ψ : A → A[1/t]` -/

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem r_isUnit (i : ι) :
    IsUnit (algebraMap (MvPolynomial (Var ι δ) K) (Localization.Away (tprod (K := K) (ι := ι) (δ := δ)))
      (r i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ ⟨tpart i, ?_⟩)
    (IsLocalization.Away.algebraMap_isUnit (tprod (K := K) (ι := ι) (δ := δ)))
  rw [tprod_eq i, mul_comm]

/-- The substitution on variables: `s_i ↦ −g_i / r_i`, all other variables fixed. -/
def subst (x : Var ι δ) : Localization.Away (tprod (K := K) (ι := ι) (δ := δ)) :=
  if x.2 = Sum.inl 3 then
    -(algebraMap (MvPolynomial (Var ι δ) K) (Localization.Away (tprod (K := K) (ι := ι) (δ := δ)))
        (gp (δ := δ) x.1)) * ↑(r_isUnit (K := K) (δ := δ) x.1).unit⁻¹
  else algebraMap (MvPolynomial (Var ι δ) K) (Localization.Away (tprod (K := K) (ι := ι) (δ := δ))) (X x)

def ψ : MvPolynomial (Var ι δ) K →ₐ[K] Localization.Away (tprod (K := K) (ι := ι) (δ := δ)) :=
  aeval subst

omit [CharZero K] in
theorem ψ_X_of_ne (x : Var ι δ) (hx : x.2 ≠ Sum.inl 3) :
    ψ (K := K) (X x) = algebraMap (MvPolynomial (Var ι δ) K) _ (X x) := by
  simp [ψ, subst, hx]

omit [CharZero K] in
theorem ψ_s (i : ι) :
    ψ (K := K) (δ := δ) (s i) =
      -(algebraMap (MvPolynomial (Var ι δ) K) (Localization.Away (tprod (K := K) (ι := ι) (δ := δ)))
        (gp (δ := δ) i)) * ↑(r_isUnit (K := K) (δ := δ) i).unit⁻¹ := by
  simp [ψ, subst, s]

omit [CharZero K] in
theorem ψ_C (c : K) : ψ (K := K) (ι := ι) (δ := δ) (C c) = algebraMap (MvPolynomial (Var ι δ) K) _ (C c) := by
  rw [ψ, aeval_C, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

omit [CharZero K] in
theorem ψ_u (i : ι) : ψ (K := K) (δ := δ) (u i) = algebraMap _ _ (u (K := K) (δ := δ) i) :=
  ψ_X_of_ne _ (by simp)

omit [CharZero K] in
theorem ψ_v (i : ι) : ψ (K := K) (δ := δ) (v i) = algebraMap _ _ (v (K := K) (δ := δ) i) :=
  ψ_X_of_ne _ (by simp)

omit [CharZero K] in
theorem ψ_r (i : ι) : ψ (K := K) (δ := δ) (r i) = algebraMap _ _ (r (K := K) (δ := δ) i) :=
  ψ_X_of_ne _ (by simp)

omit [CharZero K] in
theorem ψ_z (i : ι) (a : δ) : ψ (K := K) (z i a) = algebraMap _ _ (z (K := K) (ι := ι) i a) :=
  ψ_X_of_ne _ (by simp)

omit [CharZero K] in
theorem ψ_gp (i : ι) : ψ (K := K) (δ := δ) (gp i) = algebraMap _ _ (gp (K := K) (δ := δ) i) := by
  simp only [gp, map_add, map_mul, map_sum, ψ_u, ψ_v, ψ_z, ψ_C]

omit [CharZero K] in
theorem ψ_tprod : ψ (K := K) (ι := ι) (δ := δ) tprod = algebraMap _ _ (tprod (K := K) (ι := ι) (δ := δ)) := by
  have h : ψ (K := K) (ι := ι) (δ := δ) (∏ i : ι, r i) = algebraMap _ _ (∏ i : ι, r (K := K) (δ := δ) i) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => ψ_r i
  exact h

omit [CharZero K] in
theorem ψ_tpart (i : ι) : ψ (K := K) (δ := δ) (tpart i) = algebraMap _ _ (tpart (K := K) (δ := δ) i) := by
  simp only [tpart, map_prod, ψ_r]

omit [CharZero K] in
theorem ψ_shell (i : ι) : ψ (K := K) (δ := δ) (shell i) = 0 := by
  rw [shell_eq, map_add, map_mul, ψ_r, ψ_s, ψ_gp]
  have h := (r_isUnit (K := K) (δ := δ) i).mul_val_inv
  linear_combination (-(algebraMap (MvPolynomial (Var ι δ) K) _ (gp (K := K) (δ := δ) i))) * h

omit [CharZero K] in
theorem ψ_J : ∀ a ∈ J (K := K) (ι := ι) (δ := δ), ψ a = 0 := by
  intro a ha
  have hle : J (K := K) (ι := ι) (δ := δ) ≤ RingHom.ker (ψ (K := K) (ι := ι) (δ := δ)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ψ_shell i
  exact hle ha

omit [CharZero K] in
/-- **Denominator clearing.** Every polynomial is congruent modulo the hard shells to an `s`-free
polynomial after multiplication by a power of `t`. -/
theorem clear (a : MvPolynomial (Var ι δ) K) :
    ∃ N : ℕ, ∃ b : MvPolynomial (Var ι δ) K, tprod ^ N * a - b ∈ J ∧ ψ b = algebraMap _ _ b := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp, ψ_C c⟩
  | add p q hp hq =>
    obtain ⟨N, b, hb, hψb⟩ := hp
    obtain ⟨M, c, hc, hψc⟩ := hq
    refine ⟨N + M, tprod ^ M * b + tprod ^ N * c, ?_, ?_⟩
    · have e : tprod ^ (N + M) * (p + q) - (tprod ^ M * b + tprod ^ N * c) =
          tprod ^ M * (tprod ^ N * p - b) + tprod ^ N * (tprod ^ M * q - c) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ hc)
    · simp only [map_add, map_mul, map_pow, ψ_tprod, hψb, hψc]
  | mul_X p x hp =>
    obtain ⟨N, b, hb, hψb⟩ := hp
    by_cases hx : x.2 = Sum.inl 3
    · have hxe : x = (x.1, Sum.inl 3) := Prod.ext rfl hx
      rw [hxe]
      refine ⟨N + 1, -(b * tpart x.1 * gp x.1), ?_, ?_⟩
      · have e : tprod ^ (N + 1) * (p * X (x.1, Sum.inl 3)) - -(b * tpart x.1 * gp x.1) =
            tprod * X (x.1, Sum.inl 3) * (tprod ^ N * p - b) + b * tpart x.1 * shell x.1 := by
          rw [shell_eq, tprod_eq x.1]
          simp only [s]
          ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x.1, rfl⟩))
      · simp only [map_neg, map_mul, hψb, ψ_tpart, ψ_gp]
    · refine ⟨N, b * X x, ?_, ?_⟩
      · have e : tprod ^ N * (p * X x) - b * X x = X x * (tprod ^ N * p - b) := by ring
        rw [e]
        exact Ideal.mul_mem_left _ _ hb
      · rw [map_mul, map_mul, hψb, ψ_X_of_ne x hx]

/-! ### D. The explicit `s`-free polynomial `hpp` -/

/-- The `s`-free part of `finalShell`. -/
def H0 (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  (C (k (Sum.inl 0)) - ∑ i : ι, u i) * (C (k (Sum.inl 1)) - ∑ i : ι, v i) +
    (C (k (Sum.inl 2)) - ∑ i : ι, r i) * C (k (Sum.inl 3)) +
    C (1/2 : K) * ∑ a : δ, (C (k (Sum.inr a)) - ∑ i : ι, z i a) ^ 2

/-- The common coefficient `R − k₂` of the `s_i` in `finalShell`. -/
def Hc (k : Coord δ → K) : MvPolynomial (Var ι δ) K := (∑ j : ι, r j) - C (k (Sum.inl 2))

omit [CharZero K] [LinearOrder ι] [LinearOrder δ] in
theorem finalShell_decomp (k : Coord δ → K) :
    finalShell (ι := ι) k = H0 k + ∑ i : ι, s i * Hc k := by
  unfold finalShell quadratic H0 Hc
  simp only [u, v, r, s, z]
  rw [← Finset.sum_mul]
  ring

/-- `hpp = t·H₀ − Σ_i t_i (R − k₂) g_i`, the polynomial obtained from `t·finalShell` by the
substitution `s_i ↦ −g_i / r_i`. -/
def hpp (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  tprod * H0 k - ∑ i : ι, tpart i * Hc k * gp i

omit [CharZero K] [LinearOrder δ] in
theorem tprod_finalShell_sub (k : Coord δ → K) :
    tprod * finalShell (ι := ι) k - hpp k = ∑ i : ι, tpart i * Hc k * shell i := by
  rw [finalShell_decomp, hpp, mul_add, Finset.mul_sum]
  have h : ∀ i : ι, tprod (K := K) * (s i * Hc (δ := δ) k) = tpart i * Hc k * (r i * s i) := by
    intro i; rw [tprod_eq i]; ring
  simp only [h, shell_eq, mul_add, Finset.sum_add_distrib]
  ring

omit [CharZero K] [LinearOrder δ] in
theorem tprod_finalShell_sub_mem (k : Coord δ → K) :
    tprod * finalShell (ι := ι) k - hpp k ∈ J (K := K) (ι := ι) (δ := δ) := by
  rw [tprod_finalShell_sub]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

omit [CharZero K] in
theorem ψ_H0 (k : Coord δ → K) : ψ (K := K) (ι := ι) (H0 k) = algebraMap _ _ (H0 (ι := ι) k) := by
  simp only [H0, map_add, map_mul, map_sub, map_sum, map_pow, ψ_u, ψ_v, ψ_r, ψ_z, ψ_C]

omit [CharZero K] in
theorem ψ_Hc (k : Coord δ → K) : ψ (K := K) (ι := ι) (Hc k) = algebraMap _ _ (Hc (ι := ι) k) := by
  simp only [Hc, map_sub, map_sum, ψ_r, ψ_C]

omit [CharZero K] in
theorem ψ_hpp (k : Coord δ → K) : ψ (K := K) (ι := ι) (hpp k) = algebraMap _ _ (hpp (ι := ι) k) := by
  simp only [hpp, map_sub, map_mul, map_sum, ψ_tprod, ψ_tpart, ψ_H0, ψ_Hc, ψ_gp]

/-! ### E. Conditional primeness -/

/-- **Conditional primeness of the actual ideal.** If the explicit `s`-free polynomial `hpp k` is
a prime element of `K[u,v,r,s,z]` not dividing any `r_l`, then `shellIdeal k` is prime. Only the
Gröbner data (saturation) and the elimination bridge are used. -/
theorem shellIdeal_isPrime_of_prime (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K)
    (hprime : Prime (hpp (ι := ι) (δ := δ) k)) (hnd : ∀ l : ι, ¬ hpp (ι := ι) k ∣ r l) :
    (shellIdeal (ι := ι) k).IsPrime := by
  refine isPrime_of_elimination (S := Localization.Away (tprod (K := K) (ι := ι) (δ := δ)))
    tprod tprod_ne_zero (ψ (K := K) (ι := ι) (δ := δ)).toRingHom (shellIdeal k) J (finalShell k)
    (hpp k) (shellIdeal_eq_sup k) ψ_J ψ_tprod (ψ_hpp k) (tprod_finalShell_sub_mem k) clear
    (fun a n h => sat i₀ i₁ hne k a n h) ?_
  have hP : (Ideal.span {hpp (ι := ι) (δ := δ) k}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers tprod)
    (Localization.Away (tprod (K := K) (ι := ι) (δ := δ))) (Ideal.span {hpp k}) hP ?_
  · rwa [Ideal.map_span, Set.image_singleton] at hmap
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
    have ht : tprod (K := K) (ι := ι) (δ := δ) ∈ Ideal.span {hpp k} := hP.mem_of_pow_mem n hx'
    rw [tprod, Ideal.IsPrime.prod_mem_iff] at ht
    obtain ⟨l, -, hl⟩ := ht
    exact hnd l (Ideal.mem_span_singleton.mp hl)

end

end YMEYM.FixedSumPrimeSetup
