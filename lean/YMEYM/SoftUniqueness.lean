/-
# Soft-weight uniqueness for one-variable polynomials

A one-variable polynomial `p` over a field `K` that is forced to vanish to
prescribed orders `w i` at pairwise distinct points `a i` (a finite family) is
divisible by the *soft product* `∏ i, (X - C (a i)) ^ (w i)`.  If, in addition,
`p.natDegree ≤ d < ∑ i, w i`, then `p = 0`.

Specialisation used by the paper: `n` pion points of weight `1` and one
distinguished singlet point of weight `3`, with `p.natDegree ≤ 8` and `n ≥ 6`.
Writing `N = n + 1` for the total number of points, the total soft weight is
`n + 3 = N + 2 > 8`, so `p = 0`.

Sharpness control: over `ℚ`, with pion roots `1, …, 6` and singlet root `7` of
weight `2` only, the soft product itself is a nonzero polynomial of degree `8`
that satisfies every one of the weaker divisibility constraints (and is *not*
divisible by `(X - C 7) ^ 3`).

The proof uses pairwise coprimality of the linear factors and degree counting.
-/
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.BigOperators

open Polynomial

namespace YMEYM.SoftUniqueness

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-! ### The soft product and its elementary properties -/

/-- The soft product attached to points `a : ι → K` and weights `w : ι → ℕ`. -/
noncomputable def softProduct (a : ι → K) (w : ι → ℕ) : K[X] :=
  ∏ i, (X - C (a i)) ^ (w i)

theorem softProduct_monic (a : ι → K) (w : ι → ℕ) : (softProduct a w).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (a i)).pow (w i)

/-- The soft product is never zero (whatever the points and weights are; for an
empty index type or zero weights it is `1`). -/
theorem softProduct_ne_zero (a : ι → K) (w : ι → ℕ) : softProduct a w ≠ 0 :=
  (softProduct_monic a w).ne_zero

/-- The degree of the soft product is the total soft weight. -/
theorem natDegree_softProduct (a : ι → K) (w : ι → ℕ) :
    (softProduct a w).natDegree = ∑ i, w i := by
  unfold softProduct
  rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (a i)).pow (w i)]
  simp [Monic.natDegree_pow (monic_X_sub_C _)]

/-- Each individual factor `(X - C (a i)) ^ (w i)` divides the soft product. -/
theorem pow_X_sub_C_dvd_softProduct (a : ι → K) (w : ι → ℕ) (i : ι) :
    (X - C (a i)) ^ (w i) ∣ softProduct a w :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-! ### Divisibility by the product -/

/-- If the points `a i` are pairwise distinct (`Function.Injective a`,
equivalently `Pairwise fun i j => a i ≠ a j`) and each `(X - C (a i)) ^ (w i)` divides
`p`, then the soft product divides `p`.  The proof combines the pairwise
coprimality of distinct linear factors (hence of their powers) with
`Finset.prod_dvd_of_coprime`. -/
theorem softProduct_dvd_of_forall_dvd {a : ι → K} (ha : Function.Injective a)
    (w : ι → ℕ) {p : K[X]} (h : ∀ i, (X - C (a i)) ^ (w i) ∣ p) :
    softProduct a w ∣ p := by
  unfold softProduct
  refine Finset.prod_dvd_of_coprime ?_ fun i _ => h i
  intro i _ j _ hij
  exact ((pairwise_coprime_X_sub_C ha) hij).pow

/-- Same statement with the distinctness hypothesis phrased as
`Pairwise fun i j => a i ≠ a j`. -/
theorem softProduct_dvd_of_forall_dvd' {a : ι → K} (ha : Pairwise fun i j => a i ≠ a j)
    (w : ι → ℕ) {p : K[X]} (h : ∀ i, (X - C (a i)) ^ (w i) ∣ p) :
    softProduct a w ∣ p :=
  softProduct_dvd_of_forall_dvd (Function.injective_iff_pairwise_ne.mpr ha) w h

/-! ### Uniqueness from the degree bound -/

/-- If `p` is divisible by every `(X - C (a i)) ^ (w i)` (points
pairwise distinct), `p.natDegree ≤ d`, and `d < ∑ i, w i`, then `p = 0`.

For an empty index type or vanishing weights, the strict degree hypothesis
cannot hold. -/
theorem eq_zero_of_natDegree_lt_sum_weights {a : ι → K} (ha : Function.Injective a)
    (w : ι → ℕ) {p : K[X]} (h : ∀ i, (X - C (a i)) ^ (w i) ∣ p)
    {d : ℕ} (hd : p.natDegree ≤ d) (hlt : d < ∑ i, w i) : p = 0 := by
  by_contra hp
  have hle : (softProduct a w).natDegree ≤ p.natDegree :=
    natDegree_le_of_dvd (softProduct_dvd_of_forall_dvd ha w h) hp
  rw [natDegree_softProduct] at hle
  omega

/-! ### Pion weight one and singlet weight three -/

/-- Points indexed by `Option (Fin n)`: `none` is the singlet `s`, `some k` is the
pion `a k`. -/
def pionSingletPoints {n : ℕ} (a : Fin n → K) (s : K) : Option (Fin n) → K :=
  fun o => o.elim s a

/-- Weights: singlet weight `3`, pion weight `1`. -/
def pionSingletWeights (n : ℕ) : Option (Fin n) → ℕ :=
  fun o => o.elim 3 1

omit [Field K] in
theorem pionSingletPoints_injective {n : ℕ} {a : Fin n → K} (ha : Function.Injective a)
    {s : K} (hs : ∀ k, a k ≠ s) : Function.Injective (pionSingletPoints a s) := by
  intro o₁ o₂ hEq
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some k => exact absurd hEq.symm (hs k)
  | some k =>
    cases o₂ with
    | none => exact absurd hEq (hs k)
    | some l => exact congrArg some (ha hEq)

/-- Total soft weight: with `N = n + 1` points in total it equals `n + 3 = N + 2`. -/
theorem sum_pionSingletWeights (n : ℕ) : ∑ o, pionSingletWeights n o = n + 3 := by
  rw [Fintype.sum_option]
  simp [pionSingletWeights, add_comm]

/-- Let `a : Fin n → K` be `n ≥ 6` pairwise distinct pion points and
`s` a singlet point distinct from all of them.  If `X - C (a k)` divides `p` for
every pion, `(X - C s) ^ 3` divides `p`, and `p.natDegree ≤ 8`, then `p = 0`.
(The total number of points is `N = n + 1` and the total soft weight is
`n + 3 = N + 2 ≥ 9 > 8`.) -/
theorem eq_zero_of_pion_singlet {n : ℕ} (hn : 6 ≤ n) {a : Fin n → K}
    (ha : Function.Injective a) {s : K} (hs : ∀ k, a k ≠ s) {p : K[X]}
    (hpion : ∀ k, X - C (a k) ∣ p) (hsinglet : (X - C s) ^ 3 ∣ p)
    (hdeg : p.natDegree ≤ 8) : p = 0 := by
  refine eq_zero_of_natDegree_lt_sum_weights (pionSingletPoints_injective ha hs)
    (pionSingletWeights n) (p := p) ?_ hdeg ?_
  · intro o
    cases o with
    | none => exact hsinglet
    | some k => simpa [pionSingletPoints, pionSingletWeights] using hpion k
  · rw [sum_pionSingletWeights]
    omega

/-! ### Sharpness control over `ℚ` -/

/-- Pion roots `1, …, 6` (as `some k ↦ k + 1`) and singlet root `7` (as `none`). -/
def sharpPoints : Option (Fin 6) → ℚ :=
  pionSingletPoints (fun k : Fin 6 => ((k : ℕ) : ℚ) + 1) 7

/-- Pion weights `1` and singlet weight `2`. -/
def sharpWeights : Option (Fin 6) → ℕ :=
  fun o => o.elim 2 1

/-- The sharpness witness `∏_{k=1}^{6} (X - k) · (X - 7)^2 ∈ ℚ[X]`. -/
noncomputable def sharpWitness : ℚ[X] :=
  softProduct sharpPoints sharpWeights

theorem sharpWitness_ne_zero : sharpWitness ≠ 0 :=
  softProduct_ne_zero _ _

theorem sharpWitness_natDegree : sharpWitness.natDegree = 8 := by
  unfold sharpWitness
  rw [natDegree_softProduct, Fintype.sum_option]
  simp [sharpWeights]

/-- Each pion factor `X - C (k + 1)`, `k = 0, …, 5`, divides the witness. -/
theorem X_sub_C_dvd_sharpWitness (k : Fin 6) :
    X - C (((k : ℕ) : ℚ) + 1) ∣ sharpWitness := by
  have h := pow_X_sub_C_dvd_softProduct sharpPoints sharpWeights (some k)
  simpa [sharpWitness, sharpPoints, pionSingletPoints, sharpWeights] using h

/-- The weakened singlet factor `(X - C 7) ^ 2` divides the witness. -/
theorem X_sub_C_seven_sq_dvd_sharpWitness : (X - C (7 : ℚ)) ^ 2 ∣ sharpWitness :=
  pow_X_sub_C_dvd_softProduct sharpPoints sharpWeights none

theorem sharpPoints_injective : Function.Injective sharpPoints := by
  refine pionSingletPoints_injective ?_ ?_
  · intro i j hij
    have : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · intro k hk
    have h1 : ((k : ℕ) : ℚ) + 1 = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [h1] at hk
    have h2 : (k : ℕ) + 1 = 7 := by exact_mod_cast hk
    have := k.isLt
    omega

/-- The witness is *not* divisible by the full cubic singlet factor: if it were,
coprimality with the pion part would force `(X - C 7) ^ 3 ∣ (X - C 7) ^ 2`, which
is impossible by degree. -/
theorem not_X_sub_C_seven_cube_dvd_sharpWitness : ¬ (X - C (7 : ℚ)) ^ 3 ∣ sharpWitness := by
  intro hdvd
  -- split off the singlet factor from the soft product
  have hsplit : sharpWitness = (X - C (7 : ℚ)) ^ 2 * ∏ k : Fin 6, (X - C (((k : ℕ) : ℚ) + 1)) := by
    unfold sharpWitness softProduct
    rw [Fintype.prod_option]
    simp [sharpPoints, pionSingletPoints, sharpWeights]
  rw [hsplit] at hdvd
  -- `(X - C 7) ^ 3` is coprime to the pion part
  have hcop : IsCoprime ((X - C (7 : ℚ)) ^ 3) (∏ k : Fin 6, (X - C (((k : ℕ) : ℚ) + 1))) := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun k _ => ?_)
    have := (pairwise_coprime_X_sub_C sharpPoints_injective) (Option.some_ne_none k).symm
    simpa [Function.onFun, sharpPoints, pionSingletPoints] using this
  have h3 : (X - C (7 : ℚ)) ^ 3 ∣ (X - C (7 : ℚ)) ^ 2 := hcop.dvd_of_dvd_mul_right hdvd
  have hle := natDegree_le_of_dvd h3 (pow_ne_zero 2 (X_sub_C_ne_zero 7))
  rw [Monic.natDegree_pow (monic_X_sub_C _), Monic.natDegree_pow (monic_X_sub_C _),
    natDegree_X_sub_C] at hle
  omega

end YMEYM.SoftUniqueness
