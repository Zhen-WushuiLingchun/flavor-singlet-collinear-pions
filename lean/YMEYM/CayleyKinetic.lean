import YMEYM.ChiralAction
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The kinetic Cayley action and its ordered vertices

We extract the ordered coefficient from the actual differentiated Cayley
matrix field. The two directional derivatives are kept distinct until the
metric contraction. Derivative weights are momentum components, with their
common Fourier factors stripped; they are not the scalar-source charges
`s_iP = 2 P·k_i`.
-/

namespace YMEYM.CayleyKinetic

open ChiralAction
open scoped Fin.NatCast Fin.CommRing

section Trace

variable {A : Type*} [Ring A]

/-- Cyclicity, rather than commutation through the differentiated fields,
combines the Cayley inverses in the quadratic current trace. -/
theorem trace_cayley_product {M : Type*} [AddCommMonoid M] (τ : A →+ M)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (Y Z : A) (up um : Aˣ) :
    τ ((2 * ((↑up⁻¹ : A)*Y*↑um⁻¹)) * (2 * ((↑up⁻¹ : A)*Z*↑um⁻¹))) =
      4 • τ ((Y*↑(up*um)⁻¹) * (Z*↑(up*um)⁻¹)) := by
  have h : (2 * ((↑up⁻¹ : A)*Y*↑um⁻¹)) * (2 * ((↑up⁻¹ : A)*Z*↑um⁻¹)) =
      (4:ℕ) • ((↑up⁻¹ : A) * (Y*↑um⁻¹*↑up⁻¹*Z*↑um⁻¹)) := by
    rw [nsmul_eq_mul]
    noncomm_ring
    norm_num [nsmul_eq_mul]
  rw [h, map_nsmul, hτ]
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

end Trace

section Coefficient

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- The scalar geometric factor starts at degree `2n`, so no positive power
of it changes a squarefree degree-`n` coefficient. -/
theorem coeff_sqf_nu_pow_mul (c : K) (k : ℕ) (F : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (sqf n)
      (MvPowerSeries.invOfUnit (1-(c^n • MvPowerSeries.monomial (sqf n) (1:K))^2) 1 ^ k * F) =
      MvPowerSeries.coeff (sqf n) F := by
  set ρ : MvPowerSeries (Fin n) K := c^n • MvPowerSeries.monomial (sqf n) (1:K) with hρ
  set ν : MvPowerSeries (Fin n) K := MvPowerSeries.invOfUnit (1-ρ^2) 1 with hν
  have hc : MvPowerSeries.constantCoeff (1-ρ^2) = ((1:Kˣ):K) := by
    rw [map_sub, map_one, map_pow, hρ, constantCoeff_smul_monomial_sqf,
      zero_pow two_ne_zero, sub_zero, Units.val_one]
  have hν1 : ν*(1-ρ^2)=1 := MvPowerSeries.invOfUnit_mul _ _ hc
  obtain ⟨G,hG⟩ := sub_dvd_pow_sub_pow ν 1 k
  rw [one_pow] at hG
  have hν2 : ν-1 = ρ^2*ν := by linear_combination hν1
  have hk : ν^k = 1+ρ^2*(ν*G) := by linear_combination hG + G*hν2
  have hz : ∀ H : MvPowerSeries (Fin n) K,
      MvPowerSeries.coeff (sqf n) (ρ^2*H)=0 := by
    intro H
    rw [hρ, smul_pow, smul_mul_assoc, MvPowerSeries.coeff_smul,
      sq (MvPowerSeries.monomial (sqf n) (1:K)), mul_assoc,
      coeff_sqf_monomial_monomial_mul, mul_zero]
  rw [hk, add_mul, one_mul, map_add, mul_assoc, hz, add_zero]

theorem coeff_sqf_trace_two_block (t u : Fin n → K) (c : K) (k l : ℕ) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace
      ((c^(2*k+1) • pathProd (wordK t k)) * (c^(2*l+1) • pathProd (wordK u l)))) =
      if 2+2*(k+l)=n then c^n * ∑ j : Fin n, t j * u (j+((2*k+1:ℕ):Fin n)) else 0 := by
  rw [smul_mul_smul_comm, ← pathProd_append, Matrix.trace_smul, MvPowerSeries.coeff_smul]
  have hlen : (wordK t k ++ wordK u l).length = 2+2*(k+l) := by
    simp only [List.length_append, wordK_length]
    omega
  split_ifs with h
  · rw [coeff_sqf_trace_pathProd _ (hlen.trans h)]
    have hp : c^(2*k+1)*c^(2*l+1)=c^n := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp]
    simp only [pw_append, pw_wordK, wordK_length]
  · rw [coeff_sqf_trace_pathProd_of_ne _ (by omega), mul_zero]

/-- The exact ordered coefficient, before reducing the two odd gaps. -/
theorem coeff_sqf_trace_LM_product (t u : Fin n → K) (c : K) (hn : Even n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn * LM u c hn)) =
      4*c^n * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        if 2+2*(k+l)=n then ∑ j : Fin n, t j*u (j+((2*k+1:ℕ):Fin n)) else 0 := by
  rw [LM_eq, LM_eq]
  have hτ := trace_cayley_product
    (Matrix.traceAddMonoidHom (Fin n) (MvPowerSeries (Fin n) K))
    (fun a b => Matrix.trace_mul_comm a b) (c • shift t) (c • shift u)
    (upU c hn) (umU c)
  simp only [Matrix.traceAddMonoidHom_apply] at hτ
  rw [hτ, inv_upU_mul_umU, map_nsmul, Matrix.mul_smul, Matrix.mul_smul,
    smul_mul_smul_comm, ← sq, Matrix.trace_smul, smul_eq_mul,
    coeff_sqf_nu_pow_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [shift_mul_sq_pow]
  rw [Finset.sum_mul_sum]
  simp only [Matrix.trace_sum, map_sum, coeff_sqf_trace_two_block]
  simp only [mul_assoc, Finset.mul_sum, mul_ite, mul_zero]

end Coefficient

section TwoGaps

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem sum_two_gaps (hn : Even n) (f : ℕ → K) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if 2+2*(k+l)=n then f k else 0) = ∑ k ∈ Finset.range (n/2), f k := by
  classical
  have he : n%2=0 := Nat.even_iff.mp hn
  have hi : ∀ k ∈ Finset.range n,
      (∑ l ∈ Finset.range n, if 2+2*(k+l)=n then f k else 0) =
        if k<n/2 then f k else 0 := by
    intro k hk
    by_cases h : k<n/2
    · rw [if_pos h, Finset.sum_eq_single (n/2-1-k)]
      · rw [if_pos (by omega)]
      · intro b hb hne
        rw [if_neg (by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hi, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

omit [NeZero n] in
theorem odd_gap_iff_opposite (hn : Even n) (j q : Fin n) :
    Odd (gap n j q) ↔ j.val%2 ≠ q.val%2 := by
  have he : n%2=0 := Nat.even_iff.mp hn
  have hj := j.isLt
  have hq := q.isLt
  rw [gap_eq, Nat.odd_iff]
  split_ifs <;> omega

/-- An odd gap has a unique nonnegative half-gap parameter. -/
theorem sum_odd_gaps (hn : Even n) (j : Fin n) (f : Fin n → K) :
    (∑ k ∈ Finset.range (n/2), f (j+((2*k+1:ℕ):Fin n))) =
      ∑ q : Fin n, if j.val%2 ≠ q.val%2 then f q else 0 := by
  classical
  have he : n%2=0 := Nat.even_iff.mp hn
  have h := Finset.sum_nbij'
    (s := Finset.range (n/2))
    (t := (Finset.univ : Finset (Fin n)).filter (fun q => Odd (gap n j q)))
    (fun k => j+((2*k+1:ℕ):Fin n)) (fun q => gap n j q/2)
    (f := fun k => f (j+((2*k+1:ℕ):Fin n))) (g := f)
    (by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [gap_add n j _ (by omega)]
      exact ⟨k,rfl⟩)
    (by
      intro q hq
      have hlt := gap_lt n j q
      simp only [Finset.mem_range]
      omega)
    (by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [gap_add n j _ (by omega)]
      omega)
    (by
      intro q hq
      have ho := (Finset.mem_filter.mp hq).2
      rw [Nat.odd_iff] at ho
      have hg : 2*(gap n j q/2)+1 = gap n j q := by omega
      rw [hg, ← eq_add_gap])
    (by intro k hk; rfl)
  rw [h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [odd_gap_iff_opposite hn]

/-- Even and odd positions use zero-based indices. -/
def paritySum (b : ℕ) (t : Fin n → K) : K :=
  ∑ j : Fin n, if j.val%2=b then t j else 0

omit [NeZero n] in
theorem sum_eq_paritySum (t : Fin n → K) :
    (∑ j : Fin n, t j) = paritySum 0 t + paritySum 1 t := by
  rw [paritySum, paritySum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Nat.mod_lt j.val (by omega : 0<2)
  by_cases h : j.val%2=0
  · simp [h]
  · have h1 : j.val%2=1 := by omega
    simp [h1]

omit [NeZero n] in
theorem opposite_pair_sum (t u : Fin n → K) :
    (∑ j : Fin n, ∑ q : Fin n,
      if j.val%2 ≠ q.val%2 then t j*u q else 0) =
      paritySum 0 t * paritySum 1 u + paritySum 1 t * paritySum 0 u := by
  classical
  simp only [paritySum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro q hq
  have hjm := Nat.mod_lt j.val (by omega : 0<2)
  have hqm := Nat.mod_lt q.val (by omega : 0<2)
  rcases (show j.val%2=0 ∨ j.val%2=1 by omega) with h0 | h1 <;>
    rcases (show q.val%2=0 ∨ q.val%2=1 by omega) with g0 | g1 <;>
    simp [*]

/-- Every even ordered quadratic-current coefficient, before conservation. -/
theorem coeff_sqf_trace_LM_product_parity (t u : Fin n → K) (c : K) (hn : Even n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn * LM u c hn)) =
      4*c^n*(paritySum 0 t*paritySum 1 u + paritySum 1 t*paritySum 0 u) := by
  rw [coeff_sqf_trace_LM_product, sum_two_gaps hn, Finset.sum_comm]
  have hs : (∑ j : Fin n, ∑ k ∈ Finset.range (n/2), t j*u (j+((2*k+1:ℕ):Fin n))) =
      ∑ j : Fin n, ∑ q : Fin n, if j.val%2≠q.val%2 then t j*u q else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.mul_sum, sum_odd_gaps hn, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  rw [hs, opposite_pair_sum]

/-- With conserved derivative weights, the opposite-parity product becomes
the square of the alternating half of the word. No mass-shell condition is used. -/
theorem coeff_sqf_trace_LM_product_conserved (t u : Fin n → K) (c : K) (hn : Even n)
    (ht : ∑ j : Fin n, t j = 0) (hu : ∑ j : Fin n, u j = 0) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn * LM u c hn)) =
      -8*c^n*paritySum 0 t*paritySum 0 u := by
  rw [sum_eq_paritySum] at ht hu
  rw [coeff_sqf_trace_LM_product_parity]
  have ht' : paritySum 1 t = -paritySum 0 t := by linear_combination ht
  have hu' : paritySum 1 u = -paritySum 0 u := by linear_combination hu
  rw [ht',hu']
  ring

end TwoGaps

section Kinetic

noncomputable section

variable {K : Type*} [CommRing K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The actual quadratic-current trace contracted with a constant component
metric. No symmetry or nondegeneracy is required for coefficient extraction. -/
def kineticTrace (g : Matrix ι ι K) (p : Fin n → ι → K) (c : K) (hn : Even n) :
    MvPowerSeries (Fin n) K :=
  ∑ μ : ι, ∑ ν : ι, g μ ν • Matrix.trace
    (LM (fun j => p j μ) c hn * LM (fun j => p j ν) c hn)

/-- Momentum sum on the zero-based even positions. -/
def evenMomentum (p : Fin n → ι → K) : ι → K :=
  fun μ => paritySum 0 (fun j => p j μ)

/-- Actual kinetic-action coefficient at every even valency, under momentum
conservation alone. The external momenta need not be null. -/
theorem coefficient_kineticTrace (g : Matrix ι ι K) (p : Fin n → ι → K)
    (c : K) (hn : Even n) (hp : ∑ j : Fin n, p j = 0) :
    MvPowerSeries.coeff (sqf n) (kineticTrace g p c hn) =
      -8*c^n * Matrix.toBilin' g (evenMomentum p) (evenMomentum p) := by
  have hc : ∀ μ, ∑ j : Fin n, p j μ = 0 := by
    intro μ
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hp μ
  simp only [kineticTrace, map_sum, MvPowerSeries.coeff_smul,
    coeff_sqf_trace_LM_product_conserved _ _ c hn (hc _) (hc _)]
  rw [Matrix.toBilin'_apply]
  simp only [evenMomentum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  apply Finset.sum_congr rfl
  intro ν hν
  ring

end

end Kinetic

section Normalized

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- Fourier stripping and `a²=1/(2F²)` turn the kinetic prefactor into
`1/(8a²)`. Removing the common `a^(n-2)` leaves this normalized coefficient. -/
theorem normalized_kinetic_vertex (g : Matrix ι ι K) (p : Fin n → ι → K)
    (c a : K) (hca : c^2 = -a^2) (ha : a≠0) (hn : Even n) (h2 : 2≤n)
    (hp : ∑ j : Fin n, p j = 0) :
    MvPowerSeries.coeff (sqf n) (kineticTrace g p c hn) / (8*a^n) =
      (-1)^(n/2-1) * Matrix.toBilin' g (evenMomentum p) (evenMomentum p) := by
  rw [coefficient_kineticTrace g p c hn hp]
  obtain ⟨m,hm⟩ := id hn
  obtain ⟨k,hk⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
  have hc : c^n = -((-1:K)^k)*a^n := by
    rw [hm, ← two_mul, pow_mul, hca, neg_pow, hk, pow_succ,
      ← pow_mul]
    ring
  have he : n/2-1=k := by omega
  rw [hc,he]
  have hden : (8:K)*a^n≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  field_simp

end

end Normalized

section RecursiveVertex

open CayleyTrees

variable {V : Type*} [AddCommMonoid V]

/-- The list operation used by the recursion is the zero-based even-position
sum used by the action coefficient. -/
theorem alt_sum_ofFn : ∀ (n : ℕ) (p : Fin n → V),
    (alt (List.ofFn p)).sum = ∑ j : Fin n, if j.val%2=0 then p j else 0
  | 0,p => by simp [alt]
  | 1,p => by simp [List.ofFn_succ, alt]
  | n+2,p => by
    rw [List.ofFn_succ, List.ofFn_succ, alt, List.sum_cons,
      alt_sum_ofFn n (fun j => p j.succ.succ), Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_mod, if_true, Fin.val_succ,
      Nat.reduceMod, one_ne_zero, if_false, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h : (j.val+1+1)%2=j.val%2 := by omega
    simp only [h]

omit [AddCommMonoid V] in
theorem alt_append_last_odd : ∀ (w : List V), w.length%2=1 → ∀ root,
    alt (w++[root]) = alt w
  | [],h,root => by simp at h
  | [x],h,root => rfl
  | x::y::w,h,root => by
    simp only [List.cons_append, alt]
    congr 1
    apply alt_append_last_odd w
    simp only [List.length_cons] at h
    omega

end RecursiveVertex

section ActionToRecursion

noncomputable section

open CayleyTrees

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The normalized coefficient from the actual kinetic action is exactly the
vertex used by the recursion, with the root in the final even position.
The children may be off shell. -/
theorem kinetic_eq_recursive_vertex (g : Matrix ι ι K) (p : Fin (m+1) → ι → K)
    (c a : K) (hca : c^2 = -a^2) (ha : a≠0) (hn : Even (m+1)) (hm : 1≤m)
    (hp : ∑ j : Fin (m+1), p j = 0) :
    MvPowerSeries.coeff (sqf (m+1)) (kineticTrace g p c hn) / (8*a^(m+1)) =
      vertex (Matrix.toBilin' g)
        ((List.ofFn (fun j : Fin m => p j.castSucc)).map fun v => [v]) := by
  let w := List.ofFn (fun j : Fin m => p j.castSucc)
  have hodd : m%2=1 := by have he := Nat.even_iff.mp hn; omega
  have hf : List.ofFn p = w++[p (Fin.last m)] := by
    simpa only [List.concat_eq_append] using List.ofFn_succ' p
  have hw : w.length=m := List.length_ofFn
  have he : evenMomentum p = (alt w).sum := by
    calc evenMomentum p = (alt (List.ofFn p)).sum := by
          rw [alt_sum_ofFn]
          ext μ
          simp only [evenMomentum, paritySum, Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> rfl
      _ = (alt w).sum := by rw [hf, alt_append_last_odd w (hw ▸ hodd)]
  have hv : oddSum (w.map fun v => [v]) = (alt w).sum := by
    simp only [oddSum, alt_map]
    simp [Function.comp_def]
  rw [normalized_kinetic_vertex g p c a hca ha hn (by omega) hp]
  change _ = vertex (Matrix.toBilin' g) (w.map fun v => [v])
  rw [vertex, List.length_map, hw, hv, he]
  congr 2
  omega

end

end ActionToRecursion

section AllValencies

noncomputable section

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- The Cayley current at any valency. Both units use their actual geometric
inverses; no parity condition is imposed on the number of plane waves. -/
def currentAll (t : Fin n → K) (c : K) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  ((umU (-c) * (umU c)⁻¹)⁻¹ :
    (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val *
  (wD t).matrix (umU (-c) * (umU c)⁻¹ :
    (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val

theorem umU_neg_val (c : K) :
    ((umU (-c) : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ) :
      Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) = 1+c • piM K n := by
  simp only [umU_val, neg_smul, sub_neg_eq_add]

theorem currentAll_eq (t : Fin n → K) (c : K) :
    currentAll t c = 2 * (((umU (-c))⁻¹ :
      (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val *
      (c • shift t) * ((umU c)⁻¹ :
      (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val) := by
  rw [currentAll, cayley_current (wD t).matrix (c • piM K n) (umU (-c)) (umU c)
    (umU_neg_val c) (umU_val c), matDer_smul, matDer_piM]

theorem inverse_combined_all (c : K) :
    ((umU (-c) * umU c)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val =
      MvPowerSeries.invOfUnit (1-(c^n • MvPowerSeries.monomial (sqf n) (1:K))^2) 1 •
        ∑ k ∈ Finset.range n, ((c • piM K n)^2)^k := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [val_mul_eq_one_sub_sq (c • piM K n) _ _ (umU_neg_val c) (umU_val c)]
  refine (one_sub_mul_geom ((c • piM K n)^2) _ ?_ ?_).1
  · rw [← pow_mul, mul_comm, pow_mul, smul_piM_pow_n, smul_pow, one_pow]
  · rw [map_pow, constantCoeff_smul_monomial_sqf, zero_pow two_ne_zero]

theorem currentAll_eq_even (t : Fin n → K) (c : K) (hn : Even n) :
    currentAll t c = LM t c hn := by
  have hu : (umU (-c) : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ) = upU c hn := by
    apply Units.ext
    rw [umU_neg_val, upU_val]
  rw [currentAll, LM, hu]

/-- The ordered coefficient has two differentiated marks with even numbers
of fields between them, for every positive valency. -/
theorem coefficient_currentAll_product (t u : Fin n → K) (c : K) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (currentAll t c * currentAll u c)) =
      4*c^n * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        if 2+2*(k+l)=n then ∑ j : Fin n, t j*u (j+((2*k+1:ℕ):Fin n)) else 0 := by
  rw [currentAll_eq, currentAll_eq]
  have hτ := trace_cayley_product
    (Matrix.traceAddMonoidHom (Fin n) (MvPowerSeries (Fin n) K))
    (fun a b => Matrix.trace_mul_comm a b) (c • shift t) (c • shift u)
    (umU (-c)) (umU c)
  simp only [Matrix.traceAddMonoidHom_apply] at hτ
  rw [hτ, inverse_combined_all, map_nsmul, Matrix.mul_smul, Matrix.mul_smul,
    smul_mul_smul_comm, ← sq, Matrix.trace_smul, smul_eq_mul,
    coeff_sqf_nu_pow_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [shift_mul_sq_pow]
  rw [Finset.sum_mul_sum]
  simp only [Matrix.trace_sum, map_sum, coeff_sqf_trace_two_block]
  simp only [mul_assoc, Finset.mul_sum, mul_ite, mul_zero]

/-- Odd kinetic vertices vanish already off shell, before momentum
conservation. This follows from coefficient extraction, not an imposed rule. -/
theorem coefficient_currentAll_odd (t u : Fin n → K) (c : K) (hn : Odd n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (currentAll t c * currentAll u c)) = 0 := by
  rw [coefficient_currentAll_product]
  have ho := Nat.odd_iff.mp hn
  have hz : ∀ k l : ℕ, ¬ 2+2*(k+l)=n := by omega
  simp only [hz, if_false, Finset.sum_const_zero, mul_zero]

variable {ι : Type*} [Fintype ι]

/-- The metric-contracted action at any positive valency. -/
def kineticTraceAll (g : Matrix ι ι K) (p : Fin n → ι → K) (c : K) :
    MvPowerSeries (Fin n) K :=
  ∑ μ : ι, ∑ ν : ι, g μ ν • Matrix.trace
    (currentAll (fun j => p j μ) c * currentAll (fun j => p j ν) c)

theorem kineticTraceAll_even
    (g : Matrix ι ι K) (p : Fin n → ι → K) (c : K) (hn : Even n) :
    kineticTraceAll g p c = kineticTrace g p c hn := by
  simp only [kineticTraceAll, kineticTrace, currentAll_eq_even _ _ hn]

theorem coefficient_kineticTraceAll_odd (g : Matrix ι ι K) (p : Fin n → ι → K)
    (c : K) (hn : Odd n) :
    MvPowerSeries.coeff (sqf n) (kineticTraceAll g p c) = 0 := by
  simp only [kineticTraceAll, map_sum, MvPowerSeries.coeff_smul,
    coefficient_currentAll_odd _ _ c hn, mul_zero, Finset.sum_const_zero]

end

end AllValencies

end YMEYM.CayleyKinetic
