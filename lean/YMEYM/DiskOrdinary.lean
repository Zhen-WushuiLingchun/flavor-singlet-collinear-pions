import YMEYM.DiskSource
import YMEYM.ShiftDataAlgebra

set_option autoImplicit false

/-!
# The ordinary (α'⁰) once-inserted disk coefficient `K₁C` and its vanishing at `n = 4, 6`

The corrected disk sewing relation of paper v1.14 (`eq:gd-sewing`) carries a second term
`−(1/6) D_L B^{[0]}_{N'}`, whose coefficient is the **ordinary** once-inserted disk entry
`eq:disk-entry` `B_N^{[0]} = (H₁^{(N+1)} C_{N+1})_w`.  In the frozen Lean objects that
contraction is the linear kernel row `K₁` of `YMEYM.DiskKernelRows` paired with the equal-split
Cayley vector `C`:

```
diskOrdinary n s C = Σ_{ρ ∈ DiskKernelRows.columns n} K1row n s ρ · C ρ
```

exactly the `α'⁰` companion of the cubic source `2 (K₃ C + K₁ (P₂ C)/6)` of
`DiskKernelRows.diskSourceCanonical` / `DiskSource.diskSource` (same `columns`, same `K1row`,
same dictionary `DiskSource.mandelstam`, same vector `DiskSource.Cvec`).

## What is proved here

* `diskOrdinary_four` / `diskOrdinarySource_four`: at `n = 4` the basis has the single column
  `ρ = [2]`, the row is `K₁ = s₂₃ = B(k₂, P)`, and this vanishes on a null conserved three-state
  configuration.  Hypotheses are exactly those of `YMEYM.diskSource_three_state_zero`
  (no period table occurs on the ordinary side at all).
* `six_point_ordinary`: **the actual-object six-point statement**.  On the actual Cayley
  recursion vector `CayleyEndpoint.recursiveVector` at the equal-split endpoint, and with the
  general even-`n` row `K1row` specialised at `n = 6`, the contraction vanishes, under exactly
  the kinematic hypotheses of `YMEYM.CayleyEndpoint.recursive_vector_eq` (symmetry of the
  metric, the four hard legs and the parent null, momentum conservation, the four three-hard-leg
  channels and the three mixed channels nonzero).  No hypothesis constrains the value, degree or
  regularity of the contraction itself.
* `diskOrdinarySource_six` and `diskOrdinarySource_six_of_regular`: the same statement for the
  general-`n` object `diskOrdinarySource B k P 6`, the second one deriving the seven channel
  exclusions from `DiskSource.RegularChannels B k P 6` exactly as
  `DiskSource.theorem1Statement_six_of_P2six` does.

## Mechanism (recorded, not assumed)

At `n = 6` the four signed terms of a canonical row give
`K₁ row = (s₄₅, −s₃₅, 0, 0, −s₃₅, s₂₅)` on the lexicographic columns
`(234),(243),(324),(342),(423),(432)` (frozen `DiskKernelRows.K1row_six_*`).  At the equal split
`s₂₅ = t₁/2`, `s₃₅ = t₂/2`, `s₄₅ = t₃/2` with `t = SixPointScalar.charges`, so the row is
`(1/2) · SixPointScalar.ordinaryOne`, and the two pole families `1/(b+c+d+e)` and `1/(c+d)` of
`SixPointScalar.finiteVector` cancel pairwise against `t₁t₂t₃`.  The proof below is a direct
field computation, not an appeal to `ordinary_rows_zero`.

## Scope

Finite `n = 4` and `n = 6` statements on the declared kinematic component only.  Nothing here is
an all-`n` claim, and `DiskSource.Theorem1Statement` remains unproved.
-/

namespace YMEYM.DiskOrdinary

open scoped BigOperators

noncomputable section

/-! ### A. Definitions (B2a.1) -/

section Defs

variable {K : Type*} [Field K] [CharZero K]

/-- **The ordinary (α'⁰) once-inserted disk coefficient.**  The linear kernel row `K₁` of
`YMEYM.DiskKernelRows` contracted with a vector `C` indexed by the basis columns
`DiskKernelRows.columns n`.  This is the `α'⁰` companion of
`DiskKernelRows.diskSourceCanonical`; no period matrix enters. -/
def diskOrdinary (n : ℕ) (s : ℕ → ℕ → K) (C : List ℕ → K) : K :=
  ((DiskKernelRows.columns n).map fun r => DiskKernelRows.K1row n s r * C r).sum

end Defs

section DefsPhysical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **The ordinary disk coefficient on the equal-split configuration.**  `diskOrdinary`
evaluated on the general-`n` endpoint dictionary `DiskSource.mandelstam` and on the actual
Cayley vector `DiskSource.Cvec`, i.e. on exactly the data that `DiskSource.diskSource` uses. -/
def diskOrdinarySource (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : K :=
  diskOrdinary n (DiskSource.mandelstam B k P n) (DiskSource.Cvec B k P n)

end DefsPhysical

section SixForm

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The `n = 6` contraction written over the lexicographic column order `colSix`
(`columns 6` and `colSix` are permutations of each other). -/
theorem diskOrdinary_six_eq (s : ℕ → ℕ → K) (C : List ℕ → K) :
    diskOrdinary 6 s C =
      ∑ i : Fin 6, DiskKernelRows.K1row 6 s (DiskKernelRows.colSix i) *
        C (DiskKernelRows.colSix i) := by
  simp only [diskOrdinary, DiskKernelRows.columns_six, DiskKernelRows.colSix, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end SixForm

/-! ### B. `n = 4`: the three-state ordinary zero (B2a.2) -/

section Four

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- At `n = 4` the basis has the single column `ρ = [2]` (`YMEYM.columns_four`) and the row is
`K₁ = s₂₃` (`YMEYM.K1row_four`). -/
theorem diskOrdinary_four (s : ℕ → ℕ → K) (C : List ℕ → K) :
    diskOrdinary 4 s C = s 2 3 * C [2] := by
  rw [diskOrdinary, YMEYM.columns_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, YMEYM.K1row_four]
  ring

end Four

section FourPhysical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **The three-state ordinary coefficient vanishes.**  Hypotheses are exactly those of
`YMEYM.diskSource_three_state_zero` (minus the period table, which the ordinary side does not
take): symmetry of the metric, the two hard legs and the parent null, momentum conservation.
As there, no hypothesis is placed on the Cayley vector. -/
theorem diskOrdinarySource_four (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 2, k i) + P = 0) :
    diskOrdinarySource B k P 4 = 0 := by
  have hc : k 1 + k 2 + P = 0 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hcons
    exact hcons
  have h1 : B (k 1) (k 1) = 0 := hnull 1 le_rfl (by norm_num)
  have h2 : B (k 2) (k 2) = 0 := hnull 2 (by norm_num) le_rfl
  have hp : P = -(k 1 + k 2) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hc
  have s21 := hsymm (k 2) (k 1)
  have h12 : B (k 1) (k 2) = 0 := by
    have h := hP
    rw [hp] at h
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, h1, h2, s21] at h
    linear_combination h / 2
  have hk2P : B (k 2) P = 0 := by
    rw [hp]; simp only [map_add, map_neg, h2, s21, h12]; ring
  rw [diskOrdinarySource, diskOrdinary_four, YMEYM.mandelstam_four_two_three, hk2P, zero_mul]

end FourPhysical

/-! ### C. `n = 6`: the five-invariant core (B2a.3) -/

section SixCore

variable {K : Type*} [Field K] [CharZero K]

/-- **The ordinary six-point contraction on the five-invariant chart.**  Only the three
half-parent invariants `s₂₅, s₃₅, s₄₅` enter the row `K₁`; on the equal-split chart they are
`t₁/2, t₂/2, t₃/2`, and the contraction with `SixPointScalar.finiteVector` vanishes
identically. -/
theorem ordinary_five_core (s : ℕ → ℕ → K) (a b c d e : K)
    (e25 : s 2 5 = -(a + d + e) / 2) (e35 : s 3 5 = (a + c + e) / 2)
    (e45 : s 4 5 = (a + b + d) / 2)
    (h0 : b + c + d + e ≠ 0) (h1 : b + e ≠ 0) (h2 : c + d ≠ 0) :
    ∑ i : Fin 6, DiskKernelRows.K1row 6 s (DiskKernelRows.colSix i) *
        SixPointScalar.finiteVector a b c d e i = 0 := by
  simp only [Fin.sum_univ_six, DiskKernelRows.colSix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val,
    DiskKernelRows.K1row_six_234, DiskKernelRows.K1row_six_243, DiskKernelRows.K1row_six_324,
    DiskKernelRows.K1row_six_342, DiskKernelRows.K1row_six_423, DiskKernelRows.K1row_six_432,
    SixPointScalar.finiteVector, SixPointScalar.charges,
    e25, e35, e45]
  field_simp
  ring

end SixCore

section SixPhysical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

set_option maxHeartbeats 1000000 in
/-- **The ordinary once-inserted disk coefficient vanishes at six points, on the actual
object.**  `C` is the vector of the six ordered amplitudes produced by the *actual* Cayley
recursion at the equal-split endpoint (`CayleyEndpoint.recursiveVector`), and the row is the
general even-`n` row `DiskKernelRows.K1row` specialised at `n = 6`.  The hypotheses are exactly
the kinematic hypotheses of `YMEYM.CayleyEndpoint.recursive_vector_eq`.

This is the `n = 6` instance of the paper's `eq:ordinary-alln` `B_N^{[0]} = 0`, the identity that
lets the second term of `eq:gd-sewing` be dropped. -/
theorem six_point_ordinary (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B k1 k1 = 0) (h2 : B k2 k2 = 0) (h3 : B k3 k3 = 0) (h4 : B k4 k4 = 0)
    (hP : B P P = 0) (hcons : k1 + k2 + k3 + k4 + P = 0)
    (hc1 : B (k2+k3+k4) (k2+k3+k4) ≠ 0) (hc2 : B (k1+k3+k4) (k1+k3+k4) ≠ 0)
    (hc3 : B (k1+k2+k4) (k1+k2+k4) ≠ 0) (hc4 : B (k1+k2+k3) (k1+k2+k3) ≠ 0)
    (hm0 : B k1 k2 + B k3 k4 ≠ 0) (hm1 : B k1 k3 + B k2 k4 ≠ 0) (hm2 : B k1 k4 + B k2 k3 ≠ 0) :
    ∑ i : Fin 6, DiskKernelRows.K1row 6 (DiskKernelRows.endpointMandelstam B k1 k2 k3 k4 P)
        (DiskKernelRows.colSix i) * CayleyEndpoint.recursiveVector B k1 k2 k3 k4 P i = 0 := by
  have hrec := CayleyEndpoint.recursive_vector_eq B k1 k2 k3 k4 P hsymm h1 h2 h3 h4 hP hcons
    hc1 hc2 hc3 hc4 hm0 hm1 hm2
  have hp : P = -(k1 + k2 + k3 + k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hcons
  have s21 := hsymm k2 k1; have s31 := hsymm k3 k1; have s32 := hsymm k3 k2
  have s41 := hsymm k4 k1; have s42 := hsymm k4 k2; have s43 := hsymm k4 k3
  have hsum : B k1 k2 + B k1 k3 + B k1 k4 + B k2 k3 + B k2 k4 + B k3 k4 = 0 := by
    have h := hP
    rw [hp] at h
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      h1, h2, h3, h4, s21, s31, s32, s41, s42, s43] at h
    linear_combination h / 2
  have hk2P : B k2 P = -(B k1 k2 + B k2 k3 + B k2 k4) := by
    rw [hp]; simp only [map_add, map_neg, h2, s21]; ring
  have hk3P : B k3 P = -(B k1 k3 + B k2 k3 + B k3 k4) := by
    rw [hp]; simp only [map_add, map_neg, h3, s31, s32]; ring
  have hk4P : B k4 P = -(B k1 k4 + B k2 k4 + B k3 k4) := by
    rw [hp]; simp only [map_add, map_neg, h4, s41, s42, s43]; ring
  have e25 : DiskKernelRows.endpointMandelstam B k1 k2 k3 k4 P 2 5 =
      -(2 * B k1 k2 + 2 * B k2 k3 + 2 * B k2 k4) / 2 := by
    show 2 * B k2 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk2P]
    ring
  have e35 : DiskKernelRows.endpointMandelstam B k1 k2 k3 k4 P 3 5 =
      (2 * B k1 k2 + 2 * B k1 k4 + 2 * B k2 k4) / 2 := by
    show 2 * B k3 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk3P]
    linear_combination -hsum
  have e45 : DiskKernelRows.endpointMandelstam B k1 k2 k3 k4 P 4 5 =
      (2 * B k1 k2 + 2 * B k1 k3 + 2 * B k2 k3) / 2 := by
    show 2 * B k4 ((1 / 2 : K) • P) = _
    simp only [map_smul, smul_eq_mul, hk4P]
    linear_combination -hsum
  have hh0 : 2 * B k1 k3 + 2 * B k1 k4 + 2 * B k2 k3 + 2 * B k2 k4 ≠ 0 := by
    intro hz; exact hm0 (by linear_combination hsum - hz / 2)
  have hh1 : 2 * B k1 k3 + 2 * B k2 k4 ≠ 0 := by
    intro hz; exact hm1 (by linear_combination hz / 2)
  have hh2 : 2 * B k1 k4 + 2 * B k2 k3 ≠ 0 := by
    intro hz; exact hm2 (by linear_combination hz / 2)
  simp only [hrec]
  exact ordinary_five_core (DiskKernelRows.endpointMandelstam B k1 k2 k3 k4 P)
    (2 * B k1 k2) (2 * B k1 k3) (2 * B k1 k4) (2 * B k2 k3) (2 * B k2 k4)
    e25 e35 e45 hh0 hh1 hh2

/-- **The same vanishing for the general-`n` object at `n = 6`**, with the hypotheses in the
`k 1 … k 4` spelling of `DiskSource.theorem1_six`. -/
theorem diskOrdinarySource_six (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B (k 1) (k 1) = 0) (h2 : B (k 2) (k 2) = 0) (h3 : B (k 3) (k 3) = 0)
    (h4 : B (k 4) (k 4) = 0) (hP : B P P = 0)
    (hcons : k 1 + k 2 + k 3 + k 4 + P = 0)
    (hc1 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (hc2 : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0)
    (hc3 : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0)
    (hc4 : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0)
    (hm0 : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0)
    (hm1 : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0)
    (hm2 : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0) :
    diskOrdinarySource B k P 6 = 0 := by
  rw [diskOrdinarySource, diskOrdinary_six_eq]
  simp only [DiskSource.Cvec_six, DiskSource.mandelstam_six]
  exact six_point_ordinary B (k 1) (k 2) (k 3) (k 4) P hsymm h1 h2 h3 h4 hP hcons
    hc1 hc2 hc3 hc4 hm0 hm1 hm2

/-- **The vanishing under the regularity hypothesis of Theorem 1.**  The seven channel
exclusions of `CayleyEndpoint.recursive_vector_eq` are *derived* from
`DiskSource.RegularChannels B k P 6`, exactly as in
`DiskSource.theorem1Statement_six_of_P2six`; the remaining hypotheses are the `n = 6` instance of
the kinematic hypotheses of `DiskSource.Theorem1Statement`. -/
theorem diskOrdinarySource_six_of_regular (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), k i) + P = 0)
    (hreg : DiskSource.RegularChannels B k P 6) :
    diskOrdinarySource B k P 6 = 0 := by
  have hc : k 1 + k 2 + k 3 + k 4 + P = 0 := by
    rw [show Finset.Icc 1 (6 - 2) = ({1, 2, 3, 4} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hcons
    rw [show k 1 + k 2 + k 3 + k 4 + P = k 1 + (k 2 + (k 3 + k 4)) + P from by abel]
    exact hcons
  have h1 : B (k 1) (k 1) = 0 := hnull 1 (by norm_num) (by norm_num)
  have h2 : B (k 2) (k 2) = 0 := hnull 2 (by norm_num) (by norm_num)
  have h3 : B (k 3) (k 3) = 0 := hnull 3 (by norm_num) (by norm_num)
  have h4 : B (k 4) (k 4) = 0 := hnull 4 (by norm_num) (by norm_num)
  have hcol : ∀ r ∈ DiskKernelRows.columns 6,
      DiskSource.RegularWord B (DiskSource.diskWord K k P r).dropLast := hreg.1
  have hmem : ∀ r ∈ [[2, 3, 4], [3, 2, 4], [3, 4, 2], [2, 4, 3], [4, 2, 3], [4, 3, 2]],
      r ∈ DiskKernelRows.columns 6 := by
    rw [DiskKernelRows.columns_six]; exact fun r hr => hr
  have w234 := DiskSource.three_channels_of_regular B (k 1) (k 2) (k 3) (k 4) ((1 / 2 : K) • P)
    (hcol [2, 3, 4] (hmem _ (by simp)))
  have w324 := DiskSource.three_channels_of_regular B (k 1) (k 3) (k 2) (k 4) ((1 / 2 : K) • P)
    (hcol [3, 2, 4] (hmem _ (by simp)))
  have w342 := DiskSource.three_channels_of_regular B (k 1) (k 3) (k 4) (k 2) ((1 / 2 : K) • P)
    (hcol [3, 4, 2] (hmem _ (by simp)))
  have w243 := DiskSource.three_channels_of_regular B (k 1) (k 2) (k 4) (k 3) ((1 / 2 : K) • P)
    (hcol [2, 4, 3] (hmem _ (by simp)))
  have w423 := DiskSource.three_channels_of_regular B (k 1) (k 4) (k 2) (k 3) ((1 / 2 : K) • P)
    (hcol [4, 2, 3] (hmem _ (by simp)))
  have hc4' : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0 := w234.1
  have hc1' : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0 := w234.2.1
  have hc2' : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0 := w342.1
  have hc3' : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0 := w243.1
  have hm0' : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0 := by
    rw [← DiskSource.mixed_channel B (k 1) (k 2) (k 3) (k 4) P hsymm h1 h2 h3 h4 hP hc]
    exact w234.2.2
  have hm1' : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0 := by
    rw [← DiskSource.mixed_channel B (k 1) (k 3) (k 2) (k 4) P hsymm h1 h3 h2 h4 hP
      (by rw [show k 1 + k 3 + k 2 + k 4 + P = k 1 + k 2 + k 3 + k 4 + P from by abel]; exact hc)]
    exact w324.2.2
  have hm2' : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0 := by
    rw [← DiskSource.mixed_channel B (k 1) (k 4) (k 2) (k 3) P hsymm h1 h4 h2 h3 hP
      (by rw [show k 1 + k 4 + k 2 + k 3 + P = k 1 + k 2 + k 3 + k 4 + P from by abel]; exact hc)]
    exact w423.2.2
  exact diskOrdinarySource_six B k P hsymm h1 h2 h3 h4 hP hc
    hc1' hc2' hc3' hc4' hm0' hm1' hm2'

end SixPhysical

end

end YMEYM.DiskOrdinary
