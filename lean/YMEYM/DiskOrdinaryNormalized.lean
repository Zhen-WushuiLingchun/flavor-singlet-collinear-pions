import YMEYM.DiskOrdinary

set_option autoImplicit false

/-!
# The ordinary disk entry in the normalization of paper v1.14

`eq:source-definition` fixes `H₁ = 2 K₁`.  Component 032 proves vanishing of
`K₁ C`, but its documentation identifies that contraction with `B^[0]`.
The latter identification misses a factor of two.  We preserve the 032
definitions and proofs and supply the literal paper object here.

The all-n statements below are definition/normalization dictionaries only.
Vanishing on the actual Cayley amplitudes is proved only for input n = 4, 6.
The nonzero control uses arbitrary column data, not physical amplitudes;
its purpose is to detect the normalization that a zero contraction cannot test.
-/

namespace YMEYM.DiskOrdinaryNormalized

open scoped BigOperators

noncomputable section

section Algebra

variable {K : Type*} [Field K] [CharZero K]

/-- The linear source row of `eq:source-definition`. -/
def H1row (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) : K :=
  2 * DiskKernelRows.K1row n s r

/-- The paper's ordinary entry `B^[0] = H₁ C`, in its fixed column order. -/
def ordinary (n : ℕ) (s : ℕ → ℕ → K) (C : List ℕ → K) : K :=
  ((DiskKernelRows.columns n).map fun r => H1row n s r * C r).sum

omit [CharZero K] in
/-- This identity is valid for arbitrary column data; it is not a zero test. -/
theorem ordinary_eq_two_raw (n : ℕ) (s : ℕ → ℕ → K) (C : List ℕ → K) :
    ordinary n s C = 2 * DiskOrdinary.diskOrdinary n s C := by
  unfold ordinary DiskOrdinary.diskOrdinary
  generalize DiskKernelRows.columns n = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, H1row] at *
    rw [ih]
    ring

theorem ordinary_eq_zero_iff (n : ℕ) (s : ℕ → ℕ → K) (C : List ℕ → K) :
    ordinary n s C = 0 ↔ DiskOrdinary.diskOrdinary n s C = 0 := by
  rw [ordinary_eq_two_raw, mul_eq_zero]
  simp

/-- Nonzero arbitrary-data control: raw `K₁ C = 15`, paper `H₁ C = 30`. -/
theorem normalization_control :
    DiskOrdinary.diskOrdinary 4 (fun _ _ => (5 : ℚ)) (fun _ => 3) = 15 ∧
      ordinary 4 (fun _ _ => (5 : ℚ)) (fun _ => 3) = 30 := by
  rw [ordinary_eq_two_raw, DiskOrdinary.diskOrdinary_four]
  norm_num

end Algebra

section ActualObjects

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- `eq:disk-entry` evaluated on the actual equal-split Cayley vector. -/
def ordinarySource (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : K :=
  ordinary n (DiskSource.mandelstam B k P n) (DiskSource.Cvec B k P n)

theorem ordinarySource_eq_two_raw (B : LinearMap.BilinForm K V) (k : ℕ → V)
    (P : V) (n : ℕ) :
    ordinarySource B k P n = 2 * DiskOrdinary.diskOrdinarySource B k P n :=
  ordinary_eq_two_raw n _ _

/-- The three-output-state zero, below Theorem 1's five-state seed. -/
theorem ordinarySource_four (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hs : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hc : (∑ i ∈ Finset.Icc 1 2, k i) + P = 0) :
    ordinarySource B k P 4 = 0 := by
  rw [ordinarySource_eq_two_raw,
    DiskOrdinary.diskOrdinarySource_four B k P hs hnull hP hc, mul_zero]

/-- The five-output-state ordinary zero on the actual six-input recursion.
There are fourteen explicit proof premises: symmetry, five null conditions,
conservation, four hard channels and three mixed channels. -/
theorem ordinarySource_six (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (h1 : B (k 1) (k 1) = 0) (h2 : B (k 2) (k 2) = 0)
    (h3 : B (k 3) (k 3) = 0) (h4 : B (k 4) (k 4) = 0) (hP : B P P = 0)
    (hcons : k 1 + k 2 + k 3 + k 4 + P = 0)
    (hc1 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (hc2 : B (k 1 + k 3 + k 4) (k 1 + k 3 + k 4) ≠ 0)
    (hc3 : B (k 1 + k 2 + k 4) (k 1 + k 2 + k 4) ≠ 0)
    (hc4 : B (k 1 + k 2 + k 3) (k 1 + k 2 + k 3) ≠ 0)
    (hm0 : B (k 1) (k 2) + B (k 3) (k 4) ≠ 0)
    (hm1 : B (k 1) (k 3) + B (k 2) (k 4) ≠ 0)
    (hm2 : B (k 1) (k 4) + B (k 2) (k 3) ≠ 0) :
    ordinarySource B k P 6 = 0 := by
  rw [ordinarySource_eq_two_raw,
    DiskOrdinary.diskOrdinarySource_six B k P hsymm h1 h2 h3 h4 hP hcons
      hc1 hc2 hc3 hc4 hm0 hm1 hm2, mul_zero]

/-- The same zero with channel exclusions supplied by the paper-facing domain. -/
theorem ordinarySource_six_of_regular (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), k i) + P = 0)
    (hreg : DiskSource.RegularChannels B k P 6) :
    ordinarySource B k P 6 = 0 := by
  rw [ordinarySource_eq_two_raw,
    DiskOrdinary.diskOrdinarySource_six_of_regular B k P hsymm hnull hP hcons hreg, mul_zero]

end ActualObjects

end

end YMEYM.DiskOrdinaryNormalized
