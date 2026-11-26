import YMEYM.DiskKernelRows

/-!
# The general-`n` period matrix `P₂` from the Berends–Giele double-current recursion

This module is a **definition-level transcription** of the Berends–Giele route to the
disk period matrix `P₂` of Ref. R71 (Mafra–Schlotterer, arXiv:1609.07078v2), in the
*collapsed* normalisation chain that was validated by exact computer algebra in the task
`B0d` companion (`cas/B0d/conventions.md` §4.2, `cas/B0d/bg_period.py`).

## Conventions (transcribed, not derived)

* Our Mandelstam table is `s i j = 2 kᵢ·kⱼ`, always accessed through the sorted-pair helper
  `sp s i j = if i ≤ j then s i j else s j i` (the reference implementation sorts every pair).
* **Collapsed chain** (`conventions.md` §4.2): our `s i j` is fed straight into R71's formulas
  in place of `s^R_ij`; there are no powers of two anywhere, and `S_n = − S^rec`
  (KLT sign `−1`, uniform in `n`, `conventions.md` §4.1).
* Region invariant `sA s A = Σ_{i<j positions of A} sp s A[i] A[j]`  (R71 `s^R_A`),
  region dot product `kdot s A₁ A₂ = Σ_{a ∈ A₁, b ∈ A₂} sp s a b`  (R71 `k_{A₁}·k_{A₂}`).
* Double currents `φ_{A|B} = (φ⁰, φ²)` with `φ = φ⁰ + α'² ζ₂ φ² + O(α'³)`; R71 (3.3) gives
  `φ_{i|j} = δ_{ij}` and `φ_{A|B} = 0` unless `B` is a permutation of `A`, and R71 (3.7) is the
  recursion `s_A φ_{A|B} = numer s A B` transcribed in `quadPart`, `cubPart`, `quartPart`.
* Disk integrals: R71 (3.1) `Z_R(A,x | B,x) = s_A φ_{A|B}`, and the integrand word is rotated by
  the cyclic symmetry R71 (2.6) until its last letter matches the domain's
  (`conventions.md` §3): for basis words `β, γ` the pair `(A, B)` is
  `A = (1, β, n−1)`, `B = (n−1, 1, γ)`.  On shell `sA s A = 0`, so `Z` is evaluated as the
  right-hand side of (3.7) itself and **no division by `sA s A` ever takes place**; this is the
  cancellation of R71 (2.31).
* KLT matrix R71 (2.16) at `i = 1`: `S^rec[A,j | B,j,C] = (s_{1j} + Σ_{b ∈ B} s_{bj}) S^rec[A|B,C]`.

## Orientation of the matrices

Rows are indexed by the **integration-domain** word `β` and columns by the **integrand** word `γ`
(`conventions.md` §2), and `P₂ = Z^{(2)} S`.  All matrix-valued definitions here are *functions of
the words themselves*, so the order in which `YMEYM.DiskKernelRows.columns n` enumerates the
basis is irrelevant for their meaning; note in particular that `columns n` is
`(hardLabels n).permutations'` order, **not** the lexicographic `Permutations[Range[2,n-2]]`
order used by `cas/B0d/bg_period.py` and by `colSix`.  Only the *set* of basis words enters.

## Scope

The finite theorems below are rational-function identities at `n = 4, 5, 6` with the explicitly
listed channel sums assumed nonzero, and nothing else.  In particular **no momentum-conservation
relation is needed**: the domain and integrand words `(1,β,n−1)`, `(n−1,1,γ)` never touch the
label `n`, and the region invariants they divide by never involve `s_{1,n−1}`, so `Z0`, `Z2`,
`Smat`, `ZS` and `P2BG` are already the required rational functions on the *free* Mandelstam
table.  `P2BG_six_chart` / `ZS_six_chart` restate the `n = 6` results with the chart relation
`s₁₅ = −(s₁₂+s₁₃+s₁₄+s₂₃+s₂₄+s₂₅+s₃₄+s₃₅+s₄₅)` present as an (unused) hypothesis, in the
shape asked for by the task specification.

Nothing here is an all-`n` statement, and no value of `phi`, `Z0`, `Z2`, `Srec`, `P2BG` or `ZS`
is ever assumed: the only hypotheses anywhere are nonvanishing of region invariants of the
Mandelstam table (and, in the `_chart` variants, the momentum-conservation relation).
-/

namespace YMEYM.DiskPeriodBG

open YMEYM.DiskKernelRows

section Defs

variable {K : Type*} [Field K]

/-! ### B0b.1  Words, deconcatenations, Mandelstam sums -/

/-- Sorted-pair access to the Mandelstam table: `sp s i j = sp s j i = s (min i j) (max i j)`. -/
def sp (s : ℕ → ℕ → K) (i j : ℕ) : K := if i ≤ j then s i j else s j i

/-- The region invariant `s_A = Σ_{i<j} sp s A[i] A[j]` (R71 `s^R_A`, `BG.sR`). -/
def sA (s : ℕ → ℕ → K) : List ℕ → K
  | [] => 0
  | a :: t => ((t.map fun b => sp s a b).sum) + sA s t

/-- The region dot product `k_{A₁}·k_{A₂} = Σ_{a ∈ A₁} Σ_{b ∈ A₂} sp s a b` (`BG.kdot`). -/
def kdot (s : ℕ → ℕ → K) (A₁ A₂ : List ℕ) : K :=
  (A₁.map fun a => (A₂.map fun b => sp s a b).sum).sum

/-- All deconcatenations `A = A₁ ++ A₂` into two non-empty blocks, in order. -/
def decomp2 : List ℕ → List (List ℕ × List ℕ)
  | [] => []
  | [_] => []
  | a :: b :: t => ([a], b :: t) :: (decomp2 (b :: t)).map fun p => (a :: p.1, p.2)

/-- All deconcatenations into three non-empty consecutive blocks. -/
def decomp3 (A : List ℕ) : List (List ℕ × List ℕ × List ℕ) :=
  (decomp2 A).flatMap fun p => (decomp2 p.2).map fun q => (p.1, q.1, q.2)

/-- All deconcatenations into four non-empty consecutive blocks. -/
def decomp4 (A : List ℕ) : List (List ℕ × List ℕ × List ℕ × List ℕ) :=
  (decomp2 A).flatMap fun p => (decomp3 p.2).map fun q => (p.1, q.1, q.2.1, q.2.2)

/-! ### B0b.2  The double currents `φ = φ⁰ + α'² ζ₂ φ²`, R71 (3.3), (3.7) -/

/-- The quadratic part of R71 (3.7) (the field-theory recursion R71 (2.25) at order `α'⁰`,
together with its single-`φ²`-insertion at order `α'²`).  The signed monomial table is
`QUAD = [((1,2), +1), ((2,1), −1)]`; a product of two `(φ⁰, φ²)` pairs is taken to order `α'²`,
`(x₀,x₂)·(y₀,y₂) = (x₀y₀, x₀y₂ + x₂y₀)`.  The `B`-blocks run over **all** deconcatenations of
`B` into two non-empty blocks; the length-mismatched ones vanish by R71 (3.3). -/
def quadPart (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) : K × K :=
  ((decomp2 A).map fun a =>
      ((decomp2 B).map fun b =>
        ((ph a.1 b.1).1 * (ph a.2 b.2).1 - (ph a.1 b.2).1 * (ph a.2 b.1).1,
         ((ph a.1 b.1).1 * (ph a.2 b.2).2 + (ph a.1 b.1).2 * (ph a.2 b.2).1)
           - ((ph a.1 b.2).1 * (ph a.2 b.1).2 + (ph a.1 b.2).2 * (ph a.2 b.1).1))).sum).sum

/-- The cubic `k² φ³` part of R71 (3.7), which uses `φ⁰` only and contributes to the `α'²`
component.  Signed monomial tables (a monomial `π` means `∏ᵢ φ_{Aᵢ | B_{π i}}`):
`CUB_12 = [(1,3,2)+, (1,2,3)−, (3,1,2)+, (3,2,1)−]` with prefactor `k_{A₁}·k_{A₂}`, and
`CUB_23 = [(2,1,3)+, (1,2,3)−, (2,3,1)+, (3,2,1)−]` with prefactor `k_{A₂}·k_{A₃}`. -/
def cubPart (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) : K :=
  ((decomp3 A).map fun a =>
      ((decomp3 B).map fun b =>
        kdot s a.1 a.2.1 *
            ((ph a.1 b.1).1 * (ph a.2.1 b.2.2).1 * (ph a.2.2 b.2.1).1
              - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.2.2).1
              + (ph a.1 b.2.2).1 * (ph a.2.1 b.1).1 * (ph a.2.2 b.2.1).1
              - (ph a.1 b.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.1).1)
          + kdot s a.2.1 a.2.2 *
            ((ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2 b.2.2).1
              - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.2.2).1
              + (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2).1 * (ph a.2.2 b.1).1
              - (ph a.1 b.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.1).1)).sum).sum

/-- The quartic `φ⁴` part of R71 (3.7), `φ⁰` only, contributing to the `α'²` component.  The 16
signed monomials are
`(1,2,4,3)+ (1,2,3,4)− (1,3,2,4)+ (1,4,2,3)− (2,1,3,4)+ (2,1,4,3)− (2,3,1,4)− (2,4,1,3)+`
`(3,1,4,2)− (3,2,4,1)+ (3,4,1,2)+ (3,4,2,1)− (4,1,3,2)+ (4,2,3,1)− (4,3,1,2)− (4,3,2,1)+`. -/
def quartPart (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) : K :=
  ((decomp4 A).map fun a =>
      ((decomp4 B).map fun b =>
          (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        + (ph a.1 b.1).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.2.2.1).1
        + (ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        - (ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.2.2).1
        + (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.2.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.1).1
        + (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.1).1
        + (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.1).1
        - (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.1).1
        + (ph a.1 b.2.2.2).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.1).1
        - (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.1).1
        - (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.1).1
        + (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.1).1
        ).sum).sum

/-- The right-hand side of R71 (3.7), i.e. the value of `s_A φ_{A|B}`, order by order in `α'`. -/
def numerAux (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) : K × K :=
  ((quadPart ph A B).1, (quadPart ph A B).2 + cubPart s ph A B + quartPart ph A B)

/-- The double current with an explicit fuel parameter (`CayleyTrees.currFuel` style).
`phiFuel s f A B` agrees with the mathematical `φ_{A|B}` as soon as `A.length ≤ f`
(`phiFuel_congr`). -/
def phiFuel (s : ℕ → ℕ → K) : ℕ → List ℕ → List ℕ → K × K
  | 0, _, _ => (0, 0)
  | f + 1, A, B =>
      if A.length = B.length ∧ B.Perm A then
        if A.length = 1 then (1, 0)
        else ((numerAux s (phiFuel s f) A B).1 / sA s A,
              (numerAux s (phiFuel s f) A B).2 / sA s A)
      else (0, 0)

/-- The Berends–Giele double current `φ_{A|B} = (φ⁰_{A|B}, φ²_{A|B})`, R71 (3.3) and (3.7). -/
def phi (s : ℕ → ℕ → K) (A B : List ℕ) : K × K := phiFuel s A.length A B

/-- The right-hand side of R71 (3.7) evaluated on the actual currents. -/
def numer (s : ℕ → ℕ → K) (A B : List ℕ) : K × K := numerAux s (phi s) A B

/-! ### B0b.3  Disk integrals, KLT kernel, the chain -/

/-- `Z_R^{[0]}(1,β,n−1,n | 1,γ,n,n−1)`, evaluated as the right-hand side of R71 (3.7) after the
cyclic rotation of the integrand word (`conventions.md` §3): the on-shell factor `sA s A = 0` is
never divided by. -/
def Z0 (n : ℕ) (s : ℕ → ℕ → K) (β γ : List ℕ) : K :=
  (numer s (1 :: β ++ [n - 1]) ((n - 1) :: 1 :: γ)).1

/-- `Z_R^{[2]}(1,β,n−1,n | 1,γ,n,n−1)`, the `α'² ζ₂` coefficient; same rotation and the same
absence of any `1 / sA s A`. -/
def Z2 (n : ℕ) (s : ℕ → ℕ → K) (β γ : List ℕ) : K :=
  (numer s (1 :: β ++ [n - 1]) ((n - 1) :: 1 :: γ)).2

/-- Auxiliary right-to-left recursion for the KLT matrix; `SrecAux s A B` consumes `A` from the
left, so `Srec` feeds it the reversed word. -/
def SrecAux (s : ℕ → ℕ → K) : List ℕ → List ℕ → K
  | [], _ => 1
  | j :: t, B =>
      if j ∈ B then
        (sp s 1 j + ((B.take (B.idxOf j)).map fun b => sp s b j).sum) * SrecAux s t (B.erase j)
      else 0

/-- The KLT matrix `S^rec[A | B]₁` of R71 (2.16) at `i = 1`: `S^rec[∅|∅] = 1` and
`S^rec[A', j | Bpre, j, Bpost] = (s_{1j} + Σ_{b ∈ Bpre} s_{bj}) · S^rec[A' | Bpre, Bpost]`,
with `Bpre` the prefix of `B` before the **first** occurrence of `j` (and `0` if `j ∉ B`). -/
def Srec (s : ℕ → ℕ → K) (A B : List ℕ) : K := SrecAux s A.reverse B

/-- The KLT kernel `S_n = − S^rec` of the collapsed chain (`conventions.md` §4.1: the sign is
`−1` for every `n`, not `(−1)^{n−3}`).  The multiplicity `n` is carried only for uniformity of
the chain; the collapsed kernel does not depend on it. -/
def Smat (_n : ℕ) (s : ℕ → ℕ → K) (γ δ : List ℕ) : K := -Srec s γ δ

/-- `P₂ = Z^{(2)} S`, rows = domain word `β`, columns = integrand word `δ`.  The sum runs over
`columns n = (hardLabels n).permutations'`; since every ingredient is a function of the words,
the order of that enumeration is irrelevant (it is *not* lexicographic). -/
def P2BG (n : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ) : K :=
  ((columns n).map fun γ => Z2 n s β γ * Smat n s γ δ).sum

/-- `Z^{[0]} S`, which the chain requires to be the identity matrix. -/
def ZS (n : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ) : K :=
  ((columns n).map fun γ => Z0 n s β γ * Smat n s γ δ).sum

end Defs

/-! ### Structural lemmas for the deconcatenations -/

section Decomp

/-- **Membership lemma for `decomp2`**: both blocks are non-empty and concatenate back to `A`. -/
theorem decomp2_spec : ∀ (A : List ℕ) (p : List ℕ × List ℕ), p ∈ decomp2 A →
    p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1 ++ p.2 = A := by
  intro A
  induction A using decomp2.induct with
  | case1 => intro p hp; simp [decomp2] at hp
  | case2 a => intro p hp; simp [decomp2] at hp
  | case3 a b t ih =>
    intro p hp
    rw [decomp2, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by simp, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2, h3⟩ := ih q hq
      exact ⟨by simp, h2, by simpa using congrArg (a :: ·) h3⟩

/-- **Strict length decrease for `decomp2`** (needed for the termination of `phi`). -/
theorem decomp2_len {A : List ℕ} {p : List ℕ × List ℕ} (hp : p ∈ decomp2 A) :
    p.1.length < A.length ∧ p.2.length < A.length := by
  obtain ⟨h1, h2, h3⟩ := decomp2_spec A p hp
  have hlen : p.1.length + p.2.length = A.length := by
    rw [← h3, List.length_append]
  have n1 : 0 < p.1.length := List.length_pos_iff.mpr h1
  have n2 : 0 < p.2.length := List.length_pos_iff.mpr h2
  omega

/-- **Strict length decrease for `decomp3`**. -/
theorem decomp3_len {A : List ℕ} {q : List ℕ × List ℕ × List ℕ} (hq : q ∈ decomp3 A) :
    q.1.length < A.length ∧ q.2.1.length < A.length ∧ q.2.2.length < A.length := by
  rw [decomp3, List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp1, hp2⟩ := decomp2_len hp
  obtain ⟨hr1, hr2⟩ := decomp2_len hr
  exact ⟨hp1, lt_trans hr1 hp2, lt_trans hr2 hp2⟩

/-- **Strict length decrease for `decomp4`**. -/
theorem decomp4_len {A : List ℕ} {q : List ℕ × List ℕ × List ℕ × List ℕ} (hq : q ∈ decomp4 A) :
    q.1.length < A.length ∧ q.2.1.length < A.length ∧ q.2.2.1.length < A.length ∧
      q.2.2.2.length < A.length := by
  rw [decomp4, List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp1, hp2⟩ := decomp2_len hp
  obtain ⟨hr1, hr2, hr3⟩ := decomp3_len hr
  exact ⟨hp1, lt_trans hr1 hp2, lt_trans hr2 hp2, lt_trans hr3 hp2⟩

/-- **Membership lemma for `decomp3`**: all three blocks are non-empty and concatenate to `A`. -/
theorem decomp3_spec {A : List ℕ} {q : List ℕ × List ℕ × List ℕ} (hq : q ∈ decomp3 A) :
    q.1 ≠ [] ∧ q.2.1 ≠ [] ∧ q.2.2 ≠ [] ∧ q.1 ++ q.2.1 ++ q.2.2 = A := by
  rw [decomp3, List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, _h2, h3⟩ := decomp2_spec A p hp
  obtain ⟨g1, g2, g3⟩ := decomp2_spec p.2 r hr
  refine ⟨h1, g1, g2, ?_⟩
  simp only [List.append_assoc]
  rw [g3]
  exact h3

/-- **Membership lemma for `decomp4`**: all four blocks are non-empty and concatenate to `A`. -/
theorem decomp4_spec {A : List ℕ} {q : List ℕ × List ℕ × List ℕ × List ℕ}
    (hq : q ∈ decomp4 A) :
    q.1 ≠ [] ∧ q.2.1 ≠ [] ∧ q.2.2.1 ≠ [] ∧ q.2.2.2 ≠ [] ∧
      q.1 ++ q.2.1 ++ q.2.2.1 ++ q.2.2.2 = A := by
  rw [decomp4, List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, _h2, h3⟩ := decomp2_spec A p hp
  obtain ⟨g1, g2, g3, g4⟩ := decomp3_spec hr
  refine ⟨h1, g1, g2, g3, ?_⟩
  simp only [List.append_assoc] at g4 ⊢
  rw [g4]
  exact h3

end Decomp

/-! ### Fuel stability -/

section Fuel

variable {K : Type*} [Field K]

theorem quadPart_congr (ph₁ ph₂ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ A' B', A'.length < A.length → ph₁ A' B' = ph₂ A' B') :
    quadPart ph₁ A B = quadPart ph₂ A B := by
  unfold quadPart
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨h1, h2⟩ := decomp2_len ha
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [h a.1 b.1 h1, h a.2 b.2 h2, h a.1 b.2 h1, h a.2 b.1 h2]

theorem cubPart_congr (s : ℕ → ℕ → K) (ph₁ ph₂ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ A' B', A'.length < A.length → ph₁ A' B' = ph₂ A' B') :
    cubPart s ph₁ A B = cubPart s ph₂ A B := by
  unfold cubPart
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := decomp3_len ha
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [h a.1 b.1 h1, h a.1 b.2.1 h1, h a.1 b.2.2 h1,
    h a.2.1 b.1 h2, h a.2.1 b.2.1 h2, h a.2.1 b.2.2 h2,
    h a.2.2 b.1 h3, h a.2.2 b.2.1 h3, h a.2.2 b.2.2 h3]

theorem quartPart_congr (ph₁ ph₂ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ A' B', A'.length < A.length → ph₁ A' B' = ph₂ A' B') :
    quartPart ph₁ A B = quartPart ph₂ A B := by
  unfold quartPart
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨h1, h2, h3, h4⟩ := decomp4_len ha
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [h a.1 b.1 h1, h a.1 b.2.1 h1, h a.1 b.2.2.1 h1, h a.1 b.2.2.2 h1,
    h a.2.1 b.1 h2, h a.2.1 b.2.1 h2, h a.2.1 b.2.2.1 h2, h a.2.1 b.2.2.2 h2,
    h a.2.2.1 b.1 h3, h a.2.2.1 b.2.1 h3, h a.2.2.1 b.2.2.1 h3, h a.2.2.1 b.2.2.2 h3,
    h a.2.2.2 b.1 h4, h a.2.2.2 b.2.1 h4, h a.2.2.2 b.2.2.1 h4, h a.2.2.2 b.2.2.2 h4]

/-- `numerAux` only ever evaluates its argument on words strictly shorter than `A`. -/
theorem numerAux_congr (s : ℕ → ℕ → K) (ph₁ ph₂ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ A' B', A'.length < A.length → ph₁ A' B' = ph₂ A' B') :
    numerAux s ph₁ A B = numerAux s ph₂ A B := by
  unfold numerAux
  rw [quadPart_congr ph₁ ph₂ A B h, cubPart_congr s ph₁ ph₂ A B h,
    quartPart_congr ph₁ ph₂ A B h]

/-- The fuel is irrelevant as soon as it bounds `A.length`. -/
theorem phiFuel_congr (s : ℕ → ℕ → K) :
    ∀ f g (A B : List ℕ), A.length ≤ f → A.length ≤ g → phiFuel s f A B = phiFuel s g A B := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro g A B hf hg
    match f, g with
    | 0, 0 => rfl
    | 0, g + 1 =>
      have hA : A = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hf)
      subst hA
      simp only [phiFuel, List.length_nil]
      rcases B with _ | ⟨b, t⟩
      · norm_num [numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4]
      · simp
    | f + 1, 0 =>
      have hA : A = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hg)
      subst hA
      simp only [phiFuel, List.length_nil]
      rcases B with _ | ⟨b, t⟩
      · norm_num [numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4]
      · simp
    | f + 1, g + 1 =>
      simp only [phiFuel]
      have key : numerAux s (phiFuel s f) A B = numerAux s (phiFuel s g) A B := by
        refine numerAux_congr s _ _ A B fun A' B' hlt => ?_
        exact ih f (Nat.lt_succ_self f) g A' B' (by omega) (by omega)
      rw [key]

/-- Unfolding `phi` at any sufficient fuel. -/
theorem phi_eq_phiFuel (s : ℕ → ℕ → K) (f : ℕ) (A B : List ℕ) (hf : A.length ≤ f) :
    phi s A B = phiFuel s f A B :=
  phiFuel_congr s A.length f A B le_rfl hf

end Fuel

/-! ### Evaluation lemmas for `phi` (R71 (3.3), (2.27)) -/

section Eval

variable {K : Type*} [Field K]

omit [Field K] in
theorem sp_comm (s : ℕ → ℕ → K) (i j : ℕ) : sp s i j = sp s j i := by
  rcases lt_trichotomy i j with h | h | h
  · rw [sp, sp, if_pos h.le, if_neg (by omega)]
  · subst h; rfl
  · rw [sp, sp, if_neg (by omega), if_pos h.le]

theorem phi_nil (s : ℕ → ℕ → K) (B : List ℕ) : phi s [] B = (0, 0) := by
  rw [phi]
  rfl

/-- R71 (3.3): the double current vanishes unless `B` is a permutation of `A`. -/
theorem phi_zero_of_not_perm (s : ℕ → ℕ → K) {A B : List ℕ} (h : ¬ B.Perm A) :
    phi s A B = (0, 0) := by
  rw [phi]
  rcases Nat.eq_zero_or_pos A.length with h0 | h0
  · rw [h0]; rfl
  · obtain ⟨f, hf⟩ : ∃ f, A.length = f + 1 := ⟨A.length - 1, by omega⟩
    rw [hf]
    simp only [phiFuel]
    rw [if_neg (fun hc => h hc.2)]

/-- R71 (3.3): `φ_{i|j} = δ_{ij}`. -/
theorem phi_single (s : ℕ → ℕ → K) (i j : ℕ) :
    phi s [i] [j] = ((if i = j then 1 else 0 : K), 0) := by
  by_cases h : i = j
  · subst h
    rw [phi]
    simp only [List.length_cons, List.length_nil, zero_add, phiFuel, List.Perm.refl,
      and_true]
    simp
  · rw [phi_zero_of_not_perm s (A := [i]) (B := [j]) (by
      intro hp
      exact h (List.singleton_perm_singleton.mp hp).symm)]
    simp [h]

/-- The defining recursion R71 (3.7) for `|A| ≥ 2` and `B` a permutation of `A`. -/
theorem phi_val (s : ℕ → ℕ → K) {A B : List ℕ} (h2 : 2 ≤ A.length) (hp : B.Perm A) :
    phi s A B = ((numer s A B).1 / sA s A, (numer s A B).2 / sA s A) := by
  obtain ⟨f, hf⟩ : ∃ f, A.length = f + 1 := ⟨A.length - 1, by omega⟩
  have hl : A.length = B.length := hp.length_eq.symm
  rw [phi, hf]
  simp only [phiFuel]
  rw [if_pos ⟨hl, hp⟩, if_neg (by omega)]
  have key : numerAux s (phiFuel s f) A B = numer s A B := by
    rw [numer]
    refine numerAux_congr s _ _ A B fun A' B' hlt => ?_
    exact (phi_eq_phiFuel s f A' B' (by omega)).symm
  rw [key]

/-- R71 (2.27): `φ_{ij|ij} = 1 / s_{ij}`. -/
theorem phi_pair (s : ℕ → ℕ → K) (i j : ℕ) (hij : i ≠ j) :
    phi s [i, j] [i, j] = (1 / sp s i j, 0) := by
  rw [phi_val s (by simp) (List.Perm.refl _)]
  have hn : numer s [i, j] [i, j] = ((1 : K), 0) := by
    simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, phi_single]
    norm_num [hij, Ne.symm hij]
  have hs : sA s [i, j] = sp s i j := by simp [sA]
  rw [hn, hs]
  simp

/-- R71 (2.27): `φ_{ij|ji} = −1 / s_{ij}`. -/
theorem phi_pair_swap (s : ℕ → ℕ → K) (i j : ℕ) (hij : i ≠ j) :
    phi s [i, j] [j, i] = (-1 / sp s i j, 0) := by
  rw [phi_val s (by simp) (List.Perm.swap _ _ _)]
  have hn : numer s [i, j] [j, i] = ((-1 : K), 0) := by
    simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, phi_single]
    norm_num [hij, Ne.symm hij]
  have hs : sA s [i, j] = sp s i j := by simp [sA]
  rw [hn, hs]
  simp

end Eval

/-! ### B0b.4  Finite instance `n = 4`

Basis `columns 4 = [[2]]`; domain word `(1,2,3,4)`, integrand word `(1,2,4,3)` rotated to
`(3,1,2,4)`, so `A = (1,2,3)` and `B = (3,1,2)` (`conventions.md` §5).  The `n = 4` chain needs
no momentum-conservation relation at all. -/

section Four

variable {K : Type*} [Field K]

theorem columns_four : columns 4 = [[2]] := rfl

/-- The `n = 4` Berends–Giele numerator, `conventions.md` §5. -/
theorem numer_four (s : ℕ → ℕ → K) :
    numer s [1, 2, 3] [3, 1, 2] = (-(1 / sp s 1 2), sp s 2 3) := by
  have e12 : phi s [1, 2] [1, 2] = (1 / sp s 1 2, 0) := phi_pair s 1 2 (by norm_num)
  have z1 : phi s [2, 3] [1, 2] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z2 : phi s [1] [1, 2] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z3 : phi s [2, 3] [3] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z4 : phi s [1] [3, 1] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z5 : phi s [2, 3] [2] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z6 : phi s [2, 3] [3, 1] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z7 : phi s [1, 2] [3] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z8 : phi s [3] [1, 2] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z9 : phi s [1, 2] [3, 1] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z10 : phi s [3] [3, 1] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  have z11 : phi s [1, 2] [2] = ((0 : K), 0) := phi_zero_of_not_perm s (by decide)
  simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, phi_single,
    e12, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]
  norm_num [kdot, sp]

theorem Z0_four (s : ℕ → ℕ → K) : Z0 4 s [2] [2] = -(1 / sp s 1 2) := by
  rw [Z0]
  norm_num [numer_four]

theorem Z2_four (s : ℕ → ℕ → K) : Z2 4 s [2] [2] = sp s 2 3 := by
  rw [Z2]
  norm_num [numer_four]

theorem Smat_four (s : ℕ → ℕ → K) : Smat 4 s [2] [2] = -s 1 2 := by
  simp [Smat, Srec, SrecAux, sp]

/-- **`n = 4`, `Z^{[0]} S = I`** — needs only `s₁₂ ≠ 0`. -/
theorem ZS_four (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) : ZS 4 s [2] [2] = 1 := by
  rw [ZS, columns_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Z0_four, Smat_four]
  rw [sp]
  norm_num
  field_simp

/-- **`n = 4`, `P₂ = Z^{(2)} S = − s₁₂ s₂₃`** (`conventions.md` §5, check (d)). -/
theorem P2BG_four (s : ℕ → ℕ → K) : P2BG 4 s [2] [2] = -(s 1 2) * (s 2 3) := by
  rw [P2BG, columns_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Z2_four, Smat_four]
  rw [sp]
  norm_num
  ring

end Four

/-! ### Machine-generated value lemmas

Everything from here to the end of the file is generated by the scratch scripts in
`lean/logs/tier-033/B0b/` (`gen2.py` computes the values from `cas/B0d/bg_period.py` over the
SymPy rational function field in the *free* pair invariants; `emit_currents.py`, `emit5.py`,
`emit6.py` print the Lean).  Every lemma is a plain `theorem` proved by the kernel; the only
thing suppressed below are three *style* linters, which would otherwise emit about 8200 notes
("this simp argument is unused", "variable is not explicitly referenced", "this tactic is
never executed") coming from passing one uniform simp set and one uniform channel-hypothesis
list to every generated proof.  No soundness linter is touched. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ### Berends-Giele double currents on the words used at `n = 4, 5, 6`

Every value below is the double current `φ_{A|B} = (φ⁰, φ²)` of R71 (3.7) on a word `A` that
occurs as a consecutive sub-block of a domain word `(1,β,n−1)`, evaluated on the *free*
Mandelstam table (no momentum conservation).  The hypotheses are exactly the nonvanishing of
the region invariants `s_{A'}` of the consecutive sub-blocks `A'` of `A`, which are the only
quantities the recursion divides by.  The `sA_*` lemmas fix the canonical spelling of those
region invariants. -/

section Currents

variable {K : Type*} [Field K]

/-- The region invariant `s_A` of the word `234`, in canonical spelling. -/
theorem sA_234 (s : ℕ → ℕ → K) : sA s [2, 3, 4] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `123`, in canonical spelling. -/
theorem sA_123 (s : ℕ → ℕ → K) : sA s [1, 2, 3] = s 1 2 + s 1 3 + s 2 3 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `243`, in canonical spelling. -/
theorem sA_243 (s : ℕ → ℕ → K) : sA s [2, 4, 3] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `124`, in canonical spelling. -/
theorem sA_124 (s : ℕ → ℕ → K) : sA s [1, 2, 4] = s 1 2 + s 1 4 + s 2 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `324`, in canonical spelling. -/
theorem sA_324 (s : ℕ → ℕ → K) : sA s [3, 2, 4] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `132`, in canonical spelling. -/
theorem sA_132 (s : ℕ → ℕ → K) : sA s [1, 3, 2] = s 1 2 + s 1 3 + s 2 3 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `342`, in canonical spelling. -/
theorem sA_342 (s : ℕ → ℕ → K) : sA s [3, 4, 2] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `134`, in canonical spelling. -/
theorem sA_134 (s : ℕ → ℕ → K) : sA s [1, 3, 4] = s 1 3 + s 1 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `423`, in canonical spelling. -/
theorem sA_423 (s : ℕ → ℕ → K) : sA s [4, 2, 3] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `142`, in canonical spelling. -/
theorem sA_142 (s : ℕ → ℕ → K) : sA s [1, 4, 2] = s 1 2 + s 1 4 + s 2 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `432`, in canonical spelling. -/
theorem sA_432 (s : ℕ → ℕ → K) : sA s [4, 3, 2] = s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `143`, in canonical spelling. -/
theorem sA_143 (s : ℕ → ℕ → K) : sA s [1, 4, 3] = s 1 3 + s 1 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1234`, in canonical spelling. -/
theorem sA_1234 (s : ℕ → ℕ → K) : sA s [1, 2, 3, 4] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1243`, in canonical spelling. -/
theorem sA_1243 (s : ℕ → ℕ → K) : sA s [1, 2, 4, 3] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1324`, in canonical spelling. -/
theorem sA_1324 (s : ℕ → ℕ → K) : sA s [1, 3, 2, 4] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1342`, in canonical spelling. -/
theorem sA_1342 (s : ℕ → ℕ → K) : sA s [1, 3, 4, 2] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1423`, in canonical spelling. -/
theorem sA_1423 (s : ℕ → ℕ → K) : sA s [1, 4, 2, 3] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

/-- The region invariant `s_A` of the word `1432`, in canonical spelling. -/
theorem sA_1432 (s : ℕ → ℕ → K) : sA s [1, 4, 3, 2] = s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 := by
  simp only [sA, sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|234}` of R71 (3.7). -/
theorem phi3_234_234 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [2, 3, 4] =
      ((s 3 4 + s 2 3) / ((s 2 3) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{123|123}` of R71 (3.7). -/
theorem phi3_123_123 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    phi s [1, 2, 3] [1, 2, 3] =
      ((s 2 3 + s 1 2) / ((s 1 2) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)),
        (-s 2 3 - s 1 2) / ((s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_123 s, h12, h23, h123]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|243}` of R71 (3.7). -/
theorem phi3_234_243 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [2, 4, 3] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|324}` of R71 (3.7). -/
theorem phi3_234_324 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [3, 2, 4] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{123|132}` of R71 (3.7). -/
theorem phi3_123_132 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    phi s [1, 2, 3] [1, 3, 2] =
      ((-1) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)),
        (s 1 2) / ((s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_123 s, h12, h23, h123]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|342}` of R71 (3.7). -/
theorem phi3_234_342 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [3, 4, 2] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|423}` of R71 (3.7). -/
theorem phi3_234_423 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [4, 2, 3] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{234|432}` of R71 (3.7). -/
theorem phi3_234_432 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 3, 4] [4, 3, 2] =
      ((s 3 4 + s 2 3) / ((s 2 3) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_234 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|234}` of R71 (3.7). -/
theorem phi3_243_234 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [2, 3, 4] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|243}` of R71 (3.7). -/
theorem phi3_243_243 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [2, 4, 3] =
      ((s 3 4 + s 2 4) / ((s 2 4) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{124|124}` of R71 (3.7). -/
theorem phi3_124_124 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) :
    phi s [1, 2, 4] [1, 2, 4] =
      ((s 2 4 + s 1 2) / ((s 1 2) * (s 2 4) * (s 1 2 + s 1 4 + s 2 4)),
        (-s 2 4 - s 1 2) / ((s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_124 s, h12, h24, h124]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|324}` of R71 (3.7). -/
theorem phi3_243_324 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [3, 2, 4] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|342}` of R71 (3.7). -/
theorem phi3_243_342 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [3, 4, 2] =
      ((s 3 4 + s 2 4) / ((s 2 4) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|423}` of R71 (3.7). -/
theorem phi3_243_423 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [4, 2, 3] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{124|142}` of R71 (3.7). -/
theorem phi3_124_142 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) :
    phi s [1, 2, 4] [1, 4, 2] =
      ((-1) / ((s 2 4) * (s 1 2 + s 1 4 + s 2 4)),
        (s 1 2) / ((s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_124 s, h12, h24, h124]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{243|432}` of R71 (3.7). -/
theorem phi3_243_432 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [2, 4, 3] [4, 3, 2] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_243 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|234}` of R71 (3.7). -/
theorem phi3_324_234 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [2, 3, 4] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{132|123}` of R71 (3.7). -/
theorem phi3_132_123 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    phi s [1, 3, 2] [1, 2, 3] =
      ((-1) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)),
        (s 1 3) / ((s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_132 s, h13, h23, h123]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|243}` of R71 (3.7). -/
theorem phi3_324_243 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [2, 4, 3] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|324}` of R71 (3.7). -/
theorem phi3_324_324 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [3, 2, 4] =
      ((s 2 4 + s 2 3) / ((s 2 3) * (s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{132|132}` of R71 (3.7). -/
theorem phi3_132_132 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    phi s [1, 3, 2] [1, 3, 2] =
      ((s 2 3 + s 1 3) / ((s 1 3) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)),
        (-s 2 3 - s 1 3) / ((s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_132 s, h13, h23, h123]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|342}` of R71 (3.7). -/
theorem phi3_324_342 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [3, 4, 2] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|423}` of R71 (3.7). -/
theorem phi3_324_423 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [4, 2, 3] =
      ((s 2 4 + s 2 3) / ((s 2 3) * (s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{324|432}` of R71 (3.7). -/
theorem phi3_324_432 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 2, 4] [4, 3, 2] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_324 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|234}` of R71 (3.7). -/
theorem phi3_342_234 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [2, 3, 4] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|243}` of R71 (3.7). -/
theorem phi3_342_243 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [2, 4, 3] =
      ((s 3 4 + s 2 4) / ((s 2 4) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|324}` of R71 (3.7). -/
theorem phi3_342_324 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [3, 2, 4] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|342}` of R71 (3.7). -/
theorem phi3_342_342 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [3, 4, 2] =
      ((s 3 4 + s 2 4) / ((s 2 4) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{134|134}` of R71 (3.7). -/
theorem phi3_134_134 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4] [1, 3, 4] =
      ((s 3 4 + s 1 3) / ((s 1 3) * (s 3 4) * (s 1 3 + s 1 4 + s 3 4)),
        (-s 3 4 - s 1 3) / ((s 1 3 + s 1 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_134 s, h13, h34, h134]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|423}` of R71 (3.7). -/
theorem phi3_342_423 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [4, 2, 3] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{342|432}` of R71 (3.7). -/
theorem phi3_342_432 (s : ℕ → ℕ → K) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [3, 4, 2] [4, 3, 2] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_342 s, h24, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{134|143}` of R71 (3.7). -/
theorem phi3_134_143 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4] [1, 4, 3] =
      ((-1) / ((s 3 4) * (s 1 3 + s 1 4 + s 3 4)),
        (s 1 3) / ((s 1 3 + s 1 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_134 s, h13, h34, h134]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|234}` of R71 (3.7). -/
theorem phi3_423_234 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [2, 3, 4] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|243}` of R71 (3.7). -/
theorem phi3_423_243 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [2, 4, 3] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{142|124}` of R71 (3.7). -/
theorem phi3_142_124 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) :
    phi s [1, 4, 2] [1, 2, 4] =
      ((-1) / ((s 2 4) * (s 1 2 + s 1 4 + s 2 4)),
        (s 1 4) / ((s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_142 s, h14, h24, h124]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|324}` of R71 (3.7). -/
theorem phi3_423_324 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [3, 2, 4] =
      ((s 2 4 + s 2 3) / ((s 2 3) * (s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|342}` of R71 (3.7). -/
theorem phi3_423_342 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [3, 4, 2] =
      ((-1) / ((s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|423}` of R71 (3.7). -/
theorem phi3_423_423 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [4, 2, 3] =
      ((s 2 4 + s 2 3) / ((s 2 3) * (s 2 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{142|142}` of R71 (3.7). -/
theorem phi3_142_142 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) :
    phi s [1, 4, 2] [1, 4, 2] =
      ((s 2 4 + s 1 4) / ((s 1 4) * (s 2 4) * (s 1 2 + s 1 4 + s 2 4)),
        (-s 2 4 - s 1 4) / ((s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_142 s, h14, h24, h124]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{423|432}` of R71 (3.7). -/
theorem phi3_423_432 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 2, 3] [4, 3, 2] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_423 s, h23, h24, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|234}` of R71 (3.7). -/
theorem phi3_432_234 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [2, 3, 4] =
      ((s 3 4 + s 2 3) / ((s 2 3) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|243}` of R71 (3.7). -/
theorem phi3_432_243 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [2, 4, 3] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|324}` of R71 (3.7). -/
theorem phi3_432_324 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [3, 2, 4] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|342}` of R71 (3.7). -/
theorem phi3_432_342 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [3, 4, 2] =
      ((-1) / ((s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{143|134}` of R71 (3.7). -/
theorem phi3_143_134 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3] [1, 3, 4] =
      ((-1) / ((s 3 4) * (s 1 3 + s 1 4 + s 3 4)),
        (s 1 4) / ((s 1 3 + s 1 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_143 s, h14, h34, h134]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|423}` of R71 (3.7). -/
theorem phi3_432_423 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [4, 2, 3] =
      ((-1) / ((s 2 3) * (s 2 3 + s 2 4 + s 3 4)),
        (s 3 4) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{432|432}` of R71 (3.7). -/
theorem phi3_432_432 (s : ℕ → ℕ → K) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [4, 3, 2] [4, 3, 2] =
      ((s 3 4 + s 2 3) / ((s 2 3) * (s 3 4) * (s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_432 s, h23, h34, h234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{143|143}` of R71 (3.7). -/
theorem phi3_143_143 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3] [1, 4, 3] =
      ((s 3 4 + s 1 4) / ((s 1 4) * (s 3 4) * (s 1 3 + s 1 4 + s 3 4)),
        (-s 3 4 - s 1 4) / ((s 1 3 + s 1 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_143 s, h14, h34, h134]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1234}` of R71 (3.7). -/
theorem phi4_1234_1234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 2, 3, 4] =
      ((s 2 3 * s 3 4 ^ 2 + s 2 3 * s 2 4 * s 3 4 + 2 * s 2 3 ^ 2 * s 3 4 + s 2 3 ^ 2 * s 2 4 + s 2 3 ^ 3 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 2 * s 3 4 ^ 2 + s 1 2 * s 2 4 * s 3 4 + 3 * s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4 + 2 * s 1 2 * s 2 3 ^ 2 + s 1 2 * s 1 3 * s 3 4 + s 1 2 * s 1 3 * s 2 3 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)),
        (-s 2 3 ^ 2 * s 3 4 ^ 3 - s 2 3 ^ 2 * s 2 4 * s 3 4 ^ 2 - 2 * s 2 3 ^ 3 * s 3 4 ^ 2 - s 2 3 ^ 3 * s 2 4 * s 3 4 - s 2 3 ^ 4 * s 3 4 - s 1 3 * s 2 3 * s 3 4 ^ 3 - s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 - 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 2 * s 1 3 * s 2 3 ^ 3 * s 3 4 - s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 - s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 - 2 * s 1 2 * s 2 3 * s 3 4 ^ 3 - 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 - s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 6 * s 1 2 * s 2 3 ^ 2 * s 3 4 ^ 2 - 5 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 - s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 - 5 * s 1 2 * s 2 3 ^ 3 * s 3 4 - 2 * s 1 2 * s 2 3 ^ 3 * s 2 4 - s 1 2 * s 2 3 ^ 4 - s 1 2 * s 1 3 * s 3 4 ^ 3 - 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 ^ 2 - s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 - 5 * s 1 2 * s 1 3 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 - s 1 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 - 5 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 4 - 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 - s 1 2 * s 1 3 * s 2 3 ^ 3 - s 1 2 * s 1 3 ^ 2 * s 3 4 ^ 2 - s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 4 - s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 - s 1 2 ^ 2 * s 3 4 ^ 3 - 2 * s 1 2 ^ 2 * s 2 4 * s 3 4 ^ 2 - s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 4 - 5 * s 1 2 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 - 6 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 3 4 - 3 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 - 2 * s 1 2 ^ 2 * s 2 3 ^ 3 - 2 * s 1 2 ^ 2 * s 1 3 * s 3 4 ^ 2 - 2 * s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 4 - 3 * s 1 2 ^ 2 * s 1 3 * s 2 3 * s 3 4 - s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 4 - s 1 2 ^ 2 * s 1 3 * s 2 3 ^ 2 - s 1 2 ^ 3 * s 3 4 ^ 2 - s 1 2 ^ 3 * s 2 4 * s 3 4 - 2 * s 1 2 ^ 3 * s 2 3 * s 3 4 - s 1 2 ^ 3 * s 2 3 * s 2 4 - s 1 2 ^ 3 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1243}` of R71 (3.7). -/
theorem phi4_1234_1243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 2, 4, 3] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 3 4 ^ 2 + s 2 3 * s 2 4 * s 3 4 + s 2 3 ^ 2 * s 3 4 + s 1 3 * s 3 4 ^ 2 + s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 3 * s 3 4 + s 1 2 * s 3 4 ^ 2 + 2 * s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + 3 * s 1 2 * s 2 3 * s 3 4 + 2 * s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1324}` of R71 (3.7). -/
theorem phi4_1234_1324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 3, 2, 4] =
      ((-s 3 4 - s 2 4 - 2 * s 2 3 - s 1 3 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)),
        (s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + 3 * s 2 3 ^ 2 * s 3 4 + 2 * s 2 3 ^ 2 * s 2 4 + s 2 3 ^ 3 + s 1 3 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 4 * s 1 3 * s 2 3 * s 3 4 + 3 * s 1 3 * s 2 3 * s 2 4 + 2 * s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3 + s 1 2 * s 3 4 ^ 2 + 2 * s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + 5 * s 1 2 * s 2 3 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 + 3 * s 1 2 * s 2 3 ^ 2 + 2 * s 1 2 * s 1 3 * s 3 4 + 2 * s 1 2 * s 1 3 * s 2 4 + 2 * s 1 2 * s 1 3 * s 2 3 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1342}` of R71 (3.7). -/
theorem phi4_1234_1342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 3, 4, 2] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 ^ 2 - s 2 4 * s 3 4 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1423}` of R71 (3.7). -/
theorem phi4_1234_1423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 4, 2, 3] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 3 4 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1234|1432}` of R71 (3.7). -/
theorem phi4_1234_1432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 3, 4] [1, 4, 3, 2] =
      ((s 3 4 + s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 3 4 ^ 2 - s 2 3 ^ 2 * s 3 4 - s 1 3 * s 3 4 ^ 2 - s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 3 * s 3 4 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 4 * s 3 4 - 2 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1234 s, phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_234_234 s h23 h34 h234, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, h12, h23, h34, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1234}` of R71 (3.7). -/
theorem phi4_1243_1234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 2, 3, 4] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 4 * s 3 4 ^ 2 + s 2 4 ^ 2 * s 3 4 + s 2 3 * s 2 4 * s 3 4 + s 1 4 * s 3 4 ^ 2 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 3 * s 3 4 + s 1 2 * s 3 4 ^ 2 + 3 * s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 2 3 * s 3 4 + 2 * s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1243}` of R71 (3.7). -/
theorem phi4_1243_1243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 2, 4, 3] =
      ((s 2 4 * s 3 4 ^ 2 + 2 * s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 3 + s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + s 1 4 * s 2 3 * s 2 4 + s 1 2 * s 3 4 ^ 2 + 3 * s 1 2 * s 2 4 * s 3 4 + 2 * s 1 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 1 4 * s 3 4 + s 1 2 * s 1 4 * s 2 4 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)),
        (-s 2 4 ^ 2 * s 3 4 ^ 3 - 2 * s 2 4 ^ 3 * s 3 4 ^ 2 - s 2 4 ^ 4 * s 3 4 - s 2 3 * s 2 4 ^ 2 * s 3 4 ^ 2 - s 2 3 * s 2 4 ^ 3 * s 3 4 - s 1 4 * s 2 4 * s 3 4 ^ 3 - 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 4 ^ 3 * s 3 4 - s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 - s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 - 2 * s 1 2 * s 2 4 * s 3 4 ^ 3 - 6 * s 1 2 * s 2 4 ^ 2 * s 3 4 ^ 2 - 5 * s 1 2 * s 2 4 ^ 3 * s 3 4 - s 1 2 * s 2 4 ^ 4 - 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 5 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 2 * s 1 2 * s 2 3 * s 2 4 ^ 3 - s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 - s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 - s 1 2 * s 1 4 * s 3 4 ^ 3 - 5 * s 1 2 * s 1 4 * s 2 4 * s 3 4 ^ 2 - 5 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 4 - s 1 2 * s 1 4 * s 2 4 ^ 3 - 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 - 2 * s 1 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 - s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 - s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 - s 1 2 * s 1 4 ^ 2 * s 3 4 ^ 2 - s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 - s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 4 - s 1 2 ^ 2 * s 3 4 ^ 3 - 5 * s 1 2 ^ 2 * s 2 4 * s 3 4 ^ 2 - 6 * s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 4 - 2 * s 1 2 ^ 2 * s 2 4 ^ 3 - 2 * s 1 2 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 - 3 * s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 - s 1 2 ^ 2 * s 2 3 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 - 2 * s 1 2 ^ 2 * s 1 4 * s 3 4 ^ 2 - 3 * s 1 2 ^ 2 * s 1 4 * s 2 4 * s 3 4 - s 1 2 ^ 2 * s 1 4 * s 2 4 ^ 2 - 2 * s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 4 - s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 4 - s 1 2 ^ 3 * s 3 4 ^ 2 - 2 * s 1 2 ^ 3 * s 2 4 * s 3 4 - s 1 2 ^ 3 * s 2 4 ^ 2 - s 1 2 ^ 3 * s 2 3 * s 3 4 - s 1 2 ^ 3 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1324}` of R71 (3.7). -/
theorem phi4_1243_1324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 3, 2, 4] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 4 * s 3 4 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1342}` of R71 (3.7). -/
theorem phi4_1243_1342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 3, 4, 2] =
      ((s 3 4 + s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 * s 3 4 ^ 2 - s 2 4 ^ 2 * s 3 4 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 3 * s 3 4 - s 1 2 * s 3 4 ^ 2 - 2 * s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1423}` of R71 (3.7). -/
theorem phi4_1243_1423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 4, 2, 3] =
      ((-s 3 4 - 2 * s 2 4 - s 2 3 - s 1 4 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)),
        (s 2 4 * s 3 4 ^ 2 + 3 * s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 3 + 2 * s 2 3 * s 2 4 * s 3 4 + 2 * s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 3 4 ^ 2 + 4 * s 1 4 * s 2 4 * s 3 4 + 2 * s 1 4 * s 2 4 ^ 2 + 2 * s 1 4 * s 2 3 * s 3 4 + 3 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + s 1 2 * s 3 4 ^ 2 + 5 * s 1 2 * s 2 4 * s 3 4 + 3 * s 1 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 2 3 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + 2 * s 1 2 * s 1 4 * s 3 4 + 2 * s 1 2 * s 1 4 * s 2 4 + 2 * s 1 2 * s 1 4 * s 2 3 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1243|1432}` of R71 (3.7). -/
theorem phi4_1243_1432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 2, 4, 3] [1, 4, 3, 2] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 3 4 ^ 2 - s 2 3 * s 3 4 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1243 s, phi3_124_124 s h12 h24 h124, phi3_124_142 s h12 h24 h124, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_243_432 s h24 h34 h234, h12, h24, h34, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1234}` of R71 (3.7). -/
theorem phi4_1324_1234 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 2, 3, 4] =
      ((-s 3 4 - s 2 4 - 2 * s 2 3 - s 1 3 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)),
        (s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + 2 * s 2 3 ^ 2 * s 3 4 + 3 * s 2 3 ^ 2 * s 2 4 + s 2 3 ^ 3 + s 1 3 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 4 * s 1 3 * s 2 3 * s 3 4 + 5 * s 1 3 * s 2 3 * s 2 4 + 3 * s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3 + s 1 2 * s 3 4 ^ 2 + 2 * s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + 3 * s 1 2 * s 2 3 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 + 2 * s 1 2 * s 2 3 ^ 2 + 2 * s 1 2 * s 1 3 * s 3 4 + 2 * s 1 2 * s 1 3 * s 2 4 + 2 * s 1 2 * s 1 3 * s 2 3 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1243}` of R71 (3.7). -/
theorem phi4_1324_1243 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 2, 4, 3] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 * s 3 4 - s 2 4 ^ 2 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1324}` of R71 (3.7). -/
theorem phi4_1324_1324 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 3, 2, 4] =
      ((s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 3 4 + 2 * s 2 3 ^ 2 * s 2 4 + s 2 3 ^ 3 + s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + s 1 3 * s 2 3 * s 3 4 + 3 * s 1 3 * s 2 3 * s 2 4 + 2 * s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3 + s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + s 1 2 * s 1 3 * s 2 4 + s 1 2 * s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)),
        (-s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 4 ^ 3 - s 2 3 ^ 3 * s 2 4 * s 3 4 - 2 * s 2 3 ^ 3 * s 2 4 ^ 2 - s 2 3 ^ 4 * s 2 4 - s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 4 ^ 3 - s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 - 5 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 6 * s 1 3 * s 2 3 ^ 2 * s 2 4 ^ 2 - 2 * s 1 3 * s 2 3 ^ 3 * s 3 4 - 5 * s 1 3 * s 2 3 ^ 3 * s 2 4 - s 1 3 * s 2 3 ^ 4 - s 1 3 ^ 2 * s 2 4 * s 3 4 ^ 2 - 2 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 4 ^ 3 - s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 - 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 ^ 2 - 3 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 - 6 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 2 4 - 2 * s 1 3 ^ 2 * s 2 3 ^ 3 - s 1 3 ^ 3 * s 2 4 * s 3 4 - s 1 3 ^ 3 * s 2 4 ^ 2 - s 1 3 ^ 3 * s 2 3 * s 3 4 - 2 * s 1 3 ^ 3 * s 2 3 * s 2 4 - s 1 3 ^ 3 * s 2 3 ^ 2 - s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 - s 1 2 * s 2 3 * s 2 4 ^ 3 - 2 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 3 * s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 - 2 * s 1 2 * s 2 3 ^ 3 * s 2 4 - s 1 2 * s 1 3 * s 2 4 * s 3 4 ^ 2 - 2 * s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 - s 1 2 * s 1 3 * s 2 4 ^ 3 - s 1 2 * s 1 3 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 - 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 - 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 4 - 5 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 - s 1 2 * s 1 3 * s 2 3 ^ 3 - 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 4 - 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 ^ 2 - s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 - 3 * s 1 2 * s 1 3 ^ 2 * s 2 3 * s 2 4 - s 1 2 * s 1 3 ^ 2 * s 2 3 ^ 2 - s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 - s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 4 - s 1 2 ^ 2 * s 1 3 * s 2 4 ^ 2 - s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1342}` of R71 (3.7). -/
theorem phi4_1324_1342 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 3, 4, 2] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 2 4 + s 1 3 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 2 * s 1 3 * s 2 3 * s 3 4 + 3 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3 + s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1423}` of R71 (3.7). -/
theorem phi4_1324_1423 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 4, 2, 3] =
      ((s 2 4 + s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 2 4 - s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1324|1432}` of R71 (3.7). -/
theorem phi4_1324_1432 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 2, 4] [1, 4, 3, 2] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 2 4 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1324 s, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, phi3_324_234 s h23 h24 h234, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, h13, h23, h24, h123, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1234}` of R71 (3.7). -/
theorem phi4_1342_1234 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 2, 3, 4] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 4 * s 3 4 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1243}` of R71 (3.7). -/
theorem phi4_1342_1243 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 2, 4, 3] =
      ((s 3 4 + s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 * s 3 4 ^ 2 - s 2 4 ^ 2 * s 3 4 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 2 4 - s 1 3 * s 3 4 ^ 2 - 2 * s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1324}` of R71 (3.7). -/
theorem phi4_1342_1324 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 3, 2, 4] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 4 * s 3 4 ^ 2 + s 2 4 ^ 2 * s 3 4 + s 2 3 * s 2 4 * s 3 4 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + s 1 4 * s 2 3 * s 2 4 + s 1 3 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 2 * s 1 3 * s 2 3 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1342}` of R71 (3.7). -/
theorem phi4_1342_1342 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 3, 4, 2] =
      ((s 3 4 ^ 3 + 2 * s 2 4 * s 3 4 ^ 2 + s 2 4 ^ 2 * s 3 4 + s 2 3 * s 3 4 ^ 2 + s 2 3 * s 2 4 * s 3 4 + s 1 4 * s 3 4 ^ 2 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 3 * s 3 4 + 2 * s 1 3 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 1 4 * s 3 4 + s 1 3 * s 1 4 * s 2 4 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 * s 3 4 ^ 4 - 2 * s 2 4 ^ 2 * s 3 4 ^ 3 - s 2 4 ^ 3 * s 3 4 ^ 2 - s 2 3 * s 2 4 * s 3 4 ^ 3 - s 2 3 * s 2 4 ^ 2 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 4 * s 3 4 ^ 3 - 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 - s 1 4 * s 2 4 ^ 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 - s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 - s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 3 * s 3 4 ^ 4 - 5 * s 1 3 * s 2 4 * s 3 4 ^ 3 - 6 * s 1 3 * s 2 4 ^ 2 * s 3 4 ^ 2 - 2 * s 1 3 * s 2 4 ^ 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 3 4 ^ 3 - 5 * s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 4 - s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 - s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 - s 1 3 * s 1 4 * s 3 4 ^ 3 - 5 * s 1 3 * s 1 4 * s 2 4 * s 3 4 ^ 2 - 5 * s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 - s 1 3 * s 1 4 * s 2 4 ^ 3 - 2 * s 1 3 * s 1 4 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 - 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 - s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 4 - s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 - s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 - s 1 3 * s 1 4 ^ 2 * s 2 4 ^ 2 - s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 4 - 2 * s 1 3 ^ 2 * s 3 4 ^ 3 - 6 * s 1 3 ^ 2 * s 2 4 * s 3 4 ^ 2 - 5 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 4 ^ 3 - 3 * s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 - 2 * s 1 3 ^ 2 * s 2 3 * s 2 4 ^ 2 - s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 1 4 * s 3 4 ^ 2 - 3 * s 1 3 ^ 2 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 3 ^ 2 * s 1 4 * s 2 4 ^ 2 - s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 4 - 2 * s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 4 - s 1 3 ^ 3 * s 3 4 ^ 2 - 2 * s 1 3 ^ 3 * s 2 4 * s 3 4 - s 1 3 ^ 3 * s 2 4 ^ 2 - s 1 3 ^ 3 * s 2 3 * s 3 4 - s 1 3 ^ 3 * s 2 3 * s 2 4) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1423}` of R71 (3.7). -/
theorem phi4_1342_1423 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 4, 2, 3] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 4 ^ 2 - s 2 3 * s 2 4 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1342|1432}` of R71 (3.7). -/
theorem phi4_1342_1432 (s : ℕ → ℕ → K) (h13 : s 1 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 3, 4, 2] [1, 4, 3, 2] =
      ((-2 * s 3 4 - s 2 4 - s 2 3 - s 1 4 - s 1 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 3 4 ^ 3 + 3 * s 2 4 * s 3 4 ^ 2 + s 2 4 ^ 2 * s 3 4 + 2 * s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 * s 3 4 + s 2 3 ^ 2 * s 3 4 + 2 * s 1 4 * s 3 4 ^ 2 + 4 * s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + 3 * s 1 4 * s 2 3 * s 3 4 + 2 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + 3 * s 1 3 * s 3 4 ^ 2 + 5 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 4 * s 1 3 * s 2 3 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + 2 * s 1 3 * s 1 4 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 4 + 2 * s 1 3 * s 1 4 * s 2 3 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1342 s, phi3_134_134 s h13 h34 h134, phi3_134_143 s h13 h34 h134, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, h13, h24, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1234}` of R71 (3.7). -/
theorem phi4_1423_1234 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 2, 3, 4] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 3 4 - s 2 3 ^ 2 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1243}` of R71 (3.7). -/
theorem phi4_1423_1243 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 2, 4, 3] =
      ((-s 3 4 - 2 * s 2 4 - s 2 3 - s 1 4 - s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)),
        (s 2 4 * s 3 4 ^ 2 + 2 * s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 3 + 2 * s 2 3 * s 2 4 * s 3 4 + 3 * s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 3 4 ^ 2 + 4 * s 1 4 * s 2 4 * s 3 4 + 3 * s 1 4 * s 2 4 ^ 2 + 2 * s 1 4 * s 2 3 * s 3 4 + 5 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + s 1 2 * s 3 4 ^ 2 + 3 * s 1 2 * s 2 4 * s 3 4 + 2 * s 1 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 2 3 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + 2 * s 1 2 * s 1 4 * s 3 4 + 2 * s 1 2 * s 1 4 * s 2 4 + 2 * s 1 2 * s 1 4 * s 2 3 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1324}` of R71 (3.7). -/
theorem phi4_1423_1324 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 3, 2, 4] =
      ((s 2 4 + s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1342}` of R71 (3.7). -/
theorem phi4_1423_1342 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 3, 4, 2] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 2 4 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3 + s 1 2 * s 3 4 + s 1 2 * s 2 4 + s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1423}` of R71 (3.7). -/
theorem phi4_1423_1423 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 4, 2, 3] =
      ((s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 3 + s 2 3 * s 2 4 * s 3 4 + 2 * s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 2 4 * s 3 4 + 2 * s 1 4 * s 2 4 ^ 2 + s 1 4 * s 2 3 * s 3 4 + 3 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 1 4 * s 2 4 + s 1 2 * s 1 4 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)),
        (-s 2 3 * s 2 4 ^ 3 * s 3 4 - s 2 3 * s 2 4 ^ 4 - s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 4 - 2 * s 2 3 ^ 2 * s 2 4 ^ 3 - s 2 3 ^ 3 * s 2 4 ^ 2 - s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 4 ^ 3 * s 3 4 - s 1 4 * s 2 4 ^ 4 - s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 5 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 5 * s 1 4 * s 2 3 * s 2 4 ^ 3 - 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 6 * s 1 4 * s 2 3 ^ 2 * s 2 4 ^ 2 - 2 * s 1 4 * s 2 3 ^ 3 * s 2 4 - s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 - 3 * s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 - 2 * s 1 4 ^ 2 * s 2 4 ^ 3 - s 1 4 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 - 6 * s 1 4 ^ 2 * s 2 3 * s 2 4 ^ 2 - 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 4 - 5 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 ^ 3 - s 1 4 ^ 3 * s 2 4 * s 3 4 - s 1 4 ^ 3 * s 2 4 ^ 2 - s 1 4 ^ 3 * s 2 3 * s 3 4 - 2 * s 1 4 ^ 3 * s 2 3 * s 2 4 - s 1 4 ^ 3 * s 2 3 ^ 2 - 2 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 2 * s 1 2 * s 2 3 * s 2 4 ^ 3 - s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 3 * s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 ^ 3 * s 2 4 - s 1 2 * s 1 4 * s 2 4 * s 3 4 ^ 2 - 2 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 4 - s 1 2 * s 1 4 * s 2 4 ^ 3 - s 1 2 * s 1 4 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 - 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 - 2 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 - 5 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 - s 1 2 * s 1 4 * s 2 3 ^ 3 - s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 - s 1 2 * s 1 4 ^ 2 * s 2 4 ^ 2 - 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 4 - 3 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 2 4 - 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 ^ 2 - s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 - s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 4 - s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 4 - s 1 2 ^ 2 * s 1 4 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1423|1432}` of R71 (3.7). -/
theorem phi4_1423_1432 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 2, 3] [1, 4, 3, 2] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 2 4 * s 3 4 + s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 3 4 ^ 2 + 2 * s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + 2 * s 1 4 * s 2 3 * s 3 4 + 3 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1423 s, phi3_142_124 s h14 h24 h124, phi3_142_142 s h14 h24 h124, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_423_432 s h23 h24 h234, h14, h23, h24, h124, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1234}` of R71 (3.7). -/
theorem phi4_1432_1234 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 2, 3, 4] =
      ((s 3 4 + s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 3 4 ^ 2 - s 2 3 ^ 2 * s 3 4 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 3 * s 3 4 - s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1243}` of R71 (3.7). -/
theorem phi4_1432_1243 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 2, 4, 3] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 3 4 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3 + s 1 3 * s 3 4 + s 1 3 * s 2 4 + s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1324}` of R71 (3.7). -/
theorem phi4_1432_1324 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 3, 2, 4] =
      ((-1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 2 4 - s 2 3 ^ 2 + s 1 4 * s 3 4 + s 1 4 * s 2 4 + s 1 4 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1342}` of R71 (3.7). -/
theorem phi4_1432_1342 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 3, 4, 2] =
      ((-2 * s 3 4 - s 2 4 - s 2 3 - s 1 4 - s 1 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 3 4 ^ 3 + 2 * s 2 4 * s 3 4 ^ 2 + s 2 4 ^ 2 * s 3 4 + 3 * s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 * s 3 4 + s 2 3 ^ 2 * s 3 4 + 3 * s 1 4 * s 3 4 ^ 2 + 4 * s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + 5 * s 1 4 * s 2 3 * s 3 4 + 2 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + 2 * s 1 3 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 ^ 2 + 4 * s 1 3 * s 2 3 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + 2 * s 1 3 * s 1 4 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 4 + 2 * s 1 3 * s 1 4 * s 2 3 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1423}` of R71 (3.7). -/
theorem phi4_1432_1423 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 4, 2, 3] =
      ((-s 3 4 - s 2 4 - s 2 3 - s 1 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (s 2 3 * s 3 4 ^ 2 + s 2 3 * s 2 4 * s 3 4 + s 2 3 ^ 2 * s 3 4 + s 1 4 * s 3 4 ^ 2 + 2 * s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 ^ 2 + 3 * s 1 4 * s 2 3 * s 3 4 + 2 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The double current `φ_{1432|1432}` of R71 (3.7). -/
theorem phi4_1432_1432 (s : ℕ → ℕ → K) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h34 : s 3 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    phi s [1, 4, 3, 2] [1, 4, 3, 2] =
      ((s 3 4 ^ 3 + s 2 4 * s 3 4 ^ 2 + 2 * s 2 3 * s 3 4 ^ 2 + s 2 3 * s 2 4 * s 3 4 + s 2 3 ^ 2 * s 3 4 + 2 * s 1 4 * s 3 4 ^ 2 + s 1 4 * s 2 4 * s 3 4 + 3 * s 1 4 * s 2 3 * s 3 4 + s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 3 + s 1 3 * s 3 4 ^ 2 + s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 1 4 * s 3 4 + s 1 3 * s 1 4 * s 2 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)),
        (-s 2 3 * s 3 4 ^ 4 - s 2 3 * s 2 4 * s 3 4 ^ 3 - 2 * s 2 3 ^ 2 * s 3 4 ^ 3 - s 2 3 ^ 2 * s 2 4 * s 3 4 ^ 2 - s 2 3 ^ 3 * s 3 4 ^ 2 - s 1 4 * s 3 4 ^ 4 - 2 * s 1 4 * s 2 4 * s 3 4 ^ 3 - s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 - 5 * s 1 4 * s 2 3 * s 3 4 ^ 3 - 5 * s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 - s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 - 6 * s 1 4 * s 2 3 ^ 2 * s 3 4 ^ 2 - 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 3 ^ 3 * s 3 4 - 2 * s 1 4 ^ 2 * s 3 4 ^ 3 - 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 - s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 - 6 * s 1 4 ^ 2 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 4 ^ 2 * s 2 3 * s 2 4 ^ 2 - 5 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 4 - 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 ^ 3 - s 1 4 ^ 3 * s 3 4 ^ 2 - s 1 4 ^ 3 * s 2 4 * s 3 4 - 2 * s 1 4 ^ 3 * s 2 3 * s 3 4 - s 1 4 ^ 3 * s 2 3 * s 2 4 - s 1 4 ^ 3 * s 2 3 ^ 2 - 2 * s 1 3 * s 2 3 * s 3 4 ^ 3 - 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 - s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 - s 1 3 * s 2 3 ^ 3 * s 3 4 - s 1 3 * s 1 4 * s 3 4 ^ 3 - 2 * s 1 3 * s 1 4 * s 2 4 * s 3 4 ^ 2 - s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 - 5 * s 1 3 * s 1 4 * s 2 3 * s 3 4 ^ 2 - 5 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 - s 1 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 - 5 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 4 - 2 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 - s 1 3 * s 1 4 * s 2 3 ^ 3 - s 1 3 * s 1 4 ^ 2 * s 3 4 ^ 2 - s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 - 3 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 3 4 - 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 4 - 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 ^ 2 - s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 - s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 - s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 4 - s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 4 - s 1 3 ^ 2 * s 1 4 * s 2 3 ^ 2) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4))) := by
  rw [phi_val s (by norm_num) (by decide)]
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    sA_1432 s, phi3_143_134 s h14 h34 h134, phi3_143_143 s h14 h34 h134, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, h14, h23, h34, h134, h234, h1234]
  norm_num
  try constructor
  all_goals (try field_simp)
  all_goals (try ring)

end Currents

/-! ### B0b.4  Finite instance `n = 5`

Basis `columns 5 = [[2,3],[3,2]]`, domain words `A = (1,β,4)`, rotated integrand words
`B = (4,1,γ)`.  The Berends–Giele channels actually divided by are `s₁₂`, `s₁₃`, `s₂₃` and
`s₁₂₃ = s₁₂+s₁₃+s₂₃`; **no momentum-conservation relation is used** (the chart-carrying
restatement demanded by the task specification is `P2BG_five_chart` / `ZS_five_chart`). -/

section Five

variable {K : Type*} [Field K]

theorem columns_five : columns 5 = [[2, 3], [3, 2]] := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,23,4,5 | 1,23,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_five_23_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z0 5 s [2, 3] [2, 3] =
      (-s 2 3 - s 1 2) / ((s 1 2) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4] [4, 1, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,23,4,5 | 1,23,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_five_23_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z2 5 s [2, 3] [2, 3] =
      (s 2 3 ^ 2 * s 3 4 + s 1 3 * s 2 3 * s 3 4 + 2 * s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2 + s 1 2 * s 1 3 * s 3 4 + s 1 2 * s 1 3 * s 2 4 + s 1 2 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 2 3) / ((s 1 2) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4] [4, 1, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,23,4,5 | 1,32,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_five_23_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z0 5 s [2, 3] [3, 2] =
      (1) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4] [4, 1, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,23,4,5 | 1,32,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_five_23_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z2 5 s [2, 3] [3, 2] =
      (-s 2 3 * s 3 4 - s 2 3 * s 2 4 - s 1 3 * s 3 4 - s 1 3 * s 2 4 - s 1 2 * s 3 4 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4] [4, 1, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,32,4,5 | 1,23,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_five_32_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z0 5 s [3, 2] [2, 3] =
      (1) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4] [4, 1, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,32,4,5 | 1,23,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_five_32_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z2 5 s [3, 2] [2, 3] =
      (-s 2 3 * s 3 4 - s 2 3 * s 2 4 - s 1 3 * s 3 4 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 3 4 - s 1 2 * s 2 4) / ((s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4] [4, 1, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,32,4,5 | 1,32,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_five_32_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z0 5 s [3, 2] [3, 2] =
      (-s 2 3 - s 1 3) / ((s 1 3) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4] [4, 1, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,32,4,5 | 1,32,5,4)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_five_32_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    Z2 5 s [3, 2] [3, 2] =
      (s 2 3 ^ 2 * s 2 4 + s 1 3 * s 2 3 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 + s 1 3 ^ 2 * s 2 3 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 1 3 * s 3 4 + s 1 2 * s 1 3 * s 2 4) / ((s 1 3) * (s 2 3) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4] [4, 1, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_123_123 s h12 h23 h123, phi3_123_132 s h12 h23 h123, phi3_132_123 s h13 h23 h123, phi3_132_132 s h13 h23 h123, h12, h13, h23, h123]
  norm_num
  try field_simp
  try ring

/-- The KLT kernel `S_5 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_five_23_23 (s : ℕ → ℕ → K) : Smat 5 s [2, 3] [2, 3] = -s 1 2 * s 2 3 - s 1 2 * s 1 3 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_5 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_five_23_32 (s : ℕ → ℕ → K) : Smat 5 s [2, 3] [3, 2] = -s 1 2 * s 1 3 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_5 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_five_32_23 (s : ℕ → ℕ → K) : Smat 5 s [3, 2] [2, 3] = -s 1 2 * s 1 3 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_5 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_five_32_32 (s : ℕ → ℕ → K) : Smat 5 s [3, 2] [3, 2] = -s 1 3 * s 2 3 - s 1 2 * s 1 3 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(23,23)` of `Z^{[0]} S = I`.** -/
theorem ZS_five_23_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    ZS 5 s [2, 3] [2, 3] = 1 := by
  rw [ZS, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_five_23_23 s h12 h13 h23 h123, Z0_five_23_32 s h12 h13 h23 h123,
    Smat_five_23_23 s, Smat_five_32_23 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(23,32)` of `Z^{[0]} S = I`.** -/
theorem ZS_five_23_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    ZS 5 s [2, 3] [3, 2] = 0 := by
  rw [ZS, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_five_23_23 s h12 h13 h23 h123, Z0_five_23_32 s h12 h13 h23 h123,
    Smat_five_23_32 s, Smat_five_32_32 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(32,23)` of `Z^{[0]} S = I`.** -/
theorem ZS_five_32_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    ZS 5 s [3, 2] [2, 3] = 0 := by
  rw [ZS, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_five_32_23 s h12 h13 h23 h123, Z0_five_32_32 s h12 h13 h23 h123,
    Smat_five_23_23 s, Smat_five_32_23 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(32,32)` of `Z^{[0]} S = I`.** -/
theorem ZS_five_32_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    ZS 5 s [3, 2] [3, 2] = 1 := by
  rw [ZS, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_five_32_23 s h12 h13 h23 h123, Z0_five_32_32 s h12 h13 h23 h123,
    Smat_five_23_32 s, Smat_five_32_32 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(23,23)` of `P₂ = Z^{(2)} S`** (frozen canonical matrix, `results/p01/eight-inputs/canonical-5.wl` relabelled as in `period-regeneration.wl`). -/
theorem P2BG_five_23_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    P2BG 5 s [2, 3] [2, 3] = -s 2 3 * s 3 4 - s 1 3 * s 3 4 - s 1 2 * s 3 4 - s 1 2 * s 2 4 - s 1 2 * s 2 3 := by
  rw [P2BG, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_five_23_23 s h12 h13 h23 h123, Z2_five_23_32 s h12 h13 h23 h123,
    Smat_five_23_23 s, Smat_five_32_23 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(23,32)` of `P₂ = Z^{(2)} S`** (frozen canonical matrix, `results/p01/eight-inputs/canonical-5.wl` relabelled as in `period-regeneration.wl`). -/
theorem P2BG_five_23_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    P2BG 5 s [2, 3] [3, 2] = s 1 3 * s 2 4 := by
  rw [P2BG, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_five_23_23 s h12 h13 h23 h123, Z2_five_23_32 s h12 h13 h23 h123,
    Smat_five_23_32 s, Smat_five_32_32 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(32,23)` of `P₂ = Z^{(2)} S`** (frozen canonical matrix, `results/p01/eight-inputs/canonical-5.wl` relabelled as in `period-regeneration.wl`). -/
theorem P2BG_five_32_23 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    P2BG 5 s [3, 2] [2, 3] = s 1 2 * s 3 4 := by
  rw [P2BG, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_five_32_23 s h12 h13 h23 h123, Z2_five_32_32 s h12 h13 h23 h123,
    Smat_five_23_23 s, Smat_five_32_23 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 5`, entry `(32,32)` of `P₂ = Z^{(2)} S`** (frozen canonical matrix, `results/p01/eight-inputs/canonical-5.wl` relabelled as in `period-regeneration.wl`). -/
theorem P2BG_five_32_32 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h23 : s 2 3 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) :
    P2BG 5 s [3, 2] [3, 2] = -s 2 3 * s 2 4 - s 1 3 * s 3 4 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 2 4 := by
  rw [P2BG, columns_five]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_five_32_23 s h12 h13 h23 h123, Z2_five_32_32 s h12 h13 h23 h123,
    Smat_five_23_32 s, Smat_five_32_32 s]
  try field_simp
  try ring

end Five

/-! ### B0b.4  Finite instance `n = 6` — the theorem `DiskSource`/Theorem 1 consumes

Basis `columns 6 = [[2,3,4],[3,2,4],[3,4,2],[2,4,3],[4,2,3],[4,3,2]]` (the `permutations'`
order of `YMEYM.DiskKernelRows`), domain words `A = (1,β,5)`, rotated integrand words
`B = (5,1,γ)`.  The Berends–Giele channels actually divided by are exactly the eleven
`s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ s₁₂₃ s₁₂₄ s₁₃₄ s₂₃₄ s₁₂₃₄` recorded in
`cas/B0d/p2-instances.json` (`bg_denominator_channels`); the on-shell top-level channel
`s₁₂₃₄₅` is never divided by.  **No momentum-conservation relation is used** — see
`P2BG_six_chart` / `ZS_six_chart` for the restatement carrying the chart relation of the task
specification. -/

section Six

variable {K : Type*} [Field K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [2, 3, 4] =
      (-s 2 3 * s 3 4 ^ 2 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 4 - s 2 3 ^ 3 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 4 * s 3 4 - 3 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - 2 * s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 2 3 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [2, 3, 4] =
      (s 2 3 * s 3 4 ^ 3 * s 4 5 + 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 * s 4 5 + s 2 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 3 * s 2 3 ^ 2 * s 3 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 3 4 ^ 3 + 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 2 3 ^ 2 * s 2 4 * s 3 4 ^ 2 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 5 + 3 * s 2 3 ^ 3 * s 3 4 * s 4 5 + 2 * s 2 3 ^ 3 * s 3 4 * s 3 5 + 2 * s 2 3 ^ 3 * s 3 4 ^ 2 + 2 * s 2 3 ^ 3 * s 2 4 * s 4 5 + 2 * s 2 3 ^ 3 * s 2 4 * s 3 5 + s 2 3 ^ 3 * s 2 4 * s 3 4 + s 2 3 ^ 4 * s 4 5 + s 2 3 ^ 4 * s 3 5 + s 2 3 ^ 4 * s 3 4 + s 1 4 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 3 4 * s 3 5 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 5 + s 1 4 * s 2 3 ^ 3 * s 4 5 + s 1 4 * s 2 3 ^ 3 * s 3 5 + 2 * s 1 3 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 3 4 ^ 2 * s 3 5 + s 1 3 * s 2 3 * s 3 4 ^ 3 + 3 * s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 4 * s 1 3 * s 2 3 ^ 2 * s 3 4 * s 4 5 + 3 * s 1 3 * s 2 3 ^ 2 * s 3 4 * s 3 5 + 3 * s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 4 5 + 3 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 5 + 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 3 * s 2 3 ^ 3 * s 4 5 + 2 * s 1 3 * s 2 3 ^ 3 * s 3 5 + 2 * s 1 3 * s 2 3 ^ 3 * s 3 4 + s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 * s 4 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 4 5 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 5 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 4 5 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 5 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 + s 1 2 * s 3 4 ^ 3 * s 4 5 + 2 * s 1 2 * s 2 4 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 5 * s 1 2 * s 2 3 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 2 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 2 3 * s 3 4 ^ 3 + s 1 2 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 6 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 + s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 5 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 + 7 * s 1 2 * s 2 3 ^ 2 * s 3 4 * s 4 5 + 5 * s 1 2 * s 2 3 ^ 2 * s 3 4 * s 3 5 + 6 * s 1 2 * s 2 3 ^ 2 * s 3 4 ^ 2 + 2 * s 1 2 * s 2 3 ^ 2 * s 2 5 * s 3 4 + 4 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 4 5 + 4 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 5 + 5 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 2 5 + s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 + 3 * s 1 2 * s 2 3 ^ 3 * s 4 5 + 3 * s 1 2 * s 2 3 ^ 3 * s 3 5 + 5 * s 1 2 * s 2 3 ^ 3 * s 3 4 + s 1 2 * s 2 3 ^ 3 * s 2 5 + 2 * s 1 2 * s 2 3 ^ 3 * s 2 4 + s 1 2 * s 2 3 ^ 4 + s 1 2 * s 1 4 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 2 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 5 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 2 * s 1 3 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 1 3 * s 3 4 ^ 2 * s 3 5 + s 1 2 * s 1 3 * s 3 4 ^ 3 + s 1 2 * s 1 3 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 ^ 2 + s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 + 6 * s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 4 5 + 5 * s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 3 5 + 5 * s 1 2 * s 1 3 * s 2 3 * s 3 4 ^ 2 + 3 * s 1 2 * s 1 3 * s 2 3 * s 2 5 * s 3 4 + 3 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 4 5 + 3 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 2 5 + s 1 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 + 4 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 4 5 + 4 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 5 + 5 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 4 + 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 + s 1 2 * s 1 3 * s 2 3 ^ 3 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 2 5 + s 1 2 * s 1 3 ^ 2 * s 3 4 * s 4 5 + s 1 2 * s 1 3 ^ 2 * s 3 4 * s 3 5 + s 1 2 * s 1 3 ^ 2 * s 3 4 ^ 2 + s 1 2 * s 1 3 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 4 + s 1 2 * s 1 3 ^ 2 * s 2 3 * s 4 5 + s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 5 + s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 + s 1 2 * s 1 3 ^ 2 * s 2 3 * s 2 5 + 2 * s 1 2 ^ 2 * s 3 4 ^ 2 * s 4 5 + s 1 2 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 1 2 ^ 2 * s 3 4 ^ 3 + s 1 2 ^ 2 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 2 ^ 2 * s 2 4 * s 3 4 * s 4 5 + s 1 2 ^ 2 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 2 ^ 2 * s 2 4 * s 3 4 ^ 2 + s 1 2 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 4 + 5 * s 1 2 ^ 2 * s 2 3 * s 3 4 * s 4 5 + 4 * s 1 2 ^ 2 * s 2 3 * s 3 4 * s 3 5 + 5 * s 1 2 ^ 2 * s 2 3 * s 3 4 ^ 2 + 3 * s 1 2 ^ 2 * s 2 3 * s 2 5 * s 3 4 + 2 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 + 3 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 4 5 + 3 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 3 5 + 6 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 3 4 + 2 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 5 + 3 * s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 + 2 * s 1 2 ^ 2 * s 2 3 ^ 3 + s 1 2 ^ 2 * s 1 4 * s 3 4 * s 4 5 + s 1 2 ^ 2 * s 1 4 * s 3 4 * s 3 5 + s 1 2 ^ 2 * s 1 4 * s 2 5 * s 3 4 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 4 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 5 + 2 * s 1 2 ^ 2 * s 1 3 * s 3 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 1 3 * s 3 4 * s 3 5 + 2 * s 1 2 ^ 2 * s 1 3 * s 3 4 ^ 2 + 2 * s 1 2 ^ 2 * s 1 3 * s 2 5 * s 3 4 + 2 * s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 4 + 2 * s 1 2 ^ 2 * s 1 3 * s 2 3 * s 4 5 + 2 * s 1 2 ^ 2 * s 1 3 * s 2 3 * s 3 5 + 3 * s 1 2 ^ 2 * s 1 3 * s 2 3 * s 3 4 + 2 * s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 5 + s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 4 + s 1 2 ^ 2 * s 1 3 * s 2 3 ^ 2 + s 1 2 ^ 3 * s 3 4 * s 4 5 + s 1 2 ^ 3 * s 3 4 * s 3 5 + s 1 2 ^ 3 * s 3 4 ^ 2 + s 1 2 ^ 3 * s 2 5 * s 3 4 + s 1 2 ^ 3 * s 2 4 * s 3 4 + s 1 2 ^ 3 * s 2 3 * s 4 5 + s 1 2 ^ 3 * s 2 3 * s 3 5 + 2 * s 1 2 ^ 3 * s 2 3 * s 3 4 + s 1 2 ^ 3 * s 2 3 * s 2 5 + s 1 2 ^ 3 * s 2 3 * s 2 4 + s 1 2 ^ 3 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [2, 4, 3] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [2, 4, 3] =
      (-s 3 4 ^ 2 * s 4 5 - s 3 4 ^ 2 * s 3 5 - 2 * s 2 4 * s 3 4 * s 4 5 - 2 * s 2 4 * s 3 4 * s 3 5 - s 2 4 ^ 2 * s 4 5 - s 2 4 ^ 2 * s 3 5 - 2 * s 2 3 * s 3 4 * s 4 5 - 2 * s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 3 4 ^ 2 - 2 * s 2 3 * s 2 4 * s 4 5 - 2 * s 2 3 * s 2 4 * s 3 5 - s 2 3 * s 2 4 * s 3 4 - s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 3 5 - s 2 3 ^ 2 * s 3 4 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 3 5 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 3 4 ^ 2 - s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - s 1 3 * s 2 3 * s 3 4 - 2 * s 1 2 * s 3 4 * s 4 5 - 2 * s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - 2 * s 1 2 * s 2 4 * s 3 5 - 2 * s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 4 ^ 2 - 2 * s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 3 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 5 - 2 * s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [3, 2, 4] =
      (s 3 4 + s 2 4 + 2 * s 2 3 + s 1 3 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [3, 2, 4] =
      (-s 3 4 ^ 2 * s 4 5 - 2 * s 2 4 * s 3 4 * s 4 5 - s 2 4 ^ 2 * s 4 5 - 3 * s 2 3 * s 3 4 * s 4 5 - s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 3 4 ^ 2 - s 2 3 * s 2 5 * s 3 4 - 3 * s 2 3 * s 2 4 * s 4 5 - s 2 3 * s 2 4 * s 3 5 - 2 * s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 * s 2 5 - s 2 3 * s 2 4 ^ 2 - 2 * s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 3 5 - 3 * s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 5 - 2 * s 2 3 ^ 2 * s 2 4 - s 2 3 ^ 3 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 2 4 * s 4 5 - 2 * s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - s 1 4 * s 2 3 * s 2 5 - 2 * s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 3 4 ^ 2 - s 1 3 * s 2 5 * s 3 4 - 2 * s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 2 * s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - 3 * s 1 3 * s 2 3 * s 4 5 - 2 * s 1 3 * s 2 3 * s 3 5 - 4 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 3 * s 1 3 * s 2 3 * s 2 4 - 2 * s 1 3 * s 2 3 ^ 2 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - 2 * s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - s 1 2 * s 2 4 * s 3 5 - 2 * s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 4 ^ 2 - 3 * s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 5 * s 1 2 * s 2 3 * s 3 4 - 2 * s 1 2 * s 2 3 * s 2 5 - 4 * s 1 2 * s 2 3 * s 2 4 - 3 * s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - 2 * s 1 2 * s 1 3 * s 4 5 - 2 * s 1 2 * s 1 3 * s 3 5 - 2 * s 1 2 * s 1 3 * s 3 4 - 2 * s 1 2 * s 1 3 * s 2 5 - 2 * s 1 2 * s 1 3 * s 2 4 - 2 * s 1 2 * s 1 3 * s 2 3 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [3, 4, 2] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [3, 4, 2] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 + s 3 4 ^ 2 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 + s 2 4 * s 3 4 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [4, 2, 3] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [4, 2, 3] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 3 4 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,234,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_234_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 3, 4] [4, 3, 2] =
      (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,234,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_234_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 3, 4] [4, 3, 2] =
      (s 3 4 ^ 2 * s 4 5 + s 3 4 ^ 2 * s 3 5 + s 2 5 * s 3 4 ^ 2 + s 2 4 * s 3 4 * s 4 5 + s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 2 5 * s 3 4 + 2 * s 2 3 * s 3 4 * s 4 5 + 2 * s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 5 * s 3 4 + s 2 3 * s 2 4 * s 4 5 + s 2 3 * s 2 4 * s 3 5 + s 2 3 * s 2 4 * s 2 5 + s 2 3 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 3 4 + s 2 3 ^ 2 * s 2 5 + s 1 4 * s 3 4 * s 4 5 + s 1 4 * s 3 4 * s 3 5 + s 1 4 * s 2 5 * s 3 4 + s 1 4 * s 2 3 * s 4 5 + s 1 4 * s 2 3 * s 3 5 + s 1 4 * s 2 3 * s 2 5 + s 1 3 * s 3 4 * s 4 5 + s 1 3 * s 3 4 * s 3 5 + s 1 3 * s 3 4 ^ 2 + s 1 3 * s 2 5 * s 3 4 + s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 3 * s 4 5 + s 1 3 * s 2 3 * s 3 5 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 5 + s 1 2 * s 3 4 * s 4 5 + s 1 2 * s 3 4 * s 3 5 + s 1 2 * s 3 4 ^ 2 + s 1 2 * s 2 5 * s 3 4 + s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 3 * s 4 5 + s 1 2 * s 2 3 * s 3 5 + 2 * s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 5 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 3, 4, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [2, 3, 4] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [2, 3, 4] =
      (-s 3 4 ^ 2 * s 4 5 - s 3 4 ^ 2 * s 3 5 - 2 * s 2 4 * s 3 4 * s 4 5 - 2 * s 2 4 * s 3 4 * s 3 5 - s 2 4 * s 3 4 ^ 2 - s 2 4 ^ 2 * s 4 5 - s 2 4 ^ 2 * s 3 5 - s 2 4 ^ 2 * s 3 4 - 2 * s 2 3 * s 3 4 * s 4 5 - 2 * s 2 3 * s 3 4 * s 3 5 - 2 * s 2 3 * s 2 4 * s 4 5 - 2 * s 2 3 * s 2 4 * s 3 5 - s 2 3 * s 2 4 * s 3 4 - s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 3 5 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 3 5 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - s 1 4 * s 2 3 * s 3 4 - s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - 2 * s 1 2 * s 3 4 * s 4 5 - 2 * s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - 2 * s 1 2 * s 2 4 * s 3 5 - 3 * s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 4 ^ 2 - 2 * s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 2 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 5 - 2 * s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [2, 4, 3] =
      (-s 2 4 * s 3 4 ^ 2 - 2 * s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 3 - s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 ^ 2 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 2 4 - s 1 2 * s 3 4 ^ 2 - 3 * s 1 2 * s 2 4 * s 3 4 - 2 * s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 4 * s 2 4 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [2, 4, 3] =
      (s 2 4 * s 3 4 ^ 3 * s 3 5 + s 2 4 ^ 2 * s 3 4 ^ 2 * s 4 5 + 3 * s 2 4 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 3 4 ^ 3 + 2 * s 2 4 ^ 3 * s 3 4 * s 4 5 + 3 * s 2 4 ^ 3 * s 3 4 * s 3 5 + 2 * s 2 4 ^ 3 * s 3 4 ^ 2 + s 2 4 ^ 4 * s 4 5 + s 2 4 ^ 4 * s 3 5 + s 2 4 ^ 4 * s 3 4 + 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 2 3 * s 2 4 ^ 2 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 ^ 3 * s 4 5 + 2 * s 2 3 * s 2 4 ^ 3 * s 3 5 + s 2 3 * s 2 4 ^ 3 * s 3 4 + s 2 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 5 + s 1 4 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 4 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 1 4 * s 2 4 * s 3 4 ^ 3 + 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 4 * s 1 4 * s 2 4 ^ 2 * s 3 4 * s 3 5 + 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 + 2 * s 1 4 * s 2 4 ^ 3 * s 4 5 + 2 * s 1 4 * s 2 4 ^ 3 * s 3 5 + 2 * s 1 4 * s 2 4 ^ 3 * s 3 4 + 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 4 5 + 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 5 + s 1 4 ^ 2 * s 2 4 * s 3 4 * s 4 5 + s 1 4 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 + s 1 4 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 5 + s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 4 5 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 5 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 1 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 2 4 ^ 3 * s 4 5 + s 1 3 * s 2 4 ^ 3 * s 3 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 5 + s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + s 1 2 * s 3 4 ^ 3 * s 3 5 + 2 * s 1 2 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 5 * s 1 2 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 2 4 * s 3 4 ^ 3 + s 1 2 * s 2 4 * s 2 5 * s 3 4 ^ 2 + 5 * s 1 2 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 7 * s 1 2 * s 2 4 ^ 2 * s 3 4 * s 3 5 + 6 * s 1 2 * s 2 4 ^ 2 * s 3 4 ^ 2 + 2 * s 1 2 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 3 * s 1 2 * s 2 4 ^ 3 * s 4 5 + 3 * s 1 2 * s 2 4 ^ 3 * s 3 5 + 5 * s 1 2 * s 2 4 ^ 3 * s 3 4 + s 1 2 * s 2 4 ^ 3 * s 2 5 + s 1 2 * s 2 4 ^ 4 + 2 * s 1 2 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 6 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 + s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 4 5 + 4 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 5 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 2 5 + 2 * s 1 2 * s 2 3 * s 2 4 ^ 3 + s 1 2 * s 2 3 ^ 2 * s 3 4 * s 3 5 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 4 5 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 5 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 + s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 + s 1 2 * s 1 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 4 * s 3 4 ^ 2 * s 3 5 + s 1 2 * s 1 4 * s 3 4 ^ 3 + s 1 2 * s 1 4 * s 2 5 * s 3 4 ^ 2 + 5 * s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + 6 * s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + 5 * s 1 2 * s 1 4 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 2 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + 4 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 4 5 + 4 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 5 + 5 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 4 * s 2 4 ^ 3 + s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 ^ 2 + s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + 3 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + 3 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 + s 1 2 * s 1 4 ^ 2 * s 3 4 * s 4 5 + s 1 2 * s 1 4 ^ 2 * s 3 4 * s 3 5 + s 1 2 * s 1 4 ^ 2 * s 3 4 ^ 2 + s 1 2 * s 1 4 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 1 4 ^ 2 * s 2 4 * s 4 5 + s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 5 + s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 + s 1 2 * s 1 4 ^ 2 * s 2 4 * s 2 5 + s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 4 + s 1 2 * s 1 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 2 * s 1 3 * s 2 4 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 5 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 4 5 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 2 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 1 2 ^ 2 * s 3 4 ^ 3 + s 1 2 ^ 2 * s 2 5 * s 3 4 ^ 2 + 4 * s 1 2 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 5 * s 1 2 ^ 2 * s 2 4 * s 3 4 * s 3 5 + 5 * s 1 2 ^ 2 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 2 ^ 2 * s 2 4 * s 2 5 * s 3 4 + 3 * s 1 2 ^ 2 * s 2 4 ^ 2 * s 4 5 + 3 * s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 5 + 6 * s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 2 ^ 2 * s 2 4 ^ 2 * s 2 5 + 2 * s 1 2 ^ 2 * s 2 4 ^ 3 + s 1 2 ^ 2 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 2 3 * s 3 4 * s 3 5 + 2 * s 1 2 ^ 2 * s 2 3 * s 3 4 ^ 2 + s 1 2 ^ 2 * s 2 3 * s 2 5 * s 3 4 + 2 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 2 5 + 3 * s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 3 4 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 + 2 * s 1 2 ^ 2 * s 1 4 * s 3 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 1 4 * s 3 4 * s 3 5 + 2 * s 1 2 ^ 2 * s 1 4 * s 3 4 ^ 2 + 2 * s 1 2 ^ 2 * s 1 4 * s 2 5 * s 3 4 + 2 * s 1 2 ^ 2 * s 1 4 * s 2 4 * s 4 5 + 2 * s 1 2 ^ 2 * s 1 4 * s 2 4 * s 3 5 + 3 * s 1 2 ^ 2 * s 1 4 * s 2 4 * s 3 4 + 2 * s 1 2 ^ 2 * s 1 4 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 1 4 * s 2 4 ^ 2 + 2 * s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 4 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 4 + s 1 2 ^ 2 * s 1 3 * s 3 4 * s 4 5 + s 1 2 ^ 2 * s 1 3 * s 3 4 * s 3 5 + s 1 2 ^ 2 * s 1 3 * s 2 5 * s 3 4 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 4 5 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 5 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 2 5 + s 1 2 ^ 3 * s 3 4 * s 4 5 + s 1 2 ^ 3 * s 3 4 * s 3 5 + s 1 2 ^ 3 * s 3 4 ^ 2 + s 1 2 ^ 3 * s 2 5 * s 3 4 + s 1 2 ^ 3 * s 2 4 * s 4 5 + s 1 2 ^ 3 * s 2 4 * s 3 5 + 2 * s 1 2 ^ 3 * s 2 4 * s 3 4 + s 1 2 ^ 3 * s 2 4 * s 2 5 + s 1 2 ^ 3 * s 2 4 ^ 2 + s 1 2 ^ 3 * s 2 3 * s 3 4 + s 1 2 ^ 3 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 2) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [3, 2, 4] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [3, 2, 4] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 3 4 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [3, 4, 2] =
      (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [3, 4, 2] =
      (s 3 4 ^ 2 * s 4 5 + s 3 4 ^ 2 * s 3 5 + s 2 5 * s 3 4 ^ 2 + 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 3 4 ^ 2 + 2 * s 2 4 * s 2 5 * s 3 4 + s 2 4 ^ 2 * s 4 5 + s 2 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 2 * s 2 5 + s 2 3 * s 3 4 * s 4 5 + s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 2 5 * s 3 4 + s 2 3 * s 2 4 * s 4 5 + s 2 3 * s 2 4 * s 3 5 + s 2 3 * s 2 4 * s 2 5 + s 1 4 * s 3 4 * s 4 5 + s 1 4 * s 3 4 * s 3 5 + s 1 4 * s 3 4 ^ 2 + s 1 4 * s 2 5 * s 3 4 + s 1 4 * s 2 4 * s 4 5 + s 1 4 * s 2 4 * s 3 5 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 * s 2 5 + s 1 4 * s 2 3 * s 3 4 + s 1 3 * s 3 4 * s 4 5 + s 1 3 * s 3 4 * s 3 5 + s 1 3 * s 2 5 * s 3 4 + s 1 3 * s 2 4 * s 4 5 + s 1 3 * s 2 4 * s 3 5 + s 1 3 * s 2 4 * s 2 5 + s 1 2 * s 3 4 * s 4 5 + s 1 2 * s 3 4 * s 3 5 + s 1 2 * s 3 4 ^ 2 + s 1 2 * s 2 5 * s 3 4 + s 1 2 * s 2 4 * s 4 5 + s 1 2 * s 2 4 * s 3 5 + 2 * s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 * s 2 5 + s 1 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [4, 2, 3] =
      (s 3 4 + 2 * s 2 4 + s 2 3 + s 1 4 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [4, 2, 3] =
      (-s 3 4 ^ 2 * s 3 5 - s 2 4 * s 3 4 * s 4 5 - 3 * s 2 4 * s 3 4 * s 3 5 - s 2 4 * s 3 4 ^ 2 - s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 4 5 - 2 * s 2 4 ^ 2 * s 3 5 - 3 * s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 2 * s 2 5 - s 2 4 ^ 3 - 2 * s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 2 4 * s 4 5 - 3 * s 2 3 * s 2 4 * s 3 5 - 2 * s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 * s 2 5 - 2 * s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 3 5 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 5 * s 3 4 - 2 * s 1 4 * s 2 4 * s 4 5 - 3 * s 1 4 * s 2 4 * s 3 5 - 4 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - 2 * s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - 2 * s 1 4 * s 2 3 * s 3 5 - 2 * s 1 4 * s 2 3 * s 3 4 - s 1 4 * s 2 3 * s 2 5 - 3 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 2 4 * s 4 5 - 2 * s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 3 * s 3 5 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 2 * s 3 4 * s 4 5 - 2 * s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - 3 * s 1 2 * s 2 4 * s 3 5 - 5 * s 1 2 * s 2 4 * s 3 4 - 2 * s 1 2 * s 2 4 * s 2 5 - 3 * s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 2 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 5 - 4 * s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - 2 * s 1 2 * s 1 4 * s 4 5 - 2 * s 1 2 * s 1 4 * s 3 5 - 2 * s 1 2 * s 1 4 * s 3 4 - 2 * s 1 2 * s 1 4 * s 2 5 - 2 * s 1 2 * s 1 4 * s 2 4 - 2 * s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,243,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_243_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [2, 4, 3] [4, 3, 2] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,243,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_243_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [2, 4, 3] [4, 3, 2] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 + s 3 4 ^ 2 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 + s 2 3 * s 3 4 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 2, 4, 3, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [2, 3, 4] =
      (s 3 4 + s 2 4 + 2 * s 2 3 + s 1 3 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [2, 3, 4] =
      (-s 3 4 ^ 2 * s 4 5 - 2 * s 2 4 * s 3 4 * s 4 5 - s 2 4 ^ 2 * s 4 5 - 3 * s 2 3 * s 3 4 * s 4 5 - s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 3 4 ^ 2 - s 2 3 * s 2 5 * s 3 4 - 3 * s 2 3 * s 2 4 * s 4 5 - s 2 3 * s 2 4 * s 3 5 - 2 * s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 * s 2 5 - s 2 3 * s 2 4 ^ 2 - 2 * s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 3 5 - 2 * s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 5 - 3 * s 2 3 ^ 2 * s 2 4 - s 2 3 ^ 3 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 2 4 * s 4 5 - 2 * s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - s 1 4 * s 2 3 * s 2 5 - 2 * s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 3 4 ^ 2 - s 1 3 * s 2 5 * s 3 4 - 2 * s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 2 * s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - 3 * s 1 3 * s 2 3 * s 4 5 - 2 * s 1 3 * s 2 3 * s 3 5 - 4 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 5 * s 1 3 * s 2 3 * s 2 4 - 3 * s 1 3 * s 2 3 ^ 2 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - 2 * s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - s 1 2 * s 2 4 * s 3 5 - 2 * s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 4 ^ 2 - 3 * s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 3 * s 1 2 * s 2 3 * s 3 4 - 2 * s 1 2 * s 2 3 * s 2 5 - 4 * s 1 2 * s 2 3 * s 2 4 - 2 * s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - 2 * s 1 2 * s 1 3 * s 4 5 - 2 * s 1 2 * s 1 3 * s 3 5 - 2 * s 1 2 * s 1 3 * s 3 4 - 2 * s 1 2 * s 1 3 * s 2 5 - 2 * s 1 2 * s 1 3 * s 2 4 - 2 * s 1 2 * s 1 3 * s 2 3 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [2, 4, 3] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [2, 4, 3] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 + s 2 4 * s 3 4 - s 2 4 * s 2 5 + s 2 4 ^ 2 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [3, 2, 4] =
      (-s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 3 4 - 2 * s 2 3 ^ 2 * s 2 4 - s 2 3 ^ 3 - s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 3 4 - 3 * s 1 3 * s 2 3 * s 2 4 - 2 * s 1 3 * s 2 3 ^ 2 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [3, 2, 4] =
      (s 2 3 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + s 2 3 * s 2 4 ^ 3 * s 4 5 + s 2 3 ^ 2 * s 3 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 2 5 * s 3 4 ^ 2 + 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 2 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + 3 * s 2 3 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 4 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 2 5 + s 2 3 ^ 2 * s 2 4 ^ 3 + 2 * s 2 3 ^ 3 * s 3 4 * s 4 5 + 2 * s 2 3 ^ 3 * s 2 5 * s 3 4 + 3 * s 2 3 ^ 3 * s 2 4 * s 4 5 + s 2 3 ^ 3 * s 2 4 * s 3 4 + 2 * s 2 3 ^ 3 * s 2 4 * s 2 5 + 2 * s 2 3 ^ 3 * s 2 4 ^ 2 + s 2 3 ^ 4 * s 4 5 + s 2 3 ^ 4 * s 2 5 + s 2 3 ^ 4 * s 2 4 + s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + s 1 4 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 3 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 2 5 * s 3 4 + 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 2 5 + s 1 4 * s 2 3 ^ 3 * s 4 5 + s 1 4 * s 2 3 ^ 3 * s 2 5 + s 1 3 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + s 1 3 * s 2 4 ^ 3 * s 4 5 + s 1 3 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 6 * s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 5 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 3 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 2 5 + 2 * s 1 3 * s 2 3 * s 2 4 ^ 3 + 4 * s 1 3 * s 2 3 ^ 2 * s 3 4 * s 4 5 + s 1 3 * s 2 3 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 + 4 * s 1 3 * s 2 3 ^ 2 * s 2 5 * s 3 4 + 7 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 4 5 + 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 5 + 5 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 + 5 * s 1 3 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 6 * s 1 3 * s 2 3 ^ 2 * s 2 4 ^ 2 + 3 * s 1 3 * s 2 3 ^ 3 * s 4 5 + s 1 3 * s 2 3 ^ 3 * s 3 5 + 2 * s 1 3 * s 2 3 ^ 3 * s 3 4 + 3 * s 1 3 * s 2 3 ^ 3 * s 2 5 + 5 * s 1 3 * s 2 3 ^ 3 * s 2 4 + s 1 3 * s 2 3 ^ 4 + s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + 3 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + 2 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 3 ^ 2 * s 2 4 * s 3 4 * s 4 5 + s 1 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 2 4 * s 3 4 ^ 2 + s 1 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 4 ^ 2 * s 2 5 + s 1 3 ^ 2 * s 2 4 ^ 3 + 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 * s 4 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 + 2 * s 1 3 ^ 2 * s 2 3 * s 2 5 * s 3 4 + 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 4 5 + 3 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 + 4 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 2 5 + 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 ^ 2 + 3 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 4 5 + 2 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 5 + 3 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 + 3 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 2 5 + 6 * s 1 3 ^ 2 * s 2 3 ^ 2 * s 2 4 + 2 * s 1 3 ^ 2 * s 2 3 ^ 3 + s 1 3 ^ 2 * s 1 4 * s 2 4 * s 4 5 + s 1 3 ^ 2 * s 1 4 * s 2 4 * s 3 5 + s 1 3 ^ 2 * s 1 4 * s 2 4 * s 2 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 4 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 5 + s 1 3 ^ 3 * s 2 4 * s 4 5 + s 1 3 ^ 3 * s 2 4 * s 3 5 + s 1 3 ^ 3 * s 2 4 * s 3 4 + s 1 3 ^ 3 * s 2 4 * s 2 5 + s 1 3 ^ 3 * s 2 4 ^ 2 + s 1 3 ^ 3 * s 2 3 * s 4 5 + s 1 3 ^ 3 * s 2 3 * s 3 5 + s 1 3 ^ 3 * s 2 3 * s 3 4 + s 1 3 ^ 3 * s 2 3 * s 2 5 + 2 * s 1 3 ^ 3 * s 2 3 * s 2 4 + s 1 3 ^ 3 * s 2 3 ^ 2 + s 1 2 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 4 5 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 + s 1 2 * s 2 3 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 2 3 * s 2 4 ^ 3 + 3 * s 1 2 * s 2 3 ^ 2 * s 3 4 * s 4 5 + 3 * s 1 2 * s 2 3 ^ 2 * s 2 5 * s 3 4 + 4 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 4 5 + 2 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 + 3 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 3 * s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 2 3 ^ 3 * s 4 5 + 2 * s 1 2 * s 2 3 ^ 3 * s 2 5 + 2 * s 1 2 * s 2 3 ^ 3 * s 2 4 + s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 4 5 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 4 * s 3 4 ^ 2 + s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 2 * s 1 3 * s 2 4 ^ 2 * s 4 5 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 3 * s 2 4 ^ 3 + 3 * s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 3 * s 3 4 ^ 2 + 3 * s 1 2 * s 1 3 * s 2 3 * s 2 5 * s 3 4 + 6 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 4 5 + 3 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 + 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 2 5 + 5 * s 1 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 + 4 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 3 4 + 4 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 5 + 5 * s 1 2 * s 1 3 * s 2 3 ^ 2 * s 2 4 + s 1 2 * s 1 3 * s 2 3 ^ 3 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 2 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 2 5 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 * s 4 5 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 5 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 * s 2 5 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 3 * s 4 5 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 5 + s 1 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 + 2 * s 1 2 * s 1 3 ^ 2 * s 2 3 * s 2 5 + 3 * s 1 2 * s 1 3 ^ 2 * s 2 3 * s 2 4 + s 1 2 * s 1 3 ^ 2 * s 2 3 ^ 2 + s 1 2 ^ 2 * s 2 3 * s 3 4 * s 4 5 + s 1 2 ^ 2 * s 2 3 * s 2 5 * s 3 4 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 4 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 4 5 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 5 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 4 5 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 5 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 3 4 + s 1 2 ^ 2 * s 1 3 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 1 3 * s 2 4 ^ 2 + s 1 2 ^ 2 * s 1 3 * s 2 3 * s 4 5 + s 1 2 ^ 2 * s 1 3 * s 2 3 * s 3 5 + s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 5 + s 1 2 ^ 2 * s 1 3 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 3 + s 2 3)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [3, 4, 2] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [3, 4, 2] =
      (-s 3 4 ^ 2 * s 4 5 - s 2 5 * s 3 4 ^ 2 - 2 * s 2 4 * s 3 4 * s 4 5 - 2 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 4 5 - s 2 4 ^ 2 * s 2 5 - 2 * s 2 3 * s 3 4 * s 4 5 - 2 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 4 5 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 2 5 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 2 5 - 2 * s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 3 4 ^ 2 - 2 * s 1 3 * s 2 5 * s 3 4 - 2 * s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 2 * s 1 3 * s 2 4 * s 3 4 - 2 * s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - 2 * s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - 2 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 3 * s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 4 5 - s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 4 5 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [4, 2, 3] =
      (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [4, 2, 3] =
      (s 2 4 * s 3 4 * s 4 5 + s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 2 5 * s 3 4 + s 2 4 ^ 2 * s 4 5 + s 2 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 2 5 + s 2 3 * s 3 4 * s 4 5 + s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 2 5 * s 3 4 + 2 * s 2 3 * s 2 4 * s 4 5 + 2 * s 2 3 * s 2 4 * s 3 5 + 2 * s 2 3 * s 2 4 * s 2 5 + s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 2 5 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 2 4 * s 4 5 + s 1 4 * s 2 4 * s 3 5 + s 1 4 * s 2 4 * s 2 5 + s 1 4 * s 2 3 * s 4 5 + s 1 4 * s 2 3 * s 3 5 + s 1 4 * s 2 3 * s 2 5 + s 1 3 * s 2 4 * s 4 5 + s 1 3 * s 2 4 * s 3 5 + s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 * s 2 5 + s 1 3 * s 2 4 ^ 2 + s 1 3 * s 2 3 * s 4 5 + s 1 3 * s 2 3 * s 3 5 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 5 + 2 * s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 2 * s 2 4 * s 4 5 + s 1 2 * s 2 4 * s 3 5 + s 1 2 * s 2 4 * s 3 4 + s 1 2 * s 2 4 * s 2 5 + s 1 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 * s 4 5 + s 1 2 * s 2 3 * s 3 5 + s 1 2 * s 2 3 * s 2 5 + s 1 2 * s 2 3 * s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,324,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_324_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 2, 4] [4, 3, 2] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,324,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_324_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 2, 4] [4, 3, 2] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 2 3 * s 2 4 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 2, 4, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [2, 3, 4] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [2, 3, 4] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 3 4 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [2, 4, 3] =
      (-s 3 4 - s 2 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [2, 4, 3] =
      (s 3 4 ^ 2 * s 4 5 + s 3 4 ^ 2 * s 3 5 + s 2 5 * s 3 4 ^ 2 + 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 3 4 ^ 2 + 2 * s 2 4 * s 2 5 * s 3 4 + s 2 4 ^ 2 * s 4 5 + s 2 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 3 4 + s 2 4 ^ 2 * s 2 5 + s 2 3 * s 3 4 * s 4 5 + s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 2 5 * s 3 4 + s 2 3 * s 2 4 * s 4 5 + s 2 3 * s 2 4 * s 3 5 + s 2 3 * s 2 4 * s 2 5 + s 1 4 * s 3 4 * s 4 5 + s 1 4 * s 3 4 * s 3 5 + s 1 4 * s 2 5 * s 3 4 + s 1 4 * s 2 4 * s 4 5 + s 1 4 * s 2 4 * s 3 5 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 * s 2 5 + s 1 4 * s 2 4 ^ 2 + s 1 4 * s 2 3 * s 2 4 + s 1 3 * s 3 4 * s 4 5 + s 1 3 * s 3 4 * s 3 5 + s 1 3 * s 3 4 ^ 2 + s 1 3 * s 2 5 * s 3 4 + s 1 3 * s 2 4 * s 4 5 + s 1 3 * s 2 4 * s 3 5 + 2 * s 1 3 * s 2 4 * s 3 4 + s 1 3 * s 2 4 * s 2 5 + s 1 3 * s 2 4 ^ 2 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 4 + s 1 2 * s 3 4 * s 4 5 + s 1 2 * s 3 4 * s 3 5 + s 1 2 * s 2 5 * s 3 4 + s 1 2 * s 2 4 * s 4 5 + s 1 2 * s 2 4 * s 3 5 + s 1 2 * s 2 4 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [3, 2, 4] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [3, 2, 4] =
      (-s 3 4 ^ 2 * s 4 5 - s 2 5 * s 3 4 ^ 2 - 2 * s 2 4 * s 3 4 * s 4 5 - s 2 4 * s 3 4 ^ 2 - 2 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 4 5 - s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 2 * s 2 5 - 2 * s 2 3 * s 3 4 * s 4 5 - 2 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 4 5 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 ^ 2 * s 4 5 - s 2 3 ^ 2 * s 2 5 - s 1 4 * s 3 4 * s 4 5 - s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 2 5 - s 1 4 * s 2 3 * s 2 4 - 2 * s 1 3 * s 3 4 * s 4 5 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 3 4 ^ 2 - 2 * s 1 3 * s 2 5 * s 3 4 - 2 * s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 3 * s 1 3 * s 2 4 * s 3 4 - 2 * s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - 2 * s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - 2 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 2 * s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 4 5 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 3 * s 4 5 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [3, 4, 2] =
      (-s 3 4 ^ 3 - 2 * s 2 4 * s 3 4 ^ 2 - s 2 4 ^ 2 * s 3 4 - s 2 3 * s 3 4 ^ 2 - s 2 3 * s 2 4 * s 3 4 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 3 * s 3 4 - 2 * s 1 3 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 1 4 * s 3 4 - s 1 3 * s 1 4 * s 2 4 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 4) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [3, 4, 2] =
      (s 3 4 ^ 4 * s 4 5 + s 2 5 * s 3 4 ^ 4 + 2 * s 2 4 * s 3 4 ^ 3 * s 4 5 + s 2 4 * s 3 4 ^ 4 + 3 * s 2 4 * s 2 5 * s 3 4 ^ 3 + s 2 4 ^ 2 * s 3 4 ^ 2 * s 4 5 + 2 * s 2 4 ^ 2 * s 3 4 ^ 3 + 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 2 4 ^ 3 * s 3 4 ^ 2 + s 2 4 ^ 3 * s 2 5 * s 3 4 + 2 * s 2 3 * s 3 4 ^ 3 * s 4 5 + 2 * s 2 3 * s 2 5 * s 3 4 ^ 3 + 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 * s 4 5 + s 2 3 * s 2 4 * s 3 4 ^ 3 + 4 * s 2 3 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 2 3 * s 2 4 ^ 2 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 2 3 ^ 2 * s 3 4 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 2 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 4 * s 3 4 ^ 3 * s 4 5 + 2 * s 1 4 * s 2 5 * s 3 4 ^ 3 + 3 * s 1 4 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 4 * s 2 4 * s 3 4 ^ 3 + 4 * s 1 4 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 4 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 + 2 * s 1 4 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 1 4 * s 2 4 ^ 3 * s 3 4 + 3 * s 1 4 * s 2 3 * s 3 4 ^ 2 * s 4 5 + 3 * s 1 4 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 + s 1 4 * s 2 3 ^ 2 * s 3 4 * s 4 5 + s 1 4 * s 2 3 ^ 2 * s 2 5 * s 3 4 + s 1 4 ^ 2 * s 3 4 ^ 2 * s 4 5 + s 1 4 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 1 4 ^ 2 * s 2 4 * s 3 4 * s 4 5 + s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 + s 1 4 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 3 * s 3 4 * s 4 5 + s 1 4 ^ 2 * s 2 3 * s 2 5 * s 3 4 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 + 3 * s 1 3 * s 3 4 ^ 3 * s 4 5 + s 1 3 * s 3 4 ^ 3 * s 3 5 + s 1 3 * s 3 4 ^ 4 + 3 * s 1 3 * s 2 5 * s 3 4 ^ 3 + 5 * s 1 3 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 5 * s 1 3 * s 2 4 * s 3 4 ^ 3 + 7 * s 1 3 * s 2 4 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 4 ^ 2 * s 3 4 * s 4 5 + s 1 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + 6 * s 1 3 * s 2 4 ^ 2 * s 3 4 ^ 2 + 5 * s 1 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 2 * s 1 3 * s 2 4 ^ 3 * s 3 4 + s 1 3 * s 2 4 ^ 3 * s 2 5 + 4 * s 1 3 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 3 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 3 * s 2 3 * s 3 4 ^ 3 + 4 * s 1 3 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 5 * s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 6 * s 1 3 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 3 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 2 5 + s 1 3 * s 2 3 ^ 2 * s 3 4 * s 4 5 + s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 + s 1 3 * s 2 3 ^ 2 * s 2 5 * s 3 4 + s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 + s 1 3 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 4 * s 1 3 * s 1 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 3 * s 1 4 * s 3 4 ^ 2 * s 3 5 + s 1 3 * s 1 4 * s 3 4 ^ 3 + 4 * s 1 3 * s 1 4 * s 2 5 * s 3 4 ^ 2 + 5 * s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 4 * s 3 4 ^ 2 + 6 * s 1 3 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 4 ^ 2 * s 2 5 + s 1 3 * s 1 4 * s 2 4 ^ 3 + 3 * s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 3 * s 3 4 ^ 2 + 3 * s 1 3 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 4 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 + s 1 3 * s 1 4 ^ 2 * s 3 4 * s 4 5 + s 1 3 * s 1 4 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 2 5 * s 3 4 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 4 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 2 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 ^ 2 + s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 4 + 3 * s 1 3 ^ 2 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 3 ^ 2 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 3 ^ 2 * s 3 4 ^ 3 + 3 * s 1 3 ^ 2 * s 2 5 * s 3 4 ^ 2 + 4 * s 1 3 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + 6 * s 1 3 ^ 2 * s 2 4 * s 3 4 ^ 2 + 5 * s 1 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 3 ^ 2 * s 2 4 ^ 2 * s 4 5 + s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 5 + 5 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 3 4 + 2 * s 1 3 ^ 2 * s 2 4 ^ 2 * s 2 5 + s 1 3 ^ 2 * s 2 4 ^ 3 + 2 * s 1 3 ^ 2 * s 2 3 * s 3 4 * s 4 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 * s 3 5 + 3 * s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 + 2 * s 1 3 ^ 2 * s 2 3 * s 2 5 * s 3 4 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 4 5 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 + 2 * s 1 3 ^ 2 * s 2 3 * s 2 4 * s 2 5 + 2 * s 1 3 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 2 4 + 2 * s 1 3 ^ 2 * s 1 4 * s 3 4 * s 4 5 + 2 * s 1 3 ^ 2 * s 1 4 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 1 4 * s 3 4 ^ 2 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 5 * s 3 4 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 4 * s 4 5 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 4 * s 3 5 + 3 * s 1 3 ^ 2 * s 1 4 * s 2 4 * s 3 4 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 4 * s 2 5 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 4 ^ 2 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 4 + 2 * s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 4 + s 1 3 ^ 3 * s 3 4 * s 4 5 + s 1 3 ^ 3 * s 3 4 * s 3 5 + s 1 3 ^ 3 * s 3 4 ^ 2 + s 1 3 ^ 3 * s 2 5 * s 3 4 + s 1 3 ^ 3 * s 2 4 * s 4 5 + s 1 3 ^ 3 * s 2 4 * s 3 5 + 2 * s 1 3 ^ 3 * s 2 4 * s 3 4 + s 1 3 ^ 3 * s 2 4 * s 2 5 + s 1 3 ^ 3 * s 2 4 ^ 2 + s 1 3 ^ 3 * s 2 3 * s 3 4 + s 1 3 ^ 3 * s 2 3 * s 2 4 + s 1 2 * s 3 4 ^ 3 * s 4 5 + s 1 2 * s 2 5 * s 3 4 ^ 3 + s 1 2 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 2 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 2 3 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 2 3 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 1 4 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + s 1 2 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + 2 * s 1 2 * s 1 3 * s 3 4 ^ 2 * s 4 5 + s 1 2 * s 1 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 3 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + 3 * s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 2 3 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 2 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 2 5 + s 1 2 * s 1 3 ^ 2 * s 3 4 * s 4 5 + s 1 2 * s 1 3 ^ 2 * s 3 4 * s 3 5 + s 1 2 * s 1 3 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 1 3 ^ 2 * s 2 4 * s 4 5 + s 1 2 * s 1 3 ^ 2 * s 2 4 * s 3 5 + s 1 2 * s 1 3 ^ 2 * s 2 4 * s 2 5) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 3) * (s 2 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [4, 2, 3] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [4, 2, 3] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 + s 2 4 ^ 2 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 + s 2 3 * s 2 4 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 2 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,342,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_342_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [3, 4, 2] [4, 3, 2] =
      (2 * s 3 4 + s 2 4 + s 2 3 + s 1 4 + s 1 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,342,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_342_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [3, 4, 2] [4, 3, 2] =
      (-s 3 4 ^ 2 * s 4 5 - s 3 4 ^ 2 * s 3 5 - s 3 4 ^ 3 - 2 * s 2 5 * s 3 4 ^ 2 - s 2 4 * s 3 4 * s 4 5 - s 2 4 * s 3 4 * s 3 5 - 3 * s 2 4 * s 3 4 ^ 2 - 3 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 2 * s 2 5 - s 2 3 * s 3 4 * s 4 5 - s 2 3 * s 3 4 * s 3 5 - 2 * s 2 3 * s 3 4 ^ 2 - 3 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 5 - 2 * s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - 2 * s 1 4 * s 3 4 ^ 2 - 3 * s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 3 5 - 4 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - 3 * s 1 4 * s 2 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 5 - 2 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - 2 * s 1 3 * s 3 4 * s 4 5 - 2 * s 1 3 * s 3 4 * s 3 5 - 3 * s 1 3 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 5 * s 3 4 - s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 5 * s 1 3 * s 2 4 * s 3 4 - 2 * s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - 4 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 2 * s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - 2 * s 1 3 * s 1 4 * s 4 5 - 2 * s 1 3 * s 1 4 * s 3 5 - 2 * s 1 3 * s 1 4 * s 3 4 - 2 * s 1 3 * s 1 4 * s 2 5 - 2 * s 1 3 * s 1 4 * s 2 4 - 2 * s 1 3 * s 1 4 * s 2 3 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 3 4 * s 3 5 - 2 * s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 3, 4, 2, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [2, 3, 4] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [2, 3, 4] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 + s 2 3 * s 3 4 - s 2 3 * s 2 5 + s 2 3 ^ 2 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [2, 4, 3] =
      (s 3 4 + 2 * s 2 4 + s 2 3 + s 1 4 + s 1 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [2, 4, 3] =
      (-s 3 4 ^ 2 * s 3 5 - s 2 4 * s 3 4 * s 4 5 - 3 * s 2 4 * s 3 4 * s 3 5 - s 2 4 * s 3 4 ^ 2 - s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 4 5 - 2 * s 2 4 ^ 2 * s 3 5 - 2 * s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 2 * s 2 5 - s 2 4 ^ 3 - 2 * s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 2 4 * s 4 5 - 3 * s 2 3 * s 2 4 * s 3 5 - 2 * s 2 3 * s 2 4 * s 3 4 - s 2 3 * s 2 4 * s 2 5 - 3 * s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 3 5 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 5 * s 3 4 - 2 * s 1 4 * s 2 4 * s 4 5 - 3 * s 1 4 * s 2 4 * s 3 5 - 4 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - 3 * s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - 2 * s 1 4 * s 2 3 * s 3 5 - 2 * s 1 4 * s 2 3 * s 3 4 - s 1 4 * s 2 3 * s 2 5 - 5 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 2 4 * s 4 5 - 2 * s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 3 * s 3 5 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 2 * s 3 4 * s 4 5 - 2 * s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 3 4 ^ 2 - s 1 2 * s 2 5 * s 3 4 - 2 * s 1 2 * s 2 4 * s 4 5 - 3 * s 1 2 * s 2 4 * s 3 5 - 3 * s 1 2 * s 2 4 * s 3 4 - 2 * s 1 2 * s 2 4 * s 2 5 - 2 * s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 4 5 - 2 * s 1 2 * s 2 3 * s 3 5 - 2 * s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 5 - 4 * s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - 2 * s 1 2 * s 1 4 * s 4 5 - 2 * s 1 2 * s 1 4 * s 3 5 - 2 * s 1 2 * s 1 4 * s 3 4 - 2 * s 1 2 * s 1 4 * s 2 5 - 2 * s 1 2 * s 1 4 * s 2 4 - 2 * s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5 - s 1 2 ^ 2 * s 4 5 - s 1 2 ^ 2 * s 3 5 - s 1 2 ^ 2 * s 3 4 - s 1 2 ^ 2 * s 2 5 - s 1 2 ^ 2 * s 2 4 - s 1 2 ^ 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [3, 2, 4] =
      (-s 2 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [3, 2, 4] =
      (s 2 4 * s 3 4 * s 4 5 + s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 2 5 * s 3 4 + s 2 4 ^ 2 * s 4 5 + s 2 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 2 5 + s 2 3 * s 3 4 * s 4 5 + s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 2 5 * s 3 4 + 2 * s 2 3 * s 2 4 * s 4 5 + 2 * s 2 3 * s 2 4 * s 3 5 + 2 * s 2 3 * s 2 4 * s 2 5 + s 2 3 * s 2 4 ^ 2 + s 2 3 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 2 5 + s 2 3 ^ 2 * s 2 4 + s 1 4 * s 2 4 * s 4 5 + s 1 4 * s 2 4 * s 3 5 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 4 * s 2 5 + s 1 4 * s 2 4 ^ 2 + s 1 4 * s 2 3 * s 4 5 + s 1 4 * s 2 3 * s 3 5 + s 1 4 * s 2 3 * s 3 4 + s 1 4 * s 2 3 * s 2 5 + 2 * s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 3 * s 2 4 * s 4 5 + s 1 3 * s 2 4 * s 3 5 + s 1 3 * s 2 4 * s 2 5 + s 1 3 * s 2 3 * s 4 5 + s 1 3 * s 2 3 * s 3 5 + s 1 3 * s 2 3 * s 2 5 + s 1 2 * s 2 4 * s 4 5 + s 1 2 * s 2 4 * s 3 5 + s 1 2 * s 2 4 * s 2 5 + s 1 2 * s 2 3 * s 4 5 + s 1 2 * s 2 3 * s 3 5 + s 1 2 * s 2 3 * s 3 4 + s 1 2 * s 2 3 * s 2 5 + s 1 2 * s 2 3 * s 2 4 + s 1 2 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [3, 4, 2] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [3, 4, 2] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 - s 2 3 * s 2 4 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [4, 2, 3] =
      (-s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 3 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 3 4 - 3 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 4 ^ 2 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 2 4 - s 1 2 * s 1 4 * s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [4, 2, 3] =
      (s 2 4 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 2 5 * s 3 4 ^ 2 + 2 * s 2 4 ^ 3 * s 3 4 * s 3 5 + 2 * s 2 4 ^ 3 * s 2 5 * s 3 4 + s 2 4 ^ 4 * s 3 5 + s 2 4 ^ 4 * s 2 5 + s 2 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + 2 * s 2 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 3 * s 2 3 * s 2 4 ^ 3 * s 3 5 + s 2 3 * s 2 4 ^ 3 * s 3 4 + 2 * s 2 3 * s 2 4 ^ 3 * s 2 5 + s 2 3 * s 2 4 ^ 4 + 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + 3 * s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 3 4 + s 2 3 ^ 2 * s 2 4 ^ 2 * s 2 5 + 2 * s 2 3 ^ 2 * s 2 4 ^ 3 + s 2 3 ^ 3 * s 2 4 * s 3 5 + s 2 3 ^ 3 * s 2 4 ^ 2 + s 1 4 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 1 4 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 4 * s 2 4 ^ 2 * s 3 4 * s 4 5 + 4 * s 1 4 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 + 4 * s 1 4 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 1 4 * s 2 4 ^ 3 * s 4 5 + 3 * s 1 4 * s 2 4 ^ 3 * s 3 5 + 2 * s 1 4 * s 2 4 ^ 3 * s 3 4 + 3 * s 1 4 * s 2 4 ^ 3 * s 2 5 + s 1 4 * s 2 4 ^ 4 + s 1 4 * s 2 3 * s 3 4 ^ 2 * s 3 5 + s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 6 * s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 4 5 + 7 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 5 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 + 5 * s 1 4 * s 2 3 * s 2 4 ^ 2 * s 2 5 + 5 * s 1 4 * s 2 3 * s 2 4 ^ 3 + 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 * s 3 5 + s 1 4 * s 2 3 ^ 2 * s 2 4 * s 4 5 + 5 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 5 + 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 6 * s 1 4 * s 2 3 ^ 2 * s 2 4 ^ 2 + s 1 4 * s 2 3 ^ 3 * s 3 5 + 2 * s 1 4 * s 2 3 ^ 3 * s 2 4 + s 1 4 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 + 2 * s 1 4 ^ 2 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 4 ^ 2 * s 2 4 ^ 2 * s 4 5 + 3 * s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 5 + 3 * s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 + 3 * s 1 4 ^ 2 * s 2 4 ^ 2 * s 2 5 + 2 * s 1 4 ^ 2 * s 2 4 ^ 3 + s 1 4 ^ 2 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 4 ^ 2 * s 2 3 * s 3 4 * s 3 5 + s 1 4 ^ 2 * s 2 3 * s 3 4 ^ 2 + s 1 4 ^ 2 * s 2 3 * s 2 5 * s 3 4 + 3 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 4 5 + 5 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 + 4 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 2 5 + 6 * s 1 4 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 4 ^ 2 * s 2 3 ^ 2 * s 4 5 + 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 5 + 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 4 + s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 5 + 5 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 ^ 3 + s 1 4 ^ 3 * s 2 4 * s 4 5 + s 1 4 ^ 3 * s 2 4 * s 3 5 + s 1 4 ^ 3 * s 2 4 * s 3 4 + s 1 4 ^ 3 * s 2 4 * s 2 5 + s 1 4 ^ 3 * s 2 4 ^ 2 + s 1 4 ^ 3 * s 2 3 * s 4 5 + s 1 4 ^ 3 * s 2 3 * s 3 5 + s 1 4 ^ 3 * s 2 3 * s 3 4 + s 1 4 ^ 3 * s 2 3 * s 2 5 + 2 * s 1 4 ^ 3 * s 2 3 * s 2 4 + s 1 4 ^ 3 * s 2 3 ^ 2 + s 1 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 1 3 * s 2 4 ^ 3 * s 3 5 + s 1 3 * s 2 4 ^ 3 * s 2 5 + s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 3 * s 2 3 * s 2 4 ^ 2 * s 3 5 + s 1 3 * s 2 3 * s 2 4 ^ 2 * s 2 5 + s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 5 + s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + s 1 3 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 4 5 + 2 * s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 4 ^ 2 * s 2 5 + s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + 3 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 4 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 2 5 + s 1 3 * s 1 4 ^ 2 * s 2 3 * s 4 5 + s 1 3 * s 1 4 ^ 2 * s 2 3 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 5 + s 1 2 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 1 2 * s 2 4 * s 2 5 * s 3 4 ^ 2 + 3 * s 1 2 * s 2 4 ^ 2 * s 3 4 * s 3 5 + 3 * s 1 2 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 2 * s 1 2 * s 2 4 ^ 3 * s 3 5 + 2 * s 1 2 * s 2 4 ^ 3 * s 2 5 + 3 * s 1 2 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + 4 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 3 4 + 3 * s 1 2 * s 2 3 * s 2 4 ^ 2 * s 2 5 + 2 * s 1 2 * s 2 3 * s 2 4 ^ 3 + 2 * s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 5 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 3 4 + s 1 2 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 3 * s 1 2 * s 2 3 ^ 2 * s 2 4 ^ 2 + s 1 2 * s 2 3 ^ 3 * s 2 4 + s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 4 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 2 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + 2 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 4 5 + 4 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 3 4 + 4 * s 1 2 * s 1 4 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 4 * s 2 4 ^ 3 + s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + s 1 2 * s 1 4 * s 2 3 * s 3 4 ^ 2 + s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + 3 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + 6 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 3 4 + 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + 5 * s 1 2 * s 1 4 * s 2 3 * s 2 4 ^ 2 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 5 + 5 * s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 + s 1 2 * s 1 4 * s 2 3 ^ 3 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 4 * s 4 5 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 5 + s 1 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 4 * s 2 5 + s 1 2 * s 1 4 ^ 2 * s 2 4 ^ 2 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 4 5 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 5 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 4 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 2 5 + 3 * s 1 2 * s 1 4 ^ 2 * s 2 3 * s 2 4 + 2 * s 1 2 * s 1 4 ^ 2 * s 2 3 ^ 2 + s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 3 5 + s 1 2 * s 1 3 * s 2 4 ^ 2 * s 2 5 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 2 3 * s 2 4 * s 2 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 4 * s 2 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 2 5 + s 1 2 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 1 2 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 2 ^ 2 * s 2 4 ^ 2 * s 3 5 + s 1 2 ^ 2 * s 2 4 ^ 2 * s 2 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 2 ^ 2 * s 2 3 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 2 ^ 2 * s 2 3 ^ 2 * s 2 4 + s 1 2 ^ 2 * s 1 4 * s 2 4 * s 4 5 + s 1 2 ^ 2 * s 1 4 * s 2 4 * s 3 5 + s 1 2 ^ 2 * s 1 4 * s 2 4 * s 2 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 4 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 3 4 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 5 + s 1 2 ^ 2 * s 1 4 * s 2 3 * s 2 4 + s 1 2 ^ 2 * s 1 4 * s 2 3 ^ 2) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 2 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4) * (s 1 2 + s 1 4 + s 2 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,423,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_423_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 2, 3] [4, 3, 2] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,423,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_423_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 2, 3] [4, 3, 2] =
      (-s 3 4 ^ 2 * s 3 5 - s 2 5 * s 3 4 ^ 2 - 2 * s 2 4 * s 3 4 * s 3 5 - 2 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 3 5 - s 2 4 ^ 2 * s 2 5 - 2 * s 2 3 * s 3 4 * s 3 5 - 2 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 3 5 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 * s 2 4 ^ 2 - s 2 3 ^ 2 * s 3 5 - s 2 3 ^ 2 * s 2 5 - s 2 3 ^ 2 * s 2 4 - s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - 2 * s 1 4 * s 2 4 * s 3 5 - 2 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - 2 * s 1 4 * s 2 3 * s 3 5 - 2 * s 1 4 * s 2 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 5 - 3 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 2 5 * s 3 4 - s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 3 * s 3 5 - s 1 3 * s 2 3 * s 2 5 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 3 5 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 3 * s 3 5 - s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 2 3 ^ 2 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 2, 3, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [2, 3, 4] =
      (-s 3 4 - s 2 3) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 2, 3, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,234,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [2, 3, 4] =
      (s 3 4 ^ 2 * s 4 5 + s 3 4 ^ 2 * s 3 5 + s 2 5 * s 3 4 ^ 2 + s 2 4 * s 3 4 * s 4 5 + s 2 4 * s 3 4 * s 3 5 + s 2 4 * s 2 5 * s 3 4 + 2 * s 2 3 * s 3 4 * s 4 5 + 2 * s 2 3 * s 3 4 * s 3 5 + s 2 3 * s 3 4 ^ 2 + 2 * s 2 3 * s 2 5 * s 3 4 + s 2 3 * s 2 4 * s 4 5 + s 2 3 * s 2 4 * s 3 5 + s 2 3 * s 2 4 * s 2 5 + s 2 3 ^ 2 * s 4 5 + s 2 3 ^ 2 * s 3 5 + s 2 3 ^ 2 * s 3 4 + s 2 3 ^ 2 * s 2 5 + s 1 4 * s 3 4 * s 4 5 + s 1 4 * s 3 4 * s 3 5 + s 1 4 * s 3 4 ^ 2 + s 1 4 * s 2 5 * s 3 4 + s 1 4 * s 2 4 * s 3 4 + s 1 4 * s 2 3 * s 4 5 + s 1 4 * s 2 3 * s 3 5 + 2 * s 1 4 * s 2 3 * s 3 4 + s 1 4 * s 2 3 * s 2 5 + s 1 4 * s 2 3 * s 2 4 + s 1 4 * s 2 3 ^ 2 + s 1 3 * s 3 4 * s 4 5 + s 1 3 * s 3 4 * s 3 5 + s 1 3 * s 2 5 * s 3 4 + s 1 3 * s 2 3 * s 4 5 + s 1 3 * s 2 3 * s 3 5 + s 1 3 * s 2 3 * s 3 4 + s 1 3 * s 2 3 * s 2 5 + s 1 3 * s 2 3 * s 2 4 + s 1 3 * s 2 3 ^ 2 + s 1 2 * s 3 4 * s 4 5 + s 1 2 * s 3 4 * s 3 5 + s 1 2 * s 2 5 * s 3 4 + s 1 2 * s 2 3 * s 4 5 + s 1 2 * s 2 3 * s 3 5 + s 1 2 * s 2 3 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 2, 3, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [2, 4, 3] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 2, 4, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,243,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [2, 4, 3] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 3 4 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 2, 4, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [3, 2, 4] =
      (1) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 3, 2, 4]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,324,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [3, 2, 4] =
      (-s 3 4 * s 4 5 - s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 2 5 + s 2 3 * s 2 4 + s 2 3 ^ 2 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 3, 2, 4]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [3, 4, 2] =
      (2 * s 3 4 + s 2 4 + s 2 3 + s 1 4 + s 1 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 3, 4, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,342,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [3, 4, 2] =
      (-s 3 4 ^ 2 * s 4 5 - s 3 4 ^ 2 * s 3 5 - s 3 4 ^ 3 - 2 * s 2 5 * s 3 4 ^ 2 - s 2 4 * s 3 4 * s 4 5 - s 2 4 * s 3 4 * s 3 5 - 2 * s 2 4 * s 3 4 ^ 2 - 3 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 3 4 - s 2 4 ^ 2 * s 2 5 - s 2 3 * s 3 4 * s 4 5 - s 2 3 * s 3 4 * s 3 5 - 3 * s 2 3 * s 3 4 ^ 2 - 3 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 5 - 2 * s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - 3 * s 1 4 * s 3 4 ^ 2 - 3 * s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - s 1 4 * s 2 4 * s 3 5 - 4 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - s 1 4 * s 2 3 * s 3 5 - 5 * s 1 4 * s 2 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 5 - 2 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - 2 * s 1 3 * s 3 4 * s 4 5 - 2 * s 1 3 * s 3 4 * s 3 5 - 2 * s 1 3 * s 3 4 ^ 2 - 3 * s 1 3 * s 2 5 * s 3 4 - s 1 3 * s 2 4 * s 4 5 - s 1 3 * s 2 4 * s 3 5 - 3 * s 1 3 * s 2 4 * s 3 4 - 2 * s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 4 ^ 2 - s 1 3 * s 2 3 * s 4 5 - s 1 3 * s 2 3 * s 3 5 - 4 * s 1 3 * s 2 3 * s 3 4 - 2 * s 1 3 * s 2 3 * s 2 5 - 2 * s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - 2 * s 1 3 * s 1 4 * s 4 5 - 2 * s 1 3 * s 1 4 * s 3 5 - 2 * s 1 3 * s 1 4 * s 3 4 - 2 * s 1 3 * s 1 4 * s 2 5 - 2 * s 1 3 * s 1 4 * s 2 4 - 2 * s 1 3 * s 1 4 * s 2 3 - s 1 3 ^ 2 * s 4 5 - s 1 3 ^ 2 * s 3 5 - s 1 3 ^ 2 * s 3 4 - s 1 3 ^ 2 * s 2 5 - s 1 3 ^ 2 * s 2 4 - s 1 3 ^ 2 * s 2 3 - s 1 2 * s 3 4 * s 4 5 - s 1 2 * s 3 4 * s 3 5 - 2 * s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5 - s 1 2 * s 1 3 * s 4 5 - s 1 2 * s 1 3 * s 3 5 - s 1 2 * s 1 3 * s 2 5) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 3, 4, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [4, 2, 3] =
      (s 3 4 + s 2 4 + s 2 3 + s 1 4) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 4, 2, 3]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,423,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [4, 2, 3] =
      (-s 3 4 ^ 2 * s 3 5 - s 2 5 * s 3 4 ^ 2 - 2 * s 2 4 * s 3 4 * s 3 5 - 2 * s 2 4 * s 2 5 * s 3 4 - s 2 4 ^ 2 * s 3 5 - s 2 4 ^ 2 * s 2 5 - 2 * s 2 3 * s 3 4 * s 3 5 - s 2 3 * s 3 4 ^ 2 - 2 * s 2 3 * s 2 5 * s 3 4 - 2 * s 2 3 * s 2 4 * s 3 5 - s 2 3 * s 2 4 * s 3 4 - 2 * s 2 3 * s 2 4 * s 2 5 - s 2 3 ^ 2 * s 3 5 - s 2 3 ^ 2 * s 3 4 - s 2 3 ^ 2 * s 2 5 - s 1 4 * s 3 4 * s 4 5 - 2 * s 1 4 * s 3 4 * s 3 5 - s 1 4 * s 3 4 ^ 2 - 2 * s 1 4 * s 2 5 * s 3 4 - s 1 4 * s 2 4 * s 4 5 - 2 * s 1 4 * s 2 4 * s 3 5 - 2 * s 1 4 * s 2 4 * s 3 4 - 2 * s 1 4 * s 2 4 * s 2 5 - s 1 4 * s 2 4 ^ 2 - s 1 4 * s 2 3 * s 4 5 - 2 * s 1 4 * s 2 3 * s 3 5 - 3 * s 1 4 * s 2 3 * s 3 4 - 2 * s 1 4 * s 2 3 * s 2 5 - 2 * s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 4 5 - s 1 4 ^ 2 * s 3 5 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 5 - s 1 4 ^ 2 * s 2 4 - s 1 4 ^ 2 * s 2 3 - s 1 3 * s 3 4 * s 3 5 - s 1 3 * s 2 5 * s 3 4 - s 1 3 * s 2 4 * s 3 5 - s 1 3 * s 2 4 * s 2 5 - s 1 3 * s 2 3 * s 3 5 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 5 - s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 2 3 ^ 2 - s 1 3 * s 1 4 * s 4 5 - s 1 3 * s 1 4 * s 3 5 - s 1 3 * s 1 4 * s 2 5 - s 1 2 * s 3 4 * s 3 5 - s 1 2 * s 2 5 * s 3 4 - s 1 2 * s 2 4 * s 3 5 - s 1 2 * s 2 4 * s 2 5 - s 1 2 * s 2 3 * s 3 5 - s 1 2 * s 2 3 * s 2 5 - s 1 2 * s 1 4 * s 4 5 - s 1 2 * s 1 4 * s 3 5 - s 1 2 * s 1 4 * s 2 5) / ((s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 4, 2, 3]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[0]}(1,432,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z0_six_432_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z0 6 s [4, 3, 2] [4, 3, 2] =
      (-s 3 4 ^ 3 - s 2 4 * s 3 4 ^ 2 - 2 * s 2 3 * s 3 4 ^ 2 - s 2 3 * s 2 4 * s 3 4 - s 2 3 ^ 2 * s 3 4 - 2 * s 1 4 * s 3 4 ^ 2 - s 1 4 * s 2 4 * s 3 4 - 3 * s 1 4 * s 2 3 * s 3 4 - s 1 4 * s 2 3 * s 2 4 - s 1 4 * s 2 3 ^ 2 - s 1 4 ^ 2 * s 3 4 - s 1 4 ^ 2 * s 2 3 - s 1 3 * s 3 4 ^ 2 - s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 1 4 * s 3 4 - s 1 3 * s 1 4 * s 2 3) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 4, 3, 2]).1 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `Z_R^{[2]}(1,432,5,6 | 1,432,6,5)`, evaluated as the right-hand side of R71 (3.7)
after the cyclic rotation of the integrand word (`conventions.md` §3). -/
theorem Z2_six_432_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    Z2 6 s [4, 3, 2] [4, 3, 2] =
      (s 3 4 ^ 4 * s 3 5 + s 2 5 * s 3 4 ^ 4 + 2 * s 2 4 * s 3 4 ^ 3 * s 3 5 + 2 * s 2 4 * s 2 5 * s 3 4 ^ 3 + s 2 4 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 2 4 ^ 2 * s 2 5 * s 3 4 ^ 2 + 2 * s 2 3 * s 3 4 ^ 3 * s 3 5 + s 2 3 * s 3 4 ^ 4 + 3 * s 2 3 * s 2 5 * s 3 4 ^ 3 + 2 * s 2 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 2 3 * s 2 4 * s 3 4 ^ 3 + 4 * s 2 3 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 2 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + s 2 3 ^ 2 * s 3 4 ^ 2 * s 3 5 + 2 * s 2 3 ^ 2 * s 3 4 ^ 3 + 3 * s 2 3 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 2 3 ^ 2 * s 2 4 * s 3 4 ^ 2 + 2 * s 2 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 2 3 ^ 3 * s 3 4 ^ 2 + s 2 3 ^ 3 * s 2 5 * s 3 4 + s 1 4 * s 3 4 ^ 3 * s 4 5 + 3 * s 1 4 * s 3 4 ^ 3 * s 3 5 + s 1 4 * s 3 4 ^ 4 + 3 * s 1 4 * s 2 5 * s 3 4 ^ 3 + s 1 4 * s 2 4 * s 3 4 ^ 2 * s 4 5 + 4 * s 1 4 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 4 * s 2 4 * s 3 4 ^ 3 + 4 * s 1 4 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 4 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 1 4 * s 2 4 ^ 2 * s 3 4 ^ 2 + s 1 4 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 2 * s 1 4 * s 2 3 * s 3 4 ^ 2 * s 4 5 + 5 * s 1 4 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 5 * s 1 4 * s 2 3 * s 3 4 ^ 3 + 7 * s 1 4 * s 2 3 * s 2 5 * s 3 4 ^ 2 + s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 5 * s 1 4 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 6 * s 1 4 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 4 * s 2 3 * s 2 4 ^ 2 * s 3 4 + s 1 4 * s 2 3 * s 2 4 ^ 2 * s 2 5 + s 1 4 * s 2 3 ^ 2 * s 3 4 * s 4 5 + 2 * s 1 4 * s 2 3 ^ 2 * s 3 4 * s 3 5 + 6 * s 1 4 * s 2 3 ^ 2 * s 3 4 ^ 2 + 5 * s 1 4 * s 2 3 ^ 2 * s 2 5 * s 3 4 + 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 4 * s 2 3 ^ 2 * s 2 4 * s 2 5 + 2 * s 1 4 * s 2 3 ^ 3 * s 3 4 + s 1 4 * s 2 3 ^ 3 * s 2 5 + 2 * s 1 4 ^ 2 * s 3 4 ^ 2 * s 4 5 + 3 * s 1 4 ^ 2 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 4 ^ 2 * s 3 4 ^ 3 + 3 * s 1 4 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 1 4 ^ 2 * s 2 4 * s 3 4 * s 4 5 + 2 * s 1 4 ^ 2 * s 2 4 * s 3 4 * s 3 5 + 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 ^ 2 + 2 * s 1 4 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 4 ^ 2 * s 2 4 ^ 2 * s 3 4 + 3 * s 1 4 ^ 2 * s 2 3 * s 3 4 * s 4 5 + 4 * s 1 4 ^ 2 * s 2 3 * s 3 4 * s 3 5 + 6 * s 1 4 ^ 2 * s 2 3 * s 3 4 ^ 2 + 5 * s 1 4 ^ 2 * s 2 3 * s 2 5 * s 3 4 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 4 5 + s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 3 4 + 2 * s 1 4 ^ 2 * s 2 3 * s 2 4 * s 2 5 + s 1 4 ^ 2 * s 2 3 * s 2 4 ^ 2 + s 1 4 ^ 2 * s 2 3 ^ 2 * s 4 5 + s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 5 + 5 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 3 4 + 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 4 ^ 2 * s 2 3 ^ 2 * s 2 4 + s 1 4 ^ 2 * s 2 3 ^ 3 + s 1 4 ^ 3 * s 3 4 * s 4 5 + s 1 4 ^ 3 * s 3 4 * s 3 5 + s 1 4 ^ 3 * s 3 4 ^ 2 + s 1 4 ^ 3 * s 2 5 * s 3 4 + s 1 4 ^ 3 * s 2 4 * s 3 4 + s 1 4 ^ 3 * s 2 3 * s 4 5 + s 1 4 ^ 3 * s 2 3 * s 3 5 + 2 * s 1 4 ^ 3 * s 2 3 * s 3 4 + s 1 4 ^ 3 * s 2 3 * s 2 5 + s 1 4 ^ 3 * s 2 3 * s 2 4 + s 1 4 ^ 3 * s 2 3 ^ 2 + 2 * s 1 3 * s 3 4 ^ 3 * s 3 5 + 2 * s 1 3 * s 2 5 * s 3 4 ^ 3 + 3 * s 1 3 * s 2 4 * s 3 4 ^ 2 * s 3 5 + 3 * s 1 3 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 3 * s 2 4 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 2 4 ^ 2 * s 2 5 * s 3 4 + 3 * s 1 3 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 3 * s 2 3 * s 3 4 ^ 3 + 4 * s 1 3 * s 2 3 * s 2 5 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 3 * s 2 3 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 3 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 3 * s 2 3 ^ 2 * s 3 4 * s 3 5 + 3 * s 1 3 * s 2 3 ^ 2 * s 3 4 ^ 2 + 2 * s 1 3 * s 2 3 ^ 2 * s 2 5 * s 3 4 + s 1 3 * s 2 3 ^ 2 * s 2 4 * s 3 4 + s 1 3 * s 2 3 ^ 3 * s 3 4 + 2 * s 1 3 * s 1 4 * s 3 4 ^ 2 * s 4 5 + 4 * s 1 3 * s 1 4 * s 3 4 ^ 2 * s 3 5 + s 1 3 * s 1 4 * s 3 4 ^ 3 + 4 * s 1 3 * s 1 4 * s 2 5 * s 3 4 ^ 2 + s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 4 5 + 3 * s 1 3 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + 2 * s 1 3 * s 1 4 * s 2 4 * s 3 4 ^ 2 + 3 * s 1 3 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + s 1 3 * s 1 4 * s 2 4 ^ 2 * s 3 4 + 3 * s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + 5 * s 1 3 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 3 * s 3 4 ^ 2 + 6 * s 1 3 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 4 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + s 1 3 * s 1 4 * s 2 3 * s 2 4 ^ 2 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 4 5 + s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 5 + 5 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 3 4 + 2 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 5 + 2 * s 1 3 * s 1 4 * s 2 3 ^ 2 * s 2 4 + s 1 3 * s 1 4 * s 2 3 ^ 3 + 2 * s 1 3 * s 1 4 ^ 2 * s 3 4 * s 4 5 + 2 * s 1 3 * s 1 4 ^ 2 * s 3 4 * s 3 5 + s 1 3 * s 1 4 ^ 2 * s 3 4 ^ 2 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 5 * s 3 4 + s 1 3 * s 1 4 ^ 2 * s 2 4 * s 3 4 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 4 5 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 3 5 + 3 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 3 4 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 5 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 * s 2 4 + 2 * s 1 3 * s 1 4 ^ 2 * s 2 3 ^ 2 + s 1 3 ^ 2 * s 3 4 ^ 2 * s 3 5 + s 1 3 ^ 2 * s 2 5 * s 3 4 ^ 2 + s 1 3 ^ 2 * s 2 4 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 2 4 * s 2 5 * s 3 4 + s 1 3 ^ 2 * s 2 3 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 2 3 * s 3 4 ^ 2 + s 1 3 ^ 2 * s 2 3 * s 2 5 * s 3 4 + s 1 3 ^ 2 * s 2 3 * s 2 4 * s 3 4 + s 1 3 ^ 2 * s 2 3 ^ 2 * s 3 4 + s 1 3 ^ 2 * s 1 4 * s 3 4 * s 4 5 + s 1 3 ^ 2 * s 1 4 * s 3 4 * s 3 5 + s 1 3 ^ 2 * s 1 4 * s 2 5 * s 3 4 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 4 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 3 4 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 5 + s 1 3 ^ 2 * s 1 4 * s 2 3 * s 2 4 + s 1 3 ^ 2 * s 1 4 * s 2 3 ^ 2 + s 1 2 * s 3 4 ^ 3 * s 3 5 + s 1 2 * s 2 5 * s 3 4 ^ 3 + s 1 2 * s 2 4 * s 3 4 ^ 2 * s 3 5 + s 1 2 * s 2 4 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 2 3 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 2 3 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 2 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 2 3 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 3 4 ^ 2 * s 4 5 + 2 * s 1 2 * s 1 4 * s 3 4 ^ 2 * s 3 5 + 2 * s 1 2 * s 1 4 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 1 4 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 4 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 4 5 + 2 * s 1 2 * s 1 4 * s 2 3 * s 3 4 * s 3 5 + 3 * s 1 2 * s 1 4 * s 2 3 * s 2 5 * s 3 4 + s 1 2 * s 1 4 * s 2 3 * s 2 4 * s 2 5 + s 1 2 * s 1 4 * s 2 3 ^ 2 * s 2 5 + s 1 2 * s 1 4 ^ 2 * s 3 4 * s 4 5 + s 1 2 * s 1 4 ^ 2 * s 3 4 * s 3 5 + s 1 2 * s 1 4 ^ 2 * s 2 5 * s 3 4 + s 1 2 * s 1 4 ^ 2 * s 2 3 * s 4 5 + s 1 2 * s 1 4 ^ 2 * s 2 3 * s 3 5 + s 1 2 * s 1 4 ^ 2 * s 2 3 * s 2 5 + s 1 2 * s 1 3 * s 3 4 ^ 2 * s 3 5 + s 1 2 * s 1 3 * s 2 5 * s 3 4 ^ 2 + s 1 2 * s 1 3 * s 2 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 2 3 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 2 3 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 3 4 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 5 * s 3 4 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 4 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 3 5 + s 1 2 * s 1 3 * s 1 4 * s 2 3 * s 2 5) / ((s 1 3 + s 1 4 + s 3 4) * (s 2 3 + s 2 4 + s 3 4) * (s 1 4) * (s 2 3) * (s 3 4) * (s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4)) := by
  show (numer s [1, 4, 3, 2, 5] [5, 1, 4, 3, 2]).2 = _
  simp (config := { decide := true, maxSteps := 4000000 }) only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3, decomp4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    phi_single, phi_zero_of_not_perm, phi_pair,
    phi_pair_swap, sp, kdot, Prod.mk.injEq,
    phi3_234_234 s h23 h34 h234, phi3_123_123 s h12 h23 h123, phi3_234_243 s h23 h34 h234, phi3_234_324 s h23 h34 h234, phi3_123_132 s h12 h23 h123, phi3_234_342 s h23 h34 h234, phi3_234_423 s h23 h34 h234, phi3_234_432 s h23 h34 h234, phi3_243_234 s h24 h34 h234, phi3_243_243 s h24 h34 h234, phi3_124_124 s h12 h24 h124, phi3_243_324 s h24 h34 h234, phi3_243_342 s h24 h34 h234, phi3_243_423 s h24 h34 h234, phi3_124_142 s h12 h24 h124, phi3_243_432 s h24 h34 h234, phi3_324_234 s h23 h24 h234, phi3_132_123 s h13 h23 h123, phi3_324_243 s h23 h24 h234, phi3_324_324 s h23 h24 h234, phi3_132_132 s h13 h23 h123, phi3_324_342 s h23 h24 h234, phi3_324_423 s h23 h24 h234, phi3_324_432 s h23 h24 h234, phi3_342_234 s h24 h34 h234, phi3_342_243 s h24 h34 h234, phi3_342_324 s h24 h34 h234, phi3_342_342 s h24 h34 h234, phi3_134_134 s h13 h34 h134, phi3_342_423 s h24 h34 h234, phi3_342_432 s h24 h34 h234, phi3_134_143 s h13 h34 h134, phi3_423_234 s h23 h24 h234, phi3_423_243 s h23 h24 h234, phi3_142_124 s h14 h24 h124, phi3_423_324 s h23 h24 h234, phi3_423_342 s h23 h24 h234, phi3_423_423 s h23 h24 h234, phi3_142_142 s h14 h24 h124, phi3_423_432 s h23 h24 h234, phi3_432_234 s h23 h34 h234, phi3_432_243 s h23 h34 h234, phi3_432_324 s h23 h34 h234, phi3_432_342 s h23 h34 h234, phi3_143_134 s h14 h34 h134, phi3_432_423 s h23 h34 h234, phi3_432_432 s h23 h34 h234, phi3_143_143 s h14 h34 h134, phi4_1234_1234 s h12 h23 h34 h123 h234 h1234, phi4_1234_1243 s h12 h23 h34 h123 h234 h1234, phi4_1234_1324 s h12 h23 h34 h123 h234 h1234, phi4_1234_1342 s h12 h23 h34 h123 h234 h1234, phi4_1234_1423 s h12 h23 h34 h123 h234 h1234, phi4_1234_1432 s h12 h23 h34 h123 h234 h1234, phi4_1243_1234 s h12 h24 h34 h124 h234 h1234, phi4_1243_1243 s h12 h24 h34 h124 h234 h1234, phi4_1243_1324 s h12 h24 h34 h124 h234 h1234, phi4_1243_1342 s h12 h24 h34 h124 h234 h1234, phi4_1243_1423 s h12 h24 h34 h124 h234 h1234, phi4_1243_1432 s h12 h24 h34 h124 h234 h1234, phi4_1324_1234 s h13 h23 h24 h123 h234 h1234, phi4_1324_1243 s h13 h23 h24 h123 h234 h1234, phi4_1324_1324 s h13 h23 h24 h123 h234 h1234, phi4_1324_1342 s h13 h23 h24 h123 h234 h1234, phi4_1324_1423 s h13 h23 h24 h123 h234 h1234, phi4_1324_1432 s h13 h23 h24 h123 h234 h1234, phi4_1342_1234 s h13 h24 h34 h134 h234 h1234, phi4_1342_1243 s h13 h24 h34 h134 h234 h1234, phi4_1342_1324 s h13 h24 h34 h134 h234 h1234, phi4_1342_1342 s h13 h24 h34 h134 h234 h1234, phi4_1342_1423 s h13 h24 h34 h134 h234 h1234, phi4_1342_1432 s h13 h24 h34 h134 h234 h1234, phi4_1423_1234 s h14 h23 h24 h124 h234 h1234, phi4_1423_1243 s h14 h23 h24 h124 h234 h1234, phi4_1423_1324 s h14 h23 h24 h124 h234 h1234, phi4_1423_1342 s h14 h23 h24 h124 h234 h1234, phi4_1423_1423 s h14 h23 h24 h124 h234 h1234, phi4_1423_1432 s h14 h23 h24 h124 h234 h1234, phi4_1432_1234 s h14 h23 h34 h134 h234 h1234, phi4_1432_1243 s h14 h23 h34 h134 h234 h1234, phi4_1432_1324 s h14 h23 h34 h134 h234 h1234, phi4_1432_1342 s h14 h23 h34 h134 h234 h1234, phi4_1432_1423 s h14 h23 h34 h134 h234 h1234, phi4_1432_1432 s h14 h23 h34 h134 h234 h1234, h12, h13, h14, h23, h24, h34, h123, h124, h134, h234, h1234]
  norm_num
  try field_simp
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_234 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [2, 3, 4] = -s 1 2 * s 2 3 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_243 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [2, 4, 3] = -s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_324 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [3, 2, 4] = -s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_342 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [3, 4, 2] = -s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_423 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [4, 2, 3] = -s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_234_432 (s : ℕ → ℕ → K) : Smat 6 s [2, 3, 4] [4, 3, 2] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_234 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [2, 3, 4] = -s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_243 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [2, 4, 3] = -s 1 2 * s 2 4 * s 3 4 - s 1 2 * s 2 3 * s 2 4 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_324 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [3, 2, 4] = -s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_342 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [3, 4, 2] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_423 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [4, 2, 3] = -s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_243_432 (s : ℕ → ℕ → K) : Smat 6 s [2, 4, 3] [4, 3, 2] = -s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_234 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [2, 3, 4] = -s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_243 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [2, 4, 3] = -s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_324 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [3, 2, 4] = -s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 2 3 * s 2 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_342 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [3, 4, 2] = -s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_423 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [4, 2, 3] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_324_432 (s : ℕ → ℕ → K) : Smat 6 s [3, 2, 4] [4, 3, 2] = -s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_234 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [2, 3, 4] = -s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_243 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [2, 4, 3] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_324 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [3, 2, 4] = -s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_342 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [3, 4, 2] = -s 1 3 * s 2 4 * s 3 4 - s 1 3 * s 2 3 * s 3 4 - s 1 3 * s 1 4 * s 2 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_423 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [4, 2, 3] = -s 1 3 * s 1 4 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_342_432 (s : ℕ → ℕ → K) : Smat 6 s [3, 4, 2] [4, 3, 2] = -s 1 3 * s 1 4 * s 2 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_234 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [2, 3, 4] = -s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_243 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [2, 4, 3] = -s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_324 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [3, 2, 4] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_342 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [3, 4, 2] = -s 1 3 * s 1 4 * s 2 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_423 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [4, 2, 3] = -s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 3 * s 2 4 - s 1 3 * s 1 4 * s 2 4 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_423_432 (s : ℕ → ℕ → K) : Smat 6 s [4, 2, 3] [4, 3, 2] = -s 1 4 * s 2 4 * s 3 4 - s 1 3 * s 1 4 * s 2 4 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_234 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [2, 3, 4] = -s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_243 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [2, 4, 3] = -s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_324 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [3, 2, 4] = -s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_342 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [3, 4, 2] = -s 1 3 * s 1 4 * s 2 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_423 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [4, 2, 3] = -s 1 4 * s 2 4 * s 3 4 - s 1 3 * s 1 4 * s 2 4 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

/-- The KLT kernel `S_6 = − S^rec` (R71 (2.16) at `i = 1`, sign `−1`). -/
theorem Smat_six_432_432 (s : ℕ → ℕ → K) : Smat 6 s [4, 3, 2] [4, 3, 2] = -s 1 4 * s 2 4 * s 3 4 - s 1 4 * s 2 3 * s 3 4 - s 1 3 * s 1 4 * s 2 4 - s 1 3 * s 1 4 * s 2 3 - s 1 2 * s 1 4 * s 3 4 - s 1 2 * s 1 3 * s 1 4 := by
  simp +decide [Smat, Srec, SrecAux, sp]
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [2, 3, 4] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [2, 4, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [3, 2, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [3, 4, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [4, 2, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_234_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 3, 4] [4, 3, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [2, 3, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [2, 4, 3] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [3, 2, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [3, 4, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [4, 2, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_243_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [2, 4, 3] [4, 3, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [2, 3, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [2, 4, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [3, 2, 4] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [3, 4, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [4, 2, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_324_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 2, 4] [4, 3, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [2, 3, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [2, 4, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [3, 2, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [3, 4, 2] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [4, 2, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_342_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [3, 4, 2] [4, 3, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [2, 3, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [2, 4, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [3, 2, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [3, 4, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [4, 2, 3] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_423_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 2, 3] [4, 3, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,234)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [2, 3, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,243)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [2, 4, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,324)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [3, 2, 4] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,342)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [3, 4, 2] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,423)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [4, 2, 3] = 0 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,432)` of `Z^{[0]} S = I`.** -/
theorem ZS_six_432_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    ZS 6 s [4, 3, 2] [4, 3, 2] = 1 := by
  rw [ZS, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z0_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z0_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [2, 3, 4] = -s 3 4 * s 4 5 - s 2 4 * s 4 5 - s 2 3 * s 4 5 - s 2 3 * s 3 5 - s 2 3 * s 3 4 - s 1 4 * s 4 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [2, 4, 3] = s 2 4 * s 3 5 + s 1 4 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [3, 2, 4] = s 1 3 * s 2 5 + s 1 3 * s 2 4 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [3, 4, 2] = s 1 3 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [4, 2, 3] = s 1 4 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(234,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_234_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 3, 4] [4, 3, 2] = -s 1 4 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [2, 3, 4] = s 2 3 * s 4 5 + s 1 3 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [2, 4, 3] = -s 3 4 * s 3 5 - s 2 4 * s 4 5 - s 2 4 * s 3 5 - s 2 4 * s 3 4 - s 2 3 * s 3 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 3 * s 3 5 - s 1 2 * s 4 5 - s 1 2 * s 3 5 - s 1 2 * s 3 4 - s 1 2 * s 2 5 - s 1 2 * s 2 4 - s 1 2 * s 2 3 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [3, 2, 4] = s 1 3 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [3, 4, 2] = -s 1 3 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [4, 2, 3] = s 1 4 * s 2 5 + s 1 4 * s 2 3 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(243,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_243_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [2, 4, 3] [4, 3, 2] = s 1 4 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [2, 3, 4] = s 1 2 * s 3 5 + s 1 2 * s 3 4 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [2, 4, 3] = s 1 2 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [3, 2, 4] = -s 3 4 * s 4 5 - s 2 4 * s 4 5 - s 2 3 * s 4 5 - s 2 3 * s 2 5 - s 2 3 * s 2 4 - s 1 4 * s 4 5 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 4 5 - s 1 2 * s 2 5 - s 1 2 * s 2 4 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [3, 4, 2] = s 2 5 * s 3 4 + s 1 4 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [4, 2, 3] = -s 1 4 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(324,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_324_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 2, 4] [4, 3, 2] = s 1 4 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [2, 3, 4] = s 1 2 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [2, 4, 3] = -s 1 2 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [3, 2, 4] = s 2 3 * s 4 5 + s 1 2 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [3, 4, 2] = -s 3 4 * s 4 5 - s 2 5 * s 3 4 - s 2 4 * s 3 4 - s 2 4 * s 2 5 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 3 * s 4 5 - s 1 3 * s 3 5 - s 1 3 * s 3 4 - s 1 3 * s 2 5 - s 1 3 * s 2 4 - s 1 3 * s 2 3 - s 1 2 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [4, 2, 3] = s 1 4 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(342,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_342_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [3, 4, 2] [4, 3, 2] = s 1 4 * s 3 5 + s 1 4 * s 2 3 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [2, 3, 4] = s 1 2 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [2, 4, 3] = s 1 2 * s 4 5 + s 1 2 * s 3 4 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [3, 2, 4] = -s 1 3 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [3, 4, 2] = s 1 3 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [4, 2, 3] = -s 3 4 * s 3 5 - s 2 4 * s 3 5 - s 2 4 * s 2 5 - s 2 3 * s 3 5 - s 2 3 * s 2 4 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 3 5 - s 1 2 * s 3 5 - s 1 2 * s 2 5 - s 1 2 * s 2 3 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(423,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_423_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 2, 3] [4, 3, 2] = s 2 5 * s 3 4 + s 1 3 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,234)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_234 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [2, 3, 4] = -s 1 2 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_234 s, Smat_six_243_234 s, Smat_six_324_234 s, Smat_six_342_234 s, Smat_six_423_234 s, Smat_six_432_234 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,243)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_243 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [2, 4, 3] = s 1 2 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_243 s, Smat_six_243_243 s, Smat_six_324_243 s, Smat_six_342_243 s, Smat_six_423_243 s, Smat_six_432_243 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,324)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_324 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [3, 2, 4] = s 1 3 * s 4 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_324 s, Smat_six_243_324 s, Smat_six_324_324 s, Smat_six_342_324 s, Smat_six_423_324 s, Smat_six_432_324 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,342)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_342 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [3, 4, 2] = s 1 3 * s 4 5 + s 1 3 * s 2 4 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_342 s, Smat_six_243_342 s, Smat_six_324_342 s, Smat_six_342_342 s, Smat_six_423_342 s, Smat_six_432_342 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,423)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_423 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [4, 2, 3] = s 2 4 * s 3 5 + s 1 2 * s 3 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_423 s, Smat_six_243_423 s, Smat_six_324_423 s, Smat_six_342_423 s, Smat_six_423_423 s, Smat_six_432_423 s]
  try field_simp
  try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`, entry `(432,432)` of `P₂ = Z^{(2)} S`.** -/
theorem P2BG_six_432_432 (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) :
    P2BG 6 s [4, 3, 2] [4, 3, 2] = -s 3 4 * s 3 5 - s 2 5 * s 3 4 - s 2 4 * s 2 5 - s 2 3 * s 3 4 - s 2 3 * s 2 5 - s 1 4 * s 4 5 - s 1 4 * s 3 5 - s 1 4 * s 3 4 - s 1 4 * s 2 5 - s 1 4 * s 2 4 - s 1 4 * s 2 3 - s 1 3 * s 3 5 - s 1 3 * s 2 5 - s 1 3 * s 2 3 - s 1 2 * s 2 5 := by
  rw [P2BG, columns_six]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Z2_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234, Z2_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234,
    Smat_six_234_432 s, Smat_six_243_432 s, Smat_six_324_432 s, Smat_six_342_432 s, Smat_six_423_432 s, Smat_six_432_432 s]
  try field_simp
  try ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`: `Z^{[0]} S = I`** on the six basis words, in the `colSix` (lexicographic)
indexing of `YMEYM.DiskKernelRows`.  Each branch is one of the 36 entry theorems above; the
`show` step only unfolds `colSix` and the decidable `if`, both definitional. -/
theorem ZS_six (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) (i j : Fin 6) :
    ZS 6 s (colSix i) (colSix j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · show ZS 6 s [2, 3, 4] [2, 3, 4] = 1
    exact ZS_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 3, 4] [2, 4, 3] = 0
    exact ZS_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 3, 4] [3, 2, 4] = 0
    exact ZS_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 3, 4] [3, 4, 2] = 0
    exact ZS_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 3, 4] [4, 2, 3] = 0
    exact ZS_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 3, 4] [4, 3, 2] = 0
    exact ZS_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [2, 3, 4] = 0
    exact ZS_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [2, 4, 3] = 1
    exact ZS_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [3, 2, 4] = 0
    exact ZS_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [3, 4, 2] = 0
    exact ZS_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [4, 2, 3] = 0
    exact ZS_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [2, 4, 3] [4, 3, 2] = 0
    exact ZS_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [2, 3, 4] = 0
    exact ZS_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [2, 4, 3] = 0
    exact ZS_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [3, 2, 4] = 1
    exact ZS_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [3, 4, 2] = 0
    exact ZS_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [4, 2, 3] = 0
    exact ZS_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 2, 4] [4, 3, 2] = 0
    exact ZS_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [2, 3, 4] = 0
    exact ZS_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [2, 4, 3] = 0
    exact ZS_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [3, 2, 4] = 0
    exact ZS_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [3, 4, 2] = 1
    exact ZS_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [4, 2, 3] = 0
    exact ZS_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [3, 4, 2] [4, 3, 2] = 0
    exact ZS_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [2, 3, 4] = 0
    exact ZS_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [2, 4, 3] = 0
    exact ZS_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [3, 2, 4] = 0
    exact ZS_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [3, 4, 2] = 0
    exact ZS_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [4, 2, 3] = 1
    exact ZS_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 2, 3] [4, 3, 2] = 0
    exact ZS_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [2, 3, 4] = 0
    exact ZS_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [2, 4, 3] = 0
    exact ZS_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [3, 2, 4] = 0
    exact ZS_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [3, 4, 2] = 0
    exact ZS_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [4, 2, 3] = 0
    exact ZS_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234
  · show ZS 6 s [4, 3, 2] [4, 3, 2] = 1
    exact ZS_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`n = 6`: `P₂ = Z^{(2)} S` equals the published six-point period matrix `P2six`**
(transcribed in `YMEYM.DiskKernelRows` from `notebooks/full/data/published-six-P2-P4.json`),
entry by entry in the lexicographic `colSix` indexing.  This is the statement that the disk
source theorem consumes. -/
theorem P2BG_six (s : ℕ → ℕ → K) (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) (i j : Fin 6) :
    P2BG 6 s (colSix i) (colSix j) = P2six s i j := by
  fin_cases i <;> fin_cases j
  · show P2BG 6 s [2, 3, 4] [2, 3, 4] = P2six s 0 0
    rw [P2BG_six_234_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 3, 4] [2, 4, 3] = P2six s 0 1
    rw [P2BG_six_234_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 3, 4] [3, 2, 4] = P2six s 0 2
    rw [P2BG_six_234_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 3, 4] [3, 4, 2] = P2six s 0 3
    rw [P2BG_six_234_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 3, 4] [4, 2, 3] = P2six s 0 4
    rw [P2BG_six_234_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 3, 4] [4, 3, 2] = P2six s 0 5
    rw [P2BG_six_234_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [2, 3, 4] = P2six s 1 0
    rw [P2BG_six_243_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [2, 4, 3] = P2six s 1 1
    rw [P2BG_six_243_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [3, 2, 4] = P2six s 1 2
    rw [P2BG_six_243_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [3, 4, 2] = P2six s 1 3
    rw [P2BG_six_243_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [4, 2, 3] = P2six s 1 4
    rw [P2BG_six_243_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [2, 4, 3] [4, 3, 2] = P2six s 1 5
    rw [P2BG_six_243_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [2, 3, 4] = P2six s 2 0
    rw [P2BG_six_324_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [2, 4, 3] = P2six s 2 1
    rw [P2BG_six_324_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [3, 2, 4] = P2six s 2 2
    rw [P2BG_six_324_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [3, 4, 2] = P2six s 2 3
    rw [P2BG_six_324_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [4, 2, 3] = P2six s 2 4
    rw [P2BG_six_324_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 2, 4] [4, 3, 2] = P2six s 2 5
    rw [P2BG_six_324_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [2, 3, 4] = P2six s 3 0
    rw [P2BG_six_342_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [2, 4, 3] = P2six s 3 1
    rw [P2BG_six_342_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [3, 2, 4] = P2six s 3 2
    rw [P2BG_six_342_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [3, 4, 2] = P2six s 3 3
    rw [P2BG_six_342_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [4, 2, 3] = P2six s 3 4
    rw [P2BG_six_342_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [3, 4, 2] [4, 3, 2] = P2six s 3 5
    rw [P2BG_six_342_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [2, 3, 4] = P2six s 4 0
    rw [P2BG_six_423_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [2, 4, 3] = P2six s 4 1
    rw [P2BG_six_423_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [3, 2, 4] = P2six s 4 2
    rw [P2BG_six_423_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [3, 4, 2] = P2six s 4 3
    rw [P2BG_six_423_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [4, 2, 3] = P2six s 4 4
    rw [P2BG_six_423_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 2, 3] [4, 3, 2] = P2six s 4 5
    rw [P2BG_six_423_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [2, 3, 4] = P2six s 5 0
    rw [P2BG_six_432_234 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [2, 4, 3] = P2six s 5 1
    rw [P2BG_six_432_243 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [3, 2, 4] = P2six s 5 2
    rw [P2BG_six_432_324 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [3, 4, 2] = P2six s 5 3
    rw [P2BG_six_432_342 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [4, 2, 3] = P2six s 5 4
    rw [P2BG_six_432_423 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring
  · show P2BG 6 s [4, 3, 2] [4, 3, 2] = P2six s 5 5
    rw [P2BG_six_432_432 s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234]
    simp only [P2six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    try ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The same statement as `P2BG_six`, restated with the momentum-conservation chart relation
`s₁₅ = −(s₁₂+s₁₃+s₁₄+s₂₃+s₂₄+s₂₅+s₃₄+s₃₅+s₄₅)` of the task specification present as a
hypothesis.  The relation is **not used**: the Berends–Giele words never touch the label `6`
and never produce `s₁₅`, so the identity already holds on the free Mandelstam table. -/
theorem P2BG_six_chart (s : ℕ → ℕ → K)
    (_hchart : s 1 5 = -(s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 2 5 + s 3 4 + s 3 5 + s 4 5))
    (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) (i j : Fin 6) :
    P2BG 6 s (colSix i) (colSix j) = P2six s i j :=
  P2BG_six s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234 i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `ZS_six` restated with the chart relation of the task specification (again unused). -/
theorem ZS_six_chart (s : ℕ → ℕ → K)
    (_hchart : s 1 5 = -(s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 2 5 + s 3 4 + s 3 5 + s 4 5))
    (h12 : s 1 2 ≠ 0) (h13 : s 1 3 ≠ 0) (h14 : s 1 4 ≠ 0) (h23 : s 2 3 ≠ 0) (h24 : s 2 4 ≠ 0) (h34 : s 3 4 ≠ 0) (h123 : s 1 2 + s 1 3 + s 2 3 ≠ 0) (h124 : s 1 2 + s 1 4 + s 2 4 ≠ 0) (h134 : s 1 3 + s 1 4 + s 3 4 ≠ 0) (h234 : s 2 3 + s 2 4 + s 3 4 ≠ 0) (h1234 : s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4 ≠ 0) (i j : Fin 6) :
    ZS 6 s (colSix i) (colSix j) = if i = j then 1 else 0 :=
  ZS_six s h12 h13 h14 h23 h24 h34 h123 h124 h134 h234 h1234 i j

end Six

end YMEYM.DiskPeriodBG
