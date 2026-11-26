import YMEYM.TDomainFactorisation240
import YMEYM.ActualCayleyBAS156

/-!
# 246 (part 1) — frozen functional-diagonal row definitions

Successor interface of 234's constant-diagonal row `Prop`s. The 2026-09-30 audits (exact rational
witness at `n = 10`, `T = [2, 3, 4, 5, 7]`) showed that the diagonal remainder of 234
`TDomainFactorisation` depends on the block filling `σ` for blocks with at least five letters, so
the constant `b` of 234 must become a function `bf : List ℕ → K` of the filling.

This file contains definitions and their unfolding lemmas only: the block-restricted table
`blockTable`, the candidate actual diagonal function `blockBf` (240 `Cv` of the block-restricted
table contracted with the Cayley numerators of the block), its candidate BG-side description
`cayleyN2` (156 `bgCombination` with the order-two BG components), and the functional forms of the
234 row `Prop`s.
They are the common types of the 2026-09-30 wave; none of them is proved here and none may be used
as a hypothesis of a statement reported as closed. `blockBf` is a CONJECTURE-level candidate
(exact finite checks only); whether the actual period satisfies `TDomainFactorisationFun` with it
is an open obligation of the wave.

Theorem 1 remains OPEN. Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.FunctionalRowDefs246

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234
open DiskActualPeriodSpecialization (actualPeriod)

section

variable {K : Type*} [Field K]

/-- The block-restricted table: `sp s i j` when both labels lie in `T`, zero otherwise. -/
def blockTable (s : ℕ → ℕ → K) (T : List ℕ) (i j : ℕ) : K :=
  if i ∈ T ∧ j ∈ T then DiskPeriodBG.sp s i j else 0

theorem blockTable_of_mem (s : ℕ → ℕ → K) {T : List ℕ} {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) :
    blockTable s T i j = DiskPeriodBG.sp s i j := by
  simp [blockTable, hi, hj]

theorem blockTable_of_not_mem (s : ℕ → ℕ → K) {T : List ℕ} {i j : ℕ} (h : ¬ (i ∈ T ∧ j ∈ T)) :
    blockTable s T i j = 0 := by
  simp [blockTable, h]

end

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The order-two companion of 156 `bgCombination`: the coefficients `cayleyCoefficient` of the
actual Cayley numerator in the leading BG columns, contracted with the **order-two** components
of the actual BG numerators `(numer s W (a :: γ ++ [b])).2`. Candidate BG-side description of the
diagonal function (open: its relation to `blockBf`). -/
def cayleyN2 (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ)
    (W : List ℕ) : K :=
  (((ActualCayleyBAS156.middle H b a).permutations').map fun γ =>
    ActualCayleyBAS156.cayleyCoefficient B k s H b a γ *
      (DiskPeriodBG.numer s W (a :: γ ++ [b])).2).sum

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The candidate diagonal function of the block `T` at the 229 endpoint `(G, q, Q, n)`.

* `1 ∉ T` (interior block): `bf σ = Σ_{τ ∈ perms T} Cv(t_T)(σ, τ) · numer(τ)`;
* `1 ∈ T` (anchored block; the valid fillings start with `1`):
  `bf σ = Σ_{τ̂ ∈ perms (T.erase 1)} Cv(t_T)(σ.tail, τ̂) · numer(1 :: τ̂)`;

with `t_T = blockTable (s0 G q Q n) T` and `Cv` the common-suffix correction of 240. -/
def blockBf (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (T : List ℕ) (σ : List ℕ) : K :=
  if 1 ∈ T then
    ((T.erase 1).permutations'.map fun τ =>
      TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ.tail τ *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))).sum
  else
    (T.permutations'.map fun τ =>
      TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ τ *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum

omit [CharZero K] in
theorem blockBf_of_not_mem (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (h1 : 1 ∉ T) (σ : List ℕ) :
    blockBf G q Q n T σ =
      (T.permutations'.map fun τ =>
        TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ τ *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum := by
  simp [blockBf, h1]

omit [CharZero K] in
theorem blockBf_of_mem (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (h1 : 1 ∈ T) (σ : List ℕ) :
    blockBf G q Q n T σ =
      ((T.erase 1).permutations'.map fun τ =>
        TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ.tail τ *
          CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))).sum := by
  simp [blockBf, h1]

/-- **N2(b), functional form (open).** 234 `TDomainFactorisation` with the diagonal constant
replaced by a function of the row filling `σ`. -/
def TDomainFactorisationFun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K)
    (c : List ℕ × List ℕ) : Prop :=
  ∀ c' ∈ cwords n T, ∀ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) ≠ 0 →
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) * perLow G q Q n T c' c +
        if c' = c then bf σ else 0

/-- **Contracted row (open).** The `K₁`-weighted period contraction of the group `c`, i.e. the
conclusion of 234 `rowContraction_eq` with a functional diagonal. It follows from
`OffDomainRowZero` and `TDomainFactorisationFun` and is the weakest form the D2/H bridges need. -/
def RowContractionFun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K)
    (c : List ℕ × List ℕ) : Prop :=
  ((columns n).map fun r => K1row n (s0 G q Q n) r *
      ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum =
    ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
        ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
      ∑ σ ∈ blockPerms n T c, bf σ * K1row n (s0 G q Q n) (col c σ)

/-- **N4, functional form (open).** `Σ_σ (6 K₃(col c σ) · numer(σ) + bf(σ) · K₁(col c σ)) = 0`. -/
def HardCutRowZeroFun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K)
    (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c,
    (6 * K3row n (s0 G q Q n) (col c σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
      bf σ * K1row n (s0 G q Q n) (col c σ)) = 0

/-- **Cyclic N4, functional form (open).** The upper side carries the diagonal function `bf`, the
lower side one scalar `bbar` common to all contracted words. -/
def CyclicCutRowFun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (bbar : K)
    (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c,
    (2 * K3row n (s0 G q Q n) (col c σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
      bf σ / 3 * K1row n (s0 G q Q n) (col c σ)) =
    2 * CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
        K3row (lowerN n T) (sLow G q Q n T) (low n T c) +
      bbar / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c)

end

end

end YMEYM.FunctionalRowDefs246
