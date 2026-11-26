/-
# Local KLT block inverse and the one-propagator residue pairing

Formalisation of the local matrix/residue mechanism of paper v1.14, Appendix C.1,
`lem:local-klt`, equations `eq:gd-klt-block` and `eq:klt-one-propagator`
(`paper-v1.14.tex` lines 1631–1664).

## Exact organisation
Everything is done first over an arbitrary commutative ring `S` with a distinguished
element `t` (the local parameter), with *regular* data
`N : Matrix ι ι S` (the paper's `R + tA`), `B : Matrix ι κ S`, `C : Matrix κ ι S`,
`M' : Matrix κ κ S` (the paper's `M + tD`), and two-sided regular inverses
`U` of `N` and `H` of the Schur complement `Mc := M' - t • (C * U * B)`.
The meromorphic matrix `m = [[N/t, B],[C, M']]` is encoded through its *scaled* regular
version `P := [[N, t•B],[C, M']] = diag(t,1) · m`.

* `P_mul_Pinv`, `Pinv_mul_P`: exact two-sided inverse of `P`,
  `Pinv = [[U + t·U B H C U, -t·U B H],[-H C U, H]]`.
* `Sinv := Pinv · diag(t,1) = [[t·U + t²·U B H C U, -t·U B H],[-t·H C U, H]]` — the inverse
  of `m`, exhibiting the block orders `[[t R⁻¹ + O(t²), O(t)],[O(t), O(1)]]` of
  `eq:gd-klt-block` with explicit remainders (`Sinv_eq_Pinv_mul_diag`).
* Aligned vectors `a = (aMinus/t + aReg, aLower)`, `z = (zMinus/t + zReg, zLower)` are
  encoded by the regular vectors `a' = (aMinus + t•aReg, aLower)`, `z' = (zMinus + t•zReg, t•zLower)`;
  the scaled pairing `Φ := z' ⬝ᵥ (Pinv *ᵥ a')` satisfies `t · (zᵀ m⁻¹ a) = Φ` and
  `Φ = zMinus ⬝ᵥ (U *ᵥ aMinus) + t · rem` with `rem` explicit (`scaledPairing_eq`).

## Field realisation
For any ring hom `φ : S →+* F` into a field with `φ t ≠ 0`, the genuine meromorphic matrix
`mF = [[φt⁻¹ • Nφ, Bφ],[Cφ, M'φ]]` has two-sided inverse `Sinv.map φ`
(`mF_mul_SinvF`, `SinvF_mul_mF`), and the genuine pairing of the aligned vectors equals
`(φ t)⁻¹ * φ Φ` (`pairing_eq`).

## Power-series realisation and residue
For `S = K⟦X⟧` (`K` a field) the regular inverses `U`, `H` are **derived** from invertibility
of the constant-coefficient blocks `N₀`, `M'₀` (`exists_twoSided_inv_of_constantCoeff`), the
constant term of `Φ` is `zMinus₀ ⬝ᵥ (N₀⁻¹ *ᵥ aMinus₀)` (`constantCoeff_scaledPairing`), and in
`K⸨X⸩` the coefficient of `X⁻¹` of the pairing is exactly that (`residue_pairing`):
this is `eq:klt-one-propagator`, `Res_{t=0}(zᵀ m⁻¹ a) = z₋₁ᵀ R⁻¹ a₋₁`.

## Basis covariance
`pairing_invariant`: for invertible `U`, `V`, `m' = U m Vᵀ`, `a' = U a`, `z' = V z` give
`z'ᵀ m'⁻¹ a' = zᵀ m⁻¹ a`.

## Not proved here
BCJ basis completeness, disk boundary residues, the residue rank / product bases, and the
YM state sum are not formalised; this is the linear-algebra core of the lemma only.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LaurentSeries

open Matrix

namespace YMEYM.LocalKLT

section Exact

variable {S : Type*} [CommRing S] (t : S)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (N : Matrix ι ι S) (B : Matrix ι κ S) (C : Matrix κ ι S) (M' : Matrix κ κ S)
variable (U : Matrix ι ι S) (H : Matrix κ κ S)

/-- The Schur complement of the (scaled) upper-left block: `M' - t • (C U B)`. -/
def schur : Matrix κ κ S := M' - t • (C * U * B)

/-- The scaled regular matrix `P = diag(t,1) · m = [[N, t•B],[C, M']]`. -/
def P : Matrix (ι ⊕ κ) (ι ⊕ κ) S := fromBlocks N (t • B) C M'

/-- The exact inverse of `P` built from the regular inverses `U` of `N` and `H` of the Schur
complement. -/
def Pinv : Matrix (ι ⊕ κ) (ι ⊕ κ) S :=
  fromBlocks (U + t • (U * B * H * C * U)) (-(t • (U * B * H))) (-(H * C * U)) H

/-- The inverse of the meromorphic matrix `m`, in the block form of `eq:gd-klt-block`:
`[[t•U + t²•(U B H C U), -t•(U B H)],[-t•(H C U), H]]`. -/
def Sinv : Matrix (ι ⊕ κ) (ι ⊕ κ) S :=
  fromBlocks (t • U + t ^ 2 • (U * B * H * C * U)) (-(t • (U * B * H))) (-(t • (H * C * U))) H

/-- `diag(t, 1)` in block form. -/
def diagT : Matrix (ι ⊕ κ) (ι ⊕ κ) S := fromBlocks (t • (1 : Matrix ι ι S)) 0 0 1

variable {t N B C M' U H}

section Inverse

variable (hNU : N * U = 1) (hUN : U * N = 1)
variable (hMH : schur t B C M' U * H = 1) (hHM : H * schur t B C M' U = 1)

include hNU hMH in
/-- `P * Pinv = 1`. -/
theorem P_mul_Pinv : P t N B C M' * Pinv t B C U H = 1 := by
  have hMH' : M' * H - t • (C * U * B * H) = 1 := by
    simpa [schur, Matrix.sub_mul, Matrix.smul_mul] using hMH
  rw [P, Pinv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · -- `N (U + t U B H C U) + t B (-(H C U)) = 1`
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, Matrix.smul_mul, ← Matrix.mul_assoc,
      hNU, Matrix.one_mul]
    abel
  · -- `N (-(t U B H)) + t B H = 0`
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hNU,
      Matrix.one_mul]
    abel
  · -- `C (U + t U B H C U) + M' (-(H C U)) = 0`
    have h1 : M' * (H * C * U) = C * U + t • (C * U * B * H * C * U) := by
      calc M' * (H * C * U) = (M' * H - t • (C * U * B * H) + t • (C * U * B * H)) * (C * U) := by
            simp only [sub_add_cancel, Matrix.mul_assoc]
        _ = C * U + t • (C * U * B * H * C * U) := by
            rw [hMH', Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, h1]
    simp only [← Matrix.mul_assoc]
    abel
  · -- `C (-(t U B H)) + M' H = 1`
    rw [Matrix.mul_neg, Matrix.mul_smul, ← hMH']
    simp only [← Matrix.mul_assoc, sub_eq_add_neg, add_comm]

include hUN hHM in
/-- `Pinv * P = 1`. -/
theorem Pinv_mul_P : Pinv t B C U H * P t N B C M' = 1 := by
  have hHM' : H * M' - t • (H * C * U * B) = 1 := by
    simpa [schur, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc] using hHM
  rw [P, Pinv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · -- `(U + t U B H C U) N + (-(t U B H)) C = 1`
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, hUN,
      Matrix.mul_one]
    abel
  · -- `(U + t U B H C U) (t B) + (-(t U B H)) M' = 0`
    have h1 : U * B * H * M' = U * B + t • (U * B * H * C * U * B) := by
      calc U * B * H * M' = U * B * (H * M' - t • (H * C * U * B) + t • (H * C * U * B)) := by
            simp only [sub_add_cancel, Matrix.mul_assoc]
        _ = U * B + t • (U * B * H * C * U * B) := by
            rw [hHM', Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
            simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, h1, smul_add,
      smul_smul]
    abel
  · -- `(-(H C U)) N + H C = 0`
    simp only [Matrix.neg_mul, Matrix.mul_assoc, hUN, Matrix.mul_one]
    abel
  · -- `(-(H C U)) (t B) + H M' = 1`
    rw [Matrix.neg_mul, Matrix.mul_smul, ← hHM']
    simp only [sub_eq_add_neg, add_comm]

end Inverse

/-- `Sinv = Pinv · diag(t,1)`: the inverse of `m = diag(t,1)⁻¹ · P`. -/
theorem Sinv_eq_Pinv_mul_diag : Sinv t B C U H = Pinv t B C U H * diagT t := by
  rw [Sinv, Pinv, diagT, fromBlocks_multiply]
  congr 1
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul,
      pow_two]
  · simp only [Matrix.mul_zero, zero_add, Matrix.mul_one]
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, smul_neg]
  · simp only [Matrix.mul_zero, zero_add, Matrix.mul_one]

/-! ### The aligned vectors and the scaled pairing -/

variable (t B C U H)
variable (aMinus aReg zMinus zReg : ι → S) (aLower zLower : κ → S)

/-- Regular encoding of `a = (aMinus/t + aReg, aLower)`: `a' = diag(t,1) a`. -/
def aReg' : ι ⊕ κ → S := Sum.elim (aMinus + t • aReg) aLower

/-- Regular encoding of `z = (zMinus/t + zReg, zLower)`: `z' = t • z`. -/
def zReg' : ι ⊕ κ → S := Sum.elim (zMinus + t • zReg) (t • zLower)

/-- The scaled pairing `Φ = z' ⬝ᵥ (Pinv *ᵥ a') = t · (zᵀ m⁻¹ a)`. -/
def scaledPairing : S :=
  zReg' t zMinus zReg zLower ⬝ᵥ (Pinv t B C U H *ᵥ aReg' t aMinus aReg aLower)

/-- The explicit regular remainder in `Φ = zMinus ⬝ᵥ (U *ᵥ aMinus) + t · rem`. -/
def pairingRemainder : S :=
  zReg ⬝ᵥ (U *ᵥ aMinus) + zMinus ⬝ᵥ (U *ᵥ aReg) + t * (zReg ⬝ᵥ (U *ᵥ aReg))
    + (zMinus + t • zReg) ⬝ᵥ ((U * B * H * C * U) *ᵥ (aMinus + t • aReg))
    - (zMinus + t • zReg) ⬝ᵥ ((U * B * H) *ᵥ aLower)
    - zLower ⬝ᵥ ((H * C * U) *ᵥ (aMinus + t • aReg))
    + zLower ⬝ᵥ (H *ᵥ aLower)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Scaled pairing expansion.**  `t · (zᵀ m⁻¹ a) = zMinusᵀ U aMinus + t · rem`; the leading
term only sees the pole parts and the regular inverse `U` of `N = R + tA`. -/
theorem scaledPairing_eq :
    scaledPairing t B C U H aMinus aReg zMinus zReg aLower zLower =
      zMinus ⬝ᵥ (U *ᵥ aMinus) +
        t * pairingRemainder t B C U H aMinus aReg zMinus zReg aLower zLower := by
  unfold scaledPairing pairingRemainder aReg' zReg' Pinv
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.neg_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_neg, smul_eq_mul]
  ring

end Exact

section FieldRealisation

variable {S : Type*} [CommRing S] {F : Type*} [Field F] (φ : S →+* F) (t : S)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (N : Matrix ι ι S) (B : Matrix ι κ S) (C : Matrix κ ι S) (M' : Matrix κ κ S)
variable (U : Matrix ι ι S) (H : Matrix κ κ S)

/-- The genuine meromorphic matrix `m = [[N/t, B],[C, M']]` over the field `F`. -/
def mF : Matrix (ι ⊕ κ) (ι ⊕ κ) F :=
  fromBlocks ((φ t)⁻¹ • N.map φ) (B.map φ) (C.map φ) (M'.map φ)

/-- `diag((φ t)⁻¹, 1)` over `F`. -/
def diagTinvF : Matrix (ι ⊕ κ) (ι ⊕ κ) F := fromBlocks ((φ t)⁻¹ • (1 : Matrix ι ι F)) 0 0 1

omit [Fintype ι] [Fintype κ] in
theorem diagT_map : (diagT (ι := ι) (κ := κ) t).map φ = fromBlocks (φ t • (1 : Matrix ι ι F)) 0 0 1 := by
  rw [diagT, fromBlocks_map]
  congr 1
  · ext i j; simp [Matrix.one_apply, apply_ite φ]
  · ext i j; simp
  · ext i j; simp
  · ext i j; simp [Matrix.one_apply, apply_ite φ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem P_map : (P t N B C M').map φ = fromBlocks (N.map φ) (φ t • B.map φ) (C.map φ) (M'.map φ) := by
  rw [P, fromBlocks_map]
  congr 1
  ext i j; simp

/-- `m = diag((φt)⁻¹,1) · (P.map φ)`. -/
theorem mF_eq (hτ : φ t ≠ 0) :
    mF φ t N B C M' = diagTinvF φ t (ι := ι) (κ := κ) * (P t N B C M').map φ := by
  rw [mF, diagTinvF, P_map, fromBlocks_multiply]
  congr 1
  · simp
  · simp [smul_smul, mul_inv_cancel₀ hτ]
  · simp
  · simp

theorem diagTinvF_mul_diagT_map (hτ : φ t ≠ 0) :
    diagTinvF φ t (ι := ι) (κ := κ) * (diagT t).map φ = 1 := by
  rw [diagTinvF, diagT_map, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> simp [smul_smul, mul_inv_cancel₀ hτ]

theorem diagT_map_mul_diagTinvF (hτ : φ t ≠ 0) :
    (diagT t).map φ * diagTinvF φ t (ι := ι) (κ := κ) = 1 := by
  rw [diagTinvF, diagT_map, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> simp [smul_smul, inv_mul_cancel₀ hτ]

variable {N B C M' U H}

/-- **`m · Sinv = 1` over the field.** -/
theorem mF_mul_SinvF (hτ : φ t ≠ 0) (hNU : N * U = 1) (hMH : schur t B C M' U * H = 1) :
    mF φ t N B C M' * (Sinv t B C U H).map φ = 1 := by
  rw [mF_eq φ t N B C M' hτ, Sinv_eq_Pinv_mul_diag, Matrix.map_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((P t N B C M').map φ), ← Matrix.map_mul, P_mul_Pinv hNU hMH,
    Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mul, diagTinvF_mul_diagT_map φ t hτ]

/-- **`Sinv · m = 1` over the field.** -/
theorem SinvF_mul_mF (hτ : φ t ≠ 0) (hUN : U * N = 1) (hHM : H * schur t B C M' U = 1) :
    (Sinv t B C U H).map φ * mF φ t N B C M' = 1 := by
  rw [mF_eq φ t N B C M' hτ, Sinv_eq_Pinv_mul_diag, Matrix.map_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((diagT t).map φ), diagT_map_mul_diagTinvF φ t hτ, Matrix.one_mul,
    ← Matrix.map_mul, Pinv_mul_P hUN hHM, Matrix.map_one φ (map_zero φ) (map_one φ)]

variable (aMinus aReg zMinus zReg : ι → S) (aLower zLower : κ → S)

/-- The aligned vector `a = (aMinus/t + aReg, aLower)` over `F`. -/
def aF : ι ⊕ κ → F :=
  Sum.elim (fun i => (φ t)⁻¹ * φ (aMinus i) + φ (aReg i)) (fun j => φ (aLower j))

/-- The aligned vector `z = (zMinus/t + zReg, zLower)` over `F`. -/
def zF : ι ⊕ κ → F :=
  Sum.elim (fun i => (φ t)⁻¹ * φ (zMinus i) + φ (zReg i)) (fun j => φ (zLower j))

theorem diagT_map_mulVec_aF (hτ : φ t ≠ 0) :
    (diagT t).map φ *ᵥ aF φ t aMinus aReg aLower = φ ∘ aReg' t aMinus aReg aLower := by
  rw [diagT_map, fromBlocks_mulVec]
  ext (i | j)
  · simp [aF, aReg', Matrix.smul_mulVec, Matrix.one_mulVec, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hτ]
  · simp [aF, aReg']

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem zF_eq (hτ : φ t ≠ 0) :
    zF φ t zMinus zReg zLower = (φ t)⁻¹ • (φ ∘ zReg' t zMinus zReg zLower) := by
  ext (i | j)
  · simp [zF, zReg', mul_add, ← mul_assoc, inv_mul_cancel₀ hτ]
  · simp [zF, zReg', ← mul_assoc, inv_mul_cancel₀ hτ]

/-- **The genuine pairing.**  `zᵀ m⁻¹ a = (φ t)⁻¹ · φ Φ` with `Φ` the scaled pairing. -/
theorem pairing_eq (hτ : φ t ≠ 0) :
    zF φ t zMinus zReg zLower ⬝ᵥ ((Sinv t B C U H).map φ *ᵥ aF φ t aMinus aReg aLower) =
      (φ t)⁻¹ * φ (scaledPairing t B C U H aMinus aReg zMinus zReg aLower zLower) := by
  rw [Sinv_eq_Pinv_mul_diag, Matrix.map_mul, ← Matrix.mulVec_mulVec,
    diagT_map_mulVec_aF φ t aMinus aReg aLower hτ, zF_eq φ t zMinus zReg zLower hτ, smul_dotProduct, smul_eq_mul, scaledPairing, RingHom.map_dotProduct]
  congr 2
  ext i
  simp only [Function.comp_apply]
  exact (RingHom.map_mulVec φ _ _ i).symm

end FieldRealisation

section PowerSeries

open PowerSeries

variable {K : Type*} [Field K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Constant-coefficient (t = 0) part of a matrix over `K⟦X⟧`. -/
noncomputable def const (A : Matrix ι κ K⟦X⟧) : Matrix ι κ K := A.map (constantCoeff (R := K))

/-- **Regular inverse from an invertible constant term** (the "unit constant-coefficient
criterion"): a square matrix over `K⟦X⟧` whose constant-coefficient matrix has nonzero
determinant has a two-sided inverse over `K⟦X⟧`. -/
theorem exists_twoSided_inv_of_constantCoeff (A : Matrix ι ι K⟦X⟧) (hA : (const A).det ≠ 0) :
    ∃ U : Matrix ι ι K⟦X⟧, A * U = 1 ∧ U * A = 1 := by
  have hdet : IsUnit A.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : constantCoeff A.det = (const A).det := by
      rw [const, RingHom.map_det]; rfl
    rw [this]
    exact isUnit_iff_ne_zero.mpr hA
  exact ⟨A⁻¹, Matrix.mul_nonsing_inv A hdet, Matrix.nonsing_inv_mul A hdet⟩

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem const_schur (B : Matrix ι κ K⟦X⟧) (C : Matrix κ ι K⟦X⟧) (M' : Matrix κ κ K⟦X⟧)
    (U : Matrix ι ι K⟦X⟧) : const (schur (X : K⟦X⟧) B C M' U) = const M' := by
  ext i j
  simp [const, schur, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
    constantCoeff_X]

/-- Both regular inverses needed for the block inverse exist as soon as the constant
terms `N₀ = R` and `M'₀ = M` are invertible. -/
theorem exists_regular_inverses (N : Matrix ι ι K⟦X⟧) (B : Matrix ι κ K⟦X⟧) (C : Matrix κ ι K⟦X⟧)
    (M' : Matrix κ κ K⟦X⟧) (hN : (const N).det ≠ 0) (hM : (const M').det ≠ 0) :
    ∃ U : Matrix ι ι K⟦X⟧, ∃ H : Matrix κ κ K⟦X⟧,
      N * U = 1 ∧ U * N = 1 ∧ schur (X : K⟦X⟧) B C M' U * H = 1 ∧ H * schur (X : K⟦X⟧) B C M' U = 1 := by
  obtain ⟨U, hNU, hUN⟩ := exists_twoSided_inv_of_constantCoeff N hN
  obtain ⟨H, hMH, hHM⟩ := exists_twoSided_inv_of_constantCoeff (schur (X : K⟦X⟧) B C M' U)
    (by rw [const_schur]; exact hM)
  exact ⟨U, H, hNU, hUN, hMH, hHM⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem const_mul (A : Matrix ι κ K⟦X⟧) (A' : Matrix κ ι K⟦X⟧) :
    const (A * A') = const A * const A' := by
  simp [const, Matrix.map_mul]

omit [Fintype ι] in
theorem const_one : const (1 : Matrix ι ι K⟦X⟧) = 1 := by
  rw [const, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The constant term of the regular inverse `U` of `N` is the inverse of `N₀`. -/
theorem const_inv {N U : Matrix ι ι K⟦X⟧} (hNU : N * U = 1) : const U = (const N)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← const_mul, hNU, const_one])).symm

variable (B : Matrix ι κ K⟦X⟧) (C : Matrix κ ι K⟦X⟧) (U : Matrix ι ι K⟦X⟧) (H : Matrix κ κ K⟦X⟧)
variable (aMinus aReg zMinus zReg : ι → K⟦X⟧) (aLower zLower : κ → K⟦X⟧)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Constant term of the scaled pairing** = `zMinus₀ ⬝ᵥ (U₀ *ᵥ aMinus₀)`. -/
theorem constantCoeff_scaledPairing :
    constantCoeff (scaledPairing (X : K⟦X⟧) B C U H aMinus aReg zMinus zReg aLower zLower) =
      (constantCoeff ∘ zMinus) ⬝ᵥ (const U *ᵥ (constantCoeff ∘ aMinus)) := by
  rw [scaledPairing_eq, map_add, map_mul, constantCoeff_X, zero_mul, add_zero,
    RingHom.map_dotProduct]
  congr 1
  ext i
  simp only [Function.comp_apply]
  exact RingHom.map_mulVec _ _ _ i

omit [DecidableEq κ] in
/-- **`eq:klt-one-propagator`.**  With `U` the regular inverse of `N` (constant term `R = N₀`),
the constant term of `t · (zᵀ m⁻¹ a)` is `z₋₁(0)ᵀ R⁻¹ a₋₁(0)`. -/
theorem constantCoeff_scaledPairing_eq_inv {N : Matrix ι ι K⟦X⟧} (hNU : N * U = 1) :
    constantCoeff (scaledPairing (X : K⟦X⟧) B C U H aMinus aReg zMinus zReg aLower zLower) =
      (constantCoeff ∘ zMinus) ⬝ᵥ ((const N)⁻¹ *ᵥ (constantCoeff ∘ aMinus)) := by
  rw [constantCoeff_scaledPairing, const_inv hNU]

/-! ### Residue in Laurent series -/

/-- The coefficient of `X⁻¹` in `X⁻¹ · f` (for `f` a power series) is the constant term of `f`. -/
theorem coeff_neg_one_inv_X_mul (f : K⟦X⟧) :
    (((X : K⟦X⟧) : LaurentSeries K)⁻¹ * (f : LaurentSeries K)).coeff (-1) = constantCoeff f := by
  rw [PowerSeries.coe_X, HahnSeries.inv_single, inv_one, HahnSeries.coeff_single_mul, one_mul,
    sub_self, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact_mod_cast HahnSeries.ofPowerSeries_apply_coeff f 0

/-- **Residue of the local pairing** (`eq:klt-one-propagator`).  In `K⸨X⸩`, the coefficient of
`X⁻¹` of `zᵀ m⁻¹ a` is `z₋₁(0)ᵀ R⁻¹ a₋₁(0)` with `R = N₀`. -/
theorem residue_pairing {N : Matrix ι ι K⟦X⟧} (hNU : N * U = 1) :
    (zF (HahnSeries.ofPowerSeries ℤ K) X zMinus zReg zLower ⬝ᵥ
        ((Sinv (X : K⟦X⟧) B C U H).map (HahnSeries.ofPowerSeries ℤ K) *ᵥ
          aF (HahnSeries.ofPowerSeries ℤ K) X aMinus aReg aLower)).coeff (-1) =
      (constantCoeff ∘ zMinus) ⬝ᵥ ((const N)⁻¹ *ᵥ (constantCoeff ∘ aMinus)) := by
  have hτ : HahnSeries.ofPowerSeries ℤ K (X : K⟦X⟧) ≠ 0 := by
    rw [← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact HahnSeries.ofPowerSeries_injective.ne PowerSeries.X_ne_zero
  rw [pairing_eq _ _ _ _ _ _ _ _ hτ, ← constantCoeff_scaledPairing_eq_inv B C U H aMinus aReg zMinus zReg
    aLower zLower hNU]
  exact coeff_neg_one_inv_X_mul _

end PowerSeries

section Covariance

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Basis covariance of the pairing.**  For invertible `U`, `V`, the transformed data
`m' = U m Vᵀ`, `a' = U a`, `z' = V z` have the same pairing: `z'ᵀ m'⁻¹ a' = zᵀ m⁻¹ a`. -/
theorem pairing_invariant (m U V : Matrix n n F) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (a z : n → F) :
    (V *ᵥ z) ⬝ᵥ ((U * m * Vᵀ)⁻¹ *ᵥ (U *ᵥ a)) = z ⬝ᵥ (m⁻¹ *ᵥ a) := by
  have hVt : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul U hU, Matrix.mul_one, dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Vᵀ hVt, Matrix.one_mul,
    ← dotProduct_mulVec]

end Covariance

end YMEYM.LocalKLT
