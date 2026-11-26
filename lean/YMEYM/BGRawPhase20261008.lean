import YMEYM.BGCommonPairDictionary20261008
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The finite directed-edge sign, its exact cut product and the signed BG
reference. These are algebraic conventions, never an assumed integral/BG
identity or an unproved SL(2,R) quotient-measure theorem. -/
noncomputable section
namespace YMEYM.BGRawPhase20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.DiskPeriodBG YMEYM.DiskKernelRows

/-- There are m+1 directed finite edges, so reversing each edge gives this phase. -/
def rawPhase (m : ℕ) : ℂ := (-1)^(m+1)

def forwardArrayPT {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (z : CommonPoint m → ℝ) : ℂ :=
  ∏ e : Fin (m+1), ((z (Q e.succ) - z (Q e.castSucc) : ℝ) : ℂ)⁻¹

theorem reversed_edge (x y : ℝ) : ((x-y : ℝ) : ℂ)⁻¹ = -((y-x : ℝ) : ℂ)⁻¹ := by
  rw [← neg_sub y x, Complex.ofReal_neg, inv_neg]

/-- Literal product of the ORIGINAL directed PT edges, independent of order. -/
theorem arrayOpenPT_phase {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (z : CommonPoint m → ℝ) :
    arrayOpenPT Q z = rawPhase m * forwardArrayPT Q z := by
  unfold arrayOpenPT forwardArrayPT
  calc
    _ = ∏ e : Fin (m+1), -((z (Q e.succ) - z (Q e.castSucc) : ℝ) : ℂ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro e _
      exact reversed_edge _ _
    _ = _ := by rw [Finset.prod_neg]; simp [rawPhase]

/-- For physical multiplicity n=m+3, this edge-count phase is exactly (-1)^n. -/
theorem rawPhase_multiplicity (m : ℕ) : rawPhase m = (-1 : ℂ)^(m+3) := by
  rw [show m+3=(m+1)+2 by omega, pow_add]
  norm_num [rawPhase]

theorem rawPhase_square (m : ℕ) : rawPhase m * rawPhase m = 1 := by
  rw [rawPhase, ← mul_pow]
  norm_num

theorem rawPhase_ne_zero (m : ℕ) : rawPhase m ≠ 0 := by
  intro h
  have hs := rawPhase_square m
  rw [h, zero_mul] at hs
  exact zero_ne_one hs

/-- Exact dimensional alignment: parent m=e+h-1, lower e-1 and h-1.
The phases therefore multiply with no free cut sign parameter. -/
theorem rawPhase_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    rawPhase (e+h-1) = rawPhase (e-1) * rawPhase (h-1) := by
  unfold rawPhase
  rw [← pow_add]
  congr 1
  omega

/-- The finite first word keeps the literal domain inorder and the second
word records the actual Hamilton permutation, shifted from positions to labels. -/
def integrandWord {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : List ℕ :=
  List.ofFn (fun a => finiteLabel (Q a))

def rawBGPair {m : ℕ} (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) : ℂ × ℂ :=
  (rawPhase m * (numer (bgTable q) (domainWord m) (integrandWord Q)).1,
   rawPhase m * (numer (bgTable q) (domainWord m) (integrandWord Q)).2)

/-- This coefficient keeps the actual zeta normalization of the BG truncation.
Weight one is zero by the literal two-component reference definition. -/
def rawBGCoefficient {m : ℕ} (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) : Fin 3 → ℂ :=
  fun w => if w.val=0 then (rawBGPair q Q).1 else
    if w.val=1 then 0 else riemannZeta 2 * (rawBGPair q Q).2

theorem rawBGCoefficient_zero {m : ℕ} (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) :
    rawBGCoefficient q Q 0 = rawPhase m * (numer (bgTable q) (domainWord m) (integrandWord Q)).1 := rfl

theorem rawBGCoefficient_one {m : ℕ} (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) :
    rawBGCoefficient q Q 1 = 0 := rfl

theorem rawBGCoefficient_two {m : ℕ} (q : CommonParameter m) (Q : Equiv.Perm (CommonPoint m)) :
    rawBGCoefficient q Q 2 = riemannZeta 2 * rawPhase m *
      (numer (bgTable q) (domainWord m) (integrandWord Q)).2 := by
  change riemannZeta 2 * (rawPhase m * (numer (bgTable q) (domainWord m) (integrandWord Q)).2) = _
  ring

/-- The dual kernel gets the same phase, preserving the reference contraction. -/
def rawBasisKernel {m : ℕ} (q : CommonParameter m) (γ δ : List ℕ) : ℂ :=
  rawPhase m * Smat (m+3) (bgTable q) γ δ

theorem raw_reference_KLT {m : ℕ} (q : CommonParameter m) (β δ : List ℕ) :
    ((columns (m+3)).map fun γ =>
      (rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable q) β γ) *
        rawBasisKernel q γ δ).sum =
      riemannZeta 2 * P2BG (m+3) (bgTable q) β δ := by
  rw [P2BG, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro γ _
  unfold rawBasisKernel
  calc
    _ = (rawPhase m * rawPhase m) *
        (riemannZeta 2 * (Z2 (m+3) (bgTable q) β γ * Smat (m+3) (bgTable q) γ δ)) := by ring
    _ = _ := by rw [rawPhase_square]; ring

/-- The raw three-point same-order seed follows from the actual recursive
pair numerator and the one finite edge, rather than a numerical fit. -/
theorem raw_BG_three_same (q : CommonParameter 0) :
    rawBGPair q (Equiv.refl _) = (-1,0) := by
  have hn : numer (bgTable q) [1,2] [1,2] = (1,0) := by
    simp (config := { decide := true }) [numer, numerAux, quadPart, cubPart, quartPart,
      decomp2, decomp3, decomp4, phi_single]
  have hw : integrandWord (Equiv.refl (CommonPoint 0)) = [1,2] := by decide
  have hd : domainWord 0 = [1,2] := by decide
  rw [rawBGPair, hw, hd, hn]
  norm_num [rawPhase]

end YMEYM.BGRawPhase20261008
