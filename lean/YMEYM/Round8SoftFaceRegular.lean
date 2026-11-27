import YMEYM.Round8SoftFaceCayley
import YMEYM.Round8SoftFaceEvaluation
import YMEYM.Round8Specialization

/-! The polynomial contact difference at a regular rational soft point. -/
set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM TensorGenerators275
open scoped BigOperators

local notation "R₀" => Polynomial ℚ
local notation "F₀" => FractionRing (Polynomial ℚ)
local notation "ev₀" => Polynomial.evalRingHom (0 : ℚ)

theorem softFace_regular (hCopy : CopySoftContract.{0, 0, 0}) {n i j ℓ : ℕ} (A : Base n)
    (hn : 4 ≤ n) (he : n % 2 = 0) (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hij : i ≠ j) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    (hDiff : diff n i j = algebraMap (Base n) (Func n) A)
    (s : ℕ → ℕ → ℚ) (hSym : ∀ a b, s a b = s b a) (hDiag : ∀ a, s a a = 0)
    (hRows : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) (hSoft : ∀ a, s ℓ a = 0)
    (hHard : ∀ (r : ℕ) (X : List ℕ), X <:+: (List.range' (ℓ + 1) (n - ℓ) ++ List.range' 1 (ℓ - 1)).rotate r →
      2 ≤ X.length → X.length + 3 ≤ n → (X.map fun a => (X.map fun b => s a b).sum).sum ≠ 0) :
    MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1)) A = 0 := by
  obtain ⟨G, k, kh, t0, hPath⟩ := softPathExists n ℓ s hn hℓ hℓn hSym hDiag hRows hSoft hHard
  let pre := List.range' 1 (ℓ - 1)
  let post := List.range' (ℓ + 1) (n - ℓ)
  let W := pre ++ ℓ :: post
  have hWord : W = List.range' 1 n := softWord_eq_range hℓ hℓn
  have hard_mem (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) (haℓ : a ≠ ℓ) : a ∈ pre ++ post := by
    simp only [pre, post, List.mem_append, List.mem_range'_1]
    omega
  have hPath' := hPath
  obtain ⟨hPerm, _, hG, hNull, hCons, _, _, _, _, _⟩ := hPath'
  have hDen := softPath_nonzero_channels hPath Polynomial.X_ne_zero hn
  obtain ⟨hYPath, hAPath⟩ := specialization F₀ (Axis n) G k n i j W hPerm hn hG hNull hCons (by
    intro X hX h2 h3
    have h' : X <:+: W.rotate 0 := by
      rw [List.rotate_zero]
      exact hX.trans (List.dropLast_prefix W).isInfix
    exact hDen 0 X h' h2 h3)
  let evP := Residues.pointEval n G k
  let pvar (e : Edge n) := 2 * dot G (k (e.val.1.val + 1)) (k (e.val.2.val + 1))
  let svar (e : Edge n) := s (e.val.1.val + 1) (e.val.2.val + 1)
  let evS : Base n →+* ℚ := MvPolynomial.eval svar
  have hVar (e : Edge n) : RegularAt ev₀ (pvar e) (svar e) := by
    let a := e.val.1.val + 1
    let b := e.val.2.val + 1
    have ha : a ∈ W := by
      have h := e.val.1.isLt
      rw [hWord, List.mem_range'_1]
      dsimp [a]
      omega
    have hb : b ∈ W := by
      have h := e.val.2.isLt
      rw [hWord, List.mem_range'_1]
      dsimp [b]
      omega
    have h := softPath_regular_invariant hPath a b ha hb
    have hw : (if a = ℓ ∨ b = ℓ then 0 else s a b) = s a b := by
      by_cases hae : a = ℓ
      · rw [ite_eq_left (Or.inl hae), hae, hSoft]
      · by_cases hbe : b = ℓ
        · rw [ite_eq_left (Or.inr hbe), hbe, hSym a ℓ, hSoft]
        · simp [hae, hbe]
    rw [hw] at h
    exact h
  have hCoeffs : ∀ P, RegularAt ev₀ (evP P) (evS P) := regularAt_table_polynomial pvar svar hVar
  have hYa := hCopy R₀ ℚ (Axis n) ev₀ Polynomial.X G k kh n i j ℓ pre post s t0 hn hPath
    (hard_mem i hi hin hℓi.symm) (hard_mem j hj hjn hℓj.symm) hij
  have hCayley := cayley_soft_face hn he hℓ hℓn s hSym hDiag hRows hSoft hHard
  have hAc : RegularAt ev₀ (CayleyTrees.amplitude (Matrix.toBilin' G) (W.map k)) 0 := by
    rw [← hWord] at hCayley
    exact regularAt_along_table evP evS hCoeffs hAPath hCayley
  let Y := projectedTree G k i j W
  let C := CayleyTrees.amplitude (Matrix.toBilin' G) (W.map k)
  let f := (-1 : F₀) ^ (n / 2)
  have hPhaseP : RegularAt evP ((-1 : Func n) ^ (n / 2)) f := (regularAt_one.neg).pow _
  have hPhase₀ : RegularAt ev₀ f ((-1 : ℚ) ^ (n / 2)) := (regularAt_one.neg).pow _
  have hRegDiff : RegularAt evP (diff n i j) (Y + -(f * C)) := by
    rw [diff, ← hWord, sub_eq_add_neg]
    exact hYPath.add (hPhaseP.mul hAPath).neg
  have hRegA : RegularAt evP (diff n i j) (evP A) := hDiff.symm ▸ regularAt_of_base A
  have hEq := regularAt_unique evP hRegDiff hRegA
  have hZero : RegularAt ev₀ (Y + -(f * C)) 0 := by
    simpa only [mul_zero, neg_zero, add_zero] using hYa.add (hPhase₀.mul hAc).neg
  rw [hEq] at hZero
  exact regularAt_unique ev₀ (hCoeffs A) hZero

end
end PionProjection.Contact
