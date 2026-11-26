import YMEYM.DotsWeightedBoundary
import YMEYM.ActualCayleyPrimitive153

/-! Actual Cayley-weighted, denominator-free whole-block L/B transport.
All local straddle leaves and all primitive support conditions are derived
from the actual hard on-shell domain. No local-zero or gluing hypothesis
appears in the headline boundary theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.ActualWeightedBoundary

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentLinear DiskShufflePrimitive
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral
open DotsWeightedLTransport DotsWeightedBoundary
open HardCutResidueFormula229 (k0 s0)

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem WS_masked_eq (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ) (F : List ℕ → K) :
    WS T (ActualCayleyPrimitive153.maskedNumer B k T) F =
      WS T (fun τ => CayleyTrees.numer B (τ.map k)) F := by
  unfold WS
  congr 1
  apply List.map_congr_left
  intro τ hτ
  rw [ActualCayleyPrimitive153.maskedNumer_on_support B k T τ
    (List.mem_permutations'.mp hτ)]

variable [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem masked_primitive_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    Primitive (ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n) T) := by
  have hreg := BlockDiagonalDictionary252.properRegular_of_hard G q Q n hTnd hTb
    hsymm hKnull hhard
  have hp := BlockDiagonalDictionary252.odd_props_of_regular G q Q n hsymm hKnull hTb hreg
  apply ActualCayleyPrimitive153.maskedNumer_primitive _ _ hsymm T hTnd hT3 hTodd
    (BlockDiagonalDictionary252.null_k0_T G q Q n hTb hKnull)
  · exact hTcut
  · intro U hU h3 hlt ho
    obtain ⟨W, hperm, hsub⟩ := hU
    exact hp (U.map (k0 q Q n)) ⟨W.map (k0 q Q n), hperm.map _, hsub.map _⟩
      (by simpa using h3) (by simpa using hlt)
      (by simpa using ho)

variable {g : ℕ → ℕ} {κ : ℕ}

/-- Whole-block L factorisation for actual unmasked numerators, arbitrary
odd block and literal 240 table. The support mask is eliminated in the type. -/
theorem actual_L_fact (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (D U W : List ℕ)
    (hD : D.Nodup) (hkD : κ ∈ D) (hUW : (U ++ W).Nodup) (hkUW : κ ∈ U ++ W) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => linearRec (sp (s0 G q Q n)) (E g κ σ U) (E g κ σ W) (E g κ τ D)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        linearRec (ctab (sp (s0 G q Q n)) g κ σ) U W D := by
  have hTne : T ≠ [] := by intro e; simp [e] at hT3
  rw [← WS_masked_eq]
  rw [L_fact _ T σ _ hTnd hTne hσ
    (masked_primitive_of_hard G q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut)
    GG D U W hD hkD hUW hkUW,
    ActualCayleyPrimitive153.maskedNumer_on_support _ _ T σ hσ]

/-- Actual boundary factorisation. The only additional row/column domain
is literal label legality and no repetitions. HardGenericExcept supplies
all proper masses, including the even masses used by the 079 bridge. -/
theorem actual_B_fact (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (β δ : List ℕ)
    (hβ : β.Nodup) (hkβ : κ ∈ β) (hδ : δ.Nodup) (hkδ : κ ∈ δ)
    (hrownd : (1 :: E g κ σ β).Nodup)
    (hrowb : ∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2)
    (hcolnd : (E g κ T δ).Nodup) (hcol1 : 1 ∉ E g κ T δ)
    {e : ℕ} (he : e ≠ κ) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Bv (sp (s0 G q Q n)) (g e) (E g κ σ β) (E g κ τ δ)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Bv (ctab (sp (s0 G q Q n)) g κ σ) e β δ := by
  have hTne : T ≠ [] := by intro e; simp [e] at hT3
  let f := ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n) T
  have hf : Primitive f := masked_primitive_of_hard G q Q n T hTnd hTb hT3 hTodd
    hsymm hKnull hhard hTcut
  have hlocal : ∀ P S A B : List ℕ, P ++ κ :: S = β → A ++ B = σ → A ≠ [] → B ≠ [] →
      WS T f (fun τ => linearRec (sp (s0 G q Q n))
        (P.map g ++ A) (B ++ S.map g) (E g κ τ δ)) = 0 := by
    intro P S A B hPS hAB hA hB
    have hPSnd : (P ++ κ :: S).Nodup := by rw [hPS]; exact hβ
    obtain ⟨hP, hS⟩ := not_mem_mid hPSnd
    have he : P.map g ++ A ++ B ++ S.map g = E g κ σ β := by
      rw [← hPS, E_mid σ hP hS, ← hAB]
      simp only [List.append_assoc]
    obtain ⟨L, R, hLR⟩ := List.append_of_mem hkδ
    have hLRnd : (L ++ κ :: R).Nodup := by rw [← hLR]; exact hδ
    obtain ⟨hL, hR⟩ := not_mem_mid hLRnd
    have hc : L.map g ++ T ++ R.map g = E g κ T δ := by
      rw [hLR, E_mid T hL hR]
      simp only [List.append_assoc]
    change WS T (ActualCayleyPrimitive153.maskedNumer _ _ T) _ = 0
    rw [WS_masked_eq]
    have hz := ActualLocalLStraddle.straddle_L_context G q Q n T A B
      (P.map g) (S.map g) (L.map g) (R.map g) hTnd hTb hT3 hTodd hsymm hKnull
      hhard hTcut hA hB (hAB ▸ hσ)
      (by rw [he]; exact hrownd) (by rw [he]; exact hrowb)
      (by rw [hc]; exact hcolnd) (by rw [hc]; exact hcol1)
    simpa only [WS, hLR, E_mid _ hL hR, List.append_assoc] using hz
  rw [← WS_masked_eq]
  rw [B_fact_of_local _ T σ _ hTnd hTne hσ hf GG β δ hβ hkβ hδ hkδ hlocal he]
  exact congrArg (fun c => c * Bv (ctab (sp (s0 G q Q n)) g κ σ) e β δ)
    (ActualCayleyPrimitive153.maskedNumer_on_support _ _ T σ hσ)

end

end YMEYM.ActualWeightedBoundary
