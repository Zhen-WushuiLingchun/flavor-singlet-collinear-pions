import YMEYM.InteriorDiagonalAlgebra258
import YMEYM.FunctionalRowInterface246
import YMEYM.RootActualBlockMoments

/-!
# 258 (task AV) — interior diagonal assembly and the dictionary to the 246 row `Prop`s

For an odd **interior** hard block (`1 ∉ T`, `3 ≤ |T|`) on its cut at the 229 endpoint:

* AV2 `actual_C_end_diag_of_P4` (+ `_min`): the terminal C diagonal of
  `actual-local-l-20260930/TERMINAL-DIAGONAL-TARGET.md`, **reduction** to
  `hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T numer` (task AU's target, helper
  `InteriorDiagonalAlgebra258`), with the frozen 246 `blockBf` as the diagonal.
* AV3 `actual_C_fact_of_P4`, `actual_P_fact_of_P4`: the full interior C/P transports including
  the diagonal (successors of `actual_C_fact_off` / `actual_P_fact_off` without `β ≠ δ`),
  **reductions** to `hP4`.
* AV4 the dictionary to the literal 234/246 objects for any odd interior block: `goodB_low`,
  row/column label data from `cwords`, `period_sum_eq_WS`, `Pv_low_eq_perLow`;
  `actual_period_row_off` (**unconditional**, `c' ≠ c`), `actual_period_row_of_P4` and
  `tDomainFactorisationFun_blockBf_of_P4` (**reductions** to `hP4`).
* AV5 `rowContractionFun_blockBf_of_P4` and `nonCyclicCutVanishing_interior_of_P4` (**reductions**
  to `hP4`) through the existing bridges 246 AF1/AF2, 241 AA3, 242 AB1, RootActualBlockMoments.

`hP4` is the only non-kinematic hypothesis; it is not proved here. Anchored blocks (`1 ∈ T`) are
not treated. Theorem 1 of the paper remains OPEN. Author-side development, not accepted. No paper
statement is proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.InteriorGluingDictionary258

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentLinear
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral InteriorDiagonalAlgebra258
open HardCutResidueFormula229 (k0 s0)
open FunctionalRowDefs246 (blockBf blockTable TDomainFactorisationFun RowContractionFun)
open DiskActualPeriodSpecialization (actualPeriod)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A. Actual cut and the frozen diagonal -/

omit [CharZero K] in
/-- The block cut at the endpoint in the pair-sum form used by the block algebra. -/
theorem cut_pairSum (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T σ : List ℕ} (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    pairSum (sp (s0 G q Q n)) σ = 0 := by
  rw [DotsCorrectionOffDiagonal.pairSum_sp, TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull
    (fun i hi => hTb i (hσ.subset hi)), (hσ.map (k0 q Q n)).sum_eq, hTcut]

omit [CharZero K] in
/-- For an interior block the frozen 246 `blockBf` is the weighted correction of `blockTable`. -/
theorem WS_blockTable_eq_blockBf (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T : List ℕ} (h1 : 1 ∉ T) (σ : List ℕ) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Cv (blockTable (s0 G q Q n) T) σ τ) = blockBf G q Q n T σ := by
  rw [FunctionalRowDefs246.blockBf_of_not_mem G q Q n h1 σ]
  rfl

/-! ### B. AV2 — the terminal diagonal (reduction to `hP4`) -/

section

variable {g : ℕ → ℕ} {κ : ℕ}

omit [CharZero K] in
/-- **AV2 (minimal hypotheses; reduction to `hP4`).** The terminal C diagonal with the frozen
`blockBf`, using only the hypotheses the proof consumes. -/
theorem actual_C_end_diag_of_P4_min (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hT3 : 3 ≤ T.length)
    (h1 : 1 ∉ T) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (P : List ℕ) (hP : κ ∉ P)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Cv (sp (s0 G q Q n)) (E g κ σ (P ++ [κ])) (E g κ τ (P ++ [κ]))) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Cv (ctab (sp (s0 G q Q n)) g κ σ) (P ++ [κ]) (P ++ [κ]) +
      blockBf G q Q n T σ := by
  have hTne : T ≠ [] := by intro e; simp [e] at hT3
  rw [C_end_diag_of_P4 _ T σ _ hTnd hTne h1 hσ GG
    (cut_pairSum G q Q n hTb hσ hsymm hKnull hTcut) P hP hP4, colTable_sp_zero,
    WS_blockTable_eq_blockBf G q Q n h1 σ]

omit [CharZero K] in
set_option linter.unusedVariables false in
/-- **AV2 (reduction to `hP4`).** The terminal C diagonal in the literal binder form of
`actual-local-l-20260930/TERMINAL-DIAGONAL-TARGET.md`, plus `hP4`. The binders `hTodd`, `hhard`,
`hPnd`, `hrownd`, `hrowb`, `hcolnd`, `hcol1` of the frozen target are kept literally and are not
used by the proof (`actual_C_end_diag_of_P4_min`). -/
theorem actual_C_end_diag_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (h1 : 1 ∉ T) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i))
        (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum
      (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (P : List ℕ) (hP : κ ∉ P) (hPnd : P.Nodup)
    (hrownd : (1 :: (P.map g ++ σ)).Nodup)
    (hrowb : ∀ i ∈ 1 :: (P.map g ++ σ), 1 ≤ i ∧ i ≤ n - 2)
    (hcolnd : (P.map g ++ T).Nodup) (hcol1 : 1 ∉ P.map g ++ T)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Cv (sp (s0 G q Q n))
        (E g κ σ (P ++ [κ])) (E g κ τ (P ++ [κ]))) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Cv (ctab (sp (s0 G q Q n)) g κ σ) (P ++ [κ]) (P ++ [κ]) +
      blockBf G q Q n T σ :=
  actual_C_end_diag_of_P4_min G q Q n T σ hTnd hTb hT3 h1 hσ hsymm hKnull hTcut GG P hP hP4

/-! ### C. AV3 — the full interior C and P transports with the diagonal (reductions to `hP4`) -/

/-- A letter of the filling lies in the expansion of every word containing the marker. -/
theorem mem_E_of_marker {σ δ : List ℕ} (hkδ : κ ∈ δ) {x : ℕ} (hx : x ∈ σ) :
    x ∈ E g κ σ δ := by
  unfold TDomainFactorisation240.BlockAlgebra.E
  exact List.mem_flatMap.mpr ⟨κ, hkδ, by simp [ex, hx]⟩

/-- **AV3, correction (reduction to `hP4`).** Successor of `actual_C_fact_off` without `β ≠ δ`:
the diagonal carries the frozen `blockBf`. (`1 ∉ T` follows from `hcol1` and `κ ∈ δ`.) -/
theorem actual_C_fact_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) (δ : List ℕ) :
    ∀ β : List ℕ, β.Nodup → κ ∈ β → δ.Nodup → κ ∈ δ →
      (1 :: E g κ σ β).Nodup →
      (∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2) →
      (E g κ T δ).Nodup → 1 ∉ E g κ T δ →
      WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
        (fun τ => Cv (sp (s0 G q Q n)) (E g κ σ β) (E g κ τ δ)) =
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
          Cv (ctab (sp (s0 G q Q n)) g κ σ) β δ +
        if β = δ then blockBf G q Q n T σ else 0 := by
  have hσne : σ ≠ [] := by
    intro h
    have hl := hσ.length_eq
    simp [h] at hl
    omega
  induction δ using List.reverseRecOn with
  | nil => intro β _ _ _ h; exact absurd h List.not_mem_nil
  | append_singleton δ d ih =>
    intro β hβ hkβ hδ hkδ hrownd hrowb hcolnd hcol1
    have h1 : 1 ∉ T := fun h => hcol1 (mem_E_of_marker hkδ h)
    cases β using List.reverseRecOn with
    | nil => exact absurd hkβ List.not_mem_nil
    | append_singleton β b _ =>
      by_cases hb : b = κ <;> by_cases hd : d = κ
      · subst b d
        by_cases hβδ : β = δ
        · subst hβδ
          rw [actual_C_end_diag_of_P4_min G q Q n T σ hTnd hTb hT3 h1 hσ hsymm hKnull hTcut
            GG β (not_mem_mid hβ).1 hP4, ite_eq_left rfl]
        · rw [DotsCorrectionOffDiagonal.actual_C_end_off G q Q n T σ hTnd hTb hT3 hσ hsymm
            hKnull hTcut GG β δ (not_mem_mid hβ).1 (not_mem_mid hδ).1 hβδ,
            ite_eq_right (fun e => hβδ (snoc_inj.mp e).1), add_zero]
      · subst b
        have hβ' := (not_mem_mid hβ).1
        have hz : WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
            (fun τ => Cv (sp (s0 G q Q n))
              (E g κ σ (β ++ [κ])) (E g κ τ (δ ++ [d]))) = 0 := by
          apply WS_zero
          intro τ _
          obtain ⟨A, a, ha⟩ : ∃ A a, σ = A ++ [a] :=
            ⟨σ.dropLast, σ.getLast hσne, (List.dropLast_append_getLast hσne).symm⟩
          have haT : a ∈ T := hσ.subset (by rw [ha]; simp)
          rw [E_snoc_k_free _ hβ', E_snoc_ne hd, ha, ← List.append_assoc, Cv_snoc,
            ite_eq_right (show a ≠ g d from fun e => GG.avoid d hd (e ▸ haT))]
        rw [hz, Cv_snoc, ite_eq_right (fun e => hd e.symm), mul_zero,
          ite_eq_right (fun e => hd (snoc_inj.mp e).2.symm), add_zero]
      · subst d
        have hδ' := (not_mem_mid hδ).1
        have hz : WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
            (fun τ => Cv (sp (s0 G q Q n))
              (E g κ σ (β ++ [b])) (E g κ τ (δ ++ [κ]))) = 0 := by
          apply WS_zero
          intro τ hτ
          have hτne : τ ≠ [] := by
            intro e
            have hl := hτ.length_eq
            simp [e] at hl
            omega
          obtain ⟨D, a, ha⟩ : ∃ D a, τ = D ++ [a] :=
            ⟨τ.dropLast, τ.getLast hτne, (List.dropLast_append_getLast hτne).symm⟩
          have haT : a ∈ T := hτ.subset (by rw [ha]; simp)
          rw [E_snoc_ne hb, E_snoc_k_free _ hδ', ha, ← List.append_assoc, Cv_snoc,
            ite_eq_right (show g b ≠ a from fun e => GG.avoid b hb (e.symm ▸ haT))]
        rw [hz, Cv_snoc, ite_eq_right hb, mul_zero,
          ite_eq_right (fun e => hb (snoc_inj.mp e).2), add_zero]
      · have hβn : β.Nodup := hβ.sublist (List.sublist_append_left _ _)
        have hδn : δ.Nodup := hδ.sublist (List.sublist_append_left _ _)
        have hkβ' : κ ∈ β := by
          rcases List.mem_append.mp hkβ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hb
        have hkδ' : κ ∈ δ := by
          rcases List.mem_append.mp hkδ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hd
        have hre : 1 :: E g κ σ (β ++ [b]) = (1 :: E g κ σ β) ++ [g b] := by
          rw [E_snoc_ne hb]
          rfl
        have hrownd' : (1 :: E g κ σ β).Nodup := by
          rw [hre] at hrownd
          exact hrownd.sublist (List.sublist_append_left _ _)
        have hrowb' : ∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2 := by
          intro i hi
          apply hrowb i
          rw [hre]
          exact List.mem_append_left _ hi
        have hcolnd' : (E g κ T δ).Nodup := by
          rw [E_snoc_ne hd] at hcolnd
          exact hcolnd.sublist (List.sublist_append_left _ _)
        have hcol1' : 1 ∉ E g κ T δ := by
          intro h
          apply hcol1
          rw [E_snoc_ne hd]
          exact List.mem_append_left _ h
        by_cases hbd : b = d
        · subst d
          have hdiag : (if β ++ [b] = δ ++ [b] then blockBf G q Q n T σ else 0) =
              if β = δ then blockBf G q Q n T σ else 0 := by
            by_cases hβδ : β = δ
            · rw [hβδ, ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right hβδ, ite_eq_right (fun e => hβδ (snoc_inj.mp e).1)]
          rw [hdiag]
          simp only [E_snoc_ne hb, Cv_snoc]
          simp only [ite_true]
          rw [WS_sub, ih β hβn hkβ' hδn hkδ' hrownd' hrowb' hcolnd' hcol1',
            ActualWeightedBoundary.actual_B_fact G q Q n T σ hTnd hTb hT3 hTodd hσ
              hsymm hKnull hhard hTcut GG β δ hβn hkβ' hδn hkδ'
              hrownd' hrowb' hcolnd' hcol1' hb]
          ring
        · have hg : g b ≠ g d := fun e => hbd (GG.inj b d hb hd e)
          rw [ite_eq_right (fun e => hbd (snoc_inj.mp e).2), add_zero]
          simp only [E_snoc_ne hb, E_snoc_ne hd, Cv_snoc]
          simp only [ite_eq_right hbd, ite_eq_right hg, mul_zero]
          simp [WS]

/-- **AV3, period (reduction to `hP4`).** Successor of `actual_P_fact_off` without `hne`:
`Σ_τ Pv(E σ β, E τ δ) numer(τ) = numer(σ) Pv(ctab)(β, δ) + [β = δ] blockBf(σ)`. -/
theorem actual_P_fact_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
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
    {e : ℕ} (he : e ≠ κ)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Pv (sp (s0 G q Q n)) (g e) (E g κ σ β) (E g κ τ δ)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Pv (ctab (sp (s0 G q Q n)) g κ σ) e β δ +
      if β = δ then blockBf G q Q n T σ else 0 := by
  unfold Pv
  rw [WS_sub, actual_C_fact_of_P4 G q Q n T σ hTnd hTb hT3 hTodd hσ hsymm hKnull
    hhard hTcut GG hP4 δ β hβ hkβ hδ hkδ hrownd hrowb hcolnd hcol1,
    ActualWeightedBoundary.actual_B_fact G q Q n T σ hTnd hTb hT3 hTodd hσ hsymm hKnull
      hhard hTcut GG β δ hβ hkβ hδ hkδ hrownd hrowb hcolnd hcol1 he]
  ring

end

/-! ### D. AV4 — the dictionary to the literal 234/246 objects -/

section

open HardCutRowReduction234 (cwords blockPerms col low lowerN perLow mem_blockPerms
  validSplit_col low_mem_columns low_injOn three_le_lowerN lowerWord_eq_cons lowHead_of_not_mem
  le_of_mem_lowerWord)
open TDomainFactorisation240 (lowG lowK)

/-- **General form of 240 `good_low`.** For an interior block the lower letter map is `GoodB`. -/
theorem goodB_low {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) : GoodB (lowG n T) (lowK n T) T := by
  have h3 := three_le_lowerN hT hTnd hTb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr : 1 ≤ 1 ∧ 1 ≤ lowerN n T - 2 := by omega
    simp only [lowG, hr, and_self, ↓reduceIte, Nat.sub_self]
    rw [lowerWord_eq_cons (by omega) hTb, lowHead_of_not_mem h1]
    rfl
  · have := TDomainFactorisation240.two_le_lowK hn4 hT hTb h1
    omega
  · intro i j hi hj hij
    rcases TDomainFactorisation240.lowG_cases hn4 hT hTnd hTb i hi with
      ⟨hmi, _, hri⟩ | ⟨hgi, hii⟩ | hgi <;>
      rcases TDomainFactorisation240.lowG_cases hn4 hT hTnd hTb j hj with
        ⟨hmj, _, hrj⟩ | ⟨hgj, hjj⟩ | hgj
    · rw [← hri, ← hrj, hij]
    · have := le_of_mem_lowerWord hmi
      omega
    · have := le_of_mem_lowerWord hmi
      omega
    · have := le_of_mem_lowerWord hmj
      omega
    · omega
    · omega
    · have := le_of_mem_lowerWord hmj
      omega
    · omega
    · omega
  · exact fun i hi hm => TDomainFactorisation240.lowG_ne_block hn4 hT hTnd hTb i hi hm rfl

/-- Letters of a basis column are hard labels `2 … n − 2`. -/
theorem mem_columns_hard {n : ℕ} {r : List ℕ} (hr : r ∈ columns n) {a : ℕ} (ha : a ∈ r) :
    2 ≤ a ∧ a ≤ n - 2 := by
  have hp := List.mem_permutations'.mp hr
  have h := hp.subset ha
  simp only [hardLabels, List.mem_range'_1] at h
  omega

/-- **Row data** of `actual_P_fact_off` derived from a contracted word `c'` and a filling
`σ ∈ blockPerms n T c'`. -/
theorem row_data {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) {c' : List ℕ × List ℕ}
    (hc' : c' ∈ cwords n T) {σ : List ℕ} (hσ : σ ∈ blockPerms n T c') :
    (low n T c').Nodup ∧ lowK n T ∈ low n T c' ∧
      (1 :: E (lowG n T) (lowK n T) σ (low n T c')).Nodup ∧
      (∀ i ∈ 1 :: E (lowG n T) (lowK n T) σ (low n T c'), 1 ≤ i ∧ i ≤ n - 2) := by
  obtain ⟨hE, hk⟩ := TDomainFactorisation240.E_low hn4 hT hTnd hTb h1 hc' σ
  have hcol' : col c' σ ∈ columns n := (validSplit_col (mem_blockPerms.mp hσ).2).1
  refine ⟨DiskActualPeriodRepresentative.column_nodup _ _
    (low_mem_columns hn4 hT hTnd hTb hc'), hk, ?_, ?_⟩
  · rw [hE]
    exact TDomainFactorisation240.row_word_nodup hcol'
  · rw [hE]
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := mem_columns_hard hcol' hi
      omega

/-- **Column data** of `actual_P_fact_off` derived from a contracted word `c`. -/
theorem col_data {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) :
    (low n T c).Nodup ∧ lowK n T ∈ low n T c ∧
      (E (lowG n T) (lowK n T) T (low n T c)).Nodup ∧
      1 ∉ E (lowG n T) (lowK n T) T (low n T c) := by
  obtain ⟨hE, hk⟩ := TDomainFactorisation240.E_low hn4 hT hTnd hTb h1 hc T
  have hT' : T ∈ blockPerms n T c := by
    rw [TDomainFactorisation240.blockPerms_interior hn4 hT hTnd hTb h1 hc]
    exact List.mem_toFinset.mpr (List.mem_permutations'.mpr (List.Perm.refl T))
  have hcol : col c T ∈ columns n := (validSplit_col (mem_blockPerms.mp hT').2).1
  refine ⟨DiskActualPeriodRepresentative.column_nodup _ _
    (low_mem_columns hn4 hT hTnd hTb hc), hk, ?_, ?_⟩
  · rw [hE]
    exact DiskActualPeriodRepresentative.column_nodup _ _ hcol
  · rw [hE]
    exact DiskActualPeriodRepresentative.row_no_anchor _ _ hcol

/-- The anchor label `e = n' − 1` of the lower period is not the marker, and `lowG e = n − 1`. -/
theorem half_label {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    lowerN n T - 1 ≠ lowK n T ∧ lowG n T (lowerN n T - 1) = n - 1 := by
  have h3 := three_le_lowerN hT hTnd hTb
  have hk2 := TDomainFactorisation240.lowK_le hn4 hT hTnd hTb
  exact ⟨by omega, TDomainFactorisation240.lowG_half hT hTnd hTb⟩

/-- **The actual block sum as a weighted period.** On an interior block, the literal 234 block sum
of the actual period over the column group `c`, at the row `col c' σ`, is the weighted 240 period
`Pv` of the expanded lower words. -/
theorem period_sum_eq_WS (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) {c' c : List ℕ × List ℕ}
    (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T) {σ : List ℕ}
    (hσ : σ ∈ blockPerms n T c') :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
        (fun τ => Pv (sp (s0 G q Q n)) (lowG n T (lowerN n T - 1))
          (E (lowG n T) (lowK n T) σ (low n T c')) (E (lowG n T) (lowK n T) τ (low n T c))) := by
  have hbp := TDomainFactorisation240.blockPerms_interior hn4 hT hTnd hTb h1 hc
  have hcol : ∀ τ, τ.Perm T → col c τ ∈ columns n := fun τ hτ =>
    (validSplit_col (mem_blockPerms.mp (by
      rw [hbp]; exact List.mem_toFinset.mpr (List.mem_permutations'.mpr hτ))).2).1
  have hcol' : col c' σ ∈ columns n := (validSplit_col (mem_blockPerms.mp hσ).2).1
  rw [hbp, List.sum_toFinset _ (TDomainFactorisation240.perms_nodup hTnd)]
  unfold WS
  congr 1
  apply List.map_congr_left
  intro τ hτ
  have hτp : τ.Perm T := List.mem_permutations'.mp hτ
  dsimp only
  rw [(half_label hn4 hT hTnd hTb).2, (TDomainFactorisation240.E_low hn4 hT hTnd hTb h1 hc' σ).1,
    (TDomainFactorisation240.E_low hn4 hT hTnd hTb h1 hc τ).1,
    TDomainFactorisation240.actualPeriod_eq_Pv n _ _ _ hcol' (hcol τ hτp)]

/-- **The lower side.** The collapsed period at the lower words is 234 `perLow`. -/
theorem Pv_low_eq_perLow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) {σ : List ℕ}
    (hσ : σ.Perm T) {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T) :
    Pv (ctab (sp (s0 G q Q n)) (lowG n T) (lowK n T) σ) (lowerN n T - 1) (low n T c')
      (low n T c) = perLow G q Q n T c' c := by
  have h3 := three_le_lowerN hT hTnd hTb
  have hl' := low_mem_columns hn4 hT hTnd hTb hc'
  have hl := low_mem_columns hn4 hT hTnd hTb hc
  have hP : ∀ a b, (1 ≤ a ∧ a ≤ lowerN n T - 1) → (1 ≤ b ∧ b ≤ lowerN n T - 1) →
      ctab (sp (s0 G q Q n)) (lowG n T) (lowK n T) σ a b =
        sp (TDomainFactorisation240.lowTable n T (s0 G q Q n)) a b := fun a b ha hb =>
    TDomainFactorisation240.ctab_eq_lowTable hn4 hT hTnd hTb (s0 G q Q n)
      (TDomainFactorisation240.s0_symm G q Q n hsymm) hσ ha hb
  rw [TDomainFactorisation240.perLow_eq G q Q hn4 hT hTnd hTb c' c,
    TDomainFactorisation240.actualPeriod_eq_Pv _ _ _ _ hl' hl]
  exact Pv_congr _ _ (fun i => 1 ≤ i ∧ i ≤ lowerN n T - 1) hP ⟨le_refl 1, by omega⟩
    ⟨by omega, le_refl _⟩ _ _ (fun a ha => TDomainFactorisation240.mem_columns_bounds hl' ha)
    (fun a ha => TDomainFactorisation240.mem_columns_bounds hl ha)

/-- **AV4, headline 1 (unconditional).** For an odd interior block on its cut and two different
contracted words `c' ≠ c`, the literal block sum of the actual period factorises through the lower
configuration: `Σ_τ per(col c' σ, col c τ) numer(τ) = numer(σ) · perLow(c', c)`. No `hP4`, no
`K1row` support restriction. -/
theorem actual_period_row_off (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T) (hne : c' ≠ c)
    {σ : List ℕ} (hσ : σ ∈ blockPerms n T c') :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) * perLow G q Q n T c' c := by
  have hT : T ≠ [] := by intro e; simp [e] at hT3
  have hσp : σ.Perm T := (mem_blockPerms.mp hσ).1
  obtain ⟨hβ, hkβ, hrownd, hrowb⟩ := row_data hn4 hT hTnd hTb h1 hc' hσ
  obtain ⟨hδ, hkδ, hcolnd, hcol1⟩ := col_data hn4 hT hTnd hTb h1 hc
  have hne' : low n T c' ≠ low n T c := fun e => hne (low_injOn hn4 hT hTnd hTb hc' hc e)
  rw [period_sum_eq_WS G q Q n hn4 hT hTnd hTb h1 hc' hc hσ,
    DotsCorrectionOffDiagonal.actual_P_fact_off G q Q n T σ hTnd hTb hT3 hTodd hσp hsymm
      hKnull hhard hTcut (goodB_low hn4 hT hTnd hTb h1) (low n T c') (low n T c) hβ hkβ hδ hkδ
      hne' hrownd hrowb hcolnd hcol1 (half_label hn4 hT hTnd hTb).1,
    Pv_low_eq_perLow G q Q n hn4 hT hTnd hTb hsymm hσp hc' hc]

/-- **AV4, the row identity on every pair of contracted words (reduction to `hP4`).** -/
theorem actual_period_row_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))))
    {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T)
    {σ : List ℕ} (hσ : σ ∈ blockPerms n T c') :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) * perLow G q Q n T c' c +
        if c' = c then blockBf G q Q n T σ else 0 := by
  have hT : T ≠ [] := by intro e; simp [e] at hT3
  have hσp : σ.Perm T := (mem_blockPerms.mp hσ).1
  obtain ⟨hβ, hkβ, hrownd, hrowb⟩ := row_data hn4 hT hTnd hTb h1 hc' hσ
  obtain ⟨hδ, hkδ, hcolnd, hcol1⟩ := col_data hn4 hT hTnd hTb h1 hc
  rw [period_sum_eq_WS G q Q n hn4 hT hTnd hTb h1 hc' hc hσ,
    actual_P_fact_of_P4 G q Q n T σ hTnd hTb hT3 hTodd hσp hsymm hKnull hhard hTcut
      (goodB_low hn4 hT hTnd hTb h1) (low n T c') (low n T c) hβ hkβ hδ hkδ hrownd hrowb
      hcolnd hcol1 (half_label hn4 hT hTnd hTb).1 hP4,
    Pv_low_eq_perLow G q Q n hn4 hT hTnd hTb hsymm hσp hc' hc]
  congr 1
  by_cases h : c' = c
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have h' : low n T c' ≠ low n T c := fun e => h (low_injOn hn4 hT hTnd hTb hc' hc e)
    rw [ite_eq_right h, ite_eq_right h']

/-- **AV4, headline 2 (reduction to `hP4`).** The functional N2(b) of 246 with the frozen
`blockBf`, on every contracted word of an odd interior block. The support premise
`K1row n s₀ (col c' σ) ≠ 0` of the `Prop` is not used. -/
theorem tDomainFactorisationFun_blockBf_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    ∀ c ∈ cwords n T, TDomainFactorisationFun G q Q n T (blockBf G q Q n T) c := by
  intro c hc
  unfold FunctionalRowDefs246.TDomainFactorisationFun
  intro c' hc' σ hσ _
  exact actual_period_row_of_P4 G q Q n hn4 T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hP4
    hc' hc hσ

/-! ### E. AV5 — the contracted row and D2 for interior non-cyclic blocks (reductions to `hP4`) -/

/-- **AV5 (reduction to `hP4`).** The contracted row `RowContractionFun` with the frozen `blockBf`
on every contracted word of an odd interior block: 246 `rowContractionFun_of_factorisation` with
N2(a) from 241 `offDomainRowZero_of_233` (general odd block) and N2(b) from AV4. -/
theorem rowContractionFun_blockBf_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    ∀ c ∈ cwords n T, RowContractionFun G q Q n T (blockBf G q Q n T) c := by
  have hT : T ≠ [] := by intro e; simp [e] at hT3
  intro c hc
  exact FunctionalRowInterface246.rowContractionFun_of_factorisation G q Q n T _ c hn4 hT hc
    (KLTRowDictionary241.offDomainRowZero_of_233 G q Q n hn4 T hTnd hTb (Nat.odd_iff.mpr hTodd)
      hT3 hsymm hKnull hhard hTcut c hc)
    (tDomainFactorisationFun_blockBf_of_P4 G q Q n hn4 T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard
      hTcut hP4 c hc)

/-- **AV5, node D2 for an odd interior non-cyclic block of any size (reduction to `hP4`).**
229's `NonCyclicCutVanishing`, in the binder form of 245 `nonCyclicCutVanishing_three` adapted to a
general block, plus `hP4`: 246 `nonCyclicCutVanishing_of_rows_fun` with N3 from 242
`hardLeadingRowZero_of_232`, the contracted row from `rowContractionFun_blockBf_of_P4` and the
functional N4 from `RootActualBlockMoments.hardCutRowZeroFun_blockBf` (one diagonal `blockBf`). -/
theorem nonCyclicCutVanishing_interior_of_P4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T)
    (hP4 : AnchorColumnIndependence (sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))) :
    HardCutResidueFormula229.NonCyclicCutVanishing G q Q n T := by
  have hT : T ≠ [] := by intro e; simp [e] at hT3
  exact FunctionalRowInterface246.nonCyclicCutVanishing_of_rows_fun G q Q n T hn4 hT
    fun c hc =>
      ⟨HardRowDictionary242.hardLeadingRowZero_of_232 G q Q n hn4 T hTnd hTb hsymm hKnull hhard
          hTcut hnc c hc,
        blockBf G q Q n T,
        rowContractionFun_blockBf_of_P4 G q Q n hn4 T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard
          hTcut hP4 c hc,
        RootActualBlockMoments.hardCutRowZeroFun_blockBf G q Q n hn4 T hTnd hTb
          (Nat.odd_iff.mpr hTodd) hT3 hsymm hKnull hhard hTcut hnc c hc⟩

/-- **AV5 on the 031 shift (reduction to `hP4`).** At a separated root `z` of the all-line shift
(230 `RootSeparated`, arbitrary shift coefficients `a`) where an interior spurious class `T`
(`1 ∉ T`) is on shell (`hardMass = 0`), 229's `NonCyclicCutVanishing` holds for the list form `T`
at `q_z = kOf (shiftSeries p a z)`, `Q_z = shiftSeries p a z none`, `n = N + 2`. Every hypothesis of
`nonCyclicCutVanishing_interior_of_P4` other than `h1` and `hP4` is derived exactly as in
`RootActualBlockMoments.hardCutRowZeroFun_blockBf_at_shift`: `hn4`, `hTb`, odd length, `3 ≤ |T|`
(242 `spurious_facts`), `hKnull` (228 `shift_hKnull`), `hhard` (230
`hardGenericExcept_of_separated`), `hTcut` (245 `hTcut_of_hardMass`), `hnc` (232
`not_cyclicBlock_of_spurious`). -/
theorem nonCyclicCutVanishing_interior_at_shift {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (z : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a z)
    (T : List ℕ) (hTnd : T.Nodup)
    (hsp : ShiftRootClassification230.SpuriousClass N T.toFinset)
    (hm : ShiftRootClassification230.hardMass G p a z T.toFinset = 0) (h1 : 1 ∉ T)
    (hP4 : AnchorColumnIndependence
      (sp (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
        (SourceShiftSoft.shiftSeries p a z none) (N + 2))) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G)
        (τ.map (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
          (SourceShiftSoft.shiftSeries p a z none) (N + 2))))) :
    HardCutResidueFormula229.NonCyclicCutVanishing G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
      (SourceShiftSoft.shiftSeries p a z none) (N + 2) T := by
  obtain ⟨hn4, hTb, hTodd, hT3⟩ := HardRowDictionary242.spurious_facts hTnd hsp
  exact nonCyclicCutVanishing_interior_of_P4 G _ _ (N + 2) hn4 T hTnd hTb hT3
    (Nat.odd_iff.mp hTodd) h1 hG (ShiftRootRegularity228.shift_hKnull G p a hnull z)
    (ShiftRootClassification230.hardGenericExcept_of_separated G p a z hsep _
      (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
    (ThreeLetterClosure245.hTcut_of_hardMass G p a z hTnd hTb hm)
    (HardRowIdentities232.not_cyclicBlock_of_spurious hNe hTnd hsp) hP4

end

end

end YMEYM.InteriorGluingDictionary258
