import YMEYM.AnchoredBlockAlgebra259
import YMEYM.KLTRowDictionary241
import YMEYM.FunctionalRowInterface246
import YMEYM.RootActualBlockMoments
import YMEYM.CyclicAnchoredDefect
import YMEYM.LowerOrdinaryZero250

/-!
# 259 — gluing of the actual period on an odd anchored hard block (`1 ∈ T`)

For an odd hard block `T` containing the anchor `1`, on its cut, and from the raw kinematic
hypotheses only (duplicate-free hard labels, `3 ≤ |T|` odd, symmetric metric, null hard legs,
223 `HardGenericExcept` at `T`, the endpoint cut `B₀(K_T, K_T) = 0`; for the AW5 cyclic
consequences also even `n`, momentum conservation and, for node H, a null parent):

* `anchored_linearRec_block_zero`, `anchored_local_straddle` (AW2): the actual anchored local
  straddle zero `Σ_{π ∈ perms (T.erase 1)} linearRec (sp s₀) P S π · numer(1 :: π) = 0` for every
  split `P ++ S` of a filling of `T.erase 1` with `S ≠ []` (`P = []` allowed). Route: 079
  `pairKLT_eq_linearRec` (the two currents `1 :: P` and `S` each miss a block label, so their
  `Regular` follows from `HardGenericExcept`), a common enumeration of the column orderings, a sum
  swap, and 233 `srecAux_anchored_block_sum_eq_zero`, whose side condition holds on every term;
* `actual_anch_B_fact`, `actual_anch_C_fact`, `actual_anch_P_fact` (AW3): the weighted anchored
  boundary/correction/period transports at `t = sp s₀` with the frozen 246 `blockBf` on the
  diagonal;
* `anchored_row_fun`, `tDomainFactorisationFun_anchored`, `rowContractionFun_anchored` (AW4): the
  246 `TDomainFactorisationFun` and `RowContractionFun` with the frozen `blockBf`, on every
  contracted word of the block (anchored non-cyclic and wrapping cyclic blocks alike);
* `nonCyclicCutVanishing_anchored`, `actual_cyclic_rows_anchored_full`,
  `cyclicCutResidueIdentity_anchored_start_zero` (AW5): consequences through the frozen bridges —
  229 `NonCyclicCutVanishing` for anchored non-cyclic odd blocks (246 D2 bridge with 242 N3 and
  `RootActualBlockMoments` N4; there every anchored T-domain row has `K₁ = K₃ = 0`, 242
  `anchored_rows_zero`), the full functional H row body for every anchored cyclic segment (the
  contracted row left open in `CyclicAnchoredDefect.actual_cyclic_rows_anchored`), and 229
  `CyclicCutResidueIdentity` for the anchored cyclic segments starting at the anchor
  (`c₀.1 = 0`, even `n`; lower ordinary zero from 250, lower cyclic invariance automatic).

Theorem 1 of the paper remains OPEN. Author-side development, not accepted. No paper statement is
proved.
-/

set_option autoImplicit false

namespace YMEYM.AnchoredTailGluing259

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentRecursion DiskTwoCurrentLinear
open DiskLeadingInsertion TDomainFactorisation240 HardCutRowReduction234
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral AnchoredBlockAlgebra259
open HardCutResidueFormula229 (k0 s0)
open DiskActualPeriodSpecialization (actualPeriod)

/-! ### A. AW2: the anchored local straddle zero -/

section

variable {K : Type*} [Field K]

/-- The two-current coefficient against an anchored column `τ ++ R` as a finite KLT sum over the
orderings of the common word `Th ++ R` (`τ` a permutation of `Th`). -/
theorem pairKLT_common_anch (s : ℕ → ℕ → K) (U W Th R τ : List ℕ) (hτ : τ.Perm Th) :
    pairKLT s (1 :: U) W (τ ++ R) =
      ((Th ++ R).permutations'.map fun C =>
        pairCurrent s (1 :: U) W (1 :: C) * Srec s C (τ ++ R)).sum := by
  unfold pairKLT
  exact (((hτ.append_right R).permutations').map _).sum_eq

variable {V : Type*} [AddCommGroup V] [Module K V] [CharZero K]

/-- **Anchored block contraction of the literal 079 recursion.** For `1 ∈ T`, regular currents
`1 :: U`, `W` and the Cayley block hypotheses of 233, the anchored block sum of `linearRec`
against the columns `τ ++ R` vanishes. The side condition of 233's anchored kernel theorem
(`∃ j ∈ A, j ∈ T ∧ j ≠ 1` on the processed word `A = C.reverse`) holds on every term, because every
enumerated `C` permutes `T.erase 1 ++ R`. -/
theorem anchored_linearRec_block_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T U W R : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hTnd : T.Nodup) (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0)
    (hcut : CayleyTrees.prop B (T.map k) = 0)
    (hodd : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (h1 : 1 ∈ T) (hDnd : (T.erase 1 ++ R).Nodup) (hR1 : 1 ∉ R)
    (hU : Regular s (1 :: U)) (hW : Regular s W) :
    ((T.erase 1).permutations'.map fun τ => linearRec (sp s) U W (τ ++ R) *
      CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 := by
  have hE1 : 1 ∉ T.erase 1 := hTnd.not_mem_erase
  have hterm : ∀ τ ∈ (T.erase 1).permutations',
      linearRec (sp s) U W (τ ++ R) * CayleyTrees.numer B ((1 :: τ).map k) =
      ((T.erase 1 ++ R).permutations'.map fun C =>
        pairCurrent s (1 :: U) W (1 :: C) *
          (Srec s C (τ ++ R) * CayleyTrees.numer B ((1 :: τ).map k))).sum := by
    intro τ hτ
    have hp := List.mem_permutations'.mp hτ
    have hDp := hp.append_right R
    have h1D : 1 ∉ τ ++ R := by
      intro h
      rcases List.mem_append.mp (hDp.subset h) with h' | h'
      · exact hE1 h'
      · exact hR1 h'
    rw [← pairKLT_eq_linearRec s U W _ (hDp.nodup_iff.mpr hDnd) h1D hU hW,
      pairKLT_common_anch s U W (T.erase 1) R τ hp, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro C _
    exact mul_assoc _ _ _
  rw [List.map_congr_left hterm, ActualLocalLStraddle.sum_swap]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hz
  rw [List.sum_map_mul_left]
  have hCp : C.Perm (T.erase 1 ++ R) := List.mem_permutations'.mp hC
  have hex : ∃ j ∈ C.reverse, j ∈ T ∧ j ≠ 1 := by
    obtain ⟨j, hj, hjT⟩ := KLTCutAnnihilation233.exists_block_letter_ne_one hTnd hT3 h1
    exact ⟨j, List.mem_reverse.mpr (hCp.symm.subset (List.mem_append_left _ hj)), hjT⟩
  have hzero := KLTCutAnnihilation233.srecAux_anchored_block_sum_eq_zero s B k T hsymm hTnd hT3
    hTodd hnull hcut hodd hs h1 C.reverse R hex
  change pairCurrent s (1 :: U) W (1 :: C) *
    ((T.erase 1).permutations'.map fun τ => SrecAux s C.reverse (τ ++ R) *
      CayleyTrees.numer B ((1 :: τ).map k)).sum = 0
  rw [hzero, mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AW2: the actual anchored local straddle zero.** For an odd anchored hard block on its cut and
every split `P ++ S` of an ordering of `T.erase 1` with `S ≠ []` (`P = []` allowed):
`Σ_{π ∈ perms (T.erase 1)} linearRec (sp s₀) P S π · numer(1 :: π) = 0`. Only the raw kinematic
hypotheses are used; the currents `1 :: P` (missing the letters of `S`) and `S` (missing `1`) are
regular by 223 `HardGenericExcept`. -/
theorem anchored_local_straddle (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T P S : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hS : S ≠ []) (hp : (P ++ S).Perm (T.erase 1)) :
    ((T.erase 1).permutations'.map fun π => linearRec (sp (s0 G q Q n)) P S π *
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n))).sum = 0 := by
  have hreg := BlockDiagonalDictionary252.properRegular_of_hard G q Q n hTnd hTb hsymm hKnull hhard
  have hEnd : (T.erase 1).Nodup := hTnd.erase 1
  have hPSnd : (P ++ S).Nodup := hp.nodup_iff.mpr hEnd
  obtain ⟨hPnd, hSnd, hdis⟩ := List.nodup_append.mp hPSnd
  have hE1 : 1 ∉ T.erase 1 := hTnd.not_mem_erase
  have hsub : ∀ i ∈ P ++ S, i ∈ T := fun i hi => List.mem_of_mem_erase (hp.subset hi)
  have hP1 : 1 ∉ P := fun h => hE1 (hp.subset (List.mem_append_left _ h))
  have hS1 : 1 ∉ S := fun h => hE1 (hp.subset (List.mem_append_right _ h))
  have hTle : T.length ≤ n - 2 := ActualLocalLStraddle.hard_length_le n hTnd hTb
  have hlenE : (T.erase 1).length = T.length - 1 := List.length_erase_of_mem h1
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hSl := List.length_pos_of_ne_nil hS
  have hUb : ∀ i ∈ 1 :: P, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hTb 1 h1
    · exact hTb i (hsub i (List.mem_append_left _ hi))
  have hWb : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n - 2 := fun i hi =>
    hTb i (hsub i (List.mem_append_right _ hi))
  have hUmiss : ∃ i ∈ T, i ∉ 1 :: P := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil S hS
    refine ⟨b, hsub b (List.mem_append_right _ hb), ?_⟩
    intro hm
    rcases List.mem_cons.mp hm with hb1 | hbP
    · exact hS1 (hb1 ▸ hb)
    · exact hdis b hbP b hb rfl
  have hWmiss : ∃ i ∈ T, i ∉ S := ⟨1, h1, hS1⟩
  have hU := ActualLocalLStraddle.regular_of_missing_block G q Q n T (1 :: P) hsymm hKnull hhard
    (List.nodup_cons.mpr ⟨hP1, hPnd⟩) hUb (by simp only [List.length_cons]; omega) hUmiss
  have hW := ActualLocalLStraddle.regular_of_missing_block G q Q n T S hsymm hKnull hhard
    hSnd hWb (by omega) hWmiss
  simpa using anchored_linearRec_block_zero (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n)
    T P S [] hsymm hTnd hT3 hTodd
    (BlockDiagonalDictionary252.null_k0_T G q Q n hTb hKnull)
    hTcut (BlockDiagonalDictionary252.odd_props_of_regular G q Q n hsymm hKnull hTb hreg)
    (fun a ha b hb _ => sp_s0_hard G q Q hsymm (hTb a ha) (hTb b hb))
    h1 (by simpa using hEnd) (by simp) hU hW

end


/-! ### B. AW3: actual anchored transports with the frozen `blockBf` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- The frozen anchored 246 `blockBf` at a filling `1 :: σh` is the weighted block-local correction
at the full table `sp s₀`: 240 `Cv_congr` on the letters of `T` (the correction only reads the
letters of `σh`, of `π` and the anchor `1`, all of them block letters). -/
theorem blockBf_anch_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σh : List ℕ} (h1 : 1 ∈ T) (hσ : σh.Perm (T.erase 1)) :
    FunctionalRowDefs246.blockBf G q Q n T (1 :: σh) =
      WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
        (fun π => Cv (sp (s0 G q Q n)) σh π) := by
  rw [FunctionalRowDefs246.blockBf_of_mem G q Q n h1]
  unfold WS
  congr 1
  apply List.map_congr_left
  intro τ hτ
  have hτp := List.mem_permutations'.mp hτ
  dsimp only
  rw [List.tail_cons, Cv_congr (sp (s0 G q Q n)) (FunctionalRowDefs246.blockTable (s0 G q Q n) T)
    (· ∈ T) (fun a b ha hb => (FunctionalRowDefs246.blockTable_of_mem _ ha hb).symm) h1 τ σh
    (fun a ha => List.mem_of_mem_erase (hσ.subset ha))
    (fun a ha => List.mem_of_mem_erase (hτp.subset ha))]

/-- The anchored local straddle zero (AW2) in the weighted-sum form used by the transports. -/
theorem anch_straddle_WS (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σh : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hσ : σh.Perm (T.erase 1)) :
    ∀ P S : List ℕ, P ++ S = σh → S ≠ [] →
      WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
        (fun π => linearRec (sp (s0 G q Q n)) P S π) = 0 := by
  intro P S hPS hS
  exact anchored_local_straddle G q Q n T P S hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hS
    (by rw [hPS]; exact hσ)

theorem erase_one_ne_nil {T : List ℕ} (hT3 : 3 ≤ T.length) (h1 : 1 ∈ T) : T.erase 1 ≠ [] := by
  intro h
  have := List.length_erase_of_mem h1
  rw [h] at this
  simp at this
  omega

/-- **AW3 (boundary).** The actual weighted anchored boundary transport: for a letter map `g`
injective off `1` and avoiding `T`, and a table `c` that is `sp s₀ ∘ g` off `1` and collapses the
block onto `1`, `Σ_π numer(1 :: π) Bv(sp s₀)(g e)(σh ++ B.map g, π ++ D.map g) = numer(1 :: σh) Bv(c) e B D`. -/
theorem actual_anch_B_fact (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σh : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hσ : σh.Perm (T.erase 1)) {g : ℕ → ℕ} {c : ℕ → ℕ → K}
    (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) (hgT : ∀ i, i ≠ 1 → g i ∉ T)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = sp (s0 G q Q n) (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 →
      c i 1 = sp (s0 G q Q n) (g i) 1 + (σh.map (sp (s0 G q Q n) (g i))).sum)
    {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
      (fun π => Bv (sp (s0 G q Q n)) (g e) (σh ++ B.map g) (π ++ D.map g)) =
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σh).map (k0 q Q n)) * Bv c e B D :=
  WB_anch _ c _ (hTnd.erase 1) hσ hg (fun i hi m => hgT i hi (List.mem_of_mem_erase m)) hc hc1
    (anch_straddle_WS G q Q n T σh hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hσ) hB hD he

/-- **AW3 (correction).** The actual weighted anchored correction transport, diagonal included:
the diagonal is the frozen 246 `blockBf` at the row filling `1 :: σh`. -/
theorem actual_anch_C_fact (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σh : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hσ : σh.Perm (T.erase 1)) {g : ℕ → ℕ} {c : ℕ → ℕ → K}
    (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) (hgT : ∀ i, i ≠ 1 → g i ∉ T)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = sp (s0 G q Q n) (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 →
      c i 1 = sp (s0 G q Q n) (g i) 1 + (σh.map (sp (s0 G q Q n) (g i))).sum)
    {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) :
    WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
      (fun π => Cv (sp (s0 G q Q n)) (σh ++ B.map g) (π ++ D.map g)) =
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σh).map (k0 q Q n)) * Cv c B D +
        if B = D then FunctionalRowDefs246.blockBf G q Q n T (1 :: σh) else 0 := by
  rw [blockBf_anch_eq G q Q n h1 hσ]
  exact WC_anch _ c _ (hTnd.erase 1) hσ (erase_one_ne_nil hT3 h1) hg
    (fun i hi m => hgT i hi (List.mem_of_mem_erase m)) hc hc1
    (anch_straddle_WS G q Q n T σh hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hσ) D B hB hD

/-- **AW3 (period).** The actual weighted anchored period transport, diagonal included, with the
frozen 246 `blockBf`: `Σ_π numer(1 :: π) Pv(sp s₀)(g e)(σh ++ B.map g, π ++ D.map g) =
numer(1 :: σh) Pv(c) e B D + [B = D] blockBf(1 :: σh)`. -/
theorem actual_anch_P_fact (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σh : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hσ : σh.Perm (T.erase 1)) {g : ℕ → ℕ} {c : ℕ → ℕ → K}
    (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) (hgT : ∀ i, i ≠ 1 → g i ∉ T)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = sp (s0 G q Q n) (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 →
      c i 1 = sp (s0 G q Q n) (g i) 1 + (σh.map (sp (s0 G q Q n) (g i))).sum)
    {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
      (fun π => Pv (sp (s0 G q Q n)) (g e) (σh ++ B.map g) (π ++ D.map g)) =
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σh).map (k0 q Q n)) * Pv c e B D +
        if B = D then FunctionalRowDefs246.blockBf G q Q n T (1 :: σh) else 0 := by
  rw [blockBf_anch_eq G q Q n h1 hσ]
  exact WP_anch _ c _ (hTnd.erase 1) hσ (erase_one_ne_nil hT3 h1) hg
    (fun i hi m => hgT i hi (List.mem_of_mem_erase m)) hc hc1
    (anch_straddle_WS G q Q n T σh hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hσ) hB hD he

end


/-! ### C. AW4: the dictionary and the functional T-domain factorisation -/

section

variable {n : ℕ} {T : List ℕ}

/-- Anchored contracted words: `c = ([], R ++ [n − 1])` with `T.erase 1 ++ R` a basis column, the
upper tail `R` the image of the lower column `low n T c` under `lowG`, and `1 ∉ low n T c`
(240 `anch_low`, 241 `cwords_cases`). -/
theorem anch_word (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) :
    ∃ R : List ℕ, c = ([], R ++ [n - 1]) ∧ T.erase 1 ++ R ∈ columns n ∧
      R = (low n T c).map (lowG n T) ∧ 1 ∉ low n T c := by
  obtain ⟨R, hcR, hRR, hD1⟩ := anch_low hn4 hT hTnd hTb h1 hc
  rcases KLTRowDictionary241.cwords_cases hn4 hT hTb hc with ⟨h1', -⟩ | ⟨-, R₁, hR₁, hR₁col⟩
  · exact absurd h1 h1'
  · have e : R₁ = R := by
      rw [hcR] at hR₁
      simp only [Prod.mk.injEq, true_and, List.append_cancel_right_eq] at hR₁
      exact hR₁.symm
    exact ⟨R, hcR, e ▸ hR₁col, hRR, hD1⟩

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AW4 (row identity).** For an odd anchored hard block on its cut, contracted words `c'`, `c`
and a filling `σ` of `c'`, the actual period contraction of the row `col c' σ` against the block
columns of `c` is `numer(σ) · perLow(c', c)` plus, on the diagonal `c' = c`, the frozen 246
`blockBf` at `σ`. No support hypothesis `K₁ ≠ 0` is needed. -/
theorem anchored_row_fun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T)
    {σ : List ℕ} (hσ : σ ∈ blockPerms n T c') :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) * perLow G q Q n T c' c +
        if c' = c then FunctionalRowDefs246.blockBf G q Q n T σ else 0 := by
  have hT : T ≠ [] := by
    rintro rfl
    simp at hT3
  have hTle := ActualLocalLStraddle.hard_length_le n hTnd hTb
  have hn4 : 4 ≤ n := by omega
  have h3 := three_le_lowerN (n := n) hT hTnd hTb
  have hk1 := lowK_anch hn4 hTb h1
  obtain ⟨R', hc'e, hR'col, hR'low, hB1⟩ := anch_word hn4 hT hTnd hTb h1 hc'
  obtain ⟨R, hce, hRcol, hRlow, hD1⟩ := anch_word hn4 hT hTnd hTb h1 hc
  have hσ' := hσ
  rw [hc'e, KLTRowDictionary241.blockPerms_anchored h1 hR'col, List.mem_toFinset,
    List.mem_map] at hσ'
  obtain ⟨σh, hσh, rfl⟩ := hσ'
  have hσp : σh.Perm (T.erase 1) := List.mem_permutations'.mp hσh
  have hσT : (1 :: σh).Perm T := (hσp.cons 1).trans (List.perm_cons_erase h1).symm
  -- the diagonal condition in lower words
  have hdiag : (if c' = c then FunctionalRowDefs246.blockBf G q Q n T (1 :: σh) else 0) =
      if low n T c' = low n T c then FunctionalRowDefs246.blockBf G q Q n T (1 :: σh) else 0 := by
    by_cases h : c' = c
    · subst h
      simp
    · have h' : low n T c' ≠ low n T c := fun e => h (low_injOn hn4 hT hTnd hTb hc' hc e)
      simp [h, h']
  -- the lower period is the recursion at the collapsed table
  have hl' := low_mem_columns hn4 hT hTnd hTb hc'
  have hl := low_mem_columns hn4 hT hTnd hTb hc
  have hP : ∀ a b, (1 ≤ a ∧ a ≤ lowerN n T - 1) → (1 ≤ b ∧ b ≤ lowerN n T - 1) →
      ctab (sp (s0 G q Q n)) (lowG n T) 1 (1 :: σh) a b =
        sp (lowTable n T (s0 G q Q n)) a b := fun a b ha hb => by
    have := ctab_eq_lowTable hn4 hT hTnd hTb (s0 G q Q n) (s0_symm G q Q n hsymm) hσT ha hb
    rwa [hk1] at this
  have hR : perLow G q Q n T c' c =
      Pv (ctab (sp (s0 G q Q n)) (lowG n T) 1 (1 :: σh)) (lowerN n T - 1)
        (low n T c') (low n T c) := by
    rw [perLow_eq G q Q hn4 hT hTnd hTb, actualPeriod_eq_Pv _ _ _ _ hl' hl]
    exact (Pv_congr _ _ (fun i => 1 ≤ i ∧ i ≤ lowerN n T - 1) hP ⟨le_refl 1, by omega⟩
      ⟨by omega, le_refl _⟩ _ _ (fun a ha => mem_columns_bounds hl' ha)
      (fun a ha => mem_columns_bounds hl ha)).symm
  -- the letter map and the collapsed table
  have hg : ∀ i j, i ≠ 1 → j ≠ 1 → lowG n T i = lowG n T j → i = j := fun i j hi hj =>
    lowG_inj hn4 hT hTnd hTb i j (by rw [hk1]; exact hi) (by rw [hk1]; exact hj)
  have hgT : ∀ i, i ≠ 1 → lowG n T i ∉ T := fun i hi hm =>
    lowG_ne_block hn4 hT hTnd hTb i (by rw [hk1]; exact hi) hm rfl
  have hcf : ∀ i j, i ≠ 1 → j ≠ 1 → ctab (sp (s0 G q Q n)) (lowG n T) 1 (1 :: σh) i j =
      sp (s0 G q Q n) (lowG n T i) (lowG n T j) := fun i j hi hj => ctab_free _ _ hi hj
  have hc1 : ∀ i, i ≠ 1 → ctab (sp (s0 G q Q n)) (lowG n T) 1 (1 :: σh) i 1 =
      sp (s0 G q Q n) (lowG n T i) 1 + (σh.map (sp (s0 G q Q n) (lowG n T i))).sum :=
    fun i hi => by
      rw [ctab_k_rightB _ _ hi]
      simp
  have he : lowerN n T - 1 ≠ 1 := by omega
  have key := actual_anch_P_fact G q Q n T σh hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut
    hσp hg hgT hcf hc1 hB1 hD1 he
  rw [lowG_half hT hTnd hTb, ← hR'low, ← hRlow] at key
  -- the upper side in the language of the recursion
  have hL : ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' (1 :: σh)) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      WS (T.erase 1) (fun π => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: π).map (k0 q Q n)))
        (fun π => Pv (sp (s0 G q Q n)) (n - 1) (σh ++ R') (π ++ R)) := by
    have hrow : col c' (1 :: σh) = σh ++ R' := by
      rw [hc'e, KLTRowDictionary241.col_anchored]
    have hrowm : σh ++ R' ∈ columns n :=
      KLTRowDictionary241.mem_columns_of_perm_mem hR'col (hσp.append_right R')
    rw [hrow, hce, KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hRcol
      (fun t τ => actualPeriod K n (s0 G q Q n) (σh ++ R') t *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))]
    unfold WS
    congr 1
    apply List.map_congr_left
    intro π hπ
    have hπp := List.mem_permutations'.mp hπ
    dsimp only
    rw [actualPeriod_eq_Pv n (s0 G q Q n) _ _ hrowm
      (KLTRowDictionary241.mem_columns_of_perm_mem hRcol (hπp.append_right R))]
  rw [hL, key, hR, hdiag]

/-- **AW4 (headline).** For every odd anchored hard block on its cut (`1 ∈ T`; anchored
non-cyclic and wrapping cyclic blocks alike), the 246 functional T-domain factorisation holds with
the frozen 246 `blockBf` on every contracted word. Hypotheses: labels/nodup and the raw kinematic
block only. -/
theorem tDomainFactorisationFun_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n T, FunctionalRowDefs246.TDomainFactorisationFun G q Q n T
      (FunctionalRowDefs246.blockBf G q Q n T) c := by
  intro c hc c' hc' σ hσ _
  exact anchored_row_fun G q Q n T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut hc' hc hσ

/-- **AW4 (contracted row).** The 246 `RowContractionFun` with the frozen `blockBf` on every
contracted word of an odd anchored hard block on its cut, through 246
`rowContractionFun_of_factorisation` with N2(a) from 241 `offDomainRowZero_of_233`. -/
theorem rowContractionFun_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n T, FunctionalRowDefs246.RowContractionFun G q Q n T
      (FunctionalRowDefs246.blockBf G q Q n T) c := by
  intro c hc
  have hT : T ≠ [] := by
    rintro rfl
    simp at hT3
  have hTle := ActualLocalLStraddle.hard_length_le n hTnd hTb
  have hn4 : 4 ≤ n := by omega
  exact FunctionalRowInterface246.rowContractionFun_of_factorisation G q Q n T _ c hn4 hT hc
    (KLTRowDictionary241.offDomainRowZero_of_233 G q Q n hn4 T hTnd hTb (Nat.odd_iff.mpr hTodd)
      hT3 hsymm hKnull hhard hTcut c hc)
    (tDomainFactorisationFun_anchored G q Q n T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut c hc)

end

/-! ### D. AW5 (optional): consequences through existing bridges -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AW5 (D2, anchored non-cyclic odd blocks).** 229 `NonCyclicCutVanishing` for an odd anchored
hard block on its cut that is not a cyclic segment, from the raw kinematic block and the label
condition `¬ CyclicBlock n T`, through 246 `nonCyclicCutVanishing_of_rows_fun` with `bf = blockBf`:
N3 from 242 `hardLeadingRowZero_of_232`, the contracted row from `rowContractionFun_anchored`,
functional N4 from `RootActualBlockMoments.hardCutRowZeroFun_blockBf`. (On such blocks every
anchored row has `K₁ = K₃ = 0`, 242 `anchored_rows_zero`, so the diagonal plays no role there.) -/
theorem nonCyclicCutVanishing_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∈ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T) :
    HardCutResidueFormula229.NonCyclicCutVanishing G q Q n T := by
  have hT : T ≠ [] := by
    rintro rfl
    simp at hT3
  have hTle := ActualLocalLStraddle.hard_length_le n hTnd hTb
  have hn4 : 4 ≤ n := by omega
  exact FunctionalRowInterface246.nonCyclicCutVanishing_of_rows_fun G q Q n T hn4 hT
    fun c hc => ⟨HardRowDictionary242.hardLeadingRowZero_of_232 G q Q n hn4 T hTnd hTb hsymm
      hKnull hhard hTcut hnc c hc, FunctionalRowDefs246.blockBf G q Q n T,
      rowContractionFun_anchored G q Q n T hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut c hc,
      RootActualBlockMoments.hardCutRowZeroFun_blockBf G q Q n hn4 T hTnd hTb
        (Nat.odd_iff.mpr hTodd) hT3 hsymm hKnull hhard hTcut hnc c hc⟩

/-- **AW5 (node H rows, anchored cyclic blocks).** For the anchored cyclic segment
`T = [n−1−u, …, n−2] ++ 1 :: [2, …, v+1]` (wrapping for `u > 0`), even `n` and momentum
conservation (the hypotheses of the frozen `CyclicAnchoredDefect.actual_cyclic_rows_anchored`),
the functional H row body holds with the frozen `blockBf` and the one common scalar `gkkBbar`:
on every contracted word the cyclic leading row, the contracted row `RowContractionFun` (this
component; the premise left open in `actual_cyclic_rows_anchored`) and the functional cyclic cut
row. -/
theorem actual_cyclic_rows_anchored_full (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0) :
    ∃ bbar : K, bbar = CyclicAnchoredDefect.gkkBbar G q Q n (List.range' (n - 1 - u) u)
        (List.range' 2 v)
        (FunctionalRowDefs246.blockBf G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      ∀ c ∈ cwords n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v),
        CyclicLeadingRow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) c ∧
        FunctionalRowDefs246.RowContractionFun G q Q n
          (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)
          (FunctionalRowDefs246.blockBf G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) c ∧
        FunctionalRowDefs246.CyclicCutRowFun G q Q n
          (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)
          (FunctionalRowDefs246.blockBf G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
          bbar c := by
  obtain ⟨-, hTnd, hTb, h1⟩ :=
    CyclicRowFactorisation243.anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have hlen : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length = u + v + 1 := by
    simp only [List.length_append, List.length_cons, List.length_range']
    omega
  have hT3 : 3 ≤ (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length := by
    rw [hlen]
    omega
  have hTodd : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length % 2 = 1 := by
    rw [hlen]
    obtain ⟨j, hj⟩ := heven
    omega
  have h := CyclicAnchoredDefect.actual_cyclic_rows_anchored G q Q hn hn4 huv heven h2 hsymm
    hKnull hhard hTcut hcons
  dsimp only at h
  obtain ⟨bbar, hb, hrows⟩ := h
  exact ⟨bbar, hb, fun c hc => ⟨(hrows c hc).1,
    rowContractionFun_anchored G q Q n _ hTnd hTb hT3 hTodd h1 hsymm hKnull hhard hTcut c hc,
    (hrows c hc).2⟩⟩


/-- **AW5 (node H, anchored cyclic blocks starting at the anchor).** For even `n` and an odd
cyclic segment `T₀ = cseg (stdWord n) c₀` of length `≥ 3` with start `c₀.1 = 0` (so
`T₀ = [1, …, m]`, `m = c₀.2`), the 229 cyclic cut-residue identity holds from the raw kinematic
block alone: symmetric form, null hard legs, null parent `atZero Q`, momentum conservation, 223
`HardGenericExcept` at `T₀` and the cut `K_{T₀}² = 0`. Route: 246
`cyclicCutResidueIdentity_of_rows_fun_start_zero` with `bf = blockBf`; its rows from
`actual_cyclic_rows_anchored_full` (`u = 0`), its lower ordinary zero from 250
`lowerOrdinaryZero_of_cut`; the lower cyclic invariance is automatic at start zero (234). -/
theorem cyclicCutResidueIdentity_anchored_start_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hn4 : 4 ≤ n) (h0 : c₀.1 = 0)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0) :
    HardCutResidueFormula229.CyclicCutResidueIdentity G q Q n c₀ := by
  have hlen : (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length = min c₀.2 (n - 2) := by
    rw [SourceDenominator.cseg, List.length_take, List.length_rotate,
      HardCutRowReduction234.length_stdWord]
  have hm : c₀.2 < n - 2 := by
    by_contra h
    have ho := hTodd
    rw [hlen, min_eq_right (by omega)] at ho
    obtain ⟨k, hk⟩ := ho
    obtain ⟨r, hr⟩ := hn
    omega
  have hc1 : 1 ≤ c₀.2 := by
    have h3 := hT3
    rw [hlen, min_eq_left (by omega)] at h3
    omega
  have hc2 : c₀.2 ≤ n - 2 := by omega
  obtain ⟨-, hTnd, hTb, hlen2⟩ := HardCutRowReduction234.cseg_facts n c₀ hc1 hc2
  have hodd2 : Odd c₀.2 := by
    rw [← hlen2]
    exact hTodd
  have h3m : 3 ≤ c₀.2 := by
    rw [← hlen2]
    exact hT3
  have hseg : SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
      List.range' (n - 1 - 0) 0 ++ 1 :: List.range' 2 (c₀.2 - 1) := by
    obtain ⟨j, m⟩ := c₀
    obtain rfl : j = 0 := h0
    dsimp only at hc1 hc2 ⊢
    rw [HardRowIdentities232.cseg_std_linear n 0 m (by omega), Nat.add_zero,
      CyclicRowFactorisation243.rangeFrom_one_cons hc1, List.range'_zero, List.nil_append]
  have huv : 0 + (c₀.2 - 1) + 4 ≤ n := by
    obtain ⟨k, hk⟩ := hodd2
    obtain ⟨r, hr⟩ := hn
    omega
  have heven : Even (0 + (c₀.2 - 1)) := by
    obtain ⟨k, hk⟩ := hodd2
    exact ⟨k, by omega⟩
  obtain ⟨bbar, -, hrows⟩ := actual_cyclic_rows_anchored_full G q Q (u := 0) (v := c₀.2 - 1) hn
    hn4 huv heven (by omega) hsymm hKnull (by rw [← hseg]; exact hhard)
    (by rw [← hseg]; exact hTcut) hcons
  have hstd : (DiskSource.stdWord n).toFinset = Finset.Icc 1 (n - 2) := by
    ext i
    rw [List.mem_toFinset, HardCutRowReduction234.mem_stdWord_iff, Finset.mem_Icc]
  have hord := LowerOrdinaryZero250.lowerOrdinaryZero_of_cut G q Q n _ hn4 hn hTnd hTb
    (by rw [hlen2]; exact hodd2) hsymm hKnull hP
    (by
      rw [← hstd, ← LowerOrdinaryZero250.sum_map_k0 q Q (HardCutRowReduction234.stdWord_nodup n)
        fun i hi => HardCutRowReduction234.mem_stdWord_iff.mp hi, add_comm]
      exact hcons)
    (by
      rw [← LowerOrdinaryZero250.sum_map_k0 q Q hTnd hTb]
      exact hTcut)
    hhard
  refine FunctionalRowInterface246.cyclicCutResidueIdentity_of_rows_fun_start_zero G q Q n c₀
    bbar hn4 h0 hc1 hc2 ?_ hord
  rw [hseg]
  intro c hc
  exact ⟨(hrows c hc).1, _, (hrows c hc).2.1, (hrows c hc).2.2⟩

end

end

end YMEYM.AnchoredTailGluing259
