import YMEYM.BlockDiagonalDictionary252
import YMEYM.KLTCutAnnihilation233

/-!
Actual Cayley-weighted local L and straddling splits, arbitrary odd block.
The literal 079 linearRec is used, including its external anchor source.
The proof uses the actual two-current KLT identity and the actual U(1)/BCJ
kernel annihilation from 233. No shuffle-only closure is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.ActualLocalLStraddle

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentRecursion DiskTwoCurrentLinear
open DiskLeadingInsertion TDomainFactorisation240 HardCutRowReduction234
open HardCutResidueFormula229 (k0 s0)

variable {K : Type*} [Field K]

theorem sum_swap {α β : Type*} (A : List α) (B : List β) (F : α → β → K) :
    (A.map fun a => (B.map (F a)).sum).sum =
      (B.map fun b => (A.map fun a => F a b).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

/-- The two-current coefficient is a common finite KLT sum, independent of
the chosen ordering of the marked column block in the enumeration. -/
theorem pairKLT_common (s : ℕ → ℕ → K) (U V L R T τ : List ℕ) (hτ : τ.Perm T) :
    pairKLT s (1 :: U) V (L ++ τ ++ R) =
      ((L ++ T ++ R).permutations'.map fun C =>
        pairCurrent s (1 :: U) V (1 :: C) * Srec s C (L ++ τ ++ R)).sum := by
  unfold pairKLT
  exact ((((hτ.append_left L).append_right R).permutations').map _).sum_eq

variable {V : Type*} [AddCommGroup V] [Module K V] [CharZero K]

/-- A general actual L block contraction. The only extra conditions are the
literal regularity of the two row currents and a legal column enumeration.
The successor raw-endpoint theorem below derives those conditions from the
declared HardGenericExcept domain for straddling rows. -/
theorem linearRec_block_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T U W L R : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hTnd : T.Nodup) (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0)
    (hcut : CayleyTrees.prop B (T.map k) = 0)
    (hodd : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (hDnd : (L ++ T ++ R).Nodup) (hD1 : 1 ∉ L ++ T ++ R)
    (hU : Regular s (1 :: U)) (hW : Regular s W) :
    (T.permutations'.map fun τ => linearRec (sp s) U W (L ++ τ ++ R) *
      CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have hterm : ∀ τ ∈ T.permutations',
      linearRec (sp s) U W (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k) =
      ((L ++ T ++ R).permutations'.map fun C =>
        pairCurrent s (1 :: U) W (1 :: C) *
          (Srec s C (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k))).sum := by
    intro τ hτ
    have hp := List.mem_permutations'.mp hτ
    have hDp := (hp.append_left L).append_right R
    rw [← pairKLT_eq_linearRec s U W _ (hDp.nodup_iff.mpr hDnd)
      (fun h => hD1 (hDp.subset h)) hU hW, pairKLT_common s U W L R T τ hp,
      ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro C _
    exact mul_assoc _ _ _
  rw [List.map_congr_left hterm, sum_swap]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hz
  rw [List.sum_map_mul_left]
  have hzero := KLTCutAnnihilation233.srecAux_block_sum_eq_zero s B k T hsymm hTnd hT3 hTodd
    hnull hcut hodd hs C.reverse L R
  change pairCurrent s (1 :: U) W (1 :: C) *
    (T.permutations'.map fun τ => SrecAux s C.reverse (L ++ τ ++ R) *
      CayleyTrees.numer B (τ.map k)).sum = 0
  rw [hzero, mul_zero]

/-! Raw-endpoint regularity: a row missing one marked block letter cannot
contain the only exceptional channel. -/

theorem hard_length_le (n : ℕ) {A : List ℕ} (hAnd : A.Nodup)
    (hAb : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n - 2) : A.length ≤ n - 2 := by
  rw [← List.toFinset_card_of_nodup hAnd]
  calc A.toFinset.card ≤ (Finset.Icc 1 (n - 2)).card :=
      Finset.card_le_card fun i hi => Finset.mem_Icc.mpr (hAb i (List.mem_toFinset.mp hi))
    _ = n - 2 := by simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal Regular domain, derived from the actual endpoint domain.
No matrix inversion genericity is introduced into the final straddle theorem. -/
theorem regular_of_missing_block (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T A : List ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hAnd : A.Nodup) (hAb : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n - 2)
    (hAlen : A.length < n - 2) (hmiss : ∃ i ∈ T, i ∉ A) :
    Regular (s0 G q Q n) A := by
  intro U hU h2
  have hUnd := hAnd.sublist hU
  have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hAb i (hU.subset hi)
  have hne : U.toFinset ≠ T.toFinset := by
    obtain ⟨i, hi, hia⟩ := hmiss
    intro e
    have hm : i ∈ U.toFinset := by rw [e]; exact List.mem_toFinset.mpr hi
    exact hia (hU.subset (List.mem_toFinset.mp hm))
  rw [sA_s0_block G q Q hsymm hKnull hUb]
  have hmap : U.map (k0 q Q n) = U.map fun i => ChiralSoftRegular.atZero (q i) :=
    List.map_congr_left fun i hi => k0_hard q Q (hUb i hi)
  rw [hmap]
  exact HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hUnd hUb h2
    (lt_of_le_of_lt hU.length_le hAlen) hne

/-- Actual contraction with arbitrary external column words. Both actual row
currents miss a block letter; all genericity comes from HardGenericExcept. -/
theorem linearRec_block_zero_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T U W L R : List ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hDnd : (L ++ T ++ R).Nodup) (hD1 : 1 ∉ L ++ T ++ R)
    (hUnd : (1 :: U).Nodup) (hWnt : W.Nodup)
    (hUb : ∀ i ∈ 1 :: U, 1 ≤ i ∧ i ≤ n - 2)
    (hWb : ∀ i ∈ W, 1 ≤ i ∧ i ≤ n - 2)
    (hUl : (1 :: U).length < n - 2) (hWl : W.length < n - 2)
    (hUmiss : ∃ i ∈ T, i ∉ 1 :: U) (hWmiss : ∃ i ∈ T, i ∉ W) :
    (T.permutations'.map fun τ => linearRec (sp (s0 G q Q n)) U W (L ++ τ ++ R) *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have hreg := BlockDiagonalDictionary252.properRegular_of_hard G q Q n hTnd hTb
    hsymm hKnull hhard
  apply linearRec_block_zero (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n)
    T U W L R hsymm hTnd hT3 hTodd
    (BlockDiagonalDictionary252.null_k0_T G q Q n hTb hKnull)
    hTcut (BlockDiagonalDictionary252.odd_props_of_regular G q Q n hsymm hKnull hTb hreg)
    (fun a ha b hb _ => sp_s0_hard G q Q hsymm (hTb a ha) (hTb b hb)) hDnd hD1
  · exact regular_of_missing_block G q Q n T (1 :: U) hsymm hKnull hhard
      hUnd hUb hUl hUmiss
  · exact regular_of_missing_block G q Q n T W hsymm hKnull hhard hWnt hWb hWl hWmiss

/-- General actual Local-L-straddle for every odd interior hard block.
There is no L-zero, insertion-zero, first-moment, anchor choice, or gluing
hypothesis. In particular all external anchor weights are retained. -/
theorem local_L_straddle (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T A B : List ℕ) (hn4 : 4 ≤ n)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (h1 : 1 ∉ T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hA : A ≠ []) (hB : B ≠ []) (hp : (A ++ B).Perm T) :
    (T.permutations'.map fun τ => linearRec (sp (s0 G q Q n)) A B τ *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have hABnd := hp.nodup_iff.mpr hTnd
  obtain ⟨hAnd, hBnd, hdis⟩ := List.nodup_append.mp hABnd
  have hA1 : 1 ∉ A := fun h => h1 (hp.subset (List.mem_append_left _ h))
  have h1T : (1 :: T).Nodup := List.nodup_cons.mpr ⟨h1, hTnd⟩
  have h1Tb : ∀ i ∈ 1 :: T, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact hTb i hi
  have hTlt : T.length < n - 2 := by
    have hh := hard_length_le n h1T h1Tb
    simp only [List.length_cons] at hh
    omega
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hAl := List.length_pos_of_ne_nil hA
  have hBl := List.length_pos_of_ne_nil hB
  have hUmiss : ∃ i ∈ T, i ∉ 1 :: A := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hB
    have hbT := hp.subset (List.mem_append_right A hb)
    refine ⟨b, hbT, ?_⟩
    intro hm
    rcases List.mem_cons.mp hm with hb1 | hbA
    · exact h1 (hb1 ▸ hbT)
    · exact hdis b hbA b hb rfl
  have hWmiss : ∃ i ∈ T, i ∉ B := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA
    exact ⟨a, hp.subset (List.mem_append_left _ ha), fun hb => hdis a ha a hb rfl⟩
  have hAb : ∀ i ∈ 1 :: A, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact hTb i (hp.subset (List.mem_append_left _ hi))
  simpa using linearRec_block_zero_of_hard G q Q n T A B [] [] hsymm hKnull hTnd hTb
    hT3 hTodd hhard hTcut (by simpa using hTnd) (by simpa using h1)
    (List.nodup_cons.mpr ⟨hA1, hAnd⟩) hBnd
    hAb
    (fun i hi => hTb i (hp.subset (List.mem_append_right _ hi)))
    (by simp only [List.length_cons]; omega) (by omega) hUmiss hWmiss

/-- The same actual straddle zero with arbitrary external row and column
contexts. Row legality itself derives both current regularity conditions. -/
theorem straddle_L_context (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T A B P S L R : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hA : A ≠ []) (hB : B ≠ []) (hp : (A ++ B).Perm T)
    (hrownd : (1 :: (P ++ A ++ B ++ S)).Nodup)
    (hrowb : ∀ i ∈ 1 :: (P ++ A ++ B ++ S), 1 ≤ i ∧ i ≤ n - 2)
    (hcolnd : (L ++ T ++ R).Nodup) (hcol1 : 1 ∉ L ++ T ++ R) :
    (T.permutations'.map fun τ => linearRec (sp (s0 G q Q n)) (P ++ A) (B ++ S)
      (L ++ τ ++ R) * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have he : 1 :: (P ++ A ++ B ++ S) = (1 :: (P ++ A)) ++ (B ++ S) := by simp
  have hnd : ((1 :: (P ++ A)) ++ (B ++ S)).Nodup := he ▸ hrownd
  obtain ⟨hUnd, hWnd, hdis⟩ := List.nodup_append.mp hnd
  have hfull : (1 :: (P ++ A)).length + (B ++ S).length ≤ n - 2 := by
    have h := hard_length_le n hrownd hrowb
    rw [he, List.length_append] at h
    exact h
  have hWpos : 0 < (B ++ S).length := by
    have h := List.length_pos_of_ne_nil hB
    simp only [List.length_append]
    omega
  have hUb : ∀ i ∈ 1 :: (P ++ A), 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    apply hrowb i
    rw [he]
    exact List.mem_append_left _ hi
  have hWb : ∀ i ∈ B ++ S, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    apply hrowb i
    rw [he]
    exact List.mem_append_right _ hi
  have hUmiss : ∃ i ∈ T, i ∉ 1 :: (P ++ A) := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hB
    exact ⟨b, hp.subset (List.mem_append_right _ hb), fun hu =>
      hdis b hu b (List.mem_append_left _ hb) rfl⟩
  have hWmiss : ∃ i ∈ T, i ∉ B ++ S := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA
    exact ⟨a, hp.subset (List.mem_append_left _ ha), fun hw =>
      hdis a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)) a hw rfl⟩
  exact linearRec_block_zero_of_hard G q Q n T (P ++ A) (B ++ S) L R hsymm hKnull
    hTnd hTb hT3 hTodd hhard hTcut hcolnd hcol1 hUnd hWnd hUb hWb
    (by omega) (by simp only [List.length_cons] at hfull; omega) hUmiss hWmiss

end

end YMEYM.ActualLocalLStraddle
