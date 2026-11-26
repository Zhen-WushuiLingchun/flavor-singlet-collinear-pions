import YMEYM.KLTCutAnnihilation233
import YMEYM.HardCutRowReduction234

/-!
# 241 — dictionary from 233's block sums to 234's named row `Prop`s

Component 234 (`HardCutRowReduction234`) states N1 (`KLTCutAnnihilation`) and N2(a)
(`OffDomainRowZero`) as named `Prop`s over the contracted words `c ∈ cwords n T`, summing over the
`Finset` `blockPerms n T c` of the permutations `τ` of `T` that fill `c` to the root-last word of a
basis column, with column `col c τ = (c.1 ++ τ ++ c.2).tail.dropLast`. Component 233
(`KLTCutAnnihilation233`) proved the corresponding list sums over `T.permutations'` (block inside the
column word, `1 ∉ T`) and over `(T.erase 1).permutations'` (anchored block `1 :: τ`, `1 ∈ T`) at the
229 endpoint. This file proves the finite rearrangement between the two:

* classification of contracted words (`cwords_cases`): for `4 ≤ n`, `T ≠ []` and labels in
  `1..n−2`, either `1 ∉ T` and `c = (1 :: L, R ++ [n − 1])` with `L ++ T ++ R` a basis column
  (interior), or `1 ∈ T` and `c = ([], R ++ [n − 1])` with `T.erase 1 ++ R` a basis column
  (anchored); no other case occurs;
* AA1 (`blockPerms_eq_of_interior`, `blockPerms_eq_of_anchored`): `blockPerms n T c` is
  `T.permutations'.toFinset` resp. `((T.erase 1).permutations'.map (1 :: ·)).toFinset`, and
  `col c τ = L ++ τ ++ R` resp. `col c (1 :: τ) = τ ++ R` (029 `columns n` is all orderings of
  `hardLabels n`, so every permutation of an interior block gives a column);
* AA2 (`kltCutAnnihilation_of_233`), AA3 (`offDomainRowZero_of_233`): under 233's endpoint
  hypotheses (`H229'`, verbatim), 234's N1 and N2(a) hold on every contracted word;
* AA4 (`nonCyclicCutVanishing_of_N2b_N3_N4`, `_three`): 234's D2 bridge with N2(a) discharged; the
  remaining named `Prop`s are N2(b) `TDomainFactorisation`, N3 `HardLeadingRowZero`,
  N4 `HardCutRowZero`;
* (beyond the packet) the node-H bridge of 234 with N2(a) discharged at the cyclic segment.

Pure rearrangement: no new `Prop`, no kinematic hypothesis beyond 233's binder list.
Theorem 1 of the paper remains OPEN. Author-side development, not accepted. No paper statement is
proved.
-/

set_option autoImplicit false

namespace YMEYM.KLTRowDictionary241

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234
open DiskActualPeriodSpecialization (actualPeriod)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

/-! ### A. Contracted words: classification, block permutations, sums -/

section

/-- The permutations of a list without repetitions are pairwise distinct. -/
theorem perms_nodup {T : List ℕ} (hTnd : T.Nodup) : T.permutations'.Nodup :=
  (List.permutations_perm_permutations' T).nodup_iff.mp (List.nodup_permutations T hTnd)

/-- 029 `columns n` is closed under reordering (it is all orderings of `hardLabels n`). -/
theorem mem_columns_of_perm_mem {n : ℕ} {r r' : List ℕ} (hr : r ∈ columns n) (h : r'.Perm r) :
    r' ∈ columns n :=
  List.mem_permutations'.mpr (h.trans (List.mem_permutations'.mp hr))

/-- **Classification of contracted words.** A contracted word is either interior
(`1 ∉ T`, `c = (1 :: L, R ++ [n − 1])`, `L ++ T ++ R` a basis column) or anchored
(`1 ∈ T`, `c = ([], R ++ [n − 1])`, `T.erase 1 ++ R` a basis column). -/
theorem cwords_cases {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc : c ∈ cwords n T) :
    (1 ∉ T ∧ ∃ L R : List ℕ, c = (1 :: L, R ++ [n - 1]) ∧ L ++ T ++ R ∈ columns n) ∨
      (1 ∈ T ∧ ∃ R : List ℕ, c = ([], R ++ [n - 1]) ∧ T.erase 1 ++ R ∈ columns n) := by
  obtain ⟨τ, hτ, r, hr, hw⟩ := mem_cwords.mp hc
  have hτp : τ.Perm T := List.mem_permutations'.mp hτ
  have hτne : τ ≠ [] := by
    rintro rfl
    exact hT hτp.nil_eq.symm
  have hx : n - 1 ∉ τ := fun h => by
    have := (hTb _ (hτp.subset h)).2
    omega
  obtain ⟨R, hR, hW⟩ := split_last hw.symm hτne hx
  have hnd := column_word_nodup_of_mem hn4 hr
  rcases c with ⟨L₁, R₂⟩
  dsimp only at hR hW
  subst hR
  cases L₁ with
  | nil =>
    obtain ⟨t, τ', rfl⟩ := List.exists_cons_of_ne_nil hτne
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have h1T : 1 ∈ T := hτp.subset List.mem_cons_self
    have hτ' : τ'.Perm (T.erase 1) :=
      (List.perm_cons 1).mp (hτp.trans (List.perm_cons_erase h1T))
    exact Or.inr ⟨h1T, R, rfl, mem_columns_of_perm_mem hr (hτ'.append_right R).symm⟩
  | cons a L =>
    simp only [List.cons_append, List.cons.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have h1T : 1 ∉ T := by
      intro h
      have h1τ : 1 ∈ τ := hτp.symm.subset h
      simp only [List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (by simp [h1τ])
    exact Or.inl ⟨h1T, L, R, rfl,
      mem_columns_of_perm_mem hr ((hτp.symm.append_left L).append_right R)⟩

/-- The column of an interior contracted word. -/
theorem col_interior (n : ℕ) (L R τ : List ℕ) : col (1 :: L, R ++ [n - 1]) τ = L ++ τ ++ R := by
  have e : (1 :: L) ++ τ ++ (R ++ [n - 1]) = 1 :: (L ++ τ ++ R ++ [n - 1]) := by simp
  show ((1 :: L) ++ τ ++ (R ++ [n - 1])).tail.dropLast = L ++ τ ++ R
  rw [e, List.tail_cons, List.dropLast_concat]

/-- The column of an anchored contracted word. -/
theorem col_anchored (n : ℕ) (R τ : List ℕ) : col ([], R ++ [n - 1]) (1 :: τ) = τ ++ R := by
  have e : ([] : List ℕ) ++ (1 :: τ) ++ (R ++ [n - 1]) = 1 :: (τ ++ R ++ [n - 1]) := by simp
  show (([] : List ℕ) ++ (1 :: τ) ++ (R ++ [n - 1])).tail.dropLast = τ ++ R
  rw [e, List.tail_cons, List.dropLast_concat]

/-- **AA1, interior form.** Every permutation of an interior block fills the contracted word. -/
theorem blockPerms_interior {n : ℕ} {T L R : List ℕ} (hL : L ++ T ++ R ∈ columns n) :
    blockPerms n T (1 :: L, R ++ [n - 1]) = T.permutations'.toFinset := by
  unfold blockPerms
  refine Finset.filter_true_of_mem fun τ hτ => ?_
  have hτp : τ.Perm T := List.mem_permutations'.mp (List.mem_toFinset.mp hτ)
  refine ⟨L ++ τ ++ R, mem_columns_of_perm_mem hL ((hτp.append_left L).append_right R), ?_⟩
  simp

/-- **AA1, anchored form.** The permutations filling an anchored contracted word are exactly the
orderings `1 :: τ` with `τ` a permutation of `T.erase 1`. -/
theorem blockPerms_anchored {n : ℕ} {T R : List ℕ} (h1 : 1 ∈ T)
    (hR : T.erase 1 ++ R ∈ columns n) :
    blockPerms n T ([], R ++ [n - 1]) = ((T.erase 1).permutations'.map (1 :: ·)).toFinset := by
  ext τ
  rw [mem_blockPerms, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hτp, r, -, hw⟩
    have hne : τ ≠ [] := by
      rintro rfl
      have h := hτp.symm.subset h1
      simp at h
    obtain ⟨t, τ', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    have hτ' : τ'.Perm (T.erase 1) :=
      (List.perm_cons 1).mp (hτp.trans (List.perm_cons_erase h1))
    exact ⟨τ', List.mem_permutations'.mpr hτ', rfl⟩
  · rintro ⟨τ', hτ', rfl⟩
    have hτ'p : τ'.Perm (T.erase 1) := List.mem_permutations'.mp hτ'
    refine ⟨(hτ'p.cons 1).trans (List.perm_cons_erase h1).symm, τ' ++ R,
      mem_columns_of_perm_mem hR (hτ'p.append_right R), ?_⟩
    simp

/-- **AA1 (packet form), interior.** For `c ∈ cwords n T` with `1 ∉ T`:
`c = (1 :: L, R ++ [n − 1])`, `blockPerms n T c = T.permutations'.toFinset`, `col c τ = L ++ τ ++ R`. -/
theorem blockPerms_eq_of_interior {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n)
    (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) (hc : c ∈ cwords n T) :
    ∃ L R : List ℕ, c = (1 :: L, R ++ [n - 1]) ∧ L ++ T ++ R ∈ columns n ∧
      blockPerms n T c = T.permutations'.toFinset ∧ ∀ τ, col c τ = L ++ τ ++ R := by
  rcases cwords_cases hn4 hT hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1', -⟩
  · exact ⟨L, R, rfl, hL, blockPerms_interior hL, col_interior n L R⟩
  · exact absurd h1' h1

/-- **AA1 (packet form), anchored.** For `c ∈ cwords n T` with `1 ∈ T`: `c = ([], R ++ [n − 1])`,
`blockPerms n T c = ((T.erase 1).permutations'.map (1 :: ·)).toFinset`, `col c (1 :: τ) = τ ++ R`. -/
theorem blockPerms_eq_of_anchored {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n)
    (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T) (hc : c ∈ cwords n T) :
    ∃ R : List ℕ, c = ([], R ++ [n - 1]) ∧ T.erase 1 ++ R ∈ columns n ∧
      blockPerms n T c = ((T.erase 1).permutations'.map (1 :: ·)).toFinset ∧
      ∀ τ, col c (1 :: τ) = τ ++ R := by
  rcases cwords_cases hn4 hT hTb hc with ⟨h1', -⟩ | ⟨-, R, rfl, hR⟩
  · exact absurd h1 h1'
  · exact ⟨R, rfl, hR, blockPerms_anchored h1 hR, col_anchored n R⟩

/-- A `blockPerms` sum at an interior contracted word is the list sum over `T.permutations'`. -/
theorem sum_blockPerms_interior {M : Type*} [AddCommMonoid M] {n : ℕ} {T L R : List ℕ}
    (hTnd : T.Nodup) (hL : L ++ T ++ R ∈ columns n) (F : List ℕ → List ℕ → M) :
    ∑ τ ∈ blockPerms n T (1 :: L, R ++ [n - 1]), F (col (1 :: L, R ++ [n - 1]) τ) τ =
      (T.permutations'.map fun τ => F (L ++ τ ++ R) τ).sum := by
  rw [blockPerms_interior hL, List.sum_toFinset _ (perms_nodup hTnd)]
  refine congrArg List.sum (List.map_congr_left fun τ _ => ?_)
  rw [col_interior]

/-- A `blockPerms` sum at an anchored contracted word is the list sum over
`(T.erase 1).permutations'` of the orderings `1 :: τ`. -/
theorem sum_blockPerms_anchored {M : Type*} [AddCommMonoid M] {n : ℕ} {T R : List ℕ}
    (hTnd : T.Nodup) (h1 : 1 ∈ T) (hR : T.erase 1 ++ R ∈ columns n) (F : List ℕ → List ℕ → M) :
    ∑ τ ∈ blockPerms n T ([], R ++ [n - 1]), F (col ([], R ++ [n - 1]) τ) τ =
      ((T.erase 1).permutations'.map fun τ => F (τ ++ R) (1 :: τ)).sum := by
  have hnd : ((T.erase 1).permutations'.map (1 :: ·)).Nodup :=
    (perms_nodup (hTnd.erase 1)).map List.cons_injective
  rw [blockPerms_anchored h1 hR, List.sum_toFinset _ hnd, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun τ _ => ?_)
  simp only [Function.comp_apply]
  rw [col_anchored]

/-- A block with at least three letters is nonempty. -/
theorem ne_nil_of_three_le {T : List ℕ} (hT3 : 3 ≤ T.length) : T ≠ [] := by
  rintro rfl
  simp at hT3

end

/-! ### B. AA2 and AA3: N1 and N2(a) on every contracted word -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AA2 (N1 in 234's form).** Under 233's endpoint hypotheses, 234's `KLTCutAnnihilation` holds
on every contracted word. -/
theorem kltCutAnnihilation_of_233 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n T, KLTCutAnnihilation G q Q n T c := by
  intro c hc
  rcases cwords_cases hn4 (ne_nil_of_three_le hT3) hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · intro γ _
    exact (sum_blockPerms_interior hTnd hL fun t τ => DiskPeriodBG.Smat n (s0 G q Q n) γ t *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans
      (KLTCutAnnihilation233.smat_block_sum_eq_zero_s0 G q Q n T hTnd hTb hTodd hT3 hsymm hKnull
        hhard hTcut γ L R)
  · intro γ hγ
    exact (sum_blockPerms_anchored hTnd h1 hR fun t τ => DiskPeriodBG.Smat n (s0 G q Q n) γ t *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans
      (KLTCutAnnihilation233.smat_anchored_block_sum_eq_zero_s0 G q Q n T hTnd hTb hTodd hT3 hsymm
        hKnull hhard hTcut h1 γ R
        (KLTCutAnnihilation233.columns_block_letter n hn4 T hTnd hTb hT3 h1 γ hγ))

/-- **AA3 (N2(a) in 234's form).** Under 233's endpoint hypotheses, 234's `OffDomainRowZero` holds
on every contracted word (its support-row premise `K1row r ≠ 0` is not used). -/
theorem offDomainRowZero_of_233 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c := by
  intro c hc
  rcases cwords_cases hn4 (ne_nil_of_three_le hT3) hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · intro r hr _ hoff
    exact (sum_blockPerms_interior hTnd hL fun t τ => actualPeriod K n (s0 G q Q n) r t *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans
      (KLTCutAnnihilation233.actual_period_block_sum_eq_zero_s0 G q Q n hn4 T hTnd hTb hTodd hT3
        hsymm hKnull hhard hTcut r L R hr hL hoff)
  · intro r hr _ hoff
    exact (sum_blockPerms_anchored hTnd h1 hR fun t τ => actualPeriod K n (s0 G q Q n) r t *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans
      (KLTCutAnnihilation233.actual_period_anchored_block_sum_eq_zero_s0 G q Q n hn4 T hTnd hTb
        hTodd hT3 hsymm hKnull hhard hTcut h1 r R hr hR hoff)

/-! ### C. AA4: the D2 bridge with N2(a) discharged -/

/-- **AA4.** Under 233's endpoint hypotheses, 229's `NonCyclicCutVanishing` (node D2) follows from
N2(b) (`TDomainFactorisation`, one diagonal constant `b`), N3 (`HardLeadingRowZero`) and N4
(`HardCutRowZero`) on every contracted word; N2(a) is discharged by `offDomainRowZero_of_233`. -/
theorem nonCyclicCutVanishing_of_N2b_N3_N4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) (b : K)
    (hfac : ∀ c ∈ cwords n T, TDomainFactorisation G q Q n T b c)
    (hlead : ∀ c ∈ cwords n T, HardLeadingRowZero G q Q n T c)
    (hcut : ∀ c ∈ cwords n T, HardCutRowZero G q Q n T b c) :
    NonCyclicCutVanishing G q Q n T := by
  have hoff := offDomainRowZero_of_233 G q Q n hn4 T hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut
  exact nonCyclicCutVanishing_of_rows G q Q n T b hn4 (ne_nil_of_three_le hT3) fun c hc =>
    ⟨hoff c hc, hfac c hc, hlead c hc, hcut c hc⟩

/-- **AA4 at `|T| = 3`.** The diagonal constant is Task N's `e3_T = s_ab s_bc s_ca`; `Odd |T|` and
`3 ≤ |T|` hold for a three-letter block and are not hypotheses. -/
theorem nonCyclicCutVanishing_of_N2b_N3_N4_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hfac : ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c)
    (hlead : ∀ c ∈ cwords n [a₁, a₂, a₃], HardLeadingRowZero G q Q n [a₁, a₂, a₃] c)
    (hcut : ∀ c ∈ cwords n [a₁, a₂, a₃],
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c) :
    NonCyclicCutVanishing G q Q n [a₁, a₂, a₃] :=
  nonCyclicCutVanishing_of_N2b_N3_N4 G q Q n hn4 _ hTnd hTb ⟨1, rfl⟩ (le_refl 3) hsymm hKnull
    hhard hTcut _ hfac hlead hcut

/-! ### D. (beyond the packet) the node-H bridge with N2(a) discharged -/

/-- A cyclic segment with at least three letters has `1 ≤ c₀.2`. -/
theorem one_le_of_cseg_length {n : ℕ} {c₀ : ℕ × ℕ}
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length) : 1 ≤ c₀.2 := by
  have h := List.length_take_le c₀.2 ((DiskSource.stdWord n).rotate c₀.1)
  unfold SourceDenominator.cseg at hT3
  omega

/-- **Node H with N2(a) discharged.** 234's `cyclicCutResidueIdentity_of_rows` at the cyclic
segment `T₀ = cseg (stdWord n) c₀`, with `OffDomainRowZero` supplied by `offDomainRowZero_of_233`
(233's endpoint hypotheses at `T₀`; `T₀.Nodup`, its label range and `1 ≤ c₀.2` are derived, 234's
own `c₀.2 ≤ n − 2` is kept). -/
theorem cyclicCutResidueIdentity_of_N2b_cyclic_rows (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (c₀ : ℕ × ℕ)
    (hc2 : c₀.2 ≤ n - 2)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0) (b : K)
    (hfac : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      TDomainFactorisation G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hlead : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hcut : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))
    (hinv : LowerCyclicInvariance G q Q n c₀) :
    CyclicCutResidueIdentity G q Q n c₀ := by
  have hc1 := one_le_of_cseg_length hT3
  obtain ⟨-, hTnd, hTb, -⟩ := cseg_facts n c₀ hc1 hc2
  exact cyclicCutResidueIdentity_of_rows G q Q n c₀ b hn4 hc1 hc2
    (offDomainRowZero_of_233 G q Q n hn4 _ hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut)
    hfac hlead hcut hord hinv

/-- **Node H at start `0` with N2(a) discharged.** For `c₀.1 = 0` the lower cyclic invariance is
234's `lowerCyclicInvariance_of_start_zero`. -/
theorem cyclicCutResidueIdentity_of_N2b_cyclic_rows_start_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (c₀ : ℕ × ℕ)
    (h0 : c₀.1 = 0) (hc2 : c₀.2 ≤ n - 2)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0) (b : K)
    (hfac : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      TDomainFactorisation G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hlead : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hcut : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) :
    CyclicCutResidueIdentity G q Q n c₀ :=
  cyclicCutResidueIdentity_of_N2b_cyclic_rows G q Q n hn4 c₀ hc2 hTodd hT3 hsymm hKnull hhard
    hTcut b hfac hlead hcut hord
    (lowerCyclicInvariance_of_start_zero G q Q n c₀ hn4 h0 (one_le_of_cseg_length hT3) hc2)

end

end

end YMEYM.KLTRowDictionary241
