import YMEYM.HardRowIdentities232
import YMEYM.KLTRowDictionary241

/-!
# 242 — dictionary from 232's hard-row identities to 234's `HardLeadingRowZero`/`HardCutRowZero`

Component 232 (`HardRowIdentities232`) proved the hard-row identities N3 (every non-cyclic block) and
N4 (`|T| = 3`, constant `s₀ a b · s₀ b c · s₀ c a`; any size with 232's `blockConstant` modulo the
first-moment identity `firstMoment = 0`) as list sums over `T.permutations'` at a column position
`L ++ σ ++ R`, at the 229 endpoint (`s₀ = s0 G q Q n`, `k₀ = k0 q Q n`, `B₀ = Matrix.toBilin' G`).
Component 234 (`HardCutRowReduction234`) states N3/N4 as the named `Prop`s `HardLeadingRowZero` and
`HardCutRowZero` over the contracted words `c ∈ cwords n T` with `Finset` sums over
`blockPerms n T c`. Component 241 (`KLTRowDictionary241`) classified the contracted words
(interior / anchored) and converted the `blockPerms` sums into list sums.

This file is the finite rearrangement between the two:

* AB1 (`hardLeadingRowZero_of_232`): N3 on every contracted word, every block size. Interior words
  are 232's column identity; on anchored words (`1 ∈ T`, `c = ([], R ++ [n − 1])`) both 029 rows
  vanish **termwise** (232 `rows_zero_of_root_block`: a non-cyclic block cannot start at the root).
* AB2 (`hardCutRowZero_of_232_three`): N4 at `|T| = 3` with 234's `e3 s₀ a₁ a₂ a₃` (definitionally
  232's `s₀ a₁ a₂ · s₀ a₂ a₃ · s₀ a₃ a₁`).
* AB3 (`nonCyclicCutVanishing_three_of_N2b`, `_spurious`): 229's `NonCyclicCutVanishing` (node D2)
  at `|T| = 3` from 234's N2(b) `TDomainFactorisation` alone (241 AA4 + AB1 + AB2); beyond the
  packet, the four 234 row `Prop`s themselves at `|T| = 3` from N2(b) alone (`rows_three_of_N2b`,
  `_spurious`: the conjunction consumed by 234 `nonCyclicCutVanishing_of_rows`).
* AB4: general `|T|` (`nonCyclicCutVanishing_of_N2b_N4`, N3 discharged; N4 kept); N4 with 232's
  `blockConstant` modulo 232's first-moment hypothesis (`hardCutRowZero_of_232_block`,
  `nonCyclicCutVanishing_of_N2b_firstMoment`) and unconditionally for singleton-side splits
  (`hardCutRowZero_of_232_single_side`, `nonCyclicCutVanishing_of_N2b_single_side`).

The shell hypothesis of 232 (`prop B₀ (T.map k₀) = 0`) and the cut hypothesis of 233/241
(`B₀ (T.map k₀).sum (T.map k₀).sum = 0`) are the same term up to unfolding `CayleyTrees.prop` and
`CayleyTrees.total` (`prop_map_k0_eq`, `rfl`); only the latter is a hypothesis here.

Pure rearrangement/composition: no new `def`, `Prop` or `structure`; hypotheses are a subset of
the union of 233's endpoint list (`H229'` of 241) and 232's `¬ CyclicBlock n T` (or 230's
`SpuriousClass` via 232 `not_cyclicBlock_of_spurious`), plus 232's own `hM1`/`hside` in the
`blockConstant` variants. Author-side development, not accepted. No paper statement is proved.
Theorem 1 of the paper remains OPEN.
-/

set_option autoImplicit false

namespace YMEYM.HardRowDictionary242

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234
open DiskActualPeriodSpecialization (actualPeriod)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)
open HardRowIdentities232 (CyclicBlock lowerPart upperPart firstMoment blockConstant)
open ShiftRootClassification230 (SpuriousClass)

/-! ### A. Label helpers -/

section

/-- An anchored ordering `1 :: τ` with `τ` a permutation of `T.erase 1` is a permutation of `T`. -/
theorem perm_cons_of_mem_erase_perms {T τ : List ℕ} (h1 : 1 ∈ T)
    (hτ : τ ∈ (T.erase 1).permutations') : (1 :: τ).Perm T :=
  ((List.mem_permutations'.mp hτ).cons 1).trans (List.perm_cons_erase h1).symm

/-- A non-cyclic block is nonempty (the empty list is a cyclic block, 232 `cyclicBlock_nil`). -/
theorem ne_nil_of_not_cyclicBlock {n : ℕ} {T : List ℕ} (hnc : ¬ CyclicBlock n T) : T ≠ [] := by
  rintro rfl
  exact hnc (HardRowIdentities232.cyclicBlock_nil n)

/-- The label facts carried by 230's `SpuriousClass` (via `HardOddClass`) for a repetition-free
list form of the channel: `4 ≤ N + 2`, labels in `1..N`, odd length, length at least `3`. -/
theorem spurious_facts {N : ℕ} {T : List ℕ} (hTnd : T.Nodup)
    (hsp : SpuriousClass N T.toFinset) :
    4 ≤ N + 2 ∧ (∀ i ∈ T, 1 ≤ i ∧ i ≤ N + 2 - 2) ∧ Odd T.length ∧ 3 ≤ T.length := by
  obtain ⟨⟨hsub, hodd, h3, hle⟩, -, -⟩ := hsp
  rw [List.toFinset_card_of_nodup hTnd] at hodd h3 hle
  refine ⟨by omega, fun i hi => ?_, hodd, h3⟩
  exact Finset.mem_Icc.mp (hsub (List.mem_toFinset.mpr hi))

end

/-! ### B. Endpoint dictionaries (232 hypotheses from 233's list) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **`hshell` = `hTcut`.** 232's shell condition `prop B₀ (T.map k₀) = 0` and 233's cut condition
`B₀ (T.map k₀).sum (T.map k₀).sum = 0` are the same term (`prop B w = B (total w) (total w)`,
`total w = w.sum`). -/
theorem prop_map_k0_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) :
    CayleyTrees.prop (Matrix.toBilin' G) (T.map (k0 q Q n)) =
      Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum :=
  rfl

omit [CharZero K] in
/-- 232's null-leg hypothesis on `T` at the endpoint, from 233's `hKnull` (232 `k0_hard`). -/
theorem null_k0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0) :
    ∀ i ∈ T, Matrix.toBilin' G (k0 q Q n i) (k0 q Q n i) = 0 := fun i hi => by
  rw [HardRowIdentities232.k0_hard q Q (hTb i hi).1 (hTb i hi).2]
  exact hKnull i (hTb i hi).1 (hTb i hi).2

omit [CharZero K] in
/-- 232's sub-block regularity `hreg` at the endpoint, from 223's `HardGenericExcept` (local copy of
the argument inside 232 `hardLeadingRow_zero_endpoint`, which is not a separate lemma there). -/
theorem hardReg_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset) :
    ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length → U.length % 2 = 1 →
      CayleyTrees.prop (Matrix.toBilin' G) (U.map (k0 q Q n)) ≠ 0 := by
  have hTle : T.length ≤ n - 2 := by
    rw [← List.toFinset_card_of_nodup hTnd]
    calc T.toFinset.card ≤ (Finset.Icc 1 (n - 2)).card :=
          Finset.card_le_card fun i hi => by
            rw [List.mem_toFinset] at hi
            exact Finset.mem_Icc.mpr (hTb i hi)
      _ = n - 2 := by simp
  intro U hU h3 hlt _
  obtain ⟨U', hp, hs⟩ := hU
  have hUnd : U.Nodup := hp.nodup_iff.mp (hTnd.sublist hs)
  have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hs.subset (hp.symm.subset hi))
  have hne : U.toFinset ≠ T.toFinset := by
    intro h
    have := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hUnd, List.toFinset_card_of_nodup hTnd] at this
    omega
  have hB := HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hUnd hUb
    (by omega) (by omega) hne
  have hmap : U.map (k0 q Q n) = U.map fun i => atZero (q i) :=
    List.map_congr_left fun i hi => HardRowIdentities232.k0_hard q Q (hUb i hi).1 (hUb i hi).2
  rw [prop_map_k0_eq, hmap]
  exact hB

omit [CharZero K] in
/-- On an anchored contracted word of a non-cyclic block both 029 rows vanish at every column
`τ ++ R` (`τ` a permutation of `T.erase 1`; 232 `rows_zero_of_root_block`). -/
theorem anchored_rows_zero (n : ℕ) (s : ℕ → ℕ → K) {T : List ℕ} (hnc : ¬ CyclicBlock n T)
    (h1 : 1 ∈ T) (R τ : List ℕ) (hτ : τ ∈ (T.erase 1).permutations') :
    K1row n s (τ ++ R) = 0 ∧ K3row n s (τ ++ R) = 0 :=
  HardRowIdentities232.rows_zero_of_root_block n s T hnc τ R (perm_cons_of_mem_erase_perms h1 hτ)

/-! ### C. AB1: N3 on every contracted word -/

/-- **AB1 (N3 in 234's form, every block size).** For a non-cyclic block `T` at the 229 endpoint,
234's `HardLeadingRowZero` holds on every contracted word: interior words by 232
`hardLeadingRow_zero_endpoint` (241 `sum_blockPerms_interior`), anchored words termwise
(`anchored_rows_zero`). -/
theorem hardLeadingRowZero_of_232 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) :
    ∀ c ∈ cwords n T, HardLeadingRowZero G q Q n T c := by
  intro c hc
  unfold HardLeadingRowZero
  rcases KLTRowDictionary241.cwords_cases hn4 (ne_nil_of_not_cyclicBlock hnc) hTb hc with
    ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · exact (KLTRowDictionary241.sum_blockPerms_interior hTnd hL fun t τ =>
        K1row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans
      (HardRowIdentities232.hardLeadingRow_zero_endpoint G q Q n hsymm hKnull T hTnd hTb hTcut
        hhard hnc L R)
  · refine (KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hR fun t τ =>
        K1row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).trans ?_
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    rw [(anchored_rows_zero n (s0 G q Q n) hnc h1 R τ hτ).1, zero_mul]

/-! ### D. AB2: N4 at `|T| = 3` -/

/-- **AB2 (N4 in 234's form, `|T| = 3`).** For a non-cyclic three-letter block at the 229 endpoint,
234's `HardCutRowZero` holds with 234's constant `e3 s₀ a₁ a₂ a₃` on every contracted word
(232 `hardCutRow_zero_endpoint` on interior words; anchored words termwise). No genericity. -/
theorem hardCutRowZero_of_232_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n [a₁, a₂, a₃]) :
    ∀ c ∈ cwords n [a₁, a₂, a₃],
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c := by
  intro c hc
  unfold HardCutRowZero e3
  rcases KLTRowDictionary241.cwords_cases hn4 (ne_nil_of_not_cyclicBlock hnc) hTb hc with
    ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · exact (KLTRowDictionary241.sum_blockPerms_interior hTnd hL fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          s0 G q Q n a₁ a₂ * s0 G q Q n a₂ a₃ * s0 G q Q n a₃ a₁ * K1row n (s0 G q Q n) t).trans
      (HardRowIdentities232.hardCutRow_zero_endpoint G q Q n hsymm hKnull a₁ a₂ a₃ hTnd hTb hTcut
        hnc L R)
  · refine (KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hR fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          s0 G q Q n a₁ a₂ * s0 G q Q n a₂ a₃ * s0 G q Q n a₃ a₁ * K1row n (s0 G q Q n) t).trans ?_
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1z, h3z⟩ := anchored_rows_zero n (s0 G q Q n) hnc h1 R τ hτ
    rw [h1z, h3z]
    ring

/-! ### E. AB3: node D2 at `|T| = 3` modulo N2(b) -/

/-- **AB3 (D2 at `|T| = 3` modulo N2(b)).** For a non-cyclic three-letter block at the 229
endpoint, 229's `NonCyclicCutVanishing` follows from 234's N2(b) `TDomainFactorisation` with the
constant `e3 s₀ a₁ a₂ a₃` alone (241 `nonCyclicCutVanishing_of_N2b_N3_N4_three` with N3 = AB1 and
N4 = AB2). -/
theorem nonCyclicCutVanishing_three_of_N2b (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n [a₁, a₂, a₃])
    (hfac : ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c) :
    NonCyclicCutVanishing G q Q n [a₁, a₂, a₃] :=
  KLTRowDictionary241.nonCyclicCutVanishing_of_N2b_N3_N4_three G q Q n hn4 a₁ a₂ a₃ hTnd hTb
    hsymm hKnull hhard hTcut hfac
    (hardLeadingRowZero_of_232 G q Q n hn4 _ hTnd hTb hsymm hKnull hhard hTcut hnc)
    (hardCutRowZero_of_232_three G q Q n hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hTcut hnc)

/-- **AB3, spurious-class form.** At `n = N + 2` (`N` even), for a three-letter list form of a 230
spurious hard class, 229's `NonCyclicCutVanishing` follows from N2(b) alone. Non-cyclicity is 232
`not_cyclicBlock_of_spurious`; `4 ≤ N + 2` and the label range are read off `SpuriousClass`. -/
theorem nonCyclicCutVanishing_three_of_N2b_spurious (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (N : ℕ) (hN : Even N) (a₁ a₂ a₃ : ℕ)
    (hTnd : [a₁, a₂, a₃].Nodup) (hsp : SpuriousClass N [a₁, a₂, a₃].toFinset)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ N + 2 - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) (N + 2)
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum
      ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum = 0)
    (hfac : ∀ c ∈ cwords (N + 2) [a₁, a₂, a₃],
      TDomainFactorisation G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c) :
    NonCyclicCutVanishing G q Q (N + 2) [a₁, a₂, a₃] := by
  obtain ⟨hn4, hTb, -, -⟩ := spurious_facts hTnd hsp
  exact nonCyclicCutVanishing_three_of_N2b G q Q (N + 2) hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hhard
    hTcut (HardRowIdentities232.not_cyclicBlock_of_spurious hN hTnd hsp) hfac

/-- **(Beyond the packet) the four D2 row `Prop`s of 234 at `|T| = 3` from N2(b) alone.** The
conjunction consumed by 234 `nonCyclicCutVanishing_of_rows` (and quantified by 239's `hrows`):
N2(a) by 241 `offDomainRowZero_of_233`, N3 by AB1, N4 by AB2; N2(b) is the hypothesis `hfac`. -/
theorem rows_three_of_N2b (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (a₁ a₂ a₃ : ℕ) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n [a₁, a₂, a₃])
    (hfac : ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c) :
    ∀ c ∈ cwords n [a₁, a₂, a₃], OffDomainRowZero G q Q n [a₁, a₂, a₃] c ∧
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c ∧
      HardLeadingRowZero G q Q n [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c := fun c hc =>
  ⟨KLTRowDictionary241.offDomainRowZero_of_233 G q Q n hn4 _ hTnd hTb ⟨1, rfl⟩ (le_refl 3) hsymm
      hKnull hhard hTcut c hc,
    hfac c hc,
    hardLeadingRowZero_of_232 G q Q n hn4 _ hTnd hTb hsymm hKnull hhard hTcut hnc c hc,
    hardCutRowZero_of_232_three G q Q n hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hTcut hnc c hc⟩

/-- **(Beyond the packet) spurious-class form of `rows_three_of_N2b`** (`n = N + 2`, `N` even). -/
theorem rows_three_of_N2b_spurious (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (N : ℕ) (hN : Even N) (a₁ a₂ a₃ : ℕ)
    (hTnd : [a₁, a₂, a₃].Nodup) (hsp : SpuriousClass N [a₁, a₂, a₃].toFinset)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ N + 2 - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) (N + 2)
      [a₁, a₂, a₃].toFinset)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum
      ([a₁, a₂, a₃].map (k0 q Q (N + 2))).sum = 0)
    (hfac : ∀ c ∈ cwords (N + 2) [a₁, a₂, a₃],
      TDomainFactorisation G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c) :
    ∀ c ∈ cwords (N + 2) [a₁, a₂, a₃], OffDomainRowZero G q Q (N + 2) [a₁, a₂, a₃] c ∧
      TDomainFactorisation G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c ∧
      HardLeadingRowZero G q Q (N + 2) [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q (N + 2) [a₁, a₂, a₃] (e3 (s0 G q Q (N + 2)) a₁ a₂ a₃) c := by
  obtain ⟨hn4, hTb, -, -⟩ := spurious_facts hTnd hsp
  exact rows_three_of_N2b G q Q (N + 2) hn4 a₁ a₂ a₃ hTnd hTb hsymm hKnull hhard hTcut
    (HardRowIdentities232.not_cyclicBlock_of_spurious hN hTnd hsp) hfac

/-! ### F. AB4: general `|T|` -/

/-- **AB4 (D2 for any odd `|T| ≥ 3` modulo N2(b) and N4).** N3 is discharged by AB1; 234's N2(b)
and N4 with one common constant `b` remain hypotheses (241 `nonCyclicCutVanishing_of_N2b_N3_N4`). -/
theorem nonCyclicCutVanishing_of_N2b_N4 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) (b : K)
    (hfac : ∀ c ∈ cwords n T, TDomainFactorisation G q Q n T b c)
    (hcut : ∀ c ∈ cwords n T, HardCutRowZero G q Q n T b c) :
    NonCyclicCutVanishing G q Q n T :=
  KLTRowDictionary241.nonCyclicCutVanishing_of_N2b_N3_N4 G q Q n hn4 T hTnd hTb hTodd hT3 hsymm
    hKnull hhard hTcut b hfac
    (hardLeadingRowZero_of_232 G q Q n hn4 T hTnd hTb hsymm hKnull hhard hTcut hnc) hcut

/-- **AB4, spurious-class form.** At `n = N + 2` (`N` even), for a repetition-free list form of a
230 spurious hard class: D2 from N2(b) and N4 (common constant `b`); `4 ≤ N + 2`, the label range,
`Odd |T|`, `3 ≤ |T|` and non-cyclicity are read off `SpuriousClass`. -/
theorem nonCyclicCutVanishing_of_N2b_N4_spurious (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (N : ℕ) (hN : Even N) (T : List ℕ) (hTnd : T.Nodup)
    (hsp : SpuriousClass N T.toFinset)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ N + 2 - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) (N + 2) T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q (N + 2))).sum (T.map (k0 q Q (N + 2))).sum = 0)
    (b : K) (hfac : ∀ c ∈ cwords (N + 2) T, TDomainFactorisation G q Q (N + 2) T b c)
    (hcut : ∀ c ∈ cwords (N + 2) T, HardCutRowZero G q Q (N + 2) T b c) :
    NonCyclicCutVanishing G q Q (N + 2) T := by
  obtain ⟨hn4, hTb, hTodd, hT3⟩ := spurious_facts hTnd hsp
  exact nonCyclicCutVanishing_of_N2b_N4 G q Q (N + 2) hn4 T hTnd hTb hTodd hT3 hsymm hKnull hhard
    hTcut (HardRowIdentities232.not_cyclicBlock_of_spurious hN hTnd hsp) b hfac hcut

/-- **N4 in 234's form with 232's `blockConstant`, modulo 232's first-moment identity.** For a
non-cyclic block at the 229 endpoint, 234's `HardCutRowZero` with `b = blockConstant n s₀ B₀ k₀ T`
holds on every contracted word, provided 232's named first moment vanishes at every hard label whose
split of `T` has two nonempty sides (`hM1`, verbatim 232 `hardCutRow_zero_block` at the endpoint). -/
theorem hardCutRowZero_of_232_block (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T)
    (hM1 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T →
        firstMoment n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T l = 0) :
    ∀ c ∈ cwords n T,
      HardCutRowZero G q Q n T (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c := by
  intro c hc
  unfold HardCutRowZero
  rcases KLTRowDictionary241.cwords_cases hn4 (ne_nil_of_not_cyclicBlock hnc) hTb hc with
    ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · exact (KLTRowDictionary241.sum_blockPerms_interior hTnd hL fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T *
            K1row n (s0 G q Q n) t).trans
      (HardRowIdentities232.hardCutRow_zero_block n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n)
        hsymm T hTnd hnc (null_k0 G q Q n T hTb hKnull) hTcut
        (hardReg_of_hard G q Q n T hTnd hTb hhard) hM1 L R)
  · refine (KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hR fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T *
            K1row n (s0 G q Q n) t).trans ?_
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1z, h3z⟩ := anchored_rows_zero n (s0 G q Q n) hnc h1 R τ hτ
    rw [h1z, h3z]
    ring

/-- **N4 in 234's form with 232's `blockConstant`, unconditionally for singleton-side splits.**
232's combinatorial hypothesis `hside` (every hard label whose split covers `T` leaves a singleton
on one side) replaces the first-moment hypothesis (232 `hardCutRow_zero_block_single_side`; the
table dictionary `hsk` is 232 `s0_eq`). -/
theorem hardCutRowZero_of_232_single_side (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T)
    (hside : ∀ l ∈ hardLabels n, (lowerPart T l ++ upperPart n T l).Perm T →
      (lowerPart T l).length = 1 ∨ (upperPart n T l).length = 1) :
    ∀ c ∈ cwords n T,
      HardCutRowZero G q Q n T (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c := by
  intro c hc
  unfold HardCutRowZero
  rcases KLTRowDictionary241.cwords_cases hn4 (ne_nil_of_not_cyclicBlock hnc) hTb hc with
    ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · exact (KLTRowDictionary241.sum_blockPerms_interior hTnd hL fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T *
            K1row n (s0 G q Q n) t).trans
      (HardRowIdentities232.hardCutRow_zero_block_single_side n (s0 G q Q n) (Matrix.toBilin' G)
        (k0 q Q n) hsymm T hTnd hnc (null_k0 G q Q n T hTb hKnull) hTcut
        (hardReg_of_hard G q Q n T hTnd hTb hhard)
        (fun i _ j _ => HardRowIdentities232.s0_eq G q Q n i j) hside L R)
  · refine (KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hR fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T *
            K1row n (s0 G q Q n) t).trans ?_
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1z, h3z⟩ := anchored_rows_zero n (s0 G q Q n) hnc h1 R τ hτ
    rw [h1z, h3z]
    ring

/-- **AB4 with 232's `blockConstant` (D2 modulo N2(b) and 232's first moment).** 229's
`NonCyclicCutVanishing` from N2(b) with `b = blockConstant n s₀ B₀ k₀ T` and 232's first-moment
hypothesis `hM1` (232 open obligation O1). -/
theorem nonCyclicCutVanishing_of_N2b_firstMoment (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T)
    (hM1 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T →
        firstMoment n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T l = 0)
    (hfac : ∀ c ∈ cwords n T, TDomainFactorisation G q Q n T
      (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c) :
    NonCyclicCutVanishing G q Q n T :=
  nonCyclicCutVanishing_of_N2b_N4 G q Q n hn4 T hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut hnc _
    hfac (hardCutRowZero_of_232_block G q Q n hn4 T hTnd hTb hsymm hKnull hhard hTcut hnc hM1)

/-- **AB4 with 232's `blockConstant` for singleton-side splits (D2 modulo N2(b) alone).** 229's
`NonCyclicCutVanishing` from N2(b) with `b = blockConstant n s₀ B₀ k₀ T` under 232's combinatorial
hypothesis `hside`. -/
theorem nonCyclicCutVanishing_of_N2b_single_side (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T)
    (hside : ∀ l ∈ hardLabels n, (lowerPart T l ++ upperPart n T l).Perm T →
      (lowerPart T l).length = 1 ∨ (upperPart n T l).length = 1)
    (hfac : ∀ c ∈ cwords n T, TDomainFactorisation G q Q n T
      (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c) :
    NonCyclicCutVanishing G q Q n T :=
  nonCyclicCutVanishing_of_N2b_N4 G q Q n hn4 T hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut hnc _
    hfac (hardCutRowZero_of_232_single_side G q Q n hn4 T hTnd hTb hsymm hKnull hhard hTcut hnc
      hside)

end

end

end YMEYM.HardRowDictionary242
