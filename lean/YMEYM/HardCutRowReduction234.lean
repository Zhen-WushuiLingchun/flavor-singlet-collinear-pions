import YMEYM.HardCutResidueFormula229
import YMEYM.DiskOrdinary
import YMEYM.DiskOrdinaryAllN

/-!
# 234 — reduction of nodes D2 and H to named row-level identities

Component 229 stated the remaining content of nodes D2 and H as two `Prop`s on the actual
objects: `NonCyclicCutVanishing G q Q n T` (the explicit hard-cut value vanishes) and
`CyclicCutResidueIdentity G q Q n c` (the 031 `hres` sewing shape). Task N decomposed both
numerically into row-level identities. This file proves the **kernel-checked reduction**:

* T1 (`cut_value_eq_neg_sum_groups`): the finite rearrangement of the explicit cut value
  `diskSourceCanonical n s₀ per₀ (cutColumn B₀ k₀ n T) = − Σ_c numer(c) · G_c` over the contracted
  words `c = (L₁, R)`, with `G_c = Σ_τ W(col c τ) · numer(τ)` and `W` the literal 029 column weight;
* T2: the row-level identities as named `Prop`s (type-checked, **not proved**, assumed only as
  explicit hypotheses of the bridges below; none mentions `cutColumn`, the cut value or a 229
  `Prop`);
* T3 (`nonCyclicCutVanishing_of_rows`): `NonCyclicCutVanishing ⇐` the row-level `Prop`s;
* T4 (`cyclicCutResidueIdentity_of_rows`): `CyclicCutResidueIdentity ⇐` the cyclic row-level
  `Prop`s, the lower ordinary zero and the lower cyclic invariance, via the proved relabelling
  bijection between contracted words and lower basis columns (`sum_cwords_low`), the proved
  identification `numer(c) = Cvec_low(low c)` (`cnumer_eq_Cvec`) and the proved cut value
  `− numer(T) · S_low − (b/3) · Ord_low` (`cut_value_eq_lower`); the lower cyclic invariance is
  proved for segments starting at the first hard label (`lowerCyclicInvariance_of_start_zero`).

Theorem 1 remains OPEN. Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.HardCutRowReduction234

noncomputable section

open DiskKernelRows HardCutResidueFormula229
open DiskActualPeriodSpecialization (actualPeriod)

/-! ### A. The column weight of the canonical source -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- The literal column weight of 029 `diskSourceCanonical`:
`W t = 2 K₃(t) + (1/3) Σ_r K₁(r) P₂(r, t)`. -/
def colWeight (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K) (t : List ℕ) : K :=
  2 * K3row n s t + (1 / 3 : K) * ((columns n).map fun r => K1row n s r * P2 r t).sum

omit [CharZero K] in
/-- Swapping two finite list sums. -/
theorem list_sum_comm {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → K) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

omit [CharZero K] in
/-- Swapping a finset sum and a list sum. -/
theorem finset_list_sum_comm {α β : Type*} (s : Finset α) (l : List β) (f : α → β → K) :
    ∑ a ∈ s, (l.map fun b => f a b).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **Unfolding lemma.** The canonical source is the column sum of the column weight. -/
theorem diskSourceCanonical_eq_sum_W (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K)
    (C : List ℕ → K) :
    diskSourceCanonical n s P2 C = ((columns n).map fun t => colWeight n s P2 t * C t).sum := by
  have hswap : ((columns n).map fun r =>
      K1row n s r * ((columns n).map fun r' => P2 r r' * C r').sum).sum =
      ((columns n).map fun t => ((columns n).map fun r => K1row n s r * P2 r t).sum * C t).sum := by
    have h1 : ((columns n).map fun r =>
        K1row n s r * ((columns n).map fun r' => P2 r r' * C r').sum) =
        (columns n).map fun r => ((columns n).map fun r' => K1row n s r * (P2 r r' * C r')).sum := by
      refine List.map_congr_left fun r _ => ?_
      rw [List.sum_map_mul_left]
    rw [h1, list_sum_comm]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    ring
  have hsplit : ((columns n).map fun t => colWeight n s P2 t * C t).sum =
      2 * ((columns n).map fun t => K3row n s t * C t).sum +
        (1 / 3 : K) * ((columns n).map fun t =>
          ((columns n).map fun r => K1row n s r * P2 r t).sum * C t).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [colWeight]
    ring
  rw [hsplit, diskSourceCanonical, hswap]
  ring

end

/-! ### B. Contracted words (label combinatorics) -/

section

/-- `c.1 ++ τ ++ c.2` is the root-last word `1 :: r ++ [n − 1]` of a basis column `r`. -/
abbrev ValidSplit (n : ℕ) (c : List ℕ × List ℕ) (τ : List ℕ) : Prop :=
  ∃ r ∈ columns n, c.1 ++ τ ++ c.2 = 1 :: r ++ [n - 1]

/-- The column whose root-last word is `c.1 ++ τ ++ c.2` (`col c τ` of Task N). -/
def col (c : List ℕ × List ℕ) (τ : List ℕ) : List ℕ := (c.1 ++ τ ++ c.2).tail.dropLast

/-- The permutations `τ` of `T` that fill the contracted word `c` to a column word. -/
def blockPerms (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : Finset (List ℕ) :=
  T.permutations'.toFinset.filter (ValidSplit n c)

/-- All prefix/suffix pairs of column words (a finite superset of the contracted words). -/
def splitCandidates (n : ℕ) : Finset (List ℕ × List ℕ) :=
  (columns n).toFinset.biUnion fun r =>
    ((Finset.range (n + 3)) ×ˢ (Finset.range (n + 3))).image fun ij =>
      ((1 :: r ++ [n - 1]).take ij.1, (1 :: r ++ [n - 1]).drop ij.2)

/-- The contracted words `c = (L₁, R)`: some permutation of `T` fills `c` to a column word. -/
def cwords (n : ℕ) (T : List ℕ) : Finset (List ℕ × List ℕ) :=
  (splitCandidates n).filter fun c => ∃ τ ∈ T.permutations', ValidSplit n c τ

/-- The block columns, as the union over contracted words. -/
def blockCols (n : ℕ) (T : List ℕ) : Finset (List ℕ) :=
  (cwords n T).biUnion fun c => (blockPerms n T c).image (col c)

/-- The basis columns are pairwise distinct (local copy of 037 `columns_nodup`). -/
theorem columns_nodup (n : ℕ) : (columns n).Nodup :=
  (List.permutations_perm_permutations' (hardLabels n)).nodup_iff.mp
    (List.nodup_permutations _ List.nodup_range')

theorem validSplit_col {n : ℕ} {c : List ℕ × List ℕ} {τ : List ℕ} (h : ValidSplit n c τ) :
    col c τ ∈ columns n ∧ c.1 ++ τ ++ c.2 = 1 :: col c τ ++ [n - 1] := by
  obtain ⟨r, hr, hw⟩ := h
  have hcol : col c τ = r := by
    unfold col
    rw [hw]
    simp
  rw [hcol]
  exact ⟨hr, hw⟩

theorem mem_blockPerms {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} {τ : List ℕ} :
    τ ∈ blockPerms n T c ↔ τ.Perm T ∧ ValidSplit n c τ := by
  simp only [blockPerms, Finset.mem_filter, List.mem_toFinset, List.mem_permutations']

theorem column_word_length {n : ℕ} {r : List ℕ} (hr : r ∈ columns n) :
    (1 :: r ++ [n - 1]).length ≤ n + 2 := by
  have h := (List.mem_permutations'.mp hr).length_eq
  simp only [hardLabels, List.length_range'] at h
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem mem_cwords {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} :
    c ∈ cwords n T ↔ ∃ τ ∈ T.permutations', ValidSplit n c τ := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    obtain ⟨τ, -, r, hr, hw⟩ := h
    have hlen := column_word_length hr
    rw [← hw] at hlen
    simp only [List.length_append] at hlen
    simp only [splitCandidates, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, List.mem_toFinset]
    refine ⟨r, hr, (c.1.length, c.1.length + τ.length), ⟨by omega, by omega⟩, ?_⟩
    rw [← hw]
    have e1 : (c.1 ++ τ ++ c.2).take c.1.length = c.1 := by
      rw [List.append_assoc, List.take_left]
    have e2 : (c.1 ++ τ ++ c.2).drop (c.1.length + τ.length) = c.2 := by
      rw [← List.length_append, List.drop_left]
    rw [e1, e2]

theorem blockCols_subset (n : ℕ) (T : List ℕ) : blockCols n T ⊆ (columns n).toFinset := by
  intro t ht
  simp only [blockCols, Finset.mem_biUnion, Finset.mem_image] at ht
  obtain ⟨c, -, τ, hτ, rfl⟩ := ht
  exact List.mem_toFinset.mpr (validSplit_col (mem_blockPerms.mp hτ).2).1

/-- Every column carrying a permutation of `T` as a contiguous block is a block column. -/
theorem mem_blockCols_of_split {n : ℕ} {T t L₁ τ R : List ℕ} (ht : t ∈ columns n)
    (hw : 1 :: t ++ [n - 1] = L₁ ++ τ ++ R) (hτ : τ.Perm T) :
    (L₁, R) ∈ cwords n T ∧ τ ∈ blockPerms n T (L₁, R) ∧ col (L₁, R) τ = t ∧
      t ∈ blockCols n T := by
  have hv : ValidSplit n (L₁, R) τ := ⟨t, ht, hw.symm⟩
  have hc : (L₁, R) ∈ cwords n T := mem_cwords.mpr ⟨τ, List.mem_permutations'.mpr hτ, hv⟩
  have hb : τ ∈ blockPerms n T (L₁, R) := mem_blockPerms.mpr ⟨hτ, hv⟩
  have hcol : col (L₁, R) τ = t := by
    unfold col
    simp only
    rw [← hw]
    simp
  refine ⟨hc, hb, hcol, ?_⟩
  simp only [blockCols, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨(L₁, R), hc, τ, hb, hcol⟩

theorem not_block_of_not_mem {n : ℕ} {T t : List ℕ} (ht : t ∈ columns n)
    (hnot : t ∉ blockCols n T) :
    ¬ ∃ L₁ τ R : List ℕ, 1 :: t ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T := by
  rintro ⟨L₁, τ, R, hw, hτ⟩
  exact hnot (mem_blockCols_of_split ht hw hτ).2.2.2

theorem col_injOn (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) :
    Set.InjOn (col c) (blockPerms n T c : Set (List ℕ)) := by
  intro τ hτ τ' hτ' h
  have h1 := (validSplit_col (mem_blockPerms.mp (Finset.mem_coe.mp hτ)).2).2
  have h2 := (validSplit_col (mem_blockPerms.mp (Finset.mem_coe.mp hτ')).2).2
  have h3 : c.1 ++ τ ++ c.2 = c.1 ++ τ' ++ c.2 := by
    rw [h1, h2, h]
  simpa only [List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq]
    using h3

/-- Distinct contracted words give disjoint sets of block columns (229 K3). -/
theorem blockCols_pairwiseDisjoint (n : ℕ) (T : List ℕ) (hn4 : 4 ≤ n) (hT : T ≠ []) :
    Set.PairwiseDisjoint (cwords n T : Set (List ℕ × List ℕ))
      (fun c => (blockPerms n T c).image (col c)) := by
  intro c _ c' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro t ht ht'
  simp only [Finset.mem_image] at ht ht'
  obtain ⟨τ, hτ, rfl⟩ := ht
  obtain ⟨τ', hτ', h⟩ := ht'
  obtain ⟨hp, hv⟩ := mem_blockPerms.mp hτ
  obtain ⟨hp', hv'⟩ := mem_blockPerms.mp hτ'
  obtain ⟨hm, hw⟩ := validSplit_col hv
  obtain ⟨-, hw'⟩ := validSplit_col hv'
  rw [h] at hw'
  obtain ⟨e1, -, e3⟩ := block_decomposition_unique hT (column_word_nodup_of_mem hn4 hm)
    hw.symm hw'.symm hp hp'
  exact hne (Prod.ext e1 e3)

/-- **Regrouping.** A sum over the block columns is a sum over contracted words and the
permutations filling them. -/
theorem sum_blockCols {M : Type*} [AddCommMonoid M] (n : ℕ) (T : List ℕ) (hn4 : 4 ≤ n)
    (hT : T ≠ []) (f : List ℕ → M) :
    ∑ t ∈ blockCols n T, f t = ∑ c ∈ cwords n T, ∑ τ ∈ blockPerms n T c, f (col c τ) := by
  rw [blockCols, Finset.sum_biUnion (blockCols_pairwiseDisjoint n T hn4 hT)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_image (col_injOn n T c)]

/-- A column sum whose summand vanishes off the block columns. -/
theorem sum_columns_eq_sum_blockCols {M : Type*} [AddCommMonoid M] (n : ℕ) (T : List ℕ)
    (f : List ℕ → M) (hf : ∀ t ∈ columns n, t ∉ blockCols n T → f t = 0) :
    ((columns n).map f).sum = ∑ t ∈ blockCols n T, f t := by
  rw [← List.sum_toFinset f (columns_nodup n)]
  refine (Finset.sum_subset (blockCols_subset n T) fun t ht hnot => ?_).symm
  exact hf t (List.mem_toFinset.mp ht) hnot

end

/-! ### C. T1: the explicit cut value as a sum over contracted words -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The Cayley numerator of the contracted word `c.1 ++ [Σ T] ++ c.2` (legs `k`). -/
def cnumer (B : LinearMap.BilinForm K V) (k : ℕ → V) (T : List ℕ) (c : List ℕ × List ℕ) : K :=
  CayleyTrees.numer B (c.1.map k ++ [(T.map k).sum] ++ c.2.map k)

/-- The group `G_c = Σ_τ W(col c τ) · numer(τ)`. -/
def groupW (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (T : List ℕ) (c : List ℕ × List ℕ) : K :=
  ∑ τ ∈ blockPerms n T c, colWeight n s P2 (col c τ) * CayleyTrees.numer B (τ.map k)

omit [CharZero K] in
/-- `cutColumn` at a block column `col c τ`. -/
theorem cutColumn_col (B : LinearMap.BilinForm K V) (k : ℕ → V) {n : ℕ} {T : List ℕ}
    {c : List ℕ × List ℕ} {τ : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hτ : τ ∈ blockPerms n T c) :
    cutColumn B k n T (col c τ) = -CayleyTrees.numer B (τ.map k) * cnumer B k T c := by
  obtain ⟨hperm, hv⟩ := mem_blockPerms.mp hτ
  obtain ⟨hmem, hw⟩ := validSplit_col hv
  rw [cutColumn_block B k hT (column_word_nodup_of_mem hn4 hmem) hw.symm hperm, cnumer,
    (hperm.map k).sum_eq]

/-- **T1, generic form.** -/
theorem canonical_cutColumn_eq (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K)
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (T : List ℕ) (hn4 : 4 ≤ n) (hT : T ≠ []) :
    diskSourceCanonical n s P2 (cutColumn B k n T) =
      -∑ c ∈ cwords n T, cnumer B k T c * groupW n s P2 B k T c := by
  rw [diskSourceCanonical_eq_sum_W]
  rw [sum_columns_eq_sum_blockCols n T _ fun t ht hnot => by
    rw [cutColumn_nonblock B k (not_block_of_not_mem ht hnot), mul_zero]]
  rw [sum_blockCols n T hn4 hT, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [groupW, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [cutColumn_col B k hn4 hT hτ]
  ring

/-- `G_c = 2 A3_c + (1/3) Σ_r K₁(r) B_{r,c}` (sum swap). -/
theorem groupW_eq (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K)
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (T : List ℕ) (c : List ℕ × List ℕ) :
    groupW n s P2 B k T c =
      2 * (∑ τ ∈ blockPerms n T c, K3row n s (col c τ) * CayleyTrees.numer B (τ.map k)) +
        (1 / 3 : K) * ((columns n).map fun r => K1row n s r *
          ∑ τ ∈ blockPerms n T c, P2 r (col c τ) * CayleyTrees.numer B (τ.map k)).sum := by
  have hswap : ∑ τ ∈ blockPerms n T c, ((columns n).map fun r =>
      K1row n s r * P2 r (col c τ)).sum * CayleyTrees.numer B (τ.map k) =
      ((columns n).map fun r => K1row n s r *
        ∑ τ ∈ blockPerms n T c, P2 r (col c τ) * CayleyTrees.numer B (τ.map k)).sum := by
    have h1 : ∀ τ ∈ blockPerms n T c, ((columns n).map fun r =>
        K1row n s r * P2 r (col c τ)).sum * CayleyTrees.numer B (τ.map k) =
        ((columns n).map fun r =>
          K1row n s r * (P2 r (col c τ) * CayleyTrees.numer B (τ.map k))).sum := by
      intro τ _
      rw [← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      ring
    rw [Finset.sum_congr rfl h1, finset_list_sum_comm]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [Finset.mul_sum]
  rw [groupW, ← hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [colWeight]
  ring

end

/-! ### D. T1 on the actual objects -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **T1.** The explicit cut value of 229 (`s₀`, `per₀ = actualPeriod K n s₀`, `B₀`, `k₀`) is
`− Σ_c numer(c) · G_c` over the contracted words. Only `4 ≤ n` and `T ≠ []` are used. -/
theorem cut_value_eq_neg_sum_groups (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hn4 : 4 ≤ n) (hT : T ≠ []) :
    diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
        (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T) =
      -∑ c ∈ cwords n T, cnumer (Matrix.toBilin' G) (k0 q Q n) T c *
        groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G)
          (k0 q Q n) T c :=
  canonical_cutColumn_eq n _ _ _ _ T hn4 hT

end

/-! ### E. The Z-factorised lower configuration (Task N §3, `lowerfit.py` `lowlab`) -/

section

/-- The hard word of the contracted configuration, in upper labels, with the marker `0` for the
contracted leg `K_T`: the standard word `(1, …, n − 2)` with the letters of `T` deleted and `0`
put at the position of `min T`. (Leg `1` stays first when `1 ∉ T`; `K_T` is first when
`1 ∈ T`.) -/
def lowerWord (n : ℕ) (T : List ℕ) : List ℕ :=
  (DiskSource.stdWord n).filterMap fun u =>
    if u ∈ T then (if ∀ v ∈ T, u ≤ v then some 0 else none) else some u

/-- The lower multiplicity `n' = n − |T| + 1`. -/
def lowerN (n : ℕ) (T : List ℕ) : ℕ := n - T.length + 1

/-- Upper label (or the marker `0`) ↦ lower label: one plus its position in `lowerWord`; the
half-parent `n − 1` ↦ `n' − 1`. -/
def relab (n : ℕ) (T : List ℕ) (u : ℕ) : ℕ :=
  if u = n - 1 then lowerN n T - 1 else (lowerWord n T).idxOf u + 1

/-- The lower basis column of a contracted word `c`: relabel `c.1 ++ [K_T] ++ c.2` and strip
the first and the last letter. -/
def low (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : List ℕ :=
  ((c.1 ++ [0] ++ c.2).map (relab n T)).tail.dropLast

end

section

variable {K : Type*} [Field K] {ι : Type*}

/-- The endpoint hard legs of the lower configuration: `K_T = Σ_{i ∈ T} k₀ i` at the marker,
`k₀ u` elsewhere. -/
def lowerLegs (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) :
    List (ι → K) :=
  (lowerWord n T).map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lower endpoint Mandelstam table (029 `mandelstam` of the lower legs, same parent). -/
def sLow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (T : List ℕ) : ℕ → ℕ → K :=
  DiskSource.mandelstam (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
    (ChiralSoftRegular.atZero Q) (lowerN n T)

/-- The lower actual period `per_low(c', c)` (081/083 `actualPeriod` at `n'`, table `sLow`). -/
def perLow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (T : List ℕ) (c' c : List ℕ × List ℕ) : K :=
  actualPeriod K (lowerN n T) (sLow G q Q n T) (low n T c') (low n T c)

end

/-! ### F. T2: the row-level identities as named `Prop`s (NOT proved)

Each is a statement about `s₀ = s0 G q Q n`, the 029 rows, `Smat`, `per₀ = actualPeriod K n s₀`,
the Cayley numerators of the blocks and (for the factorised forms) the lower configuration of
section E. None mentions `cutColumn`, the cut value or a 229 `Prop`. They are hypotheses of the
bridges of sections G and J only. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **N1 (KLT cut annihilation; open).** For every row word `γ`, the literal 029 KLT kernel
annihilates the cut vector of the contracted word `c`:
`Σ_τ Smat n s₀ γ (col c τ) · numer(τ) = 0` (the orientation contracted by `P2BG = Σ Z2·Smat`). -/
def KLTCutAnnihilation (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : Prop :=
  ∀ γ ∈ columns n, ∑ τ ∈ blockPerms n T c,
    DiskPeriodBG.Smat n (s0 G q Q n) γ (col c τ) *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) = 0

/-- **N2(a) (off-domain rows; open).** On every support row `r` (`K₁(r) ≠ 0`) that carries no
permutation of `T` as a contiguous block, the period contraction `B_{r,c}` vanishes. -/
def OffDomainRowZero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : Prop :=
  ∀ r ∈ columns n, K1row n (s0 G q Q n) r ≠ 0 →
    (¬ ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T) →
      ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) = 0

/-- **N2(b) (T-domain factorisation; open).** On a support row `col c' σ` of the class `c'`,
`B_{col c' σ, c} = numer(σ) · per_low(c', c) + [c' = c] · b` (`b = e3_T` for `|T| = 3`). -/
def TDomainFactorisation (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) : Prop :=
  ∀ c' ∈ cwords n T, ∀ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) ≠ 0 →
    ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) * perLow G q Q n T c' c +
        if c' = c then b else 0

/-- **N3 (hard leading row; open).** `Σ_σ K₁(col c σ) · numer(σ) = 0`. -/
def HardLeadingRowZero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c, K1row n (s0 G q Q n) (col c σ) *
    CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) = 0

/-- **N4 (hard cut row; open).** `Σ_σ (6 K₃(col c σ) · numer(σ) + b · K₁(col c σ)) = 0`. -/
def HardCutRowZero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c, (6 * K3row n (s0 G q Q n) (col c σ) *
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
    b * K1row n (s0 G q Q n) (col c σ)) = 0

/-- The `|T| = 3` diagonal constant `e3_T = s_ab s_bc s_ca` of Task N (for `T = [a, b, c]`). -/
def e3 (s : ℕ → ℕ → K) (a b c : ℕ) : K := s a b * s b c * s c a

/-- **Cyclic N3 (F4; open).** For a cyclic block `T` the hard leading row factorises through
the lower configuration: `Σ_σ K₁(col c σ) · numer(σ) = numer(T) · K₁_low(low c)`. -/
def CyclicLeadingRow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c, K1row n (s0 G q Q n) (col c σ) *
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) =
    CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
      K1row (lowerN n T) (sLow G q Q n T) (low n T c)

/-- **Cyclic N4 (F6; open).** `Σ_σ (2 K₃(col c σ) · numer(σ) + (b/3) K₁(col c σ)) =
2 numer(T) · K₃_low(low c) + (b/3) K₁_low(low c)`. -/
def CyclicCutRow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) : Prop :=
  ∑ σ ∈ blockPerms n T c, (2 * K3row n (s0 G q Q n) (col c σ) *
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
    b / 3 * K1row n (s0 G q Q n) (col c σ)) =
    2 * CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
        K3row (lowerN n T) (sLow G q Q n T) (low n T c) +
      b / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c)

/-- **Lower ordinary zero (F7; open).** The 032 ordinary source of the Z-factorised lower
configuration vanishes. -/
def LowerOrdinaryZero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) : Prop :=
  DiskOrdinary.diskOrdinarySource (Matrix.toBilin' G)
    (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q) (lowerN n T) = 0

/-- **Lower cyclic invariance (open for `c₀.1 ≠ 0`).** The actual disk source of the Z-factorised
lower configuration of the cyclic block `cseg (stdWord n) c₀` equals the actual disk source of
229's contracted configuration `(K_T :: R₀)` (a rotation of the lower hard legs). Proved for
`c₀.1 = 0` (`lowerCyclicInvariance_of_start_zero`). -/
def LowerCyclicInvariance (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) : Prop :=
  DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
      (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
      (DiskShiftFamily.kOfList (lowerLegs q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)))
      (ChiralSoftRegular.atZero Q) (lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) =
    DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
      (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
      (DiskShiftFamily.kOfList
        (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum ::
          (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map (k0 q Q n)))
      (ChiralSoftRegular.atZero Q) (n - c₀.2 + 1)

end

/-! ### G. T3: the D2 bridge -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Row assembly.** Under N2(a) and N2(b) the period part of the group `c` is
`VB_c = Σ_{c'} per_low(c', c) · A1_{c'} + b · K1Σ_c`. -/
theorem rowContraction_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ)
    (hn4 : 4 ≤ n) (hT : T ≠ []) (hc : c ∈ cwords n T)
    (hoff : OffDomainRowZero G q Q n T c) (hfac : TDomainFactorisation G q Q n T b c) :
    ((columns n).map fun r => K1row n (s0 G q Q n) r *
      ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) r (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum =
    ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
        ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
      b * ∑ σ ∈ blockPerms n T c, K1row n (s0 G q Q n) (col c σ) := by
  have hoffcol : ∀ t ∈ columns n, t ∉ blockCols n T →
      K1row n (s0 G q Q n) t *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) t (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) = 0 := by
    intro t ht hnot
    by_cases h0 : K1row n (s0 G q Q n) t = 0
    · rw [h0, zero_mul]
    · rw [hoff t ht h0 (not_block_of_not_mem ht hnot), mul_zero]
  have hterm : ∀ c' ∈ cwords n T, ∀ σ ∈ blockPerms n T c',
      K1row n (s0 G q Q n) (col c' σ) *
        ∑ τ ∈ blockPerms n T c, actualPeriod K n (s0 G q Q n) (col c' σ) (col c τ) *
          CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      perLow G q Q n T c' c * (K1row n (s0 G q Q n) (col c' σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n))) +
        (if c' = c then b else 0) * K1row n (s0 G q Q n) (col c' σ) := by
    intro c' hc' σ hσ
    by_cases h0 : K1row n (s0 G q Q n) (col c' σ) = 0
    · rw [h0]
      ring
    · rw [hfac c' hc' σ hσ h0]
      ring
  rw [sum_columns_eq_sum_blockCols n T _ hoffcol, sum_blockCols n T hn4 hT,
    Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl (hterm c' hc')]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (cwords n T) c]
  simp only [hc, ↓reduceIte]

/-- **Group vanishing.** N2(a), N2(b) at `c`, N3 on every contracted word and N4 at `c` give
`G_c = 0`. -/
theorem groupW_zero_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ)
    (hn4 : 4 ≤ n) (hT : T ≠ []) (hc : c ∈ cwords n T)
    (hoff : OffDomainRowZero G q Q n T c) (hfac : TDomainFactorisation G q Q n T b c)
    (hlead : ∀ c' ∈ cwords n T, HardLeadingRowZero G q Q n T c')
    (hcut : HardCutRowZero G q Q n T b c) :
    groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      0 := by
  rw [groupW_eq, rowContraction_eq G q Q n T b c hn4 hT hc hoff hfac]
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) = 0 := by
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have h := hlead c' hc'
    unfold HardLeadingRowZero at h
    rw [h, mul_zero]
  rw [hA1, zero_add]
  unfold HardCutRowZero at hcut
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hcut
  linear_combination (1 / 3 : K) * hcut

/-- **T3 (the D2 bridge).** If, on every contracted word, N2(a), N2(b) (with one diagonal
constant `b`), N3 and N4 hold, then 229's `NonCyclicCutVanishing` holds. -/
theorem nonCyclicCutVanishing_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c ∧ TDomainFactorisation G q Q n T b c ∧
      HardLeadingRowZero G q Q n T c ∧ HardCutRowZero G q Q n T b c) :
    NonCyclicCutVanishing G q Q n T := by
  unfold NonCyclicCutVanishing
  rw [cut_value_eq_neg_sum_groups G q Q n T hn4 hT, Finset.sum_eq_zero, neg_zero]
  intro c hc
  rw [groupW_zero_of_rows G q Q n T b c hn4 hT hc (h c hc).1 (h c hc).2.1
    (fun c' hc' => (h c' hc').2.2.1) (h c hc).2.2.2, mul_zero]

/-- **T3, packet form.** The same bridge with the packet's conjunct list, including N1
(`KLTCutAnnihilation`). N1 is **not used** by the kernel proof: it is the conjectured route to
N2(a) (`OffDomainRowZero`), which is kept as its own named `Prop` because the frozen 138/172/083
statements do not compose literally at the cut table (see README, "N2(a) from N1"). -/
theorem nonCyclicCutVanishing_of_packet_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (h : ∀ c ∈ cwords n T, KLTCutAnnihilation G q Q n T c ∧ TDomainFactorisation G q Q n T b c ∧
      HardLeadingRowZero G q Q n T c ∧ HardCutRowZero G q Q n T b c ∧
      OffDomainRowZero G q Q n T c) :
    NonCyclicCutVanishing G q Q n T :=
  nonCyclicCutVanishing_of_rows G q Q n T b hn4 hT fun c hc =>
    ⟨(h c hc).2.2.2.2, (h c hc).2.1, (h c hc).2.2.1, (h c hc).2.2.2.1⟩

/-- **T3 at `|T| = 3`.** The diagonal constant is Task N's `e3_T = s_ab s_bc s_ca`. -/
theorem nonCyclicCutVanishing_of_rows_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n)
    (h : ∀ c ∈ cwords n [a₁, a₂, a₃], OffDomainRowZero G q Q n [a₁, a₂, a₃] c ∧
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c ∧
      HardLeadingRowZero G q Q n [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c) :
    NonCyclicCutVanishing G q Q n [a₁, a₂, a₃] :=
  nonCyclicCutVanishing_of_rows G q Q n _ _ hn4 (List.cons_ne_nil _ _) h

end

/-! ### H. The lower configuration: label combinatorics (proved) -/

section

/-- The letter map of `lowerWord`. -/
def lowerFun (T : List ℕ) (u : ℕ) : Option ℕ :=
  if u ∈ T then (if ∀ v ∈ T, u ≤ v then some 0 else none) else some u

theorem lowerWord_eq_filterMap (n : ℕ) (T : List ℕ) :
    lowerWord n T = (DiskSource.stdWord n).filterMap (lowerFun T) := rfl

/-- The first letter of the lower word: the marker `0` if `1 ∈ T`, otherwise `1`. -/
def lowHead (T : List ℕ) : ℕ := if 1 ∈ T then 0 else 1

theorem lowHead_of_mem {T : List ℕ} (h : 1 ∈ T) : lowHead T = 0 := by
  unfold lowHead
  split_ifs
  rfl

theorem lowHead_of_not_mem {T : List ℕ} (h : 1 ∉ T) : lowHead T = 1 := by
  unfold lowHead
  split_ifs
  rfl

theorem lowerFun_eq_some {T : List ℕ} {a b : ℕ} :
    lowerFun T a = some b ↔ (a ∈ T ∧ (∀ v ∈ T, a ≤ v) ∧ b = 0) ∨ (a ∉ T ∧ b = a) := by
  unfold lowerFun
  split_ifs with h1 h2
  · constructor
    · intro h
      exact Or.inl ⟨h1, h2, (Option.some.inj h).symm⟩
    · rintro (⟨-, -, rfl⟩ | ⟨h, -⟩)
      · rfl
      · exact absurd h1 h
  · constructor
    · intro h
      cases h
    · rintro (⟨-, h, -⟩ | ⟨h, -⟩)
      · exact absurd h h2
      · exact absurd h1 h
  · constructor
    · intro h
      exact Or.inr ⟨h1, (Option.some.inj h).symm⟩
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · exact absurd h h1
      · rfl

theorem stdWord_nodup (n : ℕ) : (DiskSource.stdWord n).Nodup :=
  List.Nodup.map (fun a b (h : a + 1 = b + 1) => by omega) List.nodup_range

theorem mem_stdWord_iff {n i : ℕ} : i ∈ DiskSource.stdWord n ↔ 1 ≤ i ∧ i ≤ n - 2 := by
  simp only [DiskSource.stdWord, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨i - 1, by omega, by omega⟩

theorem length_stdWord (n : ℕ) : (DiskSource.stdWord n).length = n - 2 := by
  simp [DiskSource.stdWord]

theorem stdWord_eq_cons {n : ℕ} (hn : 3 ≤ n) : DiskSource.stdWord n = 1 :: hardLabels n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 2 = m + 1 := by omega
  have e2 : m + 3 - 3 = m := by omega
  rw [DiskSource.stdWord, hardLabels, e1, e2, List.range_succ_eq_map, List.range'_eq_map_range]
  simp only [List.map_cons, List.map_map, zero_add]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

theorem exists_min_mem {T : List ℕ} (hT : T ≠ []) : ∃ m ∈ T, ∀ v ∈ T, m ≤ v := by
  have hne : T.toFinset.Nonempty := (List.toFinset_nonempty_iff T).mpr hT
  refine ⟨T.toFinset.min' hne, List.mem_toFinset.mp (Finset.min'_mem _ hne), fun v hv => ?_⟩
  exact Finset.min'_le _ _ (List.mem_toFinset.mpr hv)

theorem mem_lowerWord {n : ℕ} {T : List ℕ} (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    {u : ℕ} : u ∈ lowerWord n T ↔ u = 0 ∨ (u ∈ DiskSource.stdWord n ∧ u ∉ T) := by
  rw [lowerWord_eq_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hfa⟩
    rcases lowerFun_eq_some.mp hfa with ⟨-, -, rfl⟩ | ⟨haT, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ha, haT⟩
  · rintro (rfl | ⟨hu, huT⟩)
    · obtain ⟨m, hm, hmin⟩ := exists_min_mem hT
      exact ⟨m, mem_stdWord_iff.mpr (hTb m hm), lowerFun_eq_some.mpr (Or.inl ⟨hm, hmin, rfl⟩)⟩
    · exact ⟨u, hu, lowerFun_eq_some.mpr (Or.inr ⟨huT, rfl⟩)⟩

theorem le_of_mem_lowerWord {n : ℕ} {T : List ℕ} {u : ℕ} (hu : u ∈ lowerWord n T) :
    u ≤ n - 2 := by
  rw [lowerWord_eq_filterMap, List.mem_filterMap] at hu
  obtain ⟨a, ha, hfa⟩ := hu
  rcases lowerFun_eq_some.mp hfa with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
  · omega
  · exact (mem_stdWord_iff.mp ha).2

/-- `filterMap` of a list without repetitions is without repetitions if the map is injective on
the letters of the list. -/
theorem nodup_filterMap_of_injOn {α β : Type*} (f : α → Option β) {l : List α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 fun x hx y hy b h1 h2 =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b h1 h2
    rw [List.filterMap_cons]
    rcases hfa : f a with _ | b
    · exact ih'
    · refine List.nodup_cons.mpr ⟨fun hb => ?_, ih'⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      have e := hf a (by simp) a' (List.mem_cons_of_mem _ ha') b hfa hfa'
      exact hl.1 (by rw [e]; exact ha')

theorem lowerWord_nodup (n : ℕ) (T : List ℕ) : (lowerWord n T).Nodup := by
  rw [lowerWord_eq_filterMap]
  refine nodup_filterMap_of_injOn _ (stdWord_nodup n) fun a ha a' ha' b h1 h2 => ?_
  have ha1 := (mem_stdWord_iff.mp ha).1
  have ha1' := (mem_stdWord_iff.mp ha').1
  rcases lowerFun_eq_some.mp h1 with ⟨haT, hm, rfl⟩ | ⟨haT, rfl⟩ <;>
    rcases lowerFun_eq_some.mp h2 with ⟨haT', hm', hb⟩ | ⟨haT', hb⟩
  · exact le_antisymm (hm a' haT') (hm' a haT)
  · omega
  · omega
  · omega

/-- The letters of the standard word that lie in `T` are a permutation of `T`. -/
theorem filter_mem_perm {n : ℕ} {T : List ℕ} (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    ((DiskSource.stdWord n).filter fun u => decide (u ∈ T)).Perm T := by
  refine (List.perm_ext_iff_of_nodup ((stdWord_nodup n).filter _) hTnd).mpr fun a => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_stdWord_iff.mpr (hTb a h), h⟩

theorem stdWord_perm_split {n : ℕ} {T : List ℕ} (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    (T ++ (DiskSource.stdWord n).filter fun u => !decide (u ∈ T)).Perm
      (DiskSource.stdWord n) :=
  ((filter_mem_perm hTnd hTb).symm.append_right _).trans (List.filter_append_perm _ _)

theorem lowerWord_perm {n : ℕ} {T : List ℕ} (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    (lowerWord n T).Perm (0 :: (DiskSource.stdWord n).filter fun u => !decide (u ∈ T)) := by
  refine (List.perm_ext_iff_of_nodup (lowerWord_nodup n T) ?_).mpr fun a => ?_
  · refine List.nodup_cons.mpr ⟨fun h => ?_, (stdWord_nodup n).filter _⟩
    have := (mem_stdWord_iff.mp (List.mem_filter.mp h).1).1
    omega
  · rw [mem_lowerWord hT hTb]
    simp [List.mem_filter]

theorem length_le_of_labels {n : ℕ} {T : List ℕ} (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) : T.length ≤ n - 2 := by
  have h1 := (filter_mem_perm hTnd hTb).length_eq
  have h2 := List.length_filter_le (fun u => decide (u ∈ T)) (DiskSource.stdWord n)
  rw [length_stdWord] at h2
  exact h1.symm.le.trans h2

theorem lowerWord_length {n : ℕ} {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    (lowerWord n T).length = lowerN n T - 2 := by
  have h1 := (lowerWord_perm hT hTb).length_eq
  have h2 := (stdWord_perm_split hTnd hTb).length_eq
  have h3 := length_stdWord n
  have h4 := length_le_of_labels hTnd hTb
  have h5 : 0 < T.length := List.length_pos_iff.mpr hT
  simp only [List.length_cons, List.length_append] at h1 h2
  unfold lowerN
  omega

theorem three_le_lowerN {n : ℕ} {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) : 3 ≤ lowerN n T := by
  have := length_le_of_labels hTnd hTb
  have h5 : 0 < T.length := List.length_pos_iff.mpr hT
  unfold lowerN
  omega

theorem lowerWord_eq_cons {n : ℕ} {T : List ℕ} (hn : 3 ≤ n)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    lowerWord n T = lowHead T :: (hardLabels n).filterMap (lowerFun T) := by
  rw [lowerWord_eq_filterMap, stdWord_eq_cons hn, List.filterMap_cons]
  have h : lowerFun T 1 = some (lowHead T) := by
    unfold lowerFun lowHead
    split_ifs with h1 h2
    · rfl
    · exact absurd (fun v hv => (hTb v hv).1) h2
    · rfl
  rw [h]

theorem lowHead_mem {n : ℕ} {T : List ℕ} (hn : 3 ≤ n) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    lowHead T ∈ lowerWord n T := by
  rw [lowerWord_eq_cons hn hTb]
  exact List.mem_cons_self

theorem relab_of_mem {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) {u : ℕ} (hu : u ∈ lowerWord n T) :
    relab n T u = (lowerWord n T).idxOf u + 1 := by
  have := le_of_mem_lowerWord hu
  unfold relab
  split_ifs with h
  · omega
  · rfl

theorem relab_lowHead {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    relab n T (lowHead T) = 1 := by
  rw [relab_of_mem hn4 (lowHead_mem (by omega) hTb), lowerWord_eq_cons (by omega) hTb,
    List.idxOf_cons_self]

theorem relab_injOn {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) {u v : ℕ} (hu : u ∈ lowerWord n T)
    (hv : v ∈ lowerWord n T) (h : relab n T u = relab n T v) : u = v := by
  rw [relab_of_mem hn4 hu, relab_of_mem hn4 hv] at h
  exact (List.idxOf_inj hu).mp (by omega)

theorem lowerWord_map_relab {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    (lowerWord n T).map (relab n T) = DiskSource.stdWord (lowerN n T) := by
  have hlen := lowerWord_length hT hTnd hTb
  apply List.ext_getElem
  · simp [DiskSource.stdWord, hlen]
  · intro i h1 h2
    rw [List.getElem_map, relab_of_mem hn4 (List.getElem_mem _),
      (lowerWord_nodup n T).idxOf_getElem]
    simp [DiskSource.stdWord]

theorem not_mem_of_nodup_middle {α : Type*} {a : α} {A B : List α} (h : (A ++ a :: B).Nodup) :
    a ∉ A ∧ a ∉ B := by
  have h' := List.perm_middle.nodup_iff.mp h
  rw [List.nodup_cons, List.mem_append, not_or] at h'
  exact h'.1

theorem append_cons_inj {α : Type*} {a : α} {A A' B B' : List α} (hA : a ∉ A) (hA' : a ∉ A')
    (h : A ++ a :: B = A' ++ a :: B') : A = A' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => simpa using h
    | cons x A' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (List.mem_cons.mpr (Or.inl h.1)) hA'
  | cons x A ih =>
    cases A' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (List.mem_cons.mpr (Or.inl h.1.symm)) hA
    | cons y A' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e, h'⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun hm => hA (List.mem_cons_of_mem _ hm))
        (fun hm => hA' (List.mem_cons_of_mem _ hm)) h'
      exact ⟨by rw [e, h1], h2⟩

theorem map_eq_map_injOn {α β : Type*} (f : α → β) (s : List α) {l₁ l₂ : List α}
    (h₁ : ∀ a ∈ l₁, a ∈ s) (h₂ : ∀ a ∈ l₂, a ∈ s)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (h : l₁.map f = l₂.map f) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a (h₁ a (by simp)) b (h₂ b (by simp)) h.1,
        ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
          (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h.2]

theorem mem_columns_of_perm {n : ℕ} (hn : 3 ≤ n) {r : List ℕ}
    (h : (1 :: r).Perm (DiskSource.stdWord n)) : r ∈ columns n := by
  rw [stdWord_eq_cons hn] at h
  exact List.mem_permutations'.mpr ((List.perm_cons 1).mp h)

/-- **Decomposition of a contracted word.** `c = (L₁, R ++ [n − 1])`, and the lower word
`L₁ ++ 0 :: R` (marker `0` for `K_T`) is a permutation of `lowerWord n T` with the same first
letter `lowHead T`. -/
theorem cwords_decomp {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc : c ∈ cwords n T) :
    ∃ R Y : List ℕ, c.2 = R ++ [n - 1] ∧ c.1 ++ 0 :: R = lowHead T :: Y ∧
      (lowHead T :: Y).Perm (lowerWord n T) := by
  obtain ⟨τ, hτ, r, hr, hw⟩ := mem_cwords.mp hc
  have hτp : τ.Perm T := List.mem_permutations'.mp hτ
  have hτne : τ ≠ [] := by
    rintro rfl
    exact hT hτp.nil_eq.symm
  have hx : n - 1 ∉ τ := fun h => by
    have := (hTb _ (hτp.subset h)).2
    omega
  obtain ⟨R, hR, hW⟩ := split_last hw.symm hτne hx
  have hrp : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hWp : (c.1 ++ τ ++ R).Perm (DiskSource.stdWord n) := by
    rw [← hW, stdWord_eq_cons (by omega)]
    exact hrp.cons 1
  have hWnd : (c.1 ++ τ ++ R).Nodup := hWp.nodup_iff.mpr (stdWord_nodup n)
  have h0 : (c.1 ++ τ ++ R).Perm (τ ++ (c.1 ++ R)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right R
  have hF : (c.1 ++ R).Perm ((DiskSource.stdWord n).filter fun u => !decide (u ∈ T)) := by
    have h1 := (h0.symm.trans (hWp.trans (stdWord_perm_split hTnd hTb).symm)).trans
      (hτp.symm.append_right _)
    exact (List.perm_append_left_iff τ).mp h1
  have hYp : (c.1 ++ 0 :: R).Perm (lowerWord n T) :=
    List.perm_middle.trans ((hF.cons 0).trans (lowerWord_perm hT hTb).symm)
  rcases c with ⟨L₁, R₂⟩
  dsimp only at hR hW hWnd hYp ⊢
  cases L₁ with
  | nil =>
    rw [List.nil_append] at hW
    have h1τ : 1 ∈ τ := by
      obtain ⟨t, τ', rfl⟩ := List.exists_cons_of_ne_nil hτne
      simp only [List.cons_append, List.cons.injEq] at hW
      rw [hW.1]
      exact List.mem_cons_self
    have hh : lowHead T = 0 := lowHead_of_mem (hτp.subset h1τ)
    refine ⟨R, R, hR, ?_, ?_⟩
    · rw [hh]
      rfl
    · rw [hh]
      simpa using hYp
  | cons a L =>
    simp only [List.cons_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    have h1T : 1 ∉ T := by
      intro h
      have h1τ : 1 ∈ τ := hτp.symm.subset h
      simp only [List.cons_append, List.nodup_cons] at hWnd
      exact hWnd.1 (by simp [h1τ])
    have hh : lowHead T = 1 := lowHead_of_not_mem h1T
    refine ⟨R, L ++ 0 :: R, hR, ?_, ?_⟩
    · rw [hh]
      rfl
    · rw [hh]
      simpa using hYp

/-- The lower column of a contracted word, from any lower word presentation. -/
theorem low_eq_of_word {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} {R Y r : List ℕ}
    (hc2 : c.2 = R ++ [n - 1]) (hY : c.1 ++ 0 :: R = Y)
    (hrel : Y.map (relab n T) = 1 :: r) : low n T c = r := by
  unfold low
  have e : c.1 ++ [0] ++ c.2 = Y ++ [n - 1] := by
    rw [hc2, ← hY]
    simp
  rw [e, List.map_append, hrel]
  simp

theorem low_eq_of_decomp {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} {R Y : List ℕ}
    (hn4 : 4 ≤ n) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc2 : c.2 = R ++ [n - 1])
    (hY : c.1 ++ 0 :: R = lowHead T :: Y) : low n T c = Y.map (relab n T) :=
  low_eq_of_word hc2 hY (by rw [List.map_cons, relab_lowHead hn4 hTb])

/-- Every contracted word gives a lower basis column. -/
theorem low_mem_columns {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc : c ∈ cwords n T) :
    low n T c ∈ columns (lowerN n T) := by
  obtain ⟨R, Y, hc2, hY, hp⟩ := cwords_decomp hn4 hT hTnd hTb hc
  rw [low_eq_of_decomp hn4 hTb hc2 hY]
  have h1 := hp.map (relab n T)
  rw [lowerWord_map_relab hn4 hT hTnd hTb, List.map_cons, relab_lowHead hn4 hTb] at h1
  exact mem_columns_of_perm (three_le_lowerN hT hTnd hTb) h1

/-- `low` is injective on the contracted words. -/
theorem low_injOn {n : ℕ} {T : List ℕ} {c₁ c₂ : List ℕ × List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h₁ : c₁ ∈ cwords n T)
    (h₂ : c₂ ∈ cwords n T) (h : low n T c₁ = low n T c₂) : c₁ = c₂ := by
  obtain ⟨R₁, Y₁, e₁, f₁, p₁⟩ := cwords_decomp hn4 hT hTnd hTb h₁
  obtain ⟨R₂, Y₂, e₂, f₂, p₂⟩ := cwords_decomp hn4 hT hTnd hTb h₂
  rw [low_eq_of_decomp hn4 hTb e₁ f₁, low_eq_of_decomp hn4 hTb e₂ f₂] at h
  have hY : lowHead T :: Y₁ = lowHead T :: Y₂ := by
    refine map_eq_map_injOn (relab n T) (lowerWord n T) (fun a ha => p₁.subset ha)
      (fun a ha => p₂.subset ha) (fun a ha b hb => relab_injOn hn4 ha hb) ?_
    simp only [List.map_cons, h]
  have hnd₁ : (c₁.1 ++ 0 :: R₁).Nodup := by
    rw [f₁]
    exact p₁.nodup_iff.mpr (lowerWord_nodup n T)
  have hnd₂ : (c₂.1 ++ 0 :: R₂).Nodup := by
    rw [f₂]
    exact p₂.nodup_iff.mpr (lowerWord_nodup n T)
  rw [← f₁, ← f₂] at hY
  obtain ⟨h1, h2⟩ := append_cons_inj (not_mem_of_nodup_middle hnd₁).1
    (not_mem_of_nodup_middle hnd₂).1 hY
  exact Prod.ext h1 (by rw [e₁, e₂, h2])

/-- Every lower basis column comes from a contracted word. -/
theorem exists_cwords_of_column {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {r' : List ℕ}
    (hr' : r' ∈ columns (lowerN n T)) : ∃ c ∈ cwords n T, low n T c = r' := by
  have hlen := lowerWord_length hT hTnd hTb
  have h3 := three_le_lowerN hT hTnd hTb
  have hrp : r'.Perm (hardLabels (lowerN n T)) := List.mem_permutations'.mp hr'
  have hYp0 : (1 :: r').Perm (DiskSource.stdWord (lowerN n T)) := by
    rw [stdWord_eq_cons h3]
    exact hrp.cons 1
  -- the back map `j ↦ lowerWord[j − 1]`
  have hmapβ : (DiskSource.stdWord (lowerN n T)).map
      (fun j => (lowerWord n T).getD (j - 1) 0) = lowerWord n T := by
    apply List.ext_getElem
    · simp [DiskSource.stdWord, hlen]
    · intro i h1 h2
      simp only [DiskSource.stdWord, List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ h2]
  have hYp : ((1 :: r').map fun j => (lowerWord n T).getD (j - 1) 0).Perm (lowerWord n T) := by
    have := hYp0.map (fun j => (lowerWord n T).getD (j - 1) 0)
    rwa [hmapβ] at this
  have hYrel : ((1 :: r').map fun j => (lowerWord n T).getD (j - 1) 0).map (relab n T) =
      1 :: r' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (1 :: r')]
    refine List.map_congr_left fun j hj => ?_
    have hj' := mem_stdWord_iff.mp (hYp0.subset hj)
    have hjl : j - 1 < (lowerWord n T).length := by omega
    simp only [Function.comp_apply, id]
    rw [List.getD_eq_getElem _ _ hjl, relab_of_mem hn4 (List.getElem_mem hjl),
      (lowerWord_nodup n T).idxOf_getElem]
    omega
  have hhead : ((1 :: r').map fun j => (lowerWord n T).getD (j - 1) 0) =
      lowHead T :: r'.map fun j => (lowerWord n T).getD (j - 1) 0 := by
    rw [List.map_cons, lowerWord_eq_cons (by omega) hTb]
    rfl
  set Y := (1 :: r').map fun j => (lowerWord n T).getD (j - 1) 0 with hYdef
  have hYnd : Y.Nodup := hYp.nodup_iff.mpr (lowerWord_nodup n T)
  have h0 : 0 ∈ Y := hYp.symm.subset ((mem_lowerWord hT hTb).mpr (Or.inl rfl))
  obtain ⟨L, R, hLR⟩ := List.append_of_mem h0
  have hLRF : (L ++ R).Perm ((DiskSource.stdWord n).filter fun u => !decide (u ∈ T)) := by
    have h1 : (0 :: (L ++ R)).Perm (0 :: (DiskSource.stdWord n).filter fun u => !decide (u ∈ T)) :=
      List.perm_middle.symm.trans ((hLR ▸ hYp).trans (lowerWord_perm hT hTb))
    exact (List.perm_cons 0).mp h1
  have h0L : 0 ∉ L := (not_mem_of_nodup_middle (hLR ▸ hYnd)).1
  have hS := stdWord_perm_split hTnd hTb
  refine ⟨(L, R ++ [n - 1]), ?_, low_eq_of_word rfl hLR.symm hYrel⟩
  refine mem_cwords.mpr ?_
  cases L with
  | nil =>
    have hh : lowHead T = 0 := by
      rw [hhead] at hLR
      simp only [List.nil_append, List.cons.injEq] at hLR
      exact hLR.1
    have h1T : 1 ∈ T := by
      by_contra h
      rw [lowHead_of_not_mem h] at hh
      exact one_ne_zero hh
    refine ⟨1 :: T.erase 1, List.mem_permutations'.mpr (List.perm_cons_erase h1T).symm,
      T.erase 1 ++ R, ?_, by simp⟩
    refine mem_columns_of_perm (by omega) ?_
    have e : 1 :: (T.erase 1 ++ R) = (1 :: T.erase 1) ++ R := rfl
    rw [e]
    exact ((List.perm_cons_erase h1T).symm.append_right R).trans
      ((hLRF.append_left T).trans hS)
  | cons a L =>
    have ha : a = lowHead T := by
      rw [hhead] at hLR
      simp only [List.cons_append, List.cons.injEq] at hLR
      exact hLR.1.symm
    have ha0 : a ≠ 0 := fun h => h0L (by rw [h]; exact List.mem_cons_self)
    have h1T : 1 ∉ T := by
      intro h
      rw [lowHead_of_mem h] at ha
      exact ha0 ha
    have ha1 : a = 1 := by rw [ha, lowHead_of_not_mem h1T]
    subst ha1
    refine ⟨T, List.mem_permutations'.mpr (List.Perm.refl T), L ++ T ++ R, ?_, by simp⟩
    refine mem_columns_of_perm (by omega) ?_
    have e : 1 :: (L ++ T ++ R) = (1 :: L) ++ T ++ R := rfl
    rw [e]
    have h0 : ((1 :: L) ++ T ++ R).Perm (T ++ ((1 :: L) ++ R)) := by
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right R
    exact h0.trans ((hLRF.append_left T).trans hS)

/-- **Relabelling bijection.** A sum over the contracted words of a function of the lower column
is the sum over the lower basis columns. -/
theorem sum_cwords_low {M : Type*} [AddCommMonoid M] {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n)
    (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (g : List ℕ → M) :
    ∑ c ∈ cwords n T, g (low n T c) = ((columns (lowerN n T)).map g).sum := by
  rw [← List.sum_toFinset g (columns_nodup _)]
  refine Finset.sum_bij (fun c _ => low n T c)
    (fun c hc => List.mem_toFinset.mpr (low_mem_columns hn4 hT hTnd hTb hc))
    (fun c₁ h₁ c₂ h₂ h => low_injOn hn4 hT hTnd hTb h₁ h₂ h) (fun r' hr' => ?_)
    (fun _ _ => rfl)
  obtain ⟨c, hc, hlow⟩ := exists_cwords_of_column hn4 hT hTnd hTb (List.mem_toFinset.mp hr')
  exact ⟨c, hc, hlow⟩

/-- On a letter list `l` of labels `≥ 2`, if `1 ∈ T` then `lowerFun T` is the complement filter. -/
theorem filterMap_lowerFun_of_one_mem {T : List ℕ} (h1 : 1 ∈ T) {l : List ℕ}
    (hl : ∀ u ∈ l, 2 ≤ u) : l.filterMap (lowerFun T) = l.filter fun u => !decide (u ∈ T) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ih' := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [List.filterMap_cons, List.filter_cons]
    by_cases haT : a ∈ T
    · have hm : ¬ ∀ v ∈ T, a ≤ v := fun h => by
        have := h 1 h1
        omega
      have hf : lowerFun T a = none := by
        simp only [lowerFun, haT, hm, ↓reduceIte]
      rw [hf]
      simp [haT, ih']
    · have hf : lowerFun T a = some a := by
        simp only [lowerFun, haT, ↓reduceIte]
      rw [hf]
      simp [haT, ih']

/-- The standard facts about a cyclic segment of the standard hard word. -/
theorem cseg_facts (n : ℕ) (c₀ : ℕ × ℕ) (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2) :
    SourceDenominator.cseg (DiskSource.stdWord n) c₀ ≠ [] ∧
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).Nodup ∧
      (∀ i ∈ SourceDenominator.cseg (DiskSource.stdWord n) c₀, 1 ≤ i ∧ i ≤ n - 2) ∧
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length = c₀.2 := by
  have hlen : (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length = c₀.2 := by
    simp only [SourceDenominator.cseg, List.length_take, List.length_rotate, length_stdWord]
    omega
  refine ⟨fun h => ?_, ?_, fun i hi => mem_stdWord (SourceDenominator.mem_of_mem_cseg hi), hlen⟩
  · rw [h, List.length_nil] at hlen
    omega
  · exact (List.nodup_rotate.mpr (stdWord_nodup n)).sublist (List.take_sublist _ _)

/-- For a cyclic segment starting at the first hard label, the Z-factorised lower word is the
contracted leg followed by the complement in standard order. -/
theorem lowerWord_start_zero (n : ℕ) (c₀ : ℕ × ℕ) (hn4 : 4 ≤ n) (h0 : c₀.1 = 0)
    (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2) :
    lowerWord n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
      0 :: (DiskSource.stdWord n).drop c₀.2 := by
  obtain ⟨-, -, hTb, -⟩ := cseg_facts n c₀ hc1 hc2
  have hS := stdWord_eq_cons (n := n) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, c₀.2 = k + 1 := ⟨c₀.2 - 1, by omega⟩
  have hHnd : (hardLabels n).Nodup := by
    have h := stdWord_nodup n
    rw [hS] at h
    exact (List.nodup_cons.mp h).2
  have hH2 : ∀ u ∈ hardLabels n, 2 ≤ u := fun u hu => by
    simp only [hardLabels, List.mem_range'_1] at hu
    omega
  have hT0 : SourceDenominator.cseg (DiskSource.stdWord n) c₀ = 1 :: (hardLabels n).take k := by
    rw [SourceDenominator.cseg, h0, List.rotate_zero, hS, hk, List.take_succ_cons]
  have h1 : 1 ∈ SourceDenominator.cseg (DiskSource.stdWord n) c₀ := by
    rw [hT0]
    exact List.mem_cons_self
  have hD0 : (DiskSource.stdWord n).drop c₀.2 = (hardLabels n).drop k := by
    rw [hS, hk, List.drop_succ_cons]
  rw [lowerWord_eq_cons (by omega) hTb, lowHead_of_mem h1, filterMap_lowerFun_of_one_mem h1 hH2,
    hD0, hT0]
  congr 1
  have e1 : ((hardLabels n).take k).filter
      (fun u => !decide (u ∈ 1 :: (hardLabels n).take k)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [ha]
  have e2 : ((hardLabels n).drop k).filter
      (fun u => !decide (u ∈ 1 :: (hardLabels n).take k)) = (hardLabels n).drop k := by
    refine List.filter_eq_self.mpr fun a ha => ?_
    have hdis := List.disjoint_take_drop hHnd (le_refl k)
    have ha2 := hH2 a (List.mem_of_mem_drop ha)
    have hn1 : a ∉ 1 :: (hardLabels n).take k := by
      rw [List.mem_cons, not_or]
      exact ⟨by omega, fun h => hdis h ha⟩
    simp [hn1]
  have hsplit : (hardLabels n).filter (fun u => !decide (u ∈ 1 :: (hardLabels n).take k)) =
      ((hardLabels n).take k ++ (hardLabels n).drop k).filter
        (fun u => !decide (u ∈ 1 :: (hardLabels n).take k)) := by
    rw [List.take_append_drop]
  rw [hsplit, List.filter_append, e1, e2, List.nil_append]

end

/-! ### I. The lower configuration: physical identification (proved) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The lower leg read off by `kOfList lowerLegs` at the lower label of a lower-word letter. -/
theorem kOfList_lowerLegs_relab (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ}
    {T : List ℕ} (hn4 : 4 ≤ n) {u : ℕ} (hu : u ∈ lowerWord n T) :
    DiskShiftFamily.kOfList (lowerLegs q Q n T) (relab n T u) =
      if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u := by
  have hidx : (lowerWord n T).idxOf u < (lowerWord n T).length := List.idxOf_lt_length_of_mem hu
  have hlen : (lowerLegs q Q n T).length = (lowerWord n T).length := by
    rw [lowerLegs, List.length_map]
  have hcond : 1 ≤ (lowerWord n T).idxOf u + 1 ∧
      (lowerWord n T).idxOf u + 1 ≤ (lowerLegs q Q n T).length := ⟨by omega, by omega⟩
  rw [relab_of_mem hn4 hu]
  simp only [DiskShiftFamily.kOfList, hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [lowerLegs, List.getElem_map, List.getElem_idxOf hidx]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The half-parent leg: `k₀ (n − 1) = ½ · P`. -/
theorem k0_half (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ} (hn4 : 4 ≤ n) :
    k0 q Q n (n - 1) = (1 / 2 : K) • ChiralSoftRegular.atZero Q := by
  rw [k0_apply]
  have h1 : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  simp only [DiskShiftFamily.legS, h1, ↓reduceIte]
  exact DiskShiftFamily.atZero_halfVec Q

omit [CharZero K] in
/-- **Contracted numerator = lower Cayley vector.** On a contracted word `c`, the Cayley numerator
`numer(c.1 ++ [K_T] ++ c.2)` of the cut column is the actual 029 `Cvec` of the Z-factorised
lower configuration at the lower column `low c`. -/
theorem cnumer_eq_Cvec (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc : c ∈ cwords n T) :
    cnumer (Matrix.toBilin' G) (k0 q Q n) T c =
      DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T) (low n T c) := by
  obtain ⟨R, Y, hc2, hY, hp⟩ := cwords_decomp hn4 hT hTnd hTb hc
  rw [low_eq_of_decomp hn4 hTb hc2 hY]
  have hnd : (c.1 ++ 0 :: R).Nodup := by
    rw [hY]
    exact hp.nodup_iff.mpr (lowerWord_nodup n T)
  obtain ⟨h0L, h0R⟩ := not_mem_of_nodup_middle hnd
  have hmapL : c.1.map (k0 q Q n) =
      c.1.map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u :=
    List.map_congr_left fun u hu => by
      have hu0 : u ≠ 0 := fun h => h0L (h ▸ hu)
      simp only [hu0, ↓reduceIte]
  have hmapR : R.map (k0 q Q n) =
      R.map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u :=
    List.map_congr_left fun u hu => by
      have hu0 : u ≠ 0 := fun h => h0R (h ▸ hu)
      simp only [hu0, ↓reduceIte]
  have hword : c.1.map (k0 q Q n) ++ [(T.map (k0 q Q n)).sum] ++ c.2.map (k0 q Q n) =
      ((lowHead T :: Y).map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u) ++
        [(1 / 2 : K) • ChiralSoftRegular.atZero Q] := by
    rw [← hY, hc2, List.map_append, List.map_append, List.map_cons, hmapL, hmapR, k0_half q Q hn4]
    simp
  have hL0 : ((lowHead T :: Y).map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u) =
      ((lowHead T :: Y).map (relab n T)).map (DiskShiftFamily.kOfList (lowerLegs q Q n T)) := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu =>
      (kOfList_lowerLegs_relab q Q hn4 (hp.subset hu)).symm
  have hL : ((lowHead T :: Y).map fun u => if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u) =
      DiskShiftFamily.kOfList (lowerLegs q Q n T) 1 ::
        (Y.map (relab n T)).map (DiskShiftFamily.kOfList (lowerLegs q Q n T)) := by
    rw [hL0, List.map_cons (f := relab n T), relab_lowHead hn4 hTb, List.map_cons]
  unfold cnumer
  rw [hword, hL]
  simp only [DiskSource.Cvec, CayleyTrees.amplitude]
  congr 1
  have e : ∀ (a x : ι → K) (l : List (ι → K)), (a :: (l ++ [x, x])).dropLast = a :: (l ++ [x]) := by
    intro a x l
    have h : a :: (l ++ [x, x]) = (a :: (l ++ [x])) ++ [x] := by simp
    rw [h, List.dropLast_concat]
  simp only [List.cons_append, List.nil_append, List.map_map, e]

/-! ### J. T4: the cyclic (node H) assembly -/

/-- **Cyclic group identity.** Under N2(a), N2(b), the cyclic leading row on every contracted word
and the cyclic cut row at `c`, the group is the lower column weight plus a lower `K₁` defect:
`G_c = numer(T) · W_low(low c) + (b/3) · K₁_low(low c)`. -/
theorem groupW_eq_lower (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (c : List ℕ × List ℕ) (hn4 : 4 ≤ n)
    (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hc : c ∈ cwords n T)
    (hoff : OffDomainRowZero G q Q n T c) (hfac : TDomainFactorisation G q Q n T b c)
    (hlead : ∀ c' ∈ cwords n T, CyclicLeadingRow G q Q n T c')
    (hcut : CyclicCutRow G q Q n T b c) :
    groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
          colWeight (lowerN n T) (sLow G q Q n T)
            (actualPeriod K (lowerN n T) (sLow G q Q n T)) (low n T c) +
        b / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c) := by
  rw [groupW_eq, rowContraction_eq G q Q n T b c hn4 hT hc hoff hfac]
  have hre := sum_cwords_low hn4 hT hTnd hTb (fun r => K1row (lowerN n T) (sLow G q Q n T) r *
    actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c))
  have hA1 : ∑ c' ∈ cwords n T, perLow G q Q n T c' c *
      ∑ σ ∈ blockPerms n T c', K1row n (s0 G q Q n) (col c' σ) *
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) =
      CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
        ((columns (lowerN n T)).map fun r => K1row (lowerN n T) (sLow G q Q n T) r *
          actualPeriod K (lowerN n T) (sLow G q Q n T) r (low n T c)).sum := by
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have h := hlead c' hc'
    unfold CyclicLeadingRow at h
    rw [h, perLow]
    ring
  rw [hA1]
  unfold CyclicCutRow at hcut
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hcut
  rw [colWeight]
  linear_combination hcut

omit [CharZero K] in
theorem list_sum_split {α : Type*} (l : List α) (C W V : α → K) (a β : K) :
    (l.map fun r => C r * (a * W r + β * V r)).sum =
      a * (l.map fun r => W r * C r).sum + β * (l.map fun r => V r * C r).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun r _ => by ring)

/-- **Cyclic cut value.** Under N2(a), N2(b), `CyclicLeadingRow` and `CyclicCutRow` on every
contracted word, the explicit cut value is `− numer(T) · S_low − (b/3) · Ord_low`, with `S_low`
the actual disk source and `Ord_low` the ordinary source of the Z-factorised lower
configuration. -/
theorem cut_value_eq_lower (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b : K) (hn4 : 4 ≤ n) (hT : T ≠ [])
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hoff : ∀ c ∈ cwords n T, OffDomainRowZero G q Q n T c)
    (hfac : ∀ c ∈ cwords n T, TDomainFactorisation G q Q n T b c)
    (hlead : ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c)
    (hcut : ∀ c ∈ cwords n T, CyclicCutRow G q Q n T b c) :
    diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
        (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T) =
      -CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q)
            (lowerN n T) -
        b / 3 * DiskOrdinary.diskOrdinarySource (Matrix.toBilin' G)
          (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q)
          (lowerN n T) := by
  rw [cut_value_eq_neg_sum_groups G q Q n T hn4 hT]
  have h1 : ∀ c ∈ cwords n T, cnumer (Matrix.toBilin' G) (k0 q Q n) T c *
      groupW n (s0 G q Q n) (actualPeriod K n (s0 G q Q n)) (Matrix.toBilin' G) (k0 q Q n) T c =
      DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) (low n T c) *
        (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
            colWeight (lowerN n T) (sLow G q Q n T)
              (actualPeriod K (lowerN n T) (sLow G q Q n T)) (low n T c) +
          b / 3 * K1row (lowerN n T) (sLow G q Q n T) (low n T c)) := by
    intro c hc
    rw [cnumer_eq_Cvec G q Q hn4 hT hTnd hTb hc,
      groupW_eq_lower G q Q n T b c hn4 hT hTnd hTb hc (hoff c hc) (hfac c hc) hlead (hcut c hc)]
  have hre := sum_cwords_low hn4 hT hTnd hTb (fun r =>
    DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) r *
        (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n)) *
            colWeight (lowerN n T) (sLow G q Q n T)
              (actualPeriod K (lowerN n T) (sLow G q Q n T)) r +
          b / 3 * K1row (lowerN n T) (sLow G q Q n T) r))
  rw [Finset.sum_congr rfl h1, hre,
    list_sum_split (columns (lowerN n T))
      (DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T))
      (colWeight (lowerN n T) (sLow G q Q n T) (actualPeriod K (lowerN n T) (sLow G q Q n T)))
      (K1row (lowerN n T) (sLow G q Q n T))
      (CayleyTrees.numer (Matrix.toBilin' G) (T.map (k0 q Q n))) (b / 3)]
  have hS : DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
      (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q) (lowerN n T) =
      diskSourceCanonical (lowerN n T) (sLow G q Q n T)
        (actualPeriod K (lowerN n T) (sLow G q Q n T))
        (DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T)) := rfl
  have hO : DiskOrdinary.diskOrdinarySource (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T)) (ChiralSoftRegular.atZero Q) (lowerN n T) =
      ((columns (lowerN n T)).map fun r => K1row (lowerN n T) (sLow G q Q n T) r *
        DiskSource.Cvec (Matrix.toBilin' G) (DiskShiftFamily.kOfList (lowerLegs q Q n T))
          (ChiralSoftRegular.atZero Q) (lowerN n T) r).sum := rfl
  rw [hS, hO, diskSourceCanonical_eq_sum_W]
  ring

/-- **T4 (the node H bridge).** At the cyclic interval `c₀` (`1 ≤ c₀.2 ≤ n − 2`), N2(a), N2(b),
the cyclic leading and cut rows on every contracted word, the lower ordinary zero and the lower
cyclic invariance give 229's `CyclicCutResidueIdentity`. -/
theorem cyclicCutResidueIdentity_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (b : K) (hn4 : 4 ≤ n) (hc1 : 1 ≤ c₀.2)
    (hc2 : c₀.2 ≤ n - 2)
    (hoff : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      OffDomainRowZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hfac : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      TDomainFactorisation G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hlead : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hcut : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))
    (hinv : LowerCyclicInvariance G q Q n c₀) :
    CyclicCutResidueIdentity G q Q n c₀ := by
  obtain ⟨hT, hTnd, hTb, -⟩ := cseg_facts n c₀ hc1 hc2
  unfold CyclicCutResidueIdentity
  rw [cut_value_eq_lower G q Q n _ b hn4 hT hTnd hTb hoff hfac hlead hcut]
  unfold LowerOrdinaryZero at hord
  unfold LowerCyclicInvariance at hinv
  rw [hord, hinv]
  ring

/-- **The lower cyclic invariance at start `0` (proved).** When the cyclic segment starts at the
first hard label (`c₀.1 = 0`), the Z-factorised lower configuration is literally 229's
`(K_T :: R₀)` configuration, so `LowerCyclicInvariance` holds. -/
theorem lowerCyclicInvariance_of_start_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn4 : 4 ≤ n) (h0 : c₀.1 = 0)
    (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2) :
    LowerCyclicInvariance G q Q n c₀ := by
  obtain ⟨-, -, -, hlen⟩ := cseg_facts n c₀ hc1 hc2
  have hR0 : ((DiskSource.stdWord n).rotate c₀.1).drop c₀.2 = (DiskSource.stdWord n).drop c₀.2 := by
    rw [h0, List.rotate_zero]
  have hN : lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) = n - c₀.2 + 1 := by
    rw [lowerN, hlen]
  have hlegs : lowerLegs q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum ::
        ((DiskSource.stdWord n).drop c₀.2).map (k0 q Q n) := by
    rw [lowerLegs, lowerWord_start_zero n c₀ hn4 h0 hc1 hc2]
    simp only [List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
    refine List.map_congr_left fun u hu => ?_
    have := (mem_stdWord_iff.mp (List.mem_of_mem_drop hu)).1
    have hu0 : u ≠ 0 := by omega
    simp only [hu0, ↓reduceIte]
  unfold LowerCyclicInvariance
  rw [hN, hR0, hlegs]

/-- **T4 at start `0`.** For `c₀.1 = 0` the lower cyclic invariance is proved, so node H reduces
to the four row-level `Prop`s and the lower ordinary zero. -/
theorem cyclicCutResidueIdentity_of_rows_start_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (b : K)
    (hn4 : 4 ≤ n) (h0 : c₀.1 = 0) (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2)
    (hoff : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      OffDomainRowZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hfac : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      TDomainFactorisation G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hlead : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c)
    (hcut : ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
      CyclicCutRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) b c)
    (hord : LowerOrdinaryZero G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) :
    CyclicCutResidueIdentity G q Q n c₀ :=
  cyclicCutResidueIdentity_of_rows G q Q n c₀ b hn4 hc1 hc2 hoff hfac hlead hcut hord
    (lowerCyclicInvariance_of_start_zero G q Q n c₀ hn4 h0 hc1 hc2)

omit [CharZero K] in
/-- **`LowerOrdinaryZero` at `n' = 6` is literally 037.** If the lower configuration has six
legs, the lower ordinary zero is 037 `diskOrdinarySource_six_of_kinematics` applied to the
lower legs; its kinematic hypotheses (symmetry, null legs including `K_T`, `B(P, P) = 0`,
conservation, `RowReg`/`Reg`) are hypotheses here and are **not** derived from 229's
`HardGenericExcept`/`MixedGenericAll`. -/
theorem lowerOrdinaryZero_of_six (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (h6 : lowerN n T = 6)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hx : Matrix.toBilin' G (DiskShiftFamily.kOfList (lowerLegs q Q n T) 1)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T) 1) = 0)
    (hnull : ∀ l ∈ hardLabels 6, Matrix.toBilin' G (DiskShiftFamily.kOfList (lowerLegs q Q n T) l)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T) l) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hcons : DiskShiftFamily.kOfList (lowerLegs q Q n T) 1 +
      ((hardLabels 6).map (DiskShiftFamily.kOfList (lowerLegs q Q n T))).sum +
        ChiralSoftRegular.atZero Q = 0)
    (hrowreg : CayleyRowIdentity.RowReg (Matrix.toBilin' G)
      ((hardLabels 6).map (DiskShiftFamily.kOfList (lowerLegs q Q n T))))
    (hregE0 : ∀ l ∈ hardLabels 6, ∀ r ∈ orderings 6 l, CayleySingleSoft.Reg (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList (lowerLegs q Q n T) 1 ::
        r.map (DiskShiftFamily.kOfList (lowerLegs q Q n T)) ++ [(0 : ι → K)]))
    (hregSoft : ∀ l ∈ hardLabels 6, ∀ r ∈ orderings 6 l, CayleySingleSoft.Reg (Matrix.toBilin' G)
      (r.map (DiskShiftFamily.kOfList (lowerLegs q Q n T)) ++ [ChiralSoftRegular.atZero Q] ++
        [(0 : ι → K)])) :
    LowerOrdinaryZero G q Q n T := by
  unfold LowerOrdinaryZero
  rw [h6]
  exact DiskOrdinaryAllN.diskOrdinarySource_six_of_kinematics (Matrix.toBilin' G) _ _ hsymm hx
    hnull hP hcons hrowreg hregE0 hregSoft

end

end

end YMEYM.HardCutRowReduction234
