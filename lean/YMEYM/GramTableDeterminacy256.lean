import YMEYM.DiskSource
import YMEYM.DiskActualPeriodSpecialization
import YMEYM.CayleyFunctorial
import YMEYM.FiniteGramRealization158
import YMEYM.DiskShiftFamily
import YMEYM.ShiftPionLabelOne227

/-!
# Component 256 (task BD): Gram-table determinacy of the actual disk source and tree sum

Author-side development, not accepted; Claude same-family review pending.
**Theorem 1 of the paper is OPEN; nothing in this file proves it or any paper statement.**

Structural statements about the literal 029/083 objects `DiskSource.diskSource`, `DiskSource.Cvec`,
`DiskSource.RegularChannels`, `DiskActualPeriodSpecialization.actualPeriod` and the literal local
source `ChiralAction.treeSum`:

* **A (Cayley Gram determinacy).**  The actual Cayley recursion (`CayleyTrees.currFuel`, `curr`,
  `numer`, `amplitude`), the source tree sum and `RegularWord` of a word `u.map f` depend on the
  letters only through the pair products `B (f a) (f b)` (and `B (f a) P` for the tree sum).
* **BD1.**  Over one field `K` (`CharZero`), for arbitrary modules `V`, `V'`: equal Mandelstam tables
  `DiskSource.mandelstam B k P n = DiskSource.mandelstam B' k' P' n` give equal `Cvec` on every basis
  column, equal `diskSource` for every period matrix, equal tree sums (only the hard–hard entries and
  the hard–half-parent entries `(i, n-1)` are used) and equivalent `RegularChannels`.
* **BD2.**  For a ring homomorphism `φ : K →+* K'` of characteristic-zero fields and a matrix form,
  `diskSource`, the 083 period, the tree sum (027 `treeSum_map`), `RegularChannels` and the Theorem-1
  clause commute with `φ` (wrappers of 031 `DiskShiftFamily` functoriality).
* **BD3.**  Realization over the same field: isometric pullback (`mandelstam_pullback`); the 158 metric
  realizes every symmetric, null-hard-leg, conserving configuration (parent `-(Σ hard letters)`), with the
  reduction `clause_of_matrix_clauses`; BD3b realizes every configuration, with no hypothesis, by the
  Gram matrix of its legs.
* **BD4.**  The explicit dictionary of the 029 table at `n = h + 2` in terms of `legOf k P h`
  (`none ↦ P`, `some i ↦ k (i+1)`), and its converse.

No hypothesis beyond table equality, the ring homomorphism, or the realization data (symmetry, null
hard legs, conservation for the 158 form) is used anywhere.
-/

set_option autoImplicit false

namespace YMEYM.GramTableDeterminacy256

open CayleyTrees

noncomputable section

/-! ### A. Gram determinacy of the Cayley recursion (index form) -/

section
/-- The odd-position children `alt l` are members of `l`. -/
theorem mem_of_mem_alt {α : Type*} : ∀ (l : List α) (x : α), x ∈ alt l → x ∈ l
  | [], x, h => by simp [alt] at h
  | [a], x, h => by simpa [alt] using h
  | a :: b :: rest, x, h => by
    rw [alt, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_of_mem_alt rest x h))

variable {K : Type*} [Field K]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable {ι : Type*}

/-- Bilinearity in the first slot, list form. -/
theorem bilin_list_sum_left (B : V →ₗ[K] V →ₗ[K] K) (l : List V) (y : V) :
    B l.sum y = (l.map fun x => B x y).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, map_add, LinearMap.add_apply, ih]

/-- **Pair sums.**  `B (Σ_X f) (Σ_Y f)` is determined by the pair products on `S ⊇ X ∪ Y`. -/
theorem pairSum_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (X Y : List ι) (hX : ∀ a ∈ X, a ∈ S) (hY : ∀ b ∈ Y, b ∈ S) :
    B (X.map f).sum (Y.map f).sum = B' (X.map f').sum (Y.map f').sum := by
  rw [bilin_list_sum_left, bilin_list_sum_left, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  simp only [Function.comp_apply]
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  exact hG a (hX a ha) b (hY b hb)

/-- Numerator at fixed fuel, given current determinacy at the same fuel. -/
theorem numerFuel_gram_of (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b)) (m : ℕ)
    (hc : ∀ b : List ι, (∀ a ∈ b, a ∈ S) → currFuel B m (b.map f) = currFuel B' m (b.map f'))
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    numerFuel B m (u.map f) = numerFuel B' m (u.map f') := by
  unfold numerFuel
  rw [oddSplits_map, oddSplits_map, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨hflat, -⟩ := mem_oddSplits_iff.mp hp
  have hmem : ∀ b ∈ p, ∀ a ∈ b, a ∈ S := fun b hb a ha =>
    hu a (hflat ▸ List.mem_flatten.mpr ⟨b, hb, ha⟩)
  have halt : ∀ a ∈ (alt p).flatten, a ∈ S := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp ha
    exact hmem b (mem_of_mem_alt p b hb) a hab
  simp only [Function.comp_apply]
  congr 1
  · simp only [vertex, List.length_map, oddSum, alt_map, ← List.map_flatten]
    rw [pairSum_gram B B' f f' S hG _ _ halt halt]
  · rw [List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
    exact hc b (hmem b hb)

/-- **The fuelled Cayley current is Gram-determined.** -/
theorem currFuel_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b)) :
    ∀ (m : ℕ) (u : List ι), (∀ a ∈ u, a ∈ S) →
      currFuel B m (u.map f) = currFuel B' m (u.map f')
  | 0, _, _ => rfl
  | m + 1, u, hu => by
    rw [currFuel_succ, currFuel_succ, List.length_map, List.length_map]
    split_ifs with h1
    · rfl
    · have hnum := numerFuel_gram_of B B' f f' S hG m
        (fun b hb => currFuel_gram B B' f f' S hG m b hb) u hu
      have hprop : prop B (u.map f) = prop B' (u.map f') := by
        simp only [prop, total]
        exact pairSum_gram B B' f f' S hG u u hu hu
      rw [hnum, hprop]

/-- The Cayley current `J` is Gram-determined. -/
theorem curr_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    curr B (u.map f) = curr B' (u.map f') := by
  unfold curr
  rw [List.length_map, List.length_map]
  exact currFuel_gram B B' f f' S hG _ u hu

/-- The amputated Cayley numerator is Gram-determined. -/
theorem numer_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    numer B (u.map f) = numer B' (u.map f') := by
  unfold numer
  rw [List.length_map, List.length_map]
  exact numerFuel_gram_of B B' f f' S hG _ (fun b hb => currFuel_gram B B' f f' S hG _ b hb) u hu

/-- The ordered Cayley amplitude (root = last leg) is Gram-determined. -/
theorem amplitude_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    amplitude B (u.map f) = amplitude B' (u.map f') := by
  unfold amplitude
  rw [← List.map_dropLast, ← List.map_dropLast]
  exact numer_gram B B' f f' S hG _ fun a ha => hu a (List.mem_of_mem_dropLast ha)

/-- The source block variable `t_b = 2 B(P_b, P)` is determined by the products `B (f a) P`. -/
theorem tBlock_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι) (P : V) (P' : V')
    (hP : ∀ a ∈ S, B (f a) P = B' (f' a) P') (b : List ι) (hb : ∀ a ∈ b, a ∈ S) :
    ChiralAction.tBlock B P (b.map f) = ChiralAction.tBlock B' P' (b.map f') := by
  unfold ChiralAction.tBlock total
  rw [bilin_list_sum_left, bilin_list_sum_left, List.map_map, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  exact hP a (hb a ha)

/-- **The literal local source `ChiralAction.treeSum` is Gram-determined**: it depends on the word
only through the pair products `B (f a) (f b)` and the products `B (f a) P` with the source momentum
(first argument a letter).  No `B P P` and no conservation relation enters. -/
theorem treeSum_gram (B : V →ₗ[K] V →ₗ[K] K) (B' : V' →ₗ[K] V' →ₗ[K] K)
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (P : V) (P' : V') (hP : ∀ a ∈ S, B (f a) P = B' (f' a) P')
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    ChiralAction.treeSum B P (u.map f) = ChiralAction.treeSum B' P' (u.map f') := by
  unfold ChiralAction.treeSum
  rw [List.length_map, List.length_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [← List.map_rotate, ← List.map_rotate, ChiralAction.srcSplits_map,
    ChiralAction.srcSplits_map, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨hflat, -⟩ := ChiralAction.mem_srcSplits_iff.mp hp
  have hmem : ∀ b ∈ p, ∀ a ∈ b, a ∈ S := fun b hb a ha =>
    hu a (List.mem_rotate.mp (hflat ▸ List.mem_flatten.mpr ⟨b, hb, ha⟩))
  have ht : (p.map (List.map f)).map (ChiralAction.tBlock B P) =
      (p.map (List.map f')).map (ChiralAction.tBlock B' P') := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun b hb => tBlock_gram B B' f f' S P P' hP b (hmem b hb)
  have hc : (p.map (List.map f)).map (curr B) = (p.map (List.map f')).map (curr B') := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun b hb => curr_gram B B' f f' S hG b (hmem b hb)
  simp only [Function.comp_apply, List.length_map]
  rw [ht, hc]

end
/-! ### B. Gram determinacy of the channel-exclusion predicate -/

section
variable {K : Type*} [Field K]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable {ι : Type*}

/-- `RegularWord` of a word `u.map f` is Gram-determined. -/
theorem regularWord_gram (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (f : ι → V) (f' : ι → V') (S : Set ι)
    (hG : ∀ a ∈ S, ∀ b ∈ S, B (f a) (f b) = B' (f' a) (f' b))
    (u : List ι) (hu : ∀ a ∈ u, a ∈ S) :
    DiskSource.RegularWord B (u.map f) ↔ DiskSource.RegularWord B' (u.map f') := by
  have key : ∀ i l : ℕ,
      B (total (DiskSource.subBlock (u.map f) i l)) (total (DiskSource.subBlock (u.map f) i l)) =
        B' (total (DiskSource.subBlock (u.map f') i l))
          (total (DiskSource.subBlock (u.map f') i l)) := by
    intro i l
    have hsub : ∀ a ∈ (u.drop i).take l, a ∈ S := fun a ha =>
      hu a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    simp only [DiskSource.subBlock, total, ← List.map_drop, ← List.map_take]
    exact pairSum_gram B B' f f' S hG _ _ hsub hsub
  unfold DiskSource.RegularWord
  simp only [List.length_map, key]

/-- A word of length at most four has no channel to exclude. -/
theorem regularWord_of_length_le (B : LinearMap.BilinForm K V) (w : List V) (hw : w.length ≤ 4) :
    DiskSource.RegularWord B w := by
  intro i l h3 hl _ _
  omega

end
/-! ### C. The 029 label dictionary -/

section
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem endpointLegN_hard (k : ℕ → V) (P : V) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n - 2) :
    DiskSource.endpointLegN K k P n i = k i := by
  simp [DiskSource.endpointLegN, h1, h2]

omit [CharZero K] in
theorem endpointLegN_half (k : ℕ → V) (P : V) (n : ℕ) :
    DiskSource.endpointLegN K k P n (n - 1) = (1 / 2 : K) • P := by
  have h : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  simp only [DiskSource.endpointLegN]
  split_ifs <;> first | rfl | omega | simp_all

omit [CharZero K] in
theorem endpointLegN_top (k : ℕ → V) (P : V) (n : ℕ) (hn : 1 ≤ n) :
    DiskSource.endpointLegN K k P n n = (1 / 2 : K) • P := by
  have h : ¬(1 ≤ n ∧ n ≤ n - 2) := by omega
  simp only [DiskSource.endpointLegN]
  split_ifs <;> first | rfl | omega | simp_all

omit [CharZero K] in
/-- The hard word of 029 is the word of the labelled legs `1, …, n-2`. -/
theorem hardWord_eq_map (k : ℕ → V) (P : V) (n : ℕ) :
    DiskSource.hardWord k n = (DiskSource.stdWord n).map (DiskSource.endpointLegN K k P n) := by
  rw [DiskSource.hardWord, DiskSource.stdWord, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  exact (endpointLegN_hard k P n (i + 1) (by omega) (by omega)).symm

omit [CharZero K] in
/-- The hard–hard entries: `s_ij = 2 B(k_i, k_j)`. -/
theorem mandelstam_hard_hard (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n i j : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n - 2) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    DiskSource.mandelstam B k P n i j = 2 * B (k i) (k j) := by
  simp only [DiskSource.mandelstam, endpointLegN_hard k P n i hi1 hi2,
    endpointLegN_hard k P n j hj1 hj2]

/-- The hard–half-parent entries: `s_{i,n-1} = 2 B(k_i, P/2) = B(k_i, P)`. -/
theorem mandelstam_hard_half (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n - 2) :
    DiskSource.mandelstam B k P n i (n - 1) = B (k i) P := by
  simp only [DiskSource.mandelstam, endpointLegN_hard k P n i hi1 hi2, endpointLegN_half,
    map_smul, smul_eq_mul]
  ring

/-- The half-parent–hard entries: `s_{n-1,j} = B(P, k_j)`. -/
theorem mandelstam_half_hard (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    DiskSource.mandelstam B k P n (n - 1) j = B P (k j) := by
  simp only [DiskSource.mandelstam, endpointLegN_hard k P n j hj1 hj2, endpointLegN_half,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The half-parent–half-parent entry: `s_{n-1,n-1} = 2 B(P/2, P/2) = B(P,P)/2`. -/
theorem mandelstam_half_half (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) :
    DiskSource.mandelstam B k P n (n - 1) (n - 1) = B P P / 2 := by
  simp only [DiskSource.mandelstam, endpointLegN_half, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  ring

omit [CharZero K] in
/-- For `3 ≤ n` and a word of hard labels, the equal-split disk word is a word of labelled legs. -/
theorem diskWord_eq_map (k : ℕ → V) (P : V) (n : ℕ) (r : List ℕ) (hn : 3 ≤ n)
    (hr : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n - 2) :
    DiskSource.diskWord K k P r =
      ([1] ++ r ++ [n - 1, n]).map (DiskSource.endpointLegN K k P n) := by
  have hr' : r.map (DiskSource.endpointLegN K k P n) = r.map k :=
    List.map_congr_left fun x hx => endpointLegN_hard k P n x (hr x hx).1 (hr x hx).2
  rw [List.map_append, List.map_append, hr']
  simp only [DiskSource.diskWord, List.map_cons, List.map_nil,
    endpointLegN_hard k P n 1 le_rfl (by omega), endpointLegN_half,
    endpointLegN_top k P n (by omega)]

/-- Labels of a basis column are hard labels `2..n-2`. -/
theorem mem_columns_bounds (n : ℕ) (r : List ℕ) (hr : r ∈ DiskKernelRows.columns n) :
    ∀ x ∈ r, 2 ≤ x ∧ x ≤ n - 2 := by
  intro x hx
  have hmem : x ∈ DiskKernelRows.hardLabels n := (List.mem_permutations'.mp hr).subset hx
  simp only [DiskKernelRows.hardLabels, List.mem_range'_1] at hmem
  omega

/-- For `n < 3` the only basis column is the empty word. -/
theorem eq_nil_of_mem_columns (n : ℕ) (hn : n < 3) (r : List ℕ)
    (hr : r ∈ DiskKernelRows.columns n) : r = [] := by
  have hperm := List.mem_permutations'.mp hr
  have hnil : DiskKernelRows.hardLabels n = [] := by
    simp only [DiskKernelRows.hardLabels]
    rw [show n - 3 = 0 by omega]
    rfl
  rw [hnil] at hperm
  exact hperm.eq_nil

end
/-! ### D. BD1: same field, any modules -/

section
variable {K : Type*} [Field K] [CharZero K]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Equal Mandelstam tables give equal pair products of all equal-split legs. -/
theorem legGram_of_mandelstam_eq (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j)
    (a b : ℕ) :
    B (DiskSource.endpointLegN K k P n a) (DiskSource.endpointLegN K k P n b) =
      B' (DiskSource.endpointLegN K k' P' n a) (DiskSource.endpointLegN K k' P' n b) := by
  have h := hs a b
  simp only [DiskSource.mandelstam] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- **BD1 (`Cvec`).**  On every basis column the actual Cayley vector depends on the configuration
only through the Mandelstam table. -/
theorem Cvec_eq_of_mandelstam_eq (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j)
    (r : List ℕ) (hr : r ∈ DiskKernelRows.columns n) :
    DiskSource.Cvec B k P n r = DiskSource.Cvec B' k' P' n r := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have hr0 := eq_nil_of_mem_columns n hn r hr
    subst hr0
    rw [DiskSource.Cvec_eq_amplitude, DiskSource.Cvec_eq_amplitude]
    simp only [DiskSource.diskWord, amplitude, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append]
    rw [numer_of_even B (by simp), numer_of_even B' (by simp)]
  · have hbd : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n - 2 := fun x hx =>
      ⟨by have := (mem_columns_bounds n r hr x hx).1; omega, (mem_columns_bounds n r hr x hx).2⟩
    rw [DiskSource.Cvec_eq_amplitude, DiskSource.Cvec_eq_amplitude, diskWord_eq_map k P n r hn hbd,
      diskWord_eq_map k' P' n r hn hbd]
    exact amplitude_gram B B' _ _ Set.univ
      (fun a _ b _ => legGram_of_mandelstam_eq B B' k P k' P' n hs a b) _
      (fun _ _ => Set.mem_univ _)

/-- **BD1 (`diskSource`).**  For every period matrix `P2`, the 029 disk source depends on the
configuration `(B, k, P)` only through its Mandelstam table. -/
theorem diskSource_eq_of_mandelstam_eq (B : LinearMap.BilinForm K V)
    (B' : LinearMap.BilinForm K V') (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j)
    (P2 : List ℕ → List ℕ → K) :
    DiskSource.diskSource B k P n P2 = DiskSource.diskSource B' k' P' n P2 := by
  have htab : DiskSource.mandelstam B k P n = DiskSource.mandelstam B' k' P' n :=
    funext fun i => funext fun j => hs i j
  unfold DiskSource.diskSource
  rw [htab]
  exact ShiftPionLabelOne227.diskSourceCanonical_congr n _ P2 _ _
    fun r hr => Cvec_eq_of_mandelstam_eq B B' k P k' P' n hs r hr

/-- **BD1 (actual source).**  The disk source with the 083 polynomial period evaluated at its own
table depends only on the table. -/
theorem actualSource_eq_of_mandelstam_eq (B : LinearMap.BilinForm K V)
    (B' : LinearMap.BilinForm K V') (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j) :
    DiskSource.diskSource B k P n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) =
      DiskSource.diskSource B' k' P' n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B' k' P' n)) := by
  have htab : DiskSource.mandelstam B k P n = DiskSource.mandelstam B' k' P' n :=
    funext fun i => funext fun j => hs i j
  rw [htab]
  exact diskSource_eq_of_mandelstam_eq B B' k P k' P' n hs _

omit [CharZero K] in
/-- **BD1 (`treeSum`, raw form).**  The tree sum of the hard word `(k₁, …, k_h)` depends only on
the hard pair products `B (k (i+1)) (k (j+1))` and on `B (k (i+1)) P` (first argument hard). -/
theorem treeSum_eq_of_gram (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (h : ℕ)
    (hkk : ∀ i j, i < h → j < h → B (k (i + 1)) (k (j + 1)) = B' (k' (i + 1)) (k' (j + 1)))
    (hkP : ∀ i, i < h → B (k (i + 1)) P = B' (k' (i + 1)) P') :
    ChiralAction.treeSum B P ((List.range h).map fun i => k (i + 1)) =
      ChiralAction.treeSum B' P' ((List.range h).map fun i => k' (i + 1)) :=
  treeSum_gram B B' (fun i => k (i + 1)) (fun i => k' (i + 1)) {i | i < h}
    (fun a ha b hb => hkk a b ha hb) P P' (fun a ha => hkP a ha) (List.range h)
    (fun _ ha => List.mem_range.mp ha)

/-- **BD1 (`treeSum`, table entries used).**  The tree sum of the hard word reads exactly the
hard–hard table entries `(i, j)`, `1 ≤ i, j ≤ n-2`, and the hard–half-parent entries `(i, n-1)`,
`1 ≤ i ≤ n-2` (`= B(kᵢ, P)`); it uses neither `B(P,P)` nor momentum conservation. -/
theorem treeSum_eq_of_entries (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hhard : ∀ i j, 1 ≤ i → i ≤ n - 2 → 1 ≤ j → j ≤ n - 2 →
      DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j)
    (hpar : ∀ i, 1 ≤ i → i ≤ n - 2 →
      DiskSource.mandelstam B k P n i (n - 1) = DiskSource.mandelstam B' k' P' n i (n - 1)) :
    ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) =
      ChiralAction.treeSum B' P' ((List.range (n - 2)).map fun i => k' (i + 1)) := by
  refine treeSum_eq_of_gram B B' k P k' P' (n - 2) (fun i j hi hj => ?_) (fun i hi => ?_)
  · have h := hhard (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [mandelstam_hard_hard B k P n _ _ (by omega) (by omega) (by omega) (by omega),
      mandelstam_hard_hard B' k' P' n _ _ (by omega) (by omega) (by omega) (by omega)] at h
    exact mul_left_cancel₀ two_ne_zero h
  · have h := hpar (i + 1) (by omega) (by omega)
    rwa [mandelstam_hard_half B k P n _ (by omega) (by omega),
      mandelstam_hard_half B' k' P' n _ (by omega) (by omega)] at h

/-- **BD1 (`treeSum`).**  In particular equal tables give equal tree sums. -/
theorem treeSum_eq_of_mandelstam_eq (B : LinearMap.BilinForm K V)
    (B' : LinearMap.BilinForm K V') (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j) :
    ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) =
      ChiralAction.treeSum B' P' ((List.range (n - 2)).map fun i => k' (i + 1)) :=
  treeSum_eq_of_entries B B' k P k' P' n (fun i j _ _ _ _ => hs i j) (fun i _ _ => hs i (n - 1))

/-- **BD1 (`RegularChannels`).**  The channel-exclusion hypothesis of Theorem 1 depends only on the
Mandelstam table. -/
theorem regularChannels_iff_of_mandelstam_eq (B : LinearMap.BilinForm K V)
    (B' : LinearMap.BilinForm K V') (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j) :
    DiskSource.RegularChannels B k P n ↔ DiskSource.RegularChannels B' k' P' n := by
  have hG : ∀ a ∈ (Set.univ : Set ℕ), ∀ b ∈ (Set.univ : Set ℕ),
      B (DiskSource.endpointLegN K k P n a) (DiskSource.endpointLegN K k P n b) =
        B' (DiskSource.endpointLegN K k' P' n a) (DiskSource.endpointLegN K k' P' n b) :=
    fun a _ b _ => legGram_of_mandelstam_eq B B' k P k' P' n hs a b
  have hcol : ∀ r ∈ DiskKernelRows.columns n,
      (DiskSource.RegularWord B (DiskSource.diskWord K k P r).dropLast ↔
        DiskSource.RegularWord B' (DiskSource.diskWord K k' P' r).dropLast) := by
    intro r hr
    rcases Nat.lt_or_ge n 3 with hn | hn
    · have hr0 := eq_nil_of_mem_columns n hn r hr
      subst hr0
      exact ⟨fun _ => regularWord_of_length_le B' _ (by simp [DiskSource.diskWord]),
        fun _ => regularWord_of_length_le B _ (by simp [DiskSource.diskWord])⟩
    · have hbd : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n - 2 := fun x hx =>
        ⟨by have := (mem_columns_bounds n r hr x hx).1; omega, (mem_columns_bounds n r hr x hx).2⟩
      rw [diskWord_eq_map k P n r hn hbd, diskWord_eq_map k' P' n r hn hbd,
        ← List.map_dropLast, ← List.map_dropLast]
      exact regularWord_gram B B' _ _ Set.univ hG _ fun _ _ => Set.mem_univ _
  have hhard : ∀ j,
      (DiskSource.RegularWord B ((DiskSource.hardWord k n).rotate j) ↔
        DiskSource.RegularWord B' ((DiskSource.hardWord k' n).rotate j)) := by
    intro j
    rw [hardWord_eq_map (K := K) k P n, hardWord_eq_map (K := K) k' P' n, ← List.map_rotate,
      ← List.map_rotate]
    exact regularWord_gram B B' _ _ Set.univ hG _ fun _ _ => Set.mem_univ _
  unfold DiskSource.RegularChannels
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr => (hcol r hr).mp (h1 r hr), fun j hj => (hhard j).mp (h2 j hj)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr => (hcol r hr).mpr (h1 r hr), fun j hj => (hhard j).mpr (h2 j hj)⟩

/-- **BD1 (transfer of the Theorem-1 clause).**  For any kinematics-aware period family `P2of`, the
equation `diskSource … (P2of n table) = treeSum …` holds at one configuration iff it holds at any
other configuration (same field, any module) with the same Mandelstam table. -/
theorem clause_iff_of_mandelstam_eq (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hs : ∀ i j, DiskSource.mandelstam B k P n i j = DiskSource.mandelstam B' k' P' n i j) :
    DiskSource.diskSource B k P n (P2of n (DiskSource.mandelstam B k P n)) =
        ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) ↔
      DiskSource.diskSource B' k' P' n (P2of n (DiskSource.mandelstam B' k' P' n)) =
        ChiralAction.treeSum B' P' ((List.range (n - 2)).map fun i => k' (i + 1)) := by
  have htab : DiskSource.mandelstam B k P n = DiskSource.mandelstam B' k' P' n :=
    funext fun i => funext fun j => hs i j
  rw [diskSource_eq_of_mandelstam_eq B B' k P k' P' n hs,
    treeSum_eq_of_mandelstam_eq B B' k P k' P' n hs, htab]

end

/-! ### E. BD2: ring homomorphisms of the coefficient field (matrix forms) -/

/-- The `CharZero` hypothesis on the target field of a ring homomorphism is automatic. -/
theorem charZero_of_ringHom {K K' : Type*} [Field K] [CharZero K] [Field K'] (φ : K →+* K') :
    CharZero K' :=
  (RingHom.charZero_iff φ.injective).mp inferInstance

section

variable {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [CharZero K'] in
/-- The Mandelstam table of the mapped configuration is the image table (031 `mandelstam_map`). -/
theorem mandelstam_comp_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ) :
    DiskSource.mandelstam (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n =
      fun i j => φ (DiskSource.mandelstam (Matrix.toBilin' G) k P n i j) :=
  funext fun i => funext fun j => DiskShiftFamily.mandelstam_map φ G k P n i j

/-- **BD2 (`diskSource`).**  The 029 disk source of a matrix form commutes with every ring
homomorphism of characteristic-zero fields, for every period matrix `P2`. -/
theorem diskSource_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ)
    (P2 : List ℕ → List ℕ → K) :
    φ (DiskSource.diskSource (Matrix.toBilin' G) k P n P2) =
      DiskSource.diskSource (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n
        (fun β δ => φ (P2 β δ)) := by
  unfold DiskSource.diskSource
  rw [mandelstam_comp_map φ G k P n]
  exact (DiskShiftFamily.diskSourceCanonical_map φ n _ P2 _ _ _ (fun _ _ => rfl)
    (fun r => DiskShiftFamily.Cvec_map φ G k P n r)).symm

/-- **BD2 (period).**  The 083 polynomial period commutes with every ring homomorphism
(031 `P2of_map`: the coefficient map out of `ℚ` is unique). -/
theorem actualPeriod_map (n : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ) :
    φ (DiskActualPeriodSpecialization.actualPeriod K n s β δ) =
      DiskActualPeriodSpecialization.actualPeriod K' n (fun i j => φ (s i j)) β δ :=
  DiskShiftFamily.P2of_map DiskActualPeriodFamily.family φ n s β δ

/-- **BD2 (actual source).**  The disk source with the 083 period evaluated at its own table. -/
theorem actualSource_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ) :
    φ (DiskSource.diskSource (Matrix.toBilin' G) k P n
        (DiskActualPeriodSpecialization.actualPeriod K n
          (DiskSource.mandelstam (Matrix.toBilin' G) k P n))) =
      DiskSource.diskSource (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n
        (DiskActualPeriodSpecialization.actualPeriod K' n
          (DiskSource.mandelstam (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n)) := by
  rw [diskSource_map φ G k P n, mandelstam_comp_map φ G k P n]
  congr 1
  funext β δ
  exact actualPeriod_map φ n _ β δ

omit [CharZero K] [CharZero K'] in
/-- **BD2 (`treeSum`).**  027 `CayleyFunctorial.treeSum_map`, restated on the hard word. -/
theorem treeSum_hard_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (h : ℕ) :
    φ (ChiralAction.treeSum (Matrix.toBilin' G) P ((List.range h).map fun i => k (i + 1))) =
      ChiralAction.treeSum (Matrix.toBilin' (G.map φ)) (φ ∘ P)
        ((List.range h).map fun i => φ ∘ k (i + 1)) := by
  rw [← CayleyFunctorial.treeSum_map φ G P, List.map_map]
  rfl

omit [CharZero K] [CharZero K'] in
/-- `RegularWord` is invariant under a field homomorphism (it is injective). -/
theorem regularWord_map_iff (G : Matrix ι ι K) (w : List (ι → K)) :
    DiskSource.RegularWord (Matrix.toBilin' (G.map φ)) (w.map (CayleyFunctorial.mapVec φ)) ↔
      DiskSource.RegularWord (Matrix.toBilin' G) w := by
  have key : ∀ i l : ℕ,
      Matrix.toBilin' (G.map φ)
          (total (DiskSource.subBlock (w.map (CayleyFunctorial.mapVec φ)) i l))
          (total (DiskSource.subBlock (w.map (CayleyFunctorial.mapVec φ)) i l)) =
        φ (Matrix.toBilin' G (total (DiskSource.subBlock w i l))
          (total (DiskSource.subBlock w i l))) := by
    intro i l
    simp only [DiskSource.subBlock, total, ← List.map_drop, ← List.map_take,
      CayleyFunctorial.mapVec_sum, CayleyFunctorial.toBilin'_map]
  unfold DiskSource.RegularWord
  simp only [List.length_map, key, map_ne_zero]

omit [CharZero K] [CharZero K'] in
/-- **BD2 (`RegularChannels`).**  The channel-exclusion set is invariant under a field
homomorphism. -/
theorem regularChannels_map_iff (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ) :
    DiskSource.RegularChannels (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n ↔
      DiskSource.RegularChannels (Matrix.toBilin' G) k P n := by
  have h1 : ∀ r, (DiskSource.diskWord K' (fun i => φ ∘ k i) (φ ∘ P) r).dropLast =
      (DiskSource.diskWord K k P r).dropLast.map (CayleyFunctorial.mapVec φ) := by
    intro r
    rw [List.map_dropLast, ← DiskShiftFamily.diskWord_map]
    rfl
  have h2 : ∀ j, (DiskSource.hardWord (fun i => φ ∘ k i) n).rotate j =
      ((DiskSource.hardWord k n).rotate j).map (CayleyFunctorial.mapVec φ) := by
    intro j
    rw [List.map_rotate]
    congr 1
    simp only [DiskSource.hardWord, List.map_map]
    rfl
  unfold DiskSource.RegularChannels
  simp only [h1, h2, regularWord_map_iff]

/-- **BD2 (the Theorem-1 clause).**  For a matrix form, the clause `diskSource … (actualPeriod …)
= treeSum …` holds over `K` iff it holds for the image configuration over `K'`. -/
theorem clause_map_iff (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ) :
    DiskSource.diskSource (Matrix.toBilin' G) k P n
          (DiskActualPeriodSpecialization.actualPeriod K n
            (DiskSource.mandelstam (Matrix.toBilin' G) k P n)) =
        ChiralAction.treeSum (Matrix.toBilin' G) P ((List.range (n - 2)).map fun i => k (i + 1)) ↔
      DiskSource.diskSource (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n
          (DiskActualPeriodSpecialization.actualPeriod K' n
            (DiskSource.mandelstam (Matrix.toBilin' (G.map φ)) (fun i => φ ∘ k i) (φ ∘ P) n)) =
        ChiralAction.treeSum (Matrix.toBilin' (G.map φ)) (φ ∘ P)
          ((List.range (n - 2)).map fun i => φ ∘ k (i + 1)) := by
  rw [← actualSource_map φ G k P n, ← treeSum_hard_map φ G k P (n - 2), φ.injective.eq_iff]

end

/-! ### F. BD3: realization over the same field (isometric pullback; the 158 metric) -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

omit [CharZero K] in
/-- Legs under a linear map carrying the hard legs and the parent. -/
theorem endpointLegN_pullback (F : V' →ₗ[K] V) (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V')
    (n : ℕ) (hk : ∀ i, 1 ≤ i → i ≤ n - 2 → F (k' i) = k i) (hP : F P' = P) (i : ℕ) :
    F (DiskSource.endpointLegN K k' P' n i) = DiskSource.endpointLegN K k P n i := by
  simp only [DiskSource.endpointLegN]
  split_ifs with h1 h2
  · exact hk i h1.1 h1.2
  · rw [map_smul, hP]
  · exact map_zero F

omit [CharZero K] in
/-- **Isometric pullback.**  If `B' x y = B (F x) (F y)` for a linear `F` carrying the hard legs and
the parent of `(k', P')` to those of `(k, P)`, the Mandelstam tables agree. -/
theorem mandelstam_pullback (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (F : V' →ₗ[K] V) (hB : ∀ x y, B' x y = B (F x) (F y))
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (n : ℕ)
    (hk : ∀ i, 1 ≤ i → i ≤ n - 2 → F (k' i) = k i) (hP : F P' = P) :
    DiskSource.mandelstam B' k' P' n = DiskSource.mandelstam B k P n := by
  funext i j
  simp only [DiskSource.mandelstam, hB, endpointLegN_pullback F k P k' P' n hk hP]

/-- Membership in the 029 standard hard word `1, …, n-2`. -/
theorem mem_stdWord (n i : ℕ) : i ∈ DiskSource.stdWord n ↔ 1 ≤ i ∧ i ≤ n - 2 := by
  simp only [DiskSource.stdWord, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro h
    exact ⟨i - 1, by omega, by omega⟩

variable (K) in
/-- Coordinates of the 158 realization: `x ↦ Σ_a x a • k a` over the hard labels `1, …, n-2`. -/
def coord158 (k : ℕ → V) (n : ℕ) :
    (FiniteGramRealization158.Label (DiskSource.stdWord n) → K) →ₗ[K] V :=
  Fintype.linearCombination K fun a => k a.1

variable (K) in
/-- The realized parent: minus the sum of the 158 letters of the hard labels `1, …, n-2`. -/
def parent158 (n : ℕ) : FiniteGramRealization158.Label (DiskSource.stdWord n) → K :=
  -∑ i ∈ Finset.Icc 1 (n - 2), FiniteGramRealization158.letter (DiskSource.stdWord n) i

/-- **The 158 metric at the table of a configuration is the pullback of `B`** along `coord158`,
provided `B` is symmetric and the hard legs are null (158's `gramMatrix` has zero diagonal and is
symmetrized by `sp`, so both hypotheses are necessary for this identity). -/
theorem metric158_pullback (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (x y : FiniteGramRealization158.Label (DiskSource.stdWord n) → K) :
    FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n) x y =
      B (coord158 K k n x) (coord158 K k n y) := by
  have hext : FiniteGramRealization158.metric (DiskSource.stdWord n)
      (DiskSource.mandelstam B k P n) = B.compl₁₂ (coord158 K k n) (coord158 K k n) := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun K _) fun a b => ?_
    rw [Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.compl₁₂_apply]
    have ha := (mem_stdWord n a.1).mp (List.mem_toFinset.mp a.2)
    have hb := (mem_stdWord n b.1).mp (List.mem_toFinset.mp b.2)
    simp only [FiniteGramRealization158.metric, Matrix.toBilin'_single,
      FiniteGramRealization158.gramMatrix, coord158, Fintype.linearCombination_apply_single,
      one_smul]
    split_ifs with hab
    · subst hab
      exact (hnull a.1 ha.1 ha.2).symm
    · unfold DiskPeriodBG.sp
      split_ifs
      · rw [mandelstam_hard_hard B k P n _ _ ha.1 ha.2 hb.1 hb.2]
        ring
      · rw [mandelstam_hard_hard B k P n _ _ hb.1 hb.2 ha.1 ha.2, hsymm]
        ring
  rw [hext, LinearMap.compl₁₂_apply]

omit [CharZero K] in
theorem coord158_letter (k : ℕ → V) (n i : ℕ) (hi : 1 ≤ i ∧ i ≤ n - 2) :
    coord158 K k n (FiniteGramRealization158.letter (DiskSource.stdWord n) i) = k i := by
  have hmem : i ∈ (DiskSource.stdWord n).toFinset :=
    List.mem_toFinset.mpr ((mem_stdWord n i).mpr hi)
  rw [FiniteGramRealization158.letter, dite_eq_left hmem, coord158,
    Fintype.linearCombination_apply_single, one_smul]

omit [CharZero K] in
/-- Under conservation the realized parent is carried to `P`. -/
theorem coord158_parent (k : ℕ → V) (P : V) (n : ℕ)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    coord158 K k n (parent158 K n) = P := by
  rw [parent158, map_neg, map_sum,
    Finset.sum_congr rfl fun i hi => coord158_letter k n i (Finset.mem_Icc.mp hi),
    eq_neg_of_add_eq_zero_left hcons, neg_neg]

/-- **BD3 (158 realization of the table).**  A symmetric, null-hard-leg, conserving configuration
over any module has the same Mandelstam table as the finite matrix configuration of 158: metric
`FiniteGramRealization158.metric (stdWord n) (mandelstam B k P n)`, hard legs the letters, parent
`parent158 K n = -(Σ hard letters)`. -/
theorem realization158_mandelstam (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    DiskSource.mandelstam
        (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
        (FiniteGramRealization158.letter (DiskSource.stdWord n)) (parent158 K n) n =
      DiskSource.mandelstam B k P n :=
  mandelstam_pullback B _ (coord158 K k n) (metric158_pullback B k P n hsymm hnull) k P _ _ n
    (fun i h1 h2 => coord158_letter k n i ⟨h1, h2⟩) (coord158_parent k P n hcons)

/-- **BD3 (`diskSource`).** -/
theorem realization158_diskSource (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) (P2 : List ℕ → List ℕ → K) :
    DiskSource.diskSource B k P n P2 =
      DiskSource.diskSource
        (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
        (FiniteGramRealization158.letter (DiskSource.stdWord n)) (parent158 K n) n P2 :=
  diskSource_eq_of_mandelstam_eq B _ k P _ _ n
    (fun i j => by rw [realization158_mandelstam B k P n hsymm hnull hcons]) P2

/-- **BD3 (`treeSum`).** -/
theorem realization158_treeSum (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) =
      ChiralAction.treeSum
        (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
        (parent158 K n)
        ((List.range (n - 2)).map fun i =>
          FiniteGramRealization158.letter (DiskSource.stdWord n) (i + 1)) :=
  treeSum_eq_of_mandelstam_eq B _ k P _ _ n
    (fun i j => by rw [realization158_mandelstam B k P n hsymm hnull hcons])

/-- **BD3 (`RegularChannels`).** -/
theorem realization158_regularChannels (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    DiskSource.RegularChannels B k P n ↔
      DiskSource.RegularChannels
        (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
        (FiniteGramRealization158.letter (DiskSource.stdWord n)) (parent158 K n) n :=
  regularChannels_iff_of_mandelstam_eq B _ k P _ _ n
    (fun i j => by rw [realization158_mandelstam B k P n hsymm hnull hcons])

/-- **BD3 (kinematics of the realization).**  The 158 configuration is symmetric, its letters are
null, it is conserving by construction, and its parent has the norm `B P P`. -/
theorem realization158_kinematics (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    (∀ v w, FiniteGramRealization158.metric (DiskSource.stdWord n)
        (DiskSource.mandelstam B k P n) v w =
      FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n) w v) ∧
    (∀ i, FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n)
        (FiniteGramRealization158.letter (DiskSource.stdWord n) i)
        (FiniteGramRealization158.letter (DiskSource.stdWord n) i) = 0) ∧
    FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n)
        (parent158 K n) (parent158 K n) = B P P ∧
    (∑ i ∈ Finset.Icc 1 (n - 2), FiniteGramRealization158.letter (DiskSource.stdWord n) i) +
        parent158 K n = 0 := by
  refine ⟨FiniteGramRealization158.metric_symmetric _ _,
    fun i => FiniteGramRealization158.letter_null _ _ i, ?_, ?_⟩
  · rw [metric158_pullback B k P n hsymm hnull, coord158_parent k P n hcons]
  · rw [parent158, add_neg_cancel]

/-- **BD3 (transfer of the Theorem-1 clause from the 158 realization).** -/
theorem clause_of_realization158 (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (h : DiskSource.diskSource
          (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
          (FiniteGramRealization158.letter (DiskSource.stdWord n)) (parent158 K n) n
          (P2of n (DiskSource.mandelstam
            (FiniteGramRealization158.metric (DiskSource.stdWord n)
              (DiskSource.mandelstam B k P n))
            (FiniteGramRealization158.letter (DiskSource.stdWord n)) (parent158 K n) n)) =
        ChiralAction.treeSum
          (FiniteGramRealization158.metric (DiskSource.stdWord n) (DiskSource.mandelstam B k P n))
          (parent158 K n)
          ((List.range (n - 2)).map fun i =>
            FiniteGramRealization158.letter (DiskSource.stdWord n) (i + 1))) :
    DiskSource.diskSource B k P n (P2of n (DiskSource.mandelstam B k P n)) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) :=
  (clause_iff_of_mandelstam_eq P2of B _ k P _ _ n
    (fun i j => by rw [realization158_mandelstam B k P n hsymm hnull hcons])).mpr h

/-- **BD3 (reduction of "any module" to finite matrix forms, one level `n`).**  If the Theorem-1
clause at level `n` (any `P2of`) holds for every symmetric, null, conserving, regular matrix
configuration on the finite label type `Label (stdWord n)`, it holds for every configuration over
every `K`-module.  This is a reduction statement; its premise is the level-`n` clause on matrix
forms and is not proved here. -/
theorem clause_of_matrix_clauses (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K) (n : ℕ)
    (hmat : ∀ (G : Matrix (FiniteGramRealization158.Label (DiskSource.stdWord n))
        (FiniteGramRealization158.Label (DiskSource.stdWord n)) K)
      (k' : ℕ → FiniteGramRealization158.Label (DiskSource.stdWord n) → K)
      (P' : FiniteGramRealization158.Label (DiskSource.stdWord n) → K),
      (∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) →
      (∀ i, 1 ≤ i → i ≤ n - 2 → Matrix.toBilin' G (k' i) (k' i) = 0) →
      Matrix.toBilin' G P' P' = 0 →
      (∑ i ∈ Finset.Icc 1 (n - 2), k' i) + P' = 0 →
      DiskSource.RegularChannels (Matrix.toBilin' G) k' P' n →
      DiskSource.diskSource (Matrix.toBilin' G) k' P' n
          (P2of n (DiskSource.mandelstam (Matrix.toBilin' G) k' P' n)) =
        ChiralAction.treeSum (Matrix.toBilin' G) P' ((List.range (n - 2)).map fun i => k' (i + 1)))
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (hreg : DiskSource.RegularChannels B k P n) :
    DiskSource.diskSource B k P n (P2of n (DiskSource.mandelstam B k P n)) =
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) := by
  obtain ⟨hs', hn', hp', hc'⟩ := realization158_kinematics B k P n hsymm hnull hcons
  refine clause_of_realization158 P2of B k P n hsymm hnull hcons ?_
  exact hmat (FiniteGramRealization158.gramMatrix (DiskSource.stdWord n)
      (DiskSource.mandelstam B k P n)) _ _ hs' (fun i _ _ => hn' i) (hp'.trans hP) hc'
    ((realization158_regularChannels B k P n hsymm hnull hcons).mp hreg)


/-! #### BD3b: hypothesis-free realization by the Gram matrix of the legs (auxiliary) -/

/-- The Gram matrix of the equal-split legs on the labels `0, …, n` (auxiliary object of this
component, not the 158 metric and not a physical table). -/
def legGram (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) :
    Matrix (FiniteGramRealization158.Label (List.range (n + 1)))
      (FiniteGramRealization158.Label (List.range (n + 1))) K :=
  Matrix.of fun a b =>
    B (DiskSource.endpointLegN K k P n a.1) (DiskSource.endpointLegN K k P n b.1)

variable (K) in
/-- Coordinates of the Gram realization: `x ↦ Σ_a x a • leg a` over the labels `0, …, n`. -/
def coordGram (k : ℕ → V) (P : V) (n : ℕ) :
    (FiniteGramRealization158.Label (List.range (n + 1)) → K) →ₗ[K] V :=
  Fintype.linearCombination K fun a => DiskSource.endpointLegN K k P n a.1

omit [CharZero K] in
theorem legGram_pullback (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (x y : FiniteGramRealization158.Label (List.range (n + 1)) → K) :
    Matrix.toBilin' (legGram B k P n) x y = B (coordGram K k P n x) (coordGram K k P n y) := by
  have hext : Matrix.toBilin' (legGram B k P n) =
      B.compl₁₂ (coordGram K k P n) (coordGram K k P n) := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun K _) fun a b => ?_
    rw [Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.compl₁₂_apply, Matrix.toBilin'_single]
    simp only [legGram, Matrix.of_apply, coordGram, Fintype.linearCombination_apply_single,
      one_smul]
  rw [hext, LinearMap.compl₁₂_apply]

omit [CharZero K] in
theorem coordGram_letter (k : ℕ → V) (P : V) (n i : ℕ) (hi : i ≤ n) :
    coordGram K k P n (FiniteGramRealization158.letter (List.range (n + 1)) i) =
      DiskSource.endpointLegN K k P n i := by
  have hmem : i ∈ (List.range (n + 1)).toFinset :=
    List.mem_toFinset.mpr (List.mem_range.mpr (by omega))
  rw [FiniteGramRealization158.letter, dite_eq_left hmem, coordGram,
    Fintype.linearCombination_apply_single, one_smul]

/-- **BD3b (every configuration).**  With no hypothesis on `B`, `k`, `P`, the matrix configuration
`(toBilin' (legGram B k P n), letter, 2 • letter (n-1))` on the labels `0, …, n` has the same table. -/
theorem gramRealization_mandelstam (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) :
    DiskSource.mandelstam (Matrix.toBilin' (legGram B k P n))
        (FiniteGramRealization158.letter (List.range (n + 1)))
        ((2 : K) • FiniteGramRealization158.letter (List.range (n + 1)) (n - 1)) n =
      DiskSource.mandelstam B k P n := by
  refine mandelstam_pullback B _ (coordGram K k P n) (legGram_pullback B k P n) k P _ _ n
    (fun i h1 h2 => ?_) ?_
  · rw [coordGram_letter k P n i (by omega), endpointLegN_hard k P n i h1 h2]
  · rw [map_smul, coordGram_letter k P n (n - 1) (by omega), endpointLegN_half, smul_smul]
    norm_num

/-- **BD3b (`diskSource`, `treeSum`, `RegularChannels` of every configuration).** -/
theorem gramRealization_objects (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (P2 : List ℕ → List ℕ → K) :
    DiskSource.diskSource B k P n P2 =
        DiskSource.diskSource (Matrix.toBilin' (legGram B k P n))
          (FiniteGramRealization158.letter (List.range (n + 1)))
          ((2 : K) • FiniteGramRealization158.letter (List.range (n + 1)) (n - 1)) n P2 ∧
      ChiralAction.treeSum B P ((List.range (n - 2)).map fun i => k (i + 1)) =
        ChiralAction.treeSum (Matrix.toBilin' (legGram B k P n))
          ((2 : K) • FiniteGramRealization158.letter (List.range (n + 1)) (n - 1))
          ((List.range (n - 2)).map fun i =>
            FiniteGramRealization158.letter (List.range (n + 1)) (i + 1)) ∧
      (DiskSource.RegularChannels B k P n ↔
        DiskSource.RegularChannels (Matrix.toBilin' (legGram B k P n))
          (FiniteGramRealization158.letter (List.range (n + 1)))
          ((2 : K) • FiniteGramRealization158.letter (List.range (n + 1)) (n - 1)) n) := by
  have hs : ∀ i j, DiskSource.mandelstam B k P n i j =
      DiskSource.mandelstam (Matrix.toBilin' (legGram B k P n))
        (FiniteGramRealization158.letter (List.range (n + 1)))
        ((2 : K) • FiniteGramRealization158.letter (List.range (n + 1)) (n - 1)) n i j := by
    intro i j
    rw [gramRealization_mandelstam B k P n]
  exact ⟨diskSource_eq_of_mandelstam_eq B _ k P _ _ n hs P2,
    treeSum_eq_of_mandelstam_eq B _ k P _ _ n hs,
    regularChannels_iff_of_mandelstam_eq B _ k P _ _ n hs⟩

end

/-! ### G. BD4: the table dictionary on option labels -/

/-- The legs on option labels: `none ↦ P` (the parent), `some i ↦ k (i + 1)`. -/
def legOf {V : Type*} (k : ℕ → V) (P : V) (h : ℕ) : Option (Fin h) → V
  | none => P
  | some i => k ((i : ℕ) + 1)

theorem legOf_some_sub {V : Type*} (k : ℕ → V) (P : V) (h x : ℕ) (hx : 1 ≤ x ∧ x ≤ h) :
    legOf k P h (some ⟨x - 1, by omega⟩) = k x := by
  simp only [legOf]
  congr 1
  omega

section

variable {K : Type*} [Field K] [CharZero K]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

omit [CharZero K] in
theorem endpointLegN_halfParent (k : ℕ → V) (P : V) (h x : ℕ) (hx' : x = h + 1 ∨ x = h + 2) :
    DiskSource.endpointLegN K k P (h + 2) x = (1 / 2 : K) • P := by
  simp only [DiskSource.endpointLegN]
  split_ifs <;> first | rfl | omega

omit [CharZero K] in
theorem endpointLegN_junk (k : ℕ → V) (P : V) (h x : ℕ) (hx : ¬(1 ≤ x ∧ x ≤ h))
    (hx' : ¬(x = h + 1 ∨ x = h + 2)) :
    DiskSource.endpointLegN K k P (h + 2) x = 0 := by
  simp only [DiskSource.endpointLegN]
  split_ifs <;> first | rfl | omega

/-- **BD4 (the explicit dictionary).**  Every entry of the 029 table at `n = h + 2` in terms of the
legs `legOf k P h`: hard–hard `2 B(kᵢ, kⱼ)`; hard–half-parent (`j = h+1` or `j = h+2`, both
half-parents carry `P/2`) `2 B(kᵢ, P/2) = B(kᵢ, P)`; half–half `2 B(P/2, P/2) = B(P, P)/2`; every
other label (`0` and `> h + 2`) gives `0`. -/
theorem mandelstam_legOf (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h i j : ℕ) :
    DiskSource.mandelstam B k P (h + 2) i j =
      if hi : 1 ≤ i ∧ i ≤ h then
        if hj : 1 ≤ j ∧ j ≤ h then
          2 * B (legOf k P h (some ⟨i - 1, by omega⟩)) (legOf k P h (some ⟨j - 1, by omega⟩))
        else if j = h + 1 ∨ j = h + 2 then
          B (legOf k P h (some ⟨i - 1, by omega⟩)) (legOf k P h none)
        else 0
      else if i = h + 1 ∨ i = h + 2 then
        if hj : 1 ≤ j ∧ j ≤ h then
          B (legOf k P h none) (legOf k P h (some ⟨j - 1, by omega⟩))
        else if j = h + 1 ∨ j = h + 2 then
          B (legOf k P h none) (legOf k P h none) / 2
        else 0
      else 0 := by
  have hard : ∀ x, 1 ≤ x ∧ x ≤ h → DiskSource.endpointLegN K k P (h + 2) x = k x :=
    fun x hx => endpointLegN_hard k P (h + 2) x hx.1 (by omega)
  simp only [DiskSource.mandelstam]
  by_cases hi : 1 ≤ i ∧ i ≤ h
  · rw [dite_eq_left hi, hard i hi, legOf_some_sub k P h i hi]
    by_cases hj : 1 ≤ j ∧ j ≤ h
    · rw [dite_eq_left hj, hard j hj, legOf_some_sub k P h j hj]
    · rw [dite_eq_right hj]
      by_cases hj' : j = h + 1 ∨ j = h + 2
      · rw [ite_eq_left hj', endpointLegN_halfParent k P h j hj']
        simp only [legOf, map_smul, smul_eq_mul]
        ring
      · rw [ite_eq_right hj', endpointLegN_junk k P h j hj hj', map_zero, mul_zero]
  · rw [dite_eq_right hi]
    by_cases hi' : i = h + 1 ∨ i = h + 2
    · rw [ite_eq_left hi', endpointLegN_halfParent k P h i hi']
      by_cases hj : 1 ≤ j ∧ j ≤ h
      · rw [dite_eq_left hj, hard j hj, legOf_some_sub k P h j hj]
        simp only [legOf, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      · rw [dite_eq_right hj]
        by_cases hj' : j = h + 1 ∨ j = h + 2
        · rw [ite_eq_left hj', endpointLegN_halfParent k P h j hj']
          simp only [legOf, map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        · rw [ite_eq_right hj', endpointLegN_junk k P h j hj hj', map_zero, mul_zero]
    · rw [ite_eq_right hi', endpointLegN_junk k P h i hi hi', map_zero, LinearMap.zero_apply,
        mul_zero]

omit [CharZero K] in
theorem mandelstam_some_some (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (a b : Fin h) :
    DiskSource.mandelstam B k P (h + 2) ((a : ℕ) + 1) ((b : ℕ) + 1) =
      2 * B (legOf k P h (some a)) (legOf k P h (some b)) := by
  have ha := a.isLt
  have hb := b.isLt
  exact mandelstam_hard_hard B k P (h + 2) _ _ (by omega) (by omega) (by omega) (by omega)

theorem mandelstam_some_none (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (a : Fin h) :
    DiskSource.mandelstam B k P (h + 2) ((a : ℕ) + 1) (h + 1) =
      B (legOf k P h (some a)) (legOf k P h none) := by
  have ha := a.isLt
  have e : h + 1 = h + 2 - 1 := by omega
  rw [e, mandelstam_hard_half B k P (h + 2) _ (by omega) (by omega)]
  rfl

theorem mandelstam_none_some (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (b : Fin h) :
    DiskSource.mandelstam B k P (h + 2) (h + 1) ((b : ℕ) + 1) =
      B (legOf k P h none) (legOf k P h (some b)) := by
  have hb := b.isLt
  have e : h + 1 = h + 2 - 1 := by omega
  rw [e, mandelstam_half_hard B k P (h + 2) _ (by omega) (by omega)]
  rfl

theorem mandelstam_none_none (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ) :
    DiskSource.mandelstam B k P (h + 2) (h + 1) (h + 1) =
      B (legOf k P h none) (legOf k P h none) / 2 := by
  have e : h + 1 = h + 2 - 1 := by omega
  rw [e, mandelstam_half_half B k P (h + 2)]
  rfl

/-- **BD4 (converse dictionary).**  Equal leg products on all option labels give equal tables. -/
theorem mandelstam_eq_of_legGram (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (h : ℕ)
    (hG : ∀ a b : Option (Fin h),
      B (legOf k P h a) (legOf k P h b) = B' (legOf k' P' h a) (legOf k' P' h b))
    (i j : ℕ) :
    DiskSource.mandelstam B k P (h + 2) i j = DiskSource.mandelstam B' k' P' (h + 2) i j := by
  rw [mandelstam_legOf, mandelstam_legOf]
  simp only [hG]

/-- **BD4 (the table determines the leg products).** -/
theorem legGram_of_mandelstam_eq_legOf (B : LinearMap.BilinForm K V)
    (B' : LinearMap.BilinForm K V') (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (h : ℕ)
    (hs : ∀ i j,
      DiskSource.mandelstam B k P (h + 2) i j = DiskSource.mandelstam B' k' P' (h + 2) i j) :
    ∀ a b : Option (Fin h),
      B (legOf k P h a) (legOf k P h b) = B' (legOf k' P' h a) (legOf k' P' h b)
  | none, none => by
    have e := hs (h + 1) (h + 1)
    rw [mandelstam_none_none, mandelstam_none_none] at e
    exact (div_left_inj' two_ne_zero).mp e
  | some a, none => by
    have e := hs ((a : ℕ) + 1) (h + 1)
    rwa [mandelstam_some_none, mandelstam_some_none] at e
  | none, some b => by
    have e := hs (h + 1) ((b : ℕ) + 1)
    rwa [mandelstam_none_some, mandelstam_none_some] at e
  | some a, some b => by
    have e := hs ((a : ℕ) + 1) ((b : ℕ) + 1)
    rw [mandelstam_some_some, mandelstam_some_some] at e
    exact mul_left_cancel₀ two_ne_zero e

/-- **BD4.**  Two configurations have equal `n = h + 2` tables iff their legs `legOf` have equal
pair products. -/
theorem mandelstam_eq_iff_legGram (B : LinearMap.BilinForm K V) (B' : LinearMap.BilinForm K V')
    (k : ℕ → V) (P : V) (k' : ℕ → V') (P' : V') (h : ℕ) :
    (∀ i j,
      DiskSource.mandelstam B k P (h + 2) i j = DiskSource.mandelstam B' k' P' (h + 2) i j) ↔
      ∀ a b : Option (Fin h),
        B (legOf k P h a) (legOf k P h b) = B' (legOf k' P' h a) (legOf k' P' h b) :=
  ⟨legGram_of_mandelstam_eq_legOf B B' k P k' P' h, mandelstam_eq_of_legGram B B' k P k' P' h⟩

end

end

end YMEYM.GramTableDeterminacy256
