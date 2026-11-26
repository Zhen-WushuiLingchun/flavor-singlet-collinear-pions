import YMEYM.RowFieldsClosure261
import YMEYM.InductionThreadedAssembly244
import YMEYM.EndgameFrame262
import YMEYM.SoftBoundaryCut254
import YMEYM.HalfParentSourceRegular204
import YMEYM.SourceSoftSeries

/-!
# 265 — `LowerCyclicInvariance` from the strict lower-level induction hypothesis, and regularity of
`A_disk − A_χ` along cut paths (end-game link C3.4(c) and the tree side of C3.4)

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**

The only non-kinematic hypothesis of every theorem below that uses it is the *strict lower-level
induction hypothesis* in the literal form in which 262 `EndgameFrame262.OpenPolynomialContact`
supplies it (one universe instance, the one of `K : Type u` and `V = ι → K : Type (max w u)`):

  `IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)`.

* BH1 (`lower_config_legal`): the two lower configurations occurring in 234 `LowerCyclicInvariance`
  (the `lowerLegs` one and the rotated contracted one) satisfy all hypotheses of `Theorem1At` at
  `n' = n − c₀.2 + 1`: null legs (the aggregated leg by `hTcut`), null parent, conservation and
  `DiskSource.RegularChannels`, the latter from the raw 223 genericity `HardGenericExcept` /
  `MixedGenericAll` through the proved channel dictionary `lower_block_dict` (a lower block avoiding
  the aggregated leg is an original hard set disjoint from `T₀`; a block containing it is `T₀ ∪ J`).
  `lower_level_facts`: `4 ≤ h'`, `h' < h`, `Even h'` from `c₀ ∈ civs (n − 2)`.  Literal forms for
  the two sides of `LowerCyclicInvariance`: `lowerLegs_config_legal`, `contracted_config_legal`.
* BH2 (`lowerCyclicInvariance_of_IH`): 234 `LowerCyclicInvariance` from the strict IH (both lower
  disk sources are lower tree sums; 244 `lowerLegs_rotate`; 026 `treeSum_rotate`), hence
  (`cyclicCutResidueIdentity_of_IH`) 229 `CyclicCutResidueIdentity` through 261
  `cyclicCutResidueIdentity_all` without its `hinv` premise.
* BH3 (`treeAlong`, `treeAlong_specializes`, `treeAlong_cut_specializes`): the local tree sum along the
  203 path (same metric, same lifts) specializes when every proper odd cyclic interval is off shell,
  and has at a proper cyclic cut the 026 simple pole with residue `−numer(T₀) ·` (endpoint tree sum of
  the contracted word `(Σ T₀) :: R₀`), literally the configuration of 229 `CyclicCutResidueIdentity`.
* BH4 (`source_sub_tree_regular_cyclic`): `sourceAlong − treeAlong` is a power series at a proper
  cyclic cut (229 K4 = 223 simple pole with its value, BH2, IH, BH3(b), 203 `regular_of_scaled_zero`).
* BH5: the same at a non-cyclic proper hard cut (261 + 229, no IH), at the soft boundary
  `|T| = h − 1` (254, no IH) and at a half-parent cut (204, no IH).

Author-side development, not accepted.  No paper statement is proved here.
-/

set_option autoImplicit false

namespace YMEYM.LowerCyclicIH265

noncomputable section

open ChiralSoftRegular CayleySoftRegular

universe u w

/-! ### A. Generic list lemmas -/

section
theorem list_sum_range_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

variable {K : Type*} [Field K] {ι : Type*}

/-- The 029 momentum sum of `kOfList L` over the hard labels is the sum of `L`. -/
theorem sum_Icc_kOfList (L : List (ι → K)) :
    ∑ i ∈ Finset.Icc 1 L.length, DiskShiftFamily.kOfList L i = L.sum := by
  rw [← EndgameFrame262.sum_fin_eq_sum_Icc,
    Fin.sum_univ_eq_sum_range (fun i => DiskShiftFamily.kOfList L (i + 1)),
    ← list_sum_range_map, DiskShiftFamily.range_map_kOfList]

/-- Every hard momentum of `kOfList L` is a letter of `L`. -/
theorem kOfList_mem (L : List (ι → K)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ L.length) :
    DiskShiftFamily.kOfList L i ∈ L := by
  rw [DiskShiftFamily.kOfList, if_pos ⟨h1, h2⟩, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- A sub-multiset of the image of a duplicate-free list is the image of a duplicate-free
sub-list, with the same sum and length. -/
theorem subperm_map_sum {α M : Type*} [AddCommMonoid M] (g : α → M) {W : List α} (hW : W.Nodup)
    {b : List M} (hb : b.Subperm (W.map g)) :
    ∃ X : List α, X.Nodup ∧ (∀ x ∈ X, x ∈ W) ∧ b.sum = (X.map g).sum ∧ b.length = X.length := by
  obtain ⟨b', hperm, hsub⟩ := hb
  obtain ⟨X, hX, rfl⟩ := List.sublist_map_iff.mp hsub
  exact ⟨X, hW.sublist hX, fun x hx => hX.subset hx, hperm.sum_eq.symm,
    by rw [← hperm.length_eq, List.length_map]⟩

end
/-! ### B. `RegularChannels` of a list configuration from sub-multiset masses -/

section
variable {K : Type*} [Field K] [CharZero K] {ι : Type*}

omit [Field K] [CharZero K] in
theorem subBlock_sublist (A : List (ι → K)) (i l : ℕ) : List.Sublist (DiskSource.subBlock A i l) A :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

omit [Field K] [CharZero K] in
theorem length_subBlock (A : List (ι → K)) {i l : ℕ} (h : i + l ≤ A.length) :
    (DiskSource.subBlock A i l).length = l := by
  simp only [DiskSource.subBlock, List.length_take, List.length_drop]
  omega

omit [CharZero K] in
/-- A permutation of `L` is a regular word if every odd sub-multiset of `L` of length
`3 ≤ l ≤ |L| − 1` has nonzero norm. -/
theorem regularWord_of_perm (B : LinearMap.BilinForm K (ι → K)) (L A : List (ι → K))
    (hA : A.Perm L)
    (hhard : ∀ b : List (ι → K), b.Subperm L → 3 ≤ b.length → b.length % 2 = 1 →
      b.length + 3 ≤ L.length + 2 → B b.sum b.sum ≠ 0) :
    DiskSource.RegularWord B A := by
  intro i l h3 hl hodd hil
  have hlen := length_subBlock A hil
  have hsub : (DiskSource.subBlock A i l).Subperm L :=
    (subBlock_sublist A i l).subperm.trans hA.subperm
  have hAl := hA.length_eq
  exact hhard _ hsub (by rw [hlen]; exact h3) (by rw [hlen]; exact hodd)
    (by rw [hlen]; omega)

omit [CharZero K] in
/-- A permutation of `L` followed by one extra letter `x` is a regular word if the odd
sub-multisets of `L` and the sums `(even sub-multiset) + x` have nonzero norm. -/
theorem regularWord_of_perm_append (B : LinearMap.BilinForm K (ι → K)) (L A : List (ι → K))
    (x : ι → K) (hA : A.Perm L)
    (hhard : ∀ b : List (ι → K), b.Subperm L → 3 ≤ b.length → b.length % 2 = 1 →
      b.length + 3 ≤ L.length + 2 → B b.sum b.sum ≠ 0)
    (hmix : ∀ b : List (ι → K), b.Subperm L → 2 ≤ b.length → b.length + 4 ≤ L.length + 2 →
      B (b.sum + x) (b.sum + x) ≠ 0) :
    DiskSource.RegularWord B (A ++ [x]) := by
  intro i l h3 hl hodd hil
  rw [List.length_append, List.length_singleton] at hl hil
  have hAl := hA.length_eq
  by_cases hin : i + l ≤ A.length
  · have hi : i ≤ A.length := by omega
    have hl' : l ≤ (A.drop i).length := by rw [List.length_drop]; omega
    have e : DiskSource.subBlock (A ++ [x]) i l = DiskSource.subBlock A i l := by
      simp only [DiskSource.subBlock]
      rw [List.drop_append_of_le_length hi, List.take_append_of_le_length hl']
    rw [e]
    have hlen := length_subBlock A hin
    have hsub : (DiskSource.subBlock A i l).Subperm L :=
      (subBlock_sublist A i l).subperm.trans hA.subperm
    exact hhard _ hsub (by rw [hlen]; exact h3) (by rw [hlen]; exact hodd) (by rw [hlen]; omega)
  · have hi : i ≤ A.length := by omega
    have hl' : (A.drop i ++ [x]).length ≤ l := by
      rw [List.length_append, List.length_drop, List.length_singleton]; omega
    have e : DiskSource.subBlock (A ++ [x]) i l = A.drop i ++ [x] := by
      simp only [DiskSource.subBlock]
      rw [List.drop_append_of_le_length hi, List.take_of_length_le hl']
    have hsub : (A.drop i).Subperm L := (List.drop_sublist _ _).subperm.trans hA.subperm
    have hlen : (A.drop i).length = l - 1 := by rw [List.length_drop]; omega
    have h := hmix (A.drop i) hsub (by omega) (by rw [hlen]; omega)
    rw [e]
    simpa only [CayleyTrees.total, List.sum_append, List.sum_singleton] using h

omit [CharZero K] in
/-- The 029 hard word of `kOfList L` at `n' = |L| + 2` is `L`. -/
theorem hardWord_kOfList (L : List (ι → K)) :
    DiskSource.hardWord (DiskShiftFamily.kOfList L) (L.length + 2) = L := by
  rw [DiskSource.hardWord, Nat.add_sub_cancel]
  exact DiskShiftFamily.range_map_kOfList L

omit [CharZero K] in
/-- The standard hard word mapped by `kOfList L` is `L`. -/
theorem stdWord_map_kOfList (L : List (ι → K)) :
    (DiskSource.stdWord (L.length + 2)).map (DiskShiftFamily.kOfList L) = L := by
  rw [DiskSource.stdWord, List.map_map, Nat.add_sub_cancel]
  exact DiskShiftFamily.range_map_kOfList L

omit [CharZero K] in
/-- **`RegularChannels` of a list configuration.**  The 029 regularity of `(kOfList L, P)` at
`n' = |L| + 2` follows from the nonvanishing of the norms of the odd sub-multisets of `L` of length
`3 ≤ l ≤ n' − 3` (hard channels) and of `(sub-multiset of length 2 ≤ l ≤ n' − 4) + ½ P` (mixed
half-parent channels).  Every column word `(1, ρ, n' − 1)` is a permutation of `L` followed by
`½ P`, and every rotation of the hard word is a permutation of `L`. -/
theorem regularChannels_kOfList (B : LinearMap.BilinForm K (ι → K)) (L : List (ι → K))
    (P : ι → K) (n' : ℕ) (hL : L.length + 2 = n') (hL3 : 3 ≤ n')
    (hhard : ∀ b : List (ι → K), b.Subperm L → 3 ≤ b.length → b.length % 2 = 1 →
      b.length + 3 ≤ n' → B b.sum b.sum ≠ 0)
    (hmix : ∀ b : List (ι → K), b.Subperm L → 2 ≤ b.length → b.length + 4 ≤ n' →
      B (b.sum + (1 / 2 : K) • P) (b.sum + (1 / 2 : K) • P) ≠ 0) :
    DiskSource.RegularChannels B (DiskShiftFamily.kOfList L) P n' := by
  subst hL
  refine ⟨fun r hr => ?_, fun j _ => ?_⟩
  · have hrp : r.Perm (DiskKernelRows.hardLabels (L.length + 2)) := List.mem_permutations'.mp hr
    have hA : ((1 :: r).map (DiskShiftFamily.kOfList L)).Perm L := by
      have h := (hrp.cons 1).map (DiskShiftFamily.kOfList L)
      rwa [← HardCutRowReduction234.stdWord_eq_cons (n := L.length + 2) hL3,
        stdWord_map_kOfList] at h
    have e : (DiskSource.diskWord K (DiskShiftFamily.kOfList L) P r).dropLast =
        (1 :: r).map (DiskShiftFamily.kOfList L) ++ [(1 / 2 : K) • P] := by
      rw [DiskSource.diskWord,
        show [DiskShiftFamily.kOfList L 1] ++ r.map (DiskShiftFamily.kOfList L) ++
            [(1 / 2 : K) • P, (1 / 2 : K) • P] =
          ((1 :: r).map (DiskShiftFamily.kOfList L) ++ [(1 / 2 : K) • P]) ++ [(1 / 2 : K) • P] by
          simp,
        List.dropLast_concat]
    rw [e]
    exact regularWord_of_perm_append B L _ _ hA hhard hmix
  · rw [hardWord_kOfList]
    exact regularWord_of_perm B L _ (List.rotate_perm L j) hhard

end
/-! ### C. BH1 — the two lower configurations and the channel dictionary -/

section
variable {K : Type*} [Field K] {ι : Type*}

/-- The letter map of 234 `lowerLegs`: the marker `0` ↦ the aggregated leg `K_T = Σ_{i ∈ T} k₀ i`,
a hard label `u` ↦ `k₀ u`. -/
def lowLeg (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (u : ℕ) :
    ι → K :=
  if u = 0 then (T.map (HardCutResidueFormula229.k0 q Q n)).sum
  else HardCutResidueFormula229.k0 q Q n u

/-- 234 `lowerLegs` is the image of 234 `lowerWord` under `lowLeg` (definitional). -/
theorem lowerLegs_eq_map (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (T : List ℕ) :
    HardCutRowReduction234.lowerLegs q Q n T =
      (HardCutRowReduction234.lowerWord n T).map (lowLeg q Q n T) := rfl

/-- On a hard label, the endpoint leg `k₀ u` is `atZero (q u)`. -/
theorem k0_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n u : ℕ} (h1 : 1 ≤ u)
    (h2 : u ≤ n - 2) : HardCutResidueFormula229.k0 q Q n u = atZero (q u) := by
  simp only [HardCutResidueFormula229.k0, DiskShiftFamily.legS, if_pos (And.intro h1 h2)]

theorem k0_map_eq (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) {J : List ℕ}
    (hJ : ∀ i ∈ J, 1 ≤ i ∧ i ≤ n - 2) :
    J.map (HardCutResidueFormula229.k0 q Q n) = J.map (fun i => atZero (q i)) :=
  List.map_congr_left fun i hi => k0_hard q Q (hJ i hi).1 (hJ i hi).2

/-- 229's contracted leg list `K_T :: R₀.map k₀` is the image of `0 :: R₀` under `lowLeg`. -/
theorem contracted_eq_map (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (c₀ : ℕ × ℕ) :
    ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
          (HardCutResidueFormula229.k0 q Q n)).sum ::
        (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map (HardCutResidueFormula229.k0 q Q n) =
      (0 :: ((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
        (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) := by
  rw [List.map_cons]
  congr 1
  refine (List.map_congr_left fun u hu => ?_).symm
  have := (HardCutRowReduction234.mem_stdWord_iff.mp
    (List.mem_rotate.mp (List.mem_of_mem_drop hu))).1
  simp only [lowLeg, if_neg (show u ≠ 0 by omega)]

/-- The rotated contracted label word `0 :: R₀` is a permutation of 234 `lowerWord n T₀`
(244 `lowerWord_rotate`). -/
theorem contracted_word_perm (n : ℕ) (c₀ : ℕ × ℕ) (hc0 : c₀.1 ≤ n - 2) (hc1 : 1 ≤ c₀.2)
    (hc2 : c₀.2 ≤ n - 2) :
    (0 :: ((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).Perm
      (HardCutRowReduction234.lowerWord n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) := by
  rw [← InductionThreadedAssembly244.lowerWord_rotate n c₀ hc0 hc1 hc2]
  exact List.rotate_perm _ _

/-- **BH1, the channel dictionary.**  A duplicate-free block `X` of lower labels (letters of
`lowerWord n T`, the marker `0` standing for the aggregated leg) with `|X| ≥ 2` has the momentum
sum of an original duplicate-free hard label list `J ⊆ [1, n − 2]` with `J ≠ T` (as sets):
either `0 ∉ X` and `J = X` (disjoint from `T`, same size), or `0 ∈ X` and `J = T ++ X.erase 0`
(size `|X| − 1 + |T|`). -/
theorem lower_block_dict (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    {X : List ℕ} (hX : X.Nodup) (hXW : ∀ x ∈ X, x ∈ HardCutRowReduction234.lowerWord n T)
    (h2 : 2 ≤ X.length) :
    ∃ J : List ℕ, J.Nodup ∧ (∀ i ∈ J, 1 ≤ i ∧ i ≤ n - 2) ∧
      (X.map (lowLeg q Q n T)).sum = (J.map (HardCutResidueFormula229.k0 q Q n)).sum ∧
      J.toFinset ≠ T.toFinset ∧
      ((0 ∉ X ∧ J.length = X.length) ∨ (0 ∈ X ∧ J.length + 1 = X.length + T.length)) := by
  have hmem : ∀ x ∈ X, x = 0 ∨ (1 ≤ x ∧ x ≤ n - 2 ∧ x ∉ T) := by
    intro x hx
    rcases (HardCutRowReduction234.mem_lowerWord hT hTb).mp (hXW x hx) with h | ⟨hs, hxT⟩
    · exact Or.inl h
    · exact Or.inr ⟨(HardCutRowReduction234.mem_stdWord_iff.mp hs).1,
        (HardCutRowReduction234.mem_stdWord_iff.mp hs).2, hxT⟩
  by_cases h0 : 0 ∈ X
  · have hE : ∀ y ∈ X.erase 0, 1 ≤ y ∧ y ≤ n - 2 ∧ y ∉ T := by
      intro y hy
      rw [hX.mem_erase_iff] at hy
      rcases hmem y hy.2 with h | h
      · exact absurd h hy.1
      · exact h
    have hperm : X.Perm (0 :: X.erase 0) := List.perm_cons_erase h0
    have hElen : (X.erase 0).length = X.length - 1 := List.length_erase_of_mem h0
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.erase 0 := by
      rcases hE' : X.erase 0 with _ | ⟨y, t⟩
      · rw [hE', List.length_nil] at hElen
        omega
      · exact ⟨y, List.mem_cons_self⟩
    refine ⟨T ++ X.erase 0, ?_, ?_, ?_, ?_, Or.inr ⟨h0, ?_⟩⟩
    · exact hTnd.append (hX.erase 0) fun a ha hb => (hE a hb).2.2 ha
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact hTb i h
      · exact ⟨(hE i h).1, (hE i h).2.1⟩
    · have hl0 : lowLeg q Q n T 0 = (T.map (HardCutResidueFormula229.k0 q Q n)).sum := if_pos rfl
      have hlE : (X.erase 0).map (lowLeg q Q n T) =
          (X.erase 0).map (HardCutResidueFormula229.k0 q Q n) :=
        List.map_congr_left fun z hz => if_neg (show z ≠ 0 by have := (hE z hz).1; omega)
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, hl0, hlE, List.map_append,
        List.sum_append]
    · intro h
      have hyJ : y ∈ (T ++ X.erase 0).toFinset := List.mem_toFinset.mpr (List.mem_append_right _ hy)
      rw [h, List.mem_toFinset] at hyJ
      exact (hE y hy).2.2 hyJ
    · rw [List.length_append, hElen]
      omega
  · have hX' : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n - 2 ∧ x ∉ T := by
      intro x hx
      rcases hmem x hx with h | h
      · exact absurd (h ▸ hx) h0
      · exact h
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X := by
      rcases hE' : X with _ | ⟨y, t⟩
      · rw [hE', List.length_nil] at h2
        omega
      · exact ⟨y, List.mem_cons_self⟩
    refine ⟨X, hX, fun i hi => ⟨(hX' i hi).1, (hX' i hi).2.1⟩, ?_, ?_, Or.inl ⟨h0, rfl⟩⟩
    · congr 1
      refine List.map_congr_left fun z hz => ?_
      simp only [lowLeg, if_neg (show z ≠ 0 by have := (hX' z hz).1; omega)]
    · intro h
      have hyJ : y ∈ X.toFinset := List.mem_toFinset.mpr hy
      rw [h, List.mem_toFinset] at hyJ
      exact (hX' y hy).2.2 hyJ

end
/-! ### D. BH1 — nonvanishing of the lower channels and legality of the lower configurations -/

section
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **BH1, hard lower channels.**  An odd lower block (length `≥ 2`, at most `n' − 3`) has a
nonzero endpoint norm, from 223 `HardGenericExcept` at the marked set `T` (via `lower_block_dict`). -/
theorem lower_hard_ne_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n T.toFinset)
    {X : List ℕ} (hX : X.Nodup) (hXW : ∀ x ∈ X, x ∈ HardCutRowReduction234.lowerWord n T)
    (h2 : 2 ≤ X.length) (hlen : X.length + 3 ≤ HardCutRowReduction234.lowerN n T) :
    Matrix.toBilin' G (X.map (lowLeg q Q n T)).sum (X.map (lowLeg q Q n T)).sum ≠ 0 := by
  obtain ⟨J, hJnd, hJb, hsum, hJT, hlenJ⟩ := lower_block_dict q Q n hT hTnd hTb hX hXW h2
  have hTl := HardCutRowReduction234.length_le_of_labels hTnd hTb
  have hT1 : 0 < T.length := List.length_pos_iff.mpr hT
  unfold HardCutRowReduction234.lowerN at hlen
  rw [hsum, k0_map_eq q Q n hJb]
  apply HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hJnd hJb _ _ hJT
  · rcases hlenJ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · rcases hlenJ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

omit [CharZero K] in
/-- **BH1, mixed lower channels.**  A lower block (length `≥ 2`, at most `n' − 4`) plus the lower
half-parent `½ P` has nonzero endpoint norm, from 223 `MixedGenericAll`. -/
theorem lower_mixed_ne_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (q i)) (atZero Q) n)
    {X : List ℕ} (hX : X.Nodup) (hXW : ∀ x ∈ X, x ∈ HardCutRowReduction234.lowerWord n T)
    (h2 : 2 ≤ X.length) (hlen : X.length + 4 ≤ HardCutRowReduction234.lowerN n T) :
    Matrix.toBilin' G ((X.map (lowLeg q Q n T)).sum + (1 / 2 : K) • atZero Q)
      ((X.map (lowLeg q Q n T)).sum + (1 / 2 : K) • atZero Q) ≠ 0 := by
  obtain ⟨J, hJnd, hJb, hsum, -, hlenJ⟩ := lower_block_dict q Q n hT hTnd hTb hX hXW h2
  have hTl := HardCutRowReduction234.length_le_of_labels hTnd hTb
  have hT1 : 0 < T.length := List.length_pos_iff.mpr hT
  unfold HardCutRowReduction234.lowerN at hlen
  rw [hsum, k0_map_eq q Q n hJb]
  apply HardChannelSimplePole223.mixed_all_list_ne_zero _ _ _ n hmixed hJnd hJb _ _
  · intro hJ
    rw [hJ, List.length_nil] at hlenJ
    rcases hlenJ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · rcases hlenJ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- **BH1, size and parity facts.**  For `c₀ ∈ civs (n − 2)` and even `n`, the lower multiplicity is
`n' = n − c₀.2 + 1` and the lower hard number `h' = n' − 2` satisfies `4 ≤ h'`, `h' < n − 2`,
`Even h'`. -/
theorem lower_level_facts (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2)) :
    HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
        n - c₀.2 + 1 ∧
      4 ≤ HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 ∧
      HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 < n - 2 ∧
      Even (HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2) := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, -, -, hlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  have hn2 := Nat.even_iff.mp hn
  have hN : HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
      n - c₀.2 + 1 := by
    rw [HardCutRowReduction234.lowerN, hlen]
  rw [hN]
  exact ⟨rfl, by omega, by omega, Nat.even_iff.mpr (by omega)⟩

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint momentum sum of a lower configuration is the original hard momentum sum. -/
theorem lower_sum_eq (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ)
    (hc0 : c₀.1 ≤ n - 2) (hc1 : 1 ≤ c₀.2) (hc2 : c₀.2 ≤ n - 2) (W : List ℕ)
    (hW : W.Perm (HardCutRowReduction234.lowerWord n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) :
    (W.map (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))).sum =
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum := by
  have hperm0 := contracted_word_perm n c₀ hc0 hc1 hc2
  rw [((hW.trans hperm0.symm).map _).sum_eq, ← contracted_eq_map, List.sum_cons,
    ← List.sum_append, ← List.map_append, SourceDenominator.cseg, List.take_append_drop]
  exact ((List.rotate_perm _ _).map _).sum_eq

omit [CharZero K] in
/-- **BH1 (legality of the lower configurations).**  For every label word `W` that is a
permutation of 234 `lowerWord n T₀` (in particular `lowerWord n T₀` itself — the `lowerLegs`
configuration — and `0 :: R₀` — 229's rotated contracted configuration), the lower configuration
`(kOfList (W.map lowLeg), atZero Q)` at `n' = lowerN n T₀` satisfies every hypothesis of
`Theorem1At n'` except symmetry of the form: null hard legs, null parent, conservation and
`DiskSource.RegularChannels`.  Inputs: the literal 261 raw block and 223 `MixedGenericAll`. -/
theorem lower_config_legal (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (W : List ℕ) (hW : W.Perm (HardCutRowReduction234.lowerWord n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) :
    (∀ i, 1 ≤ i → i ≤ HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 →
      Matrix.toBilin' G
        (DiskShiftFamily.kOfList (W.map (lowLeg q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) i)
        (DiskShiftFamily.kOfList (W.map (lowLeg q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) i) = 0) ∧
    Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0 ∧
    (∑ i ∈ Finset.Icc 1 (HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2),
        DiskShiftFamily.kOfList (W.map (lowLeg q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) i) +
      ChiralSoftRegular.atZero Q = 0 ∧
    DiskSource.RegularChannels (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList (W.map (lowLeg q Q n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀))))
      (ChiralSoftRegular.atZero Q)
      (HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨hTne, hTnd, hTb, hTlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  have hWnd : W.Nodup := hW.nodup_iff.mpr (HardCutRowReduction234.lowerWord_nodup n _)
  have hWmem : ∀ x ∈ W, x ∈ HardCutRowReduction234.lowerWord n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀) := fun x hx => hW.subset hx
  have hLlen : (W.map (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))).length =
      HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 := by
    rw [List.length_map, hW.length_eq, HardCutRowReduction234.lowerWord_length hTne hTnd hTb]
  have hN : HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
      n - c₀.2 + 1 := by
    rw [HardCutRowReduction234.lowerN, hTlen]
  have hnullL : ∀ v ∈ W.map (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)),
      Matrix.toBilin' G v v = 0 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    by_cases hu0 : u = 0
    · rw [lowLeg, if_pos hu0]
      exact hTcut
    · rcases (HardCutRowReduction234.mem_lowerWord hTne hTb).mp (hWmem u hu) with h | ⟨hs, -⟩
      · exact absurd h hu0
      · have hb := HardCutRowReduction234.mem_stdWord_iff.mp hs
        rw [lowLeg, if_neg hu0, k0_hard q Q hb.1 hb.2]
        exact hKnull u hb.1 hb.2
  refine ⟨fun i h1 h2 => hnullL _ (kOfList_mem _ h1 (by rw [hLlen]; exact h2)), hP, ?_, ?_⟩
  · rw [← hLlen, sum_Icc_kOfList, lower_sum_eq q Q n c₀ (by omega) (by omega) (by omega) W hW,
      add_comm]
    exact hcons
  · refine regularChannels_kOfList _ _ _ _ (by rw [hLlen]; omega) (by omega) ?_ ?_
    · intro b hb h3 hbodd hb3
      obtain ⟨X, hXnd, hXW, hbs, hbl⟩ := subperm_map_sum _ hWnd hb
      rw [hbs]
      exact lower_hard_ne_zero G q Q n hTne hTnd hTb hhard hXnd (fun x hx => hWmem x (hXW x hx))
        (by omega) (by omega)
    · intro b hb h2 hb4
      obtain ⟨X, hXnd, hXW, hbs, hbl⟩ := subperm_map_sum _ hWnd hb
      rw [hbs]
      exact lower_mixed_ne_zero G q Q n hTne hTnd hTb hmixed hXnd
        (fun x hx => hWmem x (hXW x hx)) (by omega) (by omega)

end
/-! ### D'. BH1 for the two literal lower configurations of 234 `LowerCyclicInvariance` -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **BH1, left configuration of `LowerCyclicInvariance`** (234 `lowerLegs`, at `lowerN n T₀`):
null hard legs, null parent, conservation and `RegularChannels`, i.e. every hypothesis of
`Theorem1At (lowerN n T₀)` besides the symmetry of the form. -/
theorem lowerLegs_config_legal (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0) :
    (∀ i, 1 ≤ i → i ≤ HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 →
      Matrix.toBilin' G
        (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) i)
        (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) i) = 0) ∧
    Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0 ∧
    (∑ i ∈ Finset.Icc 1 (HardCutRowReduction234.lowerN n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2),
        DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) i) +
      ChiralSoftRegular.atZero Q = 0 ∧
    DiskSource.RegularChannels (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n
        (SourceDenominator.cseg (DiskSource.stdWord n) c₀)))
      (ChiralSoftRegular.atZero Q)
      (HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) :=
  lower_config_legal G q Q n c₀ hc hKnull hP hhard hmixed hTcut hcons _ (List.Perm.refl _)

/-- **BH1, right configuration of `LowerCyclicInvariance`** (229's rotated contracted list
`(Σ T₀) :: R₀`, at `n − c₀.2 + 1`): every hypothesis of `Theorem1At (n − c₀.2 + 1)` besides the
symmetry of the form. -/
theorem contracted_config_legal (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0) :
    (∀ i, 1 ≤ i → i ≤ n - c₀.2 + 1 - 2 →
      Matrix.toBilin' G
        (DiskShiftFamily.kOfList
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n)) i)
        (DiskShiftFamily.kOfList
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n)) i) = 0) ∧
    Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0 ∧
    (∑ i ∈ Finset.Icc 1 (n - c₀.2 + 1 - 2),
        DiskShiftFamily.kOfList
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n)) i) +
      ChiralSoftRegular.atZero Q = 0 ∧
    DiskSource.RegularChannels (Matrix.toBilin' G)
      (DiskShiftFamily.kOfList
        (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
            (HardCutResidueFormula229.k0 q Q n)).sum ::
          (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
            (HardCutResidueFormula229.k0 q Q n)))
      (ChiralSoftRegular.atZero Q) (n - c₀.2 + 1) := by
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, -, -, hlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  have hN : HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) =
      n - c₀.2 + 1 := by
    rw [HardCutRowReduction234.lowerN, hlen]
  rw [← hN, contracted_eq_map]
  exact lower_config_legal G q Q n c₀ hc hKnull hP hhard hmixed hTcut hcons _
    (contracted_word_perm n c₀ (by omega) (by omega) (by omega))

end

/-! ### E. BH2 — `LowerCyclicInvariance` from the strict lower-level induction hypothesis

The strict IH is used at the single universe instance `Theorem1At.{u, max w u}` (`K : Type u`,
`ι : Type w`, `V = ι → K`); it is the premise that 262 `OpenPolynomialContact.{u, max w u}` hands
to its consumer. -/

section
variable {K : Type u} [Field K] [CharZero K] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- **The strict IH at a lower configuration.**  For every permutation `W` of 234
`lowerWord n T₀`, the actual disk source of the lower configuration `(kOfList (W.map lowLeg),
atZero Q)` at `n' = lowerN n T₀` equals the literal local tree sum of its hard word: the IH at
`h' = n' − 2` (BH1 size facts) applied to the legal configuration of BH1. -/
theorem lower_source_eq_tree (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2))
    (W : List ℕ) (hW : W.Perm (HardCutRowReduction234.lowerWord n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) :
    DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
        (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
        (DiskShiftFamily.kOfList (W.map (lowLeg q Q n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀))))
        (ChiralSoftRegular.atZero Q)
        (HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) =
      ChiralAction.treeSum (Matrix.toBilin' G) (ChiralSoftRegular.atZero Q)
        (W.map (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))) := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨hTne, hTnd, hTb, -⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  obtain ⟨-, h4, hlt, he⟩ := lower_level_facts n c₀ hn hc
  obtain ⟨hnull, hP', hcons', hreg⟩ :=
    lower_config_legal G q Q n c₀ hc hKnull hP hhard hmixed hTcut hcons W hW
  have hLlen : (W.map (lowLeg q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀))).length =
      HardCutRowReduction234.lowerN n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) - 2 := by
    rw [List.length_map, hW.length_eq, HardCutRowReduction234.lowerWord_length hTne hTnd hTb]
  have h2 : 2 ≤ HardCutRowReduction234.lowerN n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀) := by omega
  have key := IH _ h4 hlt he K (ι → K) (Matrix.toBilin' G)
    (DiskShiftFamily.kOfList (W.map (lowLeg q Q n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀))))
    (ChiralSoftRegular.atZero Q) hsymm
  rw [Nat.sub_add_cancel h2] at key
  have key2 := key hnull hP' hcons' hreg
  rw [← hLlen, DiskShiftFamily.range_map_kOfList] at key2
  exact key2

/-- **The strict IH at 229's contracted configuration** `(Σ T₀) :: R₀` (the lower disk source in
229 `CyclicCutResidueIdentity`): it equals the literal local tree sum of the same leg list. -/
theorem contracted_source_eq_tree (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)) :
    DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
        (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
        (DiskShiftFamily.kOfList
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n)))
        (ChiralSoftRegular.atZero Q) (n - c₀.2 + 1) =
      ChiralAction.treeSum (Matrix.toBilin' G) (ChiralSoftRegular.atZero Q)
        (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
            (HardCutResidueFormula229.k0 q Q n)).sum ::
          (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
            (HardCutResidueFormula229.k0 q Q n)) := by
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨hN, -⟩ := lower_level_facts n c₀ hn hc
  rw [← hN, contracted_eq_map]
  exact lower_source_eq_tree G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons IH _
    (contracted_word_perm n c₀ (by omega) (by omega) (by omega))

/-- **BH2 (the 261 premise `hinv` discharged).**  234 `LowerCyclicInvariance` at a proper cyclic
cut `c₀ ∈ civs (n − 2)` from the literal 261 raw block, 223 `MixedGenericAll` and the strict
lower-level induction hypothesis in the 262 form.  Not assumed: `LowerCyclicInvariance`, any lower
`RegularChannels`, any lower source equality, any current-level statement.  Route: both lower disk
sources are lower tree sums (`lower_source_eq_tree`, BH1 + IH), the two hard-leg lists are rotations
of each other (244 `lowerLegs_rotate`), and the literal tree sum is rotation invariant (026
`treeSum_rotate`).  Theorem 1 of the paper remains open. -/
theorem lowerCyclicInvariance_of_IH (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)) :
    HardCutRowReduction234.LowerCyclicInvariance G q Q n c₀ := by
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  unfold HardCutRowReduction234.LowerCyclicInvariance
  rw [contracted_source_eq_tree G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons IH,
    ← InductionThreadedAssembly244.lowerLegs_rotate q Q n c₀ (by omega) (by omega) (by omega),
    SourceCutCyclic.treeSum_rotate, lowerLegs_eq_map,
    lower_source_eq_tree G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons IH _
      (List.Perm.refl _)]

/-- **BH2, corollary (229 `CyclicCutResidueIdentity` from the strict IH).**  261
`cyclicCutResidueIdentity_all` with its premise `hinv` supplied by `lowerCyclicInvariance_of_IH`. -/
theorem cyclicCutResidueIdentity_of_IH (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)) :
    HardCutResidueFormula229.CyclicCutResidueIdentity G q Q n c₀ := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, -, -, hTlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  exact RowFieldsClosure261.cyclicCutResidueIdentity_all G q Q n c₀ hn (by omega)
    (by rw [hTlen]; exact Nat.odd_iff.mpr hodd) (by rw [hTlen]; exact hc3) hsymm hKnull hP hhard
    hTcut hcons
    (fun _ => lowerCyclicInvariance_of_IH G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons
      IH)

/-- **BH2, tree form of the cut value.**  Under the strict IH, the explicit 229 cut value at a
proper cyclic cut is `−numer(T₀) ·` the literal local tree sum of 229's contracted word
`(Σ T₀) :: R₀` (endpoint legs).  This is the source residue in the normalization of the 026 tree
residue (`treeAlong_cut_specializes`). -/
theorem cut_value_eq_tree_residue (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
        (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)) :
    DiskKernelRows.diskSourceCanonical n (HardCutResidueFormula229.s0 G q Q n)
        (DiskActualPeriodSpecialization.actualPeriod K n (HardCutResidueFormula229.s0 G q Q n))
        (HardCutResidueFormula229.cutColumn (Matrix.toBilin' G)
          (HardCutResidueFormula229.k0 q Q n) n
          (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) =
      -CayleyTrees.numer (Matrix.toBilin' G)
          ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
            (HardCutResidueFormula229.k0 q Q n)) *
        ChiralAction.treeSum (Matrix.toBilin' G) (ChiralSoftRegular.atZero Q)
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n)) := by
  have h := cyclicCutResidueIdentity_of_IH G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut
    hcons IH
  unfold HardCutResidueFormula229.CyclicCutResidueIdentity at h
  rw [h, contracted_source_eq_tree G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons IH]

end
/-! ### F. BH3 — the tree side along a path -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The local tree sum along the 203 path.**  Literally the right side of 029/262 `Theorem1At`
(`ChiralAction.treeSum B P ((List.range (n − 2)).map fun i => k (i + 1))`) for the lifted
configuration of 203 `sourceAlong`: the same Laurent metric `metric G`, hard legs
`k = fun i => lift (q i)` and parent `P = lift Q`. -/
def treeAlong (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) :
    LaurentSeries K :=
  ChiralAction.treeSum (metric G) (lift Q) ((List.range (n - 2)).map fun i => lift (q (i + 1)))

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem treeAlong_word (q : ℕ → ι → PowerSeries K) (n : ℕ) :
    ((List.range (n - 2)).map fun i => lift (q (i + 1))) =
      ((DiskSource.stdWord n).map q).map lift := by
  simp only [DiskSource.stdWord, List.map_map]
  rfl

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem endpoint_word (q : ℕ → ι → PowerSeries K) (n : ℕ) :
    ((List.range (n - 2)).map fun i => atZero (q (i + 1))) =
      ((DiskSource.stdWord n).map q).map atZero := by
  simp only [DiskSource.stdWord, List.map_map]
  rfl

omit [CharZero K] in
/-- Local re-proof of the interval-only tree specialization (component 002
`ChiralSoftApplication.treeSum_specializes_intervals`, which is outside the 4.35 view), stated with
026 `IntervalGood` and built from 026 `current_specializes_infix`: if on every rotation of the word
every contiguous odd interval of length `3 ≤ l ≤ |w| − 3` has nonzero endpoint norm, the lifted
literal tree sum specializes to the endpoint tree sum. -/
theorem treeSum_specializes_intervalGood (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (w : List (ι → PowerSeries K))
    (hr : ∀ j < w.length, CayleyPoleFactorization.IntervalGood G (w.rotate j) (w.length - 3)) :
    Specializes (ChiralAction.treeSum (metric G) (lift P) (w.map lift))
      (ChiralAction.treeSum (Matrix.toBilin' G) (atZero P) (w.map atZero)) := by
  unfold ChiralAction.treeSum
  rw [List.length_map, List.length_map]
  apply specializes_sum
  intro j hj
  rw [← List.map_rotate, ← List.map_rotate, ChiralAction.srcSplits_map, ChiralAction.srcSplits_map,
    List.map_map, List.map_map]
  apply specializes_sum
  intro p hp
  simp only [Function.comp_def, List.length_map, List.map_map]
  refine specializes_mul (specializes_mul (SourceSoftSeries.specializes_inv_nat _) ?_) ?_
  · exact SourceSoftSeries.specializes_Vlist_map p _ _
      (fun b _ => SourceSoftSeries.specializes_tBlock G P b)
  · refine specializes_prod p _ _ (fun b hb => CayleyPoleFactorization.current_specializes_infix G b ?_)
    intro c hcb h3 hcl hodd
    have hbword : b <:+: w.rotate j := by
      rw [← (ChiralAction.mem_srcSplits_iff.mp hp).1]
      exact List.infix_of_mem_flatten hb
    apply hr j (List.mem_range.mp hj) c (hcb.trans hbword) h3 _ hodd
    have := ChiralDegree.source_block_length hp hb
    simp only [List.length_rotate] at this
    omega

omit [CharZero K] in
/-- The endpoint norm of the cyclic segment `cseg ((stdWord n).map q) c` is the endpoint mass of the
original hard set `cseg (stdWord n) c`. -/
theorem good_cseg_iff (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (c : ℕ × ℕ) :
    CayleyPoleFactorization.Good G ((SourceDenominator.cseg (DiskSource.stdWord n) c).map q) ↔
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0 := by
  rw [CayleyPoleFactorization.Good, HardCutResidueFormula229.map_k0_hard q Q n
    (fun i hi => HardCutResidueFormula229.mem_stdWord (SourceDenominator.mem_of_mem_cseg hi))]

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- A contiguous interval `c` of `w.rotate j` (`w = (stdWord n).map q`) is a cyclic segment of `w`,
i.e. the image of the cyclic hard segment `cseg (stdWord n) ((j + a) % (n − 2), |c|)`. -/
theorem infix_rotate_eq_cseg (q : ℕ → ι → PowerSeries K) (n j : ℕ)
    {c : List (ι → PowerSeries K)} {s t : List (ι → PowerSeries K)}
    (hst : s ++ c ++ t = ((DiskSource.stdWord n).map q).rotate j) :
    c = (SourceDenominator.cseg (DiskSource.stdWord n)
      ((j + s.length) % (n - 2), c.length)).map q ∧ s.length + c.length ≤ n - 2 := by
  have hwl : ((DiskSource.stdWord n).map q).length = n - 2 := by
    rw [List.length_map, HardCutRowReduction234.length_stdWord]
  have hsl : s.length + c.length ≤ ((DiskSource.stdWord n).map q).length := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_rotate] at this
    omega
  refine ⟨?_, by rw [← hwl]; exact hsl⟩
  have hseg : CayleyDenominator.seg (((DiskSource.stdWord n).map q).rotate j) (s.length, c.length) =
      c := by
    rw [CayleyDenominator.seg, ← hst, List.append_assoc, List.drop_left, List.take_left]
  rw [← SourceDenominator.cseg_rotate _ j s.length c.length hsl, hwl,
    ← HardCutResidueFormula229.cseg_map] at hseg
  exact hseg.symm

omit [CharZero K] in
/-- From the cyclic-interval masses to the interval regularity of every rotation of the path word. -/
theorem intervalGood_of_cycMass (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hcyc : ∀ c ∈ SourceDenominator.civs (n - 2),
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0) :
    ∀ j < ((DiskSource.stdWord n).map q).length,
      CayleyPoleFactorization.IntervalGood G (((DiskSource.stdWord n).map q).rotate j)
        (((DiskSource.stdWord n).map q).length - 3) := by
  intro j _ c hc h3 hcl hodd
  have hwl : ((DiskSource.stdWord n).map q).length = n - 2 := by
    rw [List.length_map, HardCutRowReduction234.length_stdWord]
  rw [hwl] at hcl
  obtain ⟨s, t, hst⟩ := hc
  obtain ⟨hceq, hsl⟩ := infix_rotate_eq_cseg q n j hst
  rw [hceq, good_cseg_iff G q Q n]
  apply hcyc
  rw [SourceDenominator.mem_civs]
  exact ⟨Nat.mod_lt _ (by omega), Nat.odd_iff.mp hodd, h3, by omega⟩

omit [CharZero K] in
/-- **BH3(a) (regular specialization of the tree side).**  If every proper odd cyclic interval of
the endpoint hard word has nonzero endpoint mass (`∀ c ∈ civs (n − 2)`), the tree sum along the path
is `inclusion` of a power series whose constant coefficient is the endpoint tree sum (the 262
`Theorem1At` right side at the endpoint configuration `k = fun i => atZero (q i)`, `P = atZero Q`). -/
theorem treeAlong_specializes (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hcyc : ∀ c ∈ SourceDenominator.civs (n - 2),
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0) :
    Specializes (treeAlong G q Q n)
      (ChiralAction.treeSum (Matrix.toBilin' G) (atZero Q)
        ((List.range (n - 2)).map fun i => atZero (q (i + 1)))) := by
  rw [treeAlong, treeAlong_word, endpoint_word]
  exact treeSum_specializes_intervalGood G Q _ (intervalGood_of_cycMass G q Q n hcyc)

omit [CharZero K] in
/-- 223 `HardGenericExcept` at a set `Tf` gives the endpoint mass of every cyclic interval whose
label set is not `Tf`. -/
theorem cycMass_ne_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {Tf : Finset ℕ}
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n Tf)
    {c : ℕ × ℕ} (hc : c ∈ SourceDenominator.civs (n - 2))
    (hne : (SourceDenominator.cseg (DiskSource.stdWord n) c).toFinset ≠ Tf) :
    Matrix.toBilin' G
        ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
          (HardCutResidueFormula229.k0 q Q n)).sum
        ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
          (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0 := by
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, hnd, hb, hlen⟩ := HardCutRowReduction234.cseg_facts n c (by omega) (by omega)
  rw [k0_map_eq q Q n hb]
  exact HardChannelSimplePole223.hard_except_list_ne_zero _ _ n Tf hhard hnd hb (by omega)
    (by omega) hne

omit [CharZero K] in
/-- At a proper cyclic cut `c₀`, 223 `HardGenericExcept` at `T₀` puts every *other* proper cyclic
interval off shell (distinct intervals of `civs` have distinct label sets, 244). -/
theorem cycMass_ne_zero_other (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset) :
    ∀ c ∈ SourceDenominator.civs (n - 2), c ≠ c₀ →
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0 := by
  intro c hc' hne
  apply cycMass_ne_zero G q Q n hhard hc'
  intro h
  apply hne
  have h4 : n - 2 + 2 = n := by
    have := (SourceDenominator.mem_civs.mp hc).2.2.2
    omega
  exact InductionThreadedAssembly244.cseg_std_toFinset_inj (N := n - 2) hc hc' (by rw [h4]; exact h)

omit [CharZero K] in
/-- The cyclic positional regularity (026 `CycGood`) of the rotated path word away from the marked
interval `(0, c₀.2)`, from the masses of the other proper cyclic intervals. -/
theorem cycGood_of_cycMass (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hother : ∀ c ∈ SourceDenominator.civs (n - 2), c ≠ c₀ →
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0) :
    SourceCutSewing.CycGood G (((DiskSource.stdWord n).map q).rotate c₀.1) 0 c₀.2 := by
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  have hwl : ((DiskSource.stdWord n).map q).length = n - 2 := by
    rw [List.length_map, HardCutRowReduction234.length_stdWord]
  intro j hj i c hocc h3 hodd hlen3 hne
  rw [List.length_rotate, hwl] at hj hlen3 hne
  rw [List.rotate_rotate] at hocc
  -- `c` is the interval at position `i` of `w.rotate (c₀.1 + j)`
  have hcl : i + c.length ≤ n - 2 := by
    have := congrArg List.length hocc
    rw [List.length_take, List.length_drop, List.length_rotate, hwl] at this
    omega
  have hst : (((DiskSource.stdWord n).map q).rotate (c₀.1 + j)).take i ++ c ++
      (((DiskSource.stdWord n).map q).rotate (c₀.1 + j)).drop (i + c.length) =
      ((DiskSource.stdWord n).map q).rotate (c₀.1 + j) := by
    have e : c = ((((DiskSource.stdWord n).map q).rotate (c₀.1 + j)).drop i).take c.length := hocc
    conv_rhs => rw [← List.take_append_drop i (((DiskSource.stdWord n).map q).rotate (c₀.1 + j))]
    rw [List.append_assoc]
    congr 1
    conv_rhs => rw [← List.take_append_drop c.length
      ((((DiskSource.stdWord n).map q).rotate (c₀.1 + j)).drop i)]
    rw [← e, List.drop_drop]
  have hil : ((((DiskSource.stdWord n).map q).rotate (c₀.1 + j)).take i).length = i := by
    rw [List.length_take, List.length_rotate, hwl]
    omega
  obtain ⟨hceq, -⟩ := infix_rotate_eq_cseg q n (c₀.1 + j) hst
  rw [hil] at hceq
  rw [hceq, good_cseg_iff G q Q n]
  apply hother
  · rw [SourceDenominator.mem_civs]
    exact ⟨Nat.mod_lt _ (by omega), hodd, h3, by omega⟩
  · intro heq
    have h1 : (c₀.1 + j + i) % (n - 2) = c₀.1 := congrArg Prod.fst heq
    have h2 : c.length = c₀.2 := congrArg Prod.snd heq
    rcases hne with hne | hne
    · apply hne
      have h3' : Nat.ModEq (n - 2) (c₀.1 + (i + j)) (c₀.1 + 0) := by
        show (c₀.1 + (i + j)) % (n - 2) = (c₀.1 + 0) % (n - 2)
        rw [add_zero, Nat.mod_eq_of_lt hc0, show c₀.1 + (i + j) = c₀.1 + j + i by omega]
        exact h1
      have h4 := Nat.ModEq.add_left_cancel' c₀.1 h3'
      unfold Nat.ModEq at h4
      rw [Nat.zero_mod] at h4
      exact h4
    · exact hne h2

/-- **BH3(b) (the tree residue at a proper cyclic cut).**  On a path with the cyclic hard channel
`T₀ = cseg (stdWord n) c₀` cut simply (`s_{T₀} = X · U`, `U(0) ≠ 0`) and every other proper cyclic
interval off shell, `inclusion (X · U) · treeAlong` is `inclusion` of a power series whose constant
coefficient is the 026 cut coefficient `−numer(T₀) · treeSum(endpoint, (Σ T₀) :: R₀)` — the same
sign `−numer(T₀)` and the same lower leg list `(Σ T₀) :: R₀` (in the rotated order of 229
`CyclicCutResidueIdentity`). -/
theorem treeAlong_cut_specializes (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hother : ∀ c ∈ SourceDenominator.civs (n - 2), c ≠ c₀ →
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).sum = PowerSeries.X * U) :
    Specializes (inclusion (PowerSeries.X * U) * treeAlong G q Q n)
      (-CayleyTrees.numer (Matrix.toBilin' G)
          ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
            (HardCutResidueFormula229.k0 q Q n)) *
        ChiralAction.treeSum (Matrix.toBilin' G) (atZero Q)
          (((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
              (HardCutResidueFormula229.k0 q Q n)).sum ::
            (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map
              (HardCutResidueFormula229.k0 q Q n))) := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, -, hTb, hTlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  have hRb : ∀ i ∈ ((DiskSource.stdWord n).rotate c₀.1).drop c₀.2, 1 ≤ i ∧ i ≤ n - 2 :=
    fun i hi => HardCutResidueFormula229.mem_stdWord (List.mem_rotate.mp (List.mem_of_mem_drop hi))
  have hk : ((DiskSource.stdWord n).map q).rotate c₀.1 =
      [] ++ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q ++
        (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map q := by
    rw [← List.map_rotate, List.nil_append, ← List.map_append, SourceDenominator.cseg,
      List.take_append_drop]
  have hI : ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).length % 2 = 1 := by
    rw [List.length_map, hTlen]
    exact hodd
  have hI3 : 3 ≤ ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).length := by
    rw [List.length_map, hTlen]
    exact hc3
  have hreg : SourceCutSewing.CycGood G
      ([] ++ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q ++
        (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map q)
      ([] : List (ι → PowerSeries K)).length
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).length := by
    rw [← hk, List.length_nil, List.length_map, hTlen]
    exact cycGood_of_cycMass G q Q n c₀ hc hother
  have h := SourceCutCyclic.treeSum_cut_cyclic G ((DiskSource.stdWord n).map q) []
    ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q)
    ((((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map q) Q c₀.1 hk hI hI3 hreg U hU hcut
  have e1 : ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).map atZero =
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (HardCutResidueFormula229.k0 q Q n) :=
    (HardCutResidueFormula229.map_k0_hard q Q n hTb).symm
  have e2 : ([] ++ [((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).sum] ++
        (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map q).map atZero =
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map
          (HardCutResidueFormula229.k0 q Q n)).sum ::
        (((DiskSource.stdWord n).rotate c₀.1).drop c₀.2).map (HardCutResidueFormula229.k0 q Q n) := by
    rw [List.nil_append, List.singleton_append, List.map_cons, ← zero_sum, e1,
      ← HardCutResidueFormula229.map_k0_hard q Q n hRb]
  rw [e1, e2] at h
  rw [treeAlong, treeAlong_word]
  exact h

end

/-! ### G. BH4 — the difference is regular at a proper cyclic cut -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- The endpoint mass of a cut channel vanishes: the constant coefficient of `X · U` is `0`. -/
theorem cutMass_endpoint_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T : List ℕ} (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (U : PowerSeries K) (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    Matrix.toBilin' G (T.map (HardCutResidueFormula229.k0 q Q n)).sum
      (T.map (HardCutResidueFormula229.k0 q Q n)).sum = 0 := by
  have hz := congrArg PowerSeries.constantCoeff hcut
  rw [metric_zero, map_mul, PowerSeries.constantCoeff_X, zero_mul, ← zero_sum] at hz
  rw [HardCutResidueFormula229.map_k0_hard q Q n hTb]
  exact hz

/-- Scaled difference: if both scaled sides specialize to the same value, the difference of the two
Laurent series is regular (203 `regular_of_scaled_zero`). -/
theorem regular_sub_of_scaled (x y : LaurentSeries K) (U : PowerSeries K)
    (hU : PowerSeries.constantCoeff U ≠ 0) (v : K)
    (hx : Specializes (inclusion (PowerSeries.X * U) * x) v)
    (hy : Specializes (inclusion (PowerSeries.X * U) * y) v) :
    ∃ A : PowerSeries K, x - y = inclusion A := by
  have hD := specializes_add hx (specializes_neg hy)
  rw [add_neg_cancel,
    show inclusion (PowerSeries.X * U) * x + -(inclusion (PowerSeries.X * U) * y) =
      inclusion (PowerSeries.X * U) * (x - y) by ring] at hD
  exact ActualSourceCutSpecialization203.regular_of_scaled_zero _ U hU hD

end

section

variable {K : Type u} [Field K] [CharZero K] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- **BH4 (C3.4(c): `A_disk − A_χ` is regular at a proper cyclic cut).**  On a power-series path
with the proper cyclic hard channel `T₀ = cseg (stdWord n) c₀` (`c₀ ∈ civs (n − 2)`) cut simply
(`s_{T₀} = X · U`, `U(0) ≠ 0`), under the endpoint kinematics of 261 (symmetric metric, null legs and
parent, conservation), 223 `HardGenericExcept` at `T₀` and `MixedGenericAll`, and the strict
lower-level IH in the 262 form, the actual disk source minus the local tree sum along the path is a
power series.  Route: 229 K4 `scaled_source_cut_value_min` (the 223 per-column simple-pole bound
with its explicit value: `inclusion (X·U) · sourceAlong` IS a power series, so no higher pole), the
cut value is `−numer(T₀) ·` the lower tree sum (BH2 + IH, `cut_value_eq_tree_residue`), the tree side
has the same simple-pole coefficient (BH3(b)), and 203 `regular_of_scaled_zero`. -/
theorem source_sub_tree_regular_cyclic (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n)
    (hc : c₀ ∈ SourceDenominator.civs (n - 2))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (hcons : ChiralSoftRegular.atZero Q +
      ((DiskSource.stdWord n).map (HardCutResidueFormula229.k0 q Q n)).sum = 0)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map q).sum = PowerSeries.X * U)
    (IH : ∀ h', 4 ≤ h' → h' < n - 2 → Even h' → EndgameFrame262.Theorem1At.{u, max w u} (h' + 2)) :
    ∃ A : PowerSeries K,
      ActualSourceCutSpecialization203.sourceAlong G q Q n - treeAlong G q Q n = inclusion A := by
  obtain ⟨hc0, hodd, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨-, hTnd, hTb, hTlen⟩ := HardCutRowReduction234.cseg_facts n c₀ (by omega) (by omega)
  have hTcut := cutMass_endpoint_zero G q Q n hTb U hcut
  have hS := HardCutResidueFormula229.scaled_source_cut_value_min G q Q n hn (by omega) _ hTnd hTb
    (by rw [hTlen]; exact Nat.odd_iff.mpr hodd) (by rw [hTlen]; exact hc3) hhard hmixed U hU hcut
  rw [cut_value_eq_tree_residue G q Q n c₀ hn hc hsymm hKnull hP hhard hmixed hTcut hcons IH] at hS
  exact regular_sub_of_scaled _ _ U hU _ hS
    (treeAlong_cut_specializes G q Q n c₀ hc (cycMass_ne_zero_other G q Q n c₀ hc hhard) U hU hcut)

end

/-! ### H. BH5 — the other divisor classes (no induction hypothesis needed) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A duplicate-free block that is not a cyclic block has a label set different from every cyclic
segment of the standard hard word. -/
theorem cseg_toFinset_ne_of_not_cyclic (n : ℕ) {T : List ℕ} (hTnd : T.Nodup)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T) (c : ℕ × ℕ) :
    (SourceDenominator.cseg (DiskSource.stdWord n) c).toFinset ≠ T.toFinset := by
  intro h
  apply hnc
  refine ⟨c, (List.perm_ext_iff_of_nodup ?_ hTnd).mpr fun a => ?_⟩
  · exact (List.nodup_rotate.mpr (HardCutRowReduction234.stdWord_nodup n)).sublist
      (List.take_sublist _ _)
  · rw [← List.mem_toFinset, h, List.mem_toFinset]

/-- **BH5(a) (non-cyclic proper hard cut).**  At a simple cut of a duplicate-free odd hard block
`T` (`3 ≤ |T|`) that is not a cyclic block, the difference is a power series: the source is regular
(261 `nonCyclicCutVanishing_all` + 229 `source_regular_of_cut_vanishing`, i.e. the 223 simple pole
with vanishing residue) and the tree side has no pole (BH3(a); every cyclic interval differs from
`T`, so `HardGenericExcept` at `T` puts it off shell).  No induction hypothesis. -/
theorem source_sub_tree_regular_noncyclic (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hmixed : HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (hnc : ¬ HardRowIdentities232.CyclicBlock n T) :
    ∃ A : PowerSeries K,
      ActualSourceCutSpecialization203.sourceAlong G q Q n - treeAlong G q Q n = inclusion A := by
  have hTcut := cutMass_endpoint_zero G q Q n hTb U hcut
  have hvan := RowFieldsClosure261.nonCyclicCutVanishing_all G q Q n T hTnd hTb hT3 hTodd hsymm
    hKnull hhard hTcut hnc
  obtain ⟨A₁, hA₁⟩ := HardCutResidueFormula229.source_regular_of_cut_vanishing G q Q n hn hn4 T
    hTnd hTb (Nat.odd_iff.mpr hTodd) hT3 hhard hmixed U hU hcut hvan
  obtain ⟨A₂, hA₂, -⟩ := treeAlong_specializes G q Q n
    (fun c hc => cycMass_ne_zero G q Q n hhard hc (cseg_toFinset_ne_of_not_cyclic n hTnd hnc c))
  exact ⟨A₁ - A₂, by rw [hA₁, ← hA₂, map_sub]⟩

/-- **BH5(b) (soft boundary `|T| = h − 1`).**  At a simple cut of a hard set of size `n − 3`, the
difference is a power series: 254 `actual_source_soft_boundary_regular` (with 254's
`MixedGenericMid`, since 223 `MixedGenericAll` is false there) and BH3(a) (every proper cyclic
interval has size `≤ n − 5 < |T|`, so `HardGenericExcept` at `T` puts it off shell).  No induction
hypothesis (`h' = 2` here). -/
theorem source_sub_tree_regular_soft_boundary (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : CayleyTrees.total (((1 :: DiskKernelRows.hardLabels n).map q).map atZero) +
      atZero Q = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n T.toFinset)
    (hmixed : SoftBoundaryCut254.MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i))
      (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K,
      ActualSourceCutSpecialization203.sourceAlong G q Q n - treeAlong G q Q n = inclusion A := by
  obtain ⟨A₁, hA₁⟩ := SoftBoundaryCut254.actual_source_soft_boundary_regular G q Q n hn hn6 T hTnd
    hTb hTlen hKnull hPnull hConserve hhard hmixed U hU hcut
  have hne : ∀ c ∈ SourceDenominator.civs (n - 2),
      (SourceDenominator.cseg (DiskSource.stdWord n) c).toFinset ≠ T.toFinset := by
    intro c hc h
    obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
    obtain ⟨-, hnd, -, hlen⟩ := HardCutRowReduction234.cseg_facts n c (by omega) (by omega)
    have hcard := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hTnd, hlen] at hcard
    omega
  obtain ⟨A₂, hA₂, -⟩ := treeAlong_specializes G q Q n
    (fun c hc => cycMass_ne_zero G q Q n hhard hc (hne c hc))
  exact ⟨A₁ - A₂, by rw [hA₁, ← hA₂, map_sub]⟩

omit [CharZero K] in
/-- `HardGenericExcept … ∅` (every hard channel of size `2 ≤ |T'| < n − 2` off shell) gives the
cyclic-interval masses needed by BH3(a). -/
theorem cycMass_of_hardGenericExcept_empty (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (q i)) n ∅) :
    ∀ c ∈ SourceDenominator.civs (n - 2),
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0 := by
  intro c hc
  apply cycMass_ne_zero G q Q n hhard hc
  obtain ⟨hc0, -, hc3, hc5⟩ := SourceDenominator.mem_civs.mp hc
  obtain ⟨hne, -, -, -⟩ := HardCutRowReduction234.cseg_facts n c (by omega) (by omega)
  intro h
  apply hne
  rw [← List.toFinset_eq_empty_iff]
  exact h

/-- **BH5(c) (half-parent / mixed cut).**  At a simple marked half-parent cut `I ++ [n − 1]` the
difference is a power series: 204 `actual_source_half_parent_regular` (all its literal hypotheses)
and BH3(a) with the explicit cyclic-interval masses `hcyc` (which follow from
`HardGenericExcept … ∅`, `cycMass_of_hardGenericExcept_empty`).  No induction hypothesis. -/
theorem source_sub_tree_regular_half_parent (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (DiskKernelRows.hardLabels n))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ DiskKernelRows.columns n,
      (beta.drop (beta.length - I.length)).Perm I →
      CayleyPoleFactorization.PosGood G
        ((beta.drop (beta.length - I.length)).map q ++ [DiskShiftFamily.halfVec Q])
        (CayleyPoleFactorization.rotated (q 1) ((beta.take (beta.length - I.length)).map q)
          ((beta.drop (beta.length - I.length)).map q ++ [DiskShiftFamily.halfVec Q]) []))
    (hother : ∀ beta ∈ DiskKernelRows.columns n,
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      CayleyTrees.prop (Matrix.toBilin' G) ((T.map (DiskShiftFamily.legS q Q n)).map atZero) ≠ 0)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : CayleyTrees.total (((1 :: DiskKernelRows.hardLabels n).map q).map atZero) +
      atZero Q = 0)
    (hright : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
      (I ++ [n - 1]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (I.map q ++ [DiskShiftFamily.halfVec Q]).sum
      (I.map q ++ [DiskShiftFamily.halfVec Q]).sum = PowerSeries.X * U)
    (hcyc : ∀ c ∈ SourceDenominator.civs (n - 2),
      Matrix.toBilin' G
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum
          ((SourceDenominator.cseg (DiskSource.stdWord n) c).map
            (HardCutResidueFormula229.k0 q Q n)).sum ≠ 0) :
    ∃ A : PowerSeries K,
      ActualSourceCutSpecialization203.sourceAlong G q Q n - treeAlong G q Q n = inclusion A := by
  obtain ⟨A₁, hA₁⟩ := HalfParentSourceRegular204.actual_source_half_parent_regular G q Q n hn hn4 I
    hI2 hsub hIodd hpos hother hsymm hKnull hPnull hConserve hright U hU hcut
  obtain ⟨A₂, hA₂, -⟩ := treeAlong_specializes G q Q n hcyc
  exact ⟨A₁ - A₂, by rw [hA₁, ← hA₂, map_sub]⟩

end

end

end YMEYM.LowerCyclicIH265
