import YMEYM.InductionThreadedAssembly244
import YMEYM.DiskOrdinaryConserving

/-!
# 250 — `LowerOrdinaryZero` for every cyclic hard cut (application of 045)

234 `HardCutRowReduction234.LowerOrdinaryZero G q Q n T` is the vanishing of the 032 ordinary source
of the Z-factorised lower configuration of a hard block `T` (hard legs `lowerLegs q Q n T`: the
standard hard word with the letters of `T` replaced by one leg `K_T = Σ_{i ∈ T} k₀ i` at the position
of `min T`; same parent `atZero Q`; multiplicity `lowerN n T = n - |T| + 1`).  It is a conjunct of
the node-H field `hcyc` of 239 `RowInputs`, 244 `RowInputsLow` and 245 `RowInputsFive`.  Before this
file it was proved only for six lower points (234 `lowerOrdinaryZero_of_six`).

This file applies the frozen 045 theorem `DiskOrdinaryConserving.ordinarySource_eq_zero` (the actual
ordinary source vanishes at every even multiplicity `≥ 4` from null hard legs, a null conserved
parent and regularity of the proper odd hard subwords) to the lower configuration:

* **AJ1** (`lowerOrdinaryZero_of_cut`): for an odd block `T` of hard labels at an even multiplicity
  `n ≥ 4`, from symmetry, null endpoint legs and parent, endpoint conservation, the block cut
  `B(K_T, K_T) = 0` and 223 `HardGenericExcept … n T.toFinset` (every upper hard channel other
  than `T` off shell), the lower ordinary zero holds.  The 045 hypotheses for the lower legs are
  proved here: `K_T` is null by the cut, the lower configuration is conserving because the block legs
  are summed, and every proper odd subword of the lower hard word is an upper hard channel different
  from `T` — either free of the marker (a subset of the complement of `T`, the full complement
  included) or containing it (`T ∪ S` with `S ≠ ∅`, of size `< n - 2` by parity).  No hypothesis
  beyond the packet list is needed; `3 ≤ |T|` is not used (`Odd |T|` suffices).
* **AJ2** (`lowerOrdinaryZero_at_root`): the literal `LowerOrdinaryZero` conjunct of 244
  `RowInputsLow.hcyc` at every on-shell cyclic channel of a physical channel root of a 031 witness,
  from `4 ≤ N`, `Even N`, symmetry, `hnull` and the `RowInputsLow` node-I fields `Dp`, `hDp`, `hD0`,
  `hsep` (root separation at the root through 231 `rootSeparated_of_chan`).
* **AJ3** (`RowInputsOrd`, `rowInputsLow_of_ord`, `theorem1_of_row_inputs_ord_exists`): one
  interface structure — 244 `RowInputsLow` with the `LowerOrdinaryZero` conjunct of `hcyc` removed —
  and the proof that the removed conjunct is redundant, so that 244's conditional assembly holds with
  `RowInputsOrd` in place of `RowInputsLow`.

This is a conditional-assembly ingredient.  No paper statement is proved here, and Theorem 1 of the
paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.LowerOrdinaryZero250

noncomputable section

open scoped Polynomial

/-! ### A. Bookkeeping for the lower legs -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- On a hard label, the 229 endpoint leg `k₀` is the endpoint of `q`. -/
theorem k0_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n - 2) :
    HardCutResidueFormula229.k0 q Q n i = ChiralSoftRegular.atZero (q i) := by
  rw [HardCutResidueFormula229.k0_apply]
  simp only [DiskShiftFamily.legS, hi.1, hi.2, and_self, ite_true]

/-- The `k₀` sum over a duplicate-free list of hard labels is the finset sum of the endpoints. -/
theorem sum_map_k0 (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ} {L : List ℕ}
    (hL : L.Nodup) (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) :
    (L.map (HardCutResidueFormula229.k0 q Q n)).sum =
      ∑ i ∈ L.toFinset, ChiralSoftRegular.atZero (q i) := by
  rw [List.sum_toFinset _ hL]
  exact congrArg List.sum (List.map_congr_left fun i hi => k0_hard q Q (hb i hi))

/-- The 031 one-based assignment `kOfList l`, read along the standard word of multiplicity
`|l| + 2`, returns `l`. -/
theorem stdWord_map_kOfList (l : List (ι → K)) :
    (DiskSource.stdWord (l.length + 2)).map (DiskShiftFamily.kOfList l) = l := by
  apply List.ext_getElem
  · simp [DiskSource.stdWord]
  · intro i h1 h2
    have hi : 1 ≤ i + 1 ∧ i + 1 ≤ l.length := ⟨by omega, by omega⟩
    simp only [DiskSource.stdWord, List.getElem_map, List.getElem_range]
    simp only [DiskShiftFamily.kOfList, hi.1, hi.2, and_self, ite_true, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ h2]

/-- **The 045 hard word of the lower configuration is the lower-leg list.**  With
`k = kOfList (lowerLegs q Q n T)` and `n' = lowerN n T`, 045's word `k 1 :: (hardLabels n').map k`
is literally `lowerLegs q Q n T`. -/
theorem hardWord045_eq (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ}
    (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1 ::
        (DiskKernelRows.hardLabels (HardCutRowReduction234.lowerN n T)).map
          (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T)) =
      HardCutRowReduction234.lowerLegs q Q n T := by
  have h3 := HardCutRowReduction234.three_le_lowerN hT hTnd hTb
  have hlen : (HardCutRowReduction234.lowerLegs q Q n T).length + 2 =
      HardCutRowReduction234.lowerN n T := by
    rw [HardCutRowReduction234.lowerLegs, List.length_map,
      HardCutRowReduction234.lowerWord_length hT hTnd hTb]
    omega
  have e := stdWord_map_kOfList (HardCutRowReduction234.lowerLegs q Q n T)
  rw [hlen, HardCutRowReduction234.stdWord_eq_cons h3, List.map_cons] at e
  exact e

/-- **The two marker positions.**  The first lower leg (045's leg `k 1`) is the contracted leg
`K_T` when `1 ∈ T` (in particular for wrapping cyclic blocks) and the upper leg `k₀ 1` when
`1 ∉ T`.  (Documentation lemma: the proof of AJ1 is uniform and does not split on this.) -/
theorem kOfList_lowerLegs_one (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ}
    {T : List ℕ} (hn : 3 ≤ n) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1 =
      if 1 ∈ T then (T.map (HardCutResidueFormula229.k0 q Q n)).sum
      else HardCutResidueFormula229.k0 q Q n 1 := by
  rw [HardCutRowReduction234.lowerLegs, HardCutRowReduction234.lowerWord_eq_cons hn hTb,
    List.map_cons]
  unfold HardCutRowReduction234.lowHead
  by_cases h1 : 1 ∈ T <;> simp [DiskShiftFamily.kOfList, h1]

/-- **Conservation of the lower configuration.**  The lower legs sum to the sum of all upper hard
endpoint legs (the block legs are summed into `K_T`). -/
theorem lowerLegs_sum (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ}
    (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    (HardCutRowReduction234.lowerLegs q Q n T).sum =
      ∑ i ∈ Finset.Icc 1 (n - 2), ChiralSoftRegular.atZero (q i) := by
  have hp := HardCutRowReduction234.lowerWord_perm hT hTb
  have hs := HardCutRowReduction234.stdWord_perm_split hTnd hTb
  rw [HardCutRowReduction234.lowerLegs]
  set F := (DiskSource.stdWord n).filter fun u => !decide (u ∈ T) with hF
  set φ : ℕ → ι → K := fun u => if u = 0 then (T.map (HardCutResidueFormula229.k0 q Q n)).sum
    else HardCutResidueFormula229.k0 q Q n u with hφ
  have hFk : F.map φ = F.map (HardCutResidueFormula229.k0 q Q n) :=
    List.map_congr_left fun u hu => by
      have h1 := (HardCutRowReduction234.mem_stdWord_iff.mp (List.mem_filter.mp hu).1).1
      have hu0 : u ≠ 0 := by omega
      simp only [hφ, hu0, ite_false]
  have h0 : φ 0 = (T.map (HardCutResidueFormula229.k0 q Q n)).sum := by
    simp only [hφ, ite_true]
  rw [(hp.map φ).sum_eq, List.map_cons, List.sum_cons, h0, hFk, ← List.sum_append,
    ← List.map_append, (hs.map _).sum_eq,
    sum_map_k0 q Q (HardCutRowReduction234.stdWord_nodup n)
      (fun i hi => HardCutRowReduction234.mem_stdWord_iff.mp hi)]
  congr 1
  ext i
  simp only [List.mem_toFinset, HardCutRowReduction234.mem_stdWord_iff, Finset.mem_Icc]

/-- **Nullness of the lower legs.**  `k₀ u` (`u ∉ T`) is null by endpoint nullness, the contracted
leg `K_T` by the block cut. -/
theorem lowerLegs_null (B : LinearMap.BilinForm K (ι → K)) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ} (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      B (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hcut : B (∑ i ∈ T.toFinset, ChiralSoftRegular.atZero (q i))
      (∑ i ∈ T.toFinset, ChiralSoftRegular.atZero (q i)) = 0) :
    ∀ v ∈ HardCutRowReduction234.lowerLegs q Q n T, B v v = 0 := by
  intro v hv
  rw [HardCutRowReduction234.lowerLegs, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rcases (HardCutRowReduction234.mem_lowerWord hT hTb).mp hu with rfl | ⟨hus, -⟩
  · simp only [ite_true]
    rw [sum_map_k0 q Q hTnd hTb]
    exact hcut
  · have hb := HardCutRowReduction234.mem_stdWord_iff.mp hus
    have hu0 : u ≠ 0 := by omega
    simp only [hu0, ite_false]
    rw [k0_hard q Q hb]
    exact hnull u hb.1 hb.2

/-- **Regularity of the proper odd lower subwords (045 `OddSubwords`).**  Every odd sub-multiset
`c` (`|c| ≥ 3`) of the lower legs has the momentum of an upper hard channel different from `T`:
without the marker, a subset of the complement of `T`; with the marker, `T ∪ S` with `S ≠ ∅` and
`|T| + |S| < n - 2` (parity: the lower word has even length `n - |T| - 1`).  223
`HardGenericExcept … n T.toFinset` makes all of them nonzero. -/
theorem lowerLegs_oddSubwords (B : LinearMap.BilinForm K (ι → K)) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ} (heven : Even n) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hodd : Odd T.length)
    (hgen : HardChannelSimplePole223.HardGenericExcept B
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset) :
    CayleyPairingSpecialization.OddSubwords B id (HardCutRowReduction234.lowerLegs q Q n T) := by
  have hTo : T.length % 2 = 1 := Nat.odd_iff.mp hodd
  have hne : n % 2 = 0 := Nat.even_iff.mp heven
  have hT : T ≠ [] := by
    intro h
    rw [h, List.length_nil] at hTo
    omega
  have hTle := HardCutRowReduction234.length_le_of_labels hTnd hTb
  have hWlen := HardCutRowReduction234.lowerWord_length hT hTnd hTb
  have hlowN : HardCutRowReduction234.lowerN n T = n - T.length + 1 := rfl
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hT
  intro c hc h3 hco
  obtain ⟨l, hlc, hl⟩ := hc
  rw [HardCutRowReduction234.lowerLegs] at hl
  set φ : ℕ → ι → K := fun u => if u = 0 then (T.map (HardCutResidueFormula229.k0 q Q n)).sum
    else HardCutResidueFormula229.k0 q Q n u with hφ
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
  have hlen : l'.length = c.length := by rw [← hlc.length_eq, List.length_map]
  have hl'nd : l'.Nodup := (HardCutRowReduction234.lowerWord_nodup n T).sublist hl'
  have hl'le := hl'.length_le
  have hmem : ∀ u ∈ l', u = 0 ∨ (u ∈ DiskSource.stdWord n ∧ u ∉ T) := fun u hu =>
    (HardCutRowReduction234.mem_lowerWord hT hTb).mp (hl'.subset hu)
  have hφk : ∀ u, u ∈ DiskSource.stdWord n → φ u = ChiralSoftRegular.atZero (q u) := by
    intro u hu
    have hb := HardCutRowReduction234.mem_stdWord_iff.mp hu
    have hu0 : u ≠ 0 := by omega
    simp only [hφ, hu0, ite_false]
    exact k0_hard q Q hb
  simp only [CayleyTrees.prop, CayleyTrees.total, List.map_id]
  rw [← hlc.sum_eq]
  by_cases h0 : (0 : ℕ) ∈ l'
  · -- the subword contains the contracted leg `K_T`: upper channel `T ∪ S`
    have hperm := List.perm_cons_erase h0
    have hRnd : (l'.erase 0).Nodup := hl'nd.erase 0
    have hRmem : ∀ u ∈ l'.erase 0, u ∈ DiskSource.stdWord n ∧ u ∉ T := by
      intro u hu
      obtain ⟨hu0, hu'⟩ := hl'nd.mem_erase_iff.mp hu
      rcases hmem u hu' with h | h
      · exact absurd h hu0
      · exact h
    have hRlen : (l'.erase 0).length = l'.length - 1 := List.length_erase_of_mem h0
    have hsum : (l'.map φ).sum =
        ((T ++ l'.erase 0).map fun i => ChiralSoftRegular.atZero (q i)).sum := by
      have h0' : φ 0 = (T.map (HardCutResidueFormula229.k0 q Q n)).sum := by
        simp only [hφ, ite_true]
      rw [(hperm.map φ).sum_eq, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        h0']
      congr 1
      · exact congrArg List.sum (List.map_congr_left fun i hi => k0_hard q Q (hTb i hi))
      · exact congrArg List.sum (List.map_congr_left fun u hu => hφk u (hRmem u hu).1)
    rw [hsum]
    refine HardChannelSimplePole223.hard_except_list_ne_zero B _ n T.toFinset hgen ?_ ?_ ?_ ?_ ?_
    · refine List.nodup_append.mpr ⟨hTnd, hRnd, fun a ha b hb hab => ?_⟩
      exact (hRmem b hb).2 (by rw [← hab]; exact ha)
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact hTb i h
      · exact HardCutRowReduction234.mem_stdWord_iff.mp (hRmem i h).1
    · rw [List.length_append]
      omega
    · rw [List.length_append]
      omega
    · intro h
      have hRne : l'.erase 0 ≠ [] := by
        intro he
        rw [he, List.length_nil] at hRlen
        omega
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hRne
      have hu' : u ∈ T.toFinset := by
        rw [← h]
        exact List.mem_toFinset.mpr (List.mem_append_right _ hu)
      exact (hRmem u hu).2 (List.mem_toFinset.mp hu')
  · -- the subword is free of the marker: an upper channel inside the complement of `T`
    have hmem' : ∀ u ∈ l', u ∈ DiskSource.stdWord n ∧ u ∉ T := fun u hu =>
      (hmem u hu).resolve_left fun h => h0 (h ▸ hu)
    have hmap : l'.map φ = l'.map fun i => ChiralSoftRegular.atZero (q i) :=
      List.map_congr_left fun u hu => hφk u (hmem' u hu).1
    rw [hmap]
    have hb' : ∀ i ∈ l', 1 ≤ i ∧ i ≤ n - 2 := fun i hi =>
      HardCutRowReduction234.mem_stdWord_iff.mp (hmem' i hi).1
    have hsz : (l' ++ T).length ≤ n - 2 := by
      refine HardCutRowReduction234.length_le_of_labels ?_ ?_
      · refine List.nodup_append.mpr ⟨hl'nd, hTnd, fun a ha b hb hab => ?_⟩
        exact (hmem' a ha).2 (by rw [hab]; exact hb)
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact hb' i h
        · exact hTb i h
    rw [List.length_append] at hsz
    refine HardChannelSimplePole223.hard_except_list_ne_zero B _ n T.toFinset hgen hl'nd hb'
      (by omega) (by omega) ?_
    intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hT
    have ht' : t ∈ l'.toFinset := by
      rw [h]
      exact List.mem_toFinset.mpr ht
    exact (hmem' t (List.mem_toFinset.mp ht')).2 ht

end

/-! ### B. AJ1 — the endpoint form -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AJ1 (endpoint form).**  For an odd block `T` of hard labels at an even multiplicity
`n ≥ 4` (so `lowerN n T = n - |T| + 1` is even and `≥ 4`), with symmetric `G`, null endpoint legs
and parent, endpoint conservation, the block cut `B(K_T, K_T) = 0` and every other upper hard channel
off shell (223 `HardGenericExcept`), the 234 lower ordinary zero holds.  Proof: 045
`ordinarySource_eq_zero` at the lower configuration, its four inputs from section A, and
`ordinarySource = 2 · diskOrdinarySource` (033). -/
theorem lowerOrdinaryZero_of_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hn : 4 ≤ n) (heven : Even n)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hodd : Odd T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hP : Matrix.toBilin' G (ChiralSoftRegular.atZero Q) (ChiralSoftRegular.atZero Q) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), ChiralSoftRegular.atZero (q i)) +
      ChiralSoftRegular.atZero Q = 0)
    (hcut : Matrix.toBilin' G (∑ i ∈ T.toFinset, ChiralSoftRegular.atZero (q i))
      (∑ i ∈ T.toFinset, ChiralSoftRegular.atZero (q i)) = 0)
    (hgen : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset) :
    HardCutRowReduction234.LowerOrdinaryZero G q Q n T := by
  have hTo : T.length % 2 = 1 := Nat.odd_iff.mp hodd
  have hne : n % 2 = 0 := Nat.even_iff.mp heven
  have hT : T ≠ [] := by
    intro h
    rw [h, List.length_nil] at hTo
    omega
  have hTle := HardCutRowReduction234.length_le_of_labels hTnd hTb
  have hlowN : HardCutRowReduction234.lowerN n T = n - T.length + 1 := rfl
  have hn' : 4 ≤ HardCutRowReduction234.lowerN n T := by omega
  have he' : Even (HardCutRowReduction234.lowerN n T) := Nat.even_iff.mpr (by omega)
  have hword := hardWord045_eq q Q hT hTnd hTb
  have hLnull := lowerLegs_null (Matrix.toBilin' G) q Q hT hTnd hTb hnull hcut
  have hx : Matrix.toBilin' G
      (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1)
      (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1) = 0 := by
    have hm := List.mem_cons_self (a := DiskShiftFamily.kOfList
      (HardCutRowReduction234.lowerLegs q Q n T) 1) (l := (DiskKernelRows.hardLabels
        (HardCutRowReduction234.lowerN n T)).map
          (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T)))
    rw [hword] at hm
    exact hLnull _ hm
  have hnull' : ∀ l ∈ DiskKernelRows.hardLabels (HardCutRowReduction234.lowerN n T),
      Matrix.toBilin' G (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) l)
        (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) l) = 0 := by
    intro l hl
    have hm := List.mem_cons_of_mem (DiskShiftFamily.kOfList
      (HardCutRowReduction234.lowerLegs q Q n T) 1) (List.mem_map_of_mem
        (f := DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T)) hl)
    rw [hword] at hm
    exact hLnull _ hm
  have hcons' : DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1 +
      ((DiskKernelRows.hardLabels (HardCutRowReduction234.lowerN n T)).map
        (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T))).sum +
      ChiralSoftRegular.atZero Q = 0 := by
    have hs := congrArg List.sum hword
    rw [List.sum_cons, lowerLegs_sum q Q hT hTnd hTb] at hs
    rw [hs]
    exact hcons
  have hr : CayleyPairingSpecialization.OddSubwords (Matrix.toBilin' G) id
      (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T) 1 ::
        (DiskKernelRows.hardLabels (HardCutRowReduction234.lowerN n T)).map
          (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T))) := by
    rw [hword]
    exact lowerLegs_oddSubwords (Matrix.toBilin' G) q Q heven hTnd hTb hodd hgen
  have h2 := DiskOrdinaryConserving.ordinarySource_eq_zero (Matrix.toBilin' G)
    (HardCutRowReduction234.lowerN n T) hn' he'
    (DiskShiftFamily.kOfList (HardCutRowReduction234.lowerLegs q Q n T))
    (ChiralSoftRegular.atZero Q) hsymm hx hnull' hP hcons' hr
  rw [DiskOrdinaryNormalized.ordinarySource_eq_two_raw] at h2
  unfold HardCutRowReduction234.LowerOrdinaryZero
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end

/-! ### C. AJ2 — on the 031 shift, at every on-shell cyclic channel of a channel root -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AJ2.**  The `LowerOrdinaryZero` conjunct of 244 `RowInputsLow.hcyc`, in its literal shape, at
every physical channel root `b ∈ s.chan` of a 031 witness and every on-shell cyclic channel
`q ∈ civs N`.  Hypotheses: `4 ≤ N`, `Even N`, symmetric `G`, null momenta `hnull` (binders /
`hconf` of 244 `theorem1_of_row_inputs_low_exists`) and the node-I fields `Dp`, `hDp`, `hD0`,
`hsep` of `RowInputsLow` (root separation at `b` through 231 `rootSeparated_of_chan`, as in 244
`cutPremises_of_hardMass`).  The 045 inputs: 228 `shift_hKnull`, `shift_hPnull`; 230
`shift_sum_Icc` (`s.hshift`); the cut is `hm`; 230 `hardGenericExcept_of_separated`. -/
theorem lowerOrdinaryZero_at_root (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      HardCutRowReduction234.LowerOrdinaryZero G
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
        (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) := by
  intro b hb q hq hm
  have hsepb : ShiftRootClassification230.RootSeparated G p s.a b :=
    ConditionalAssembly231.rootSeparated_of_chan G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull
      s.hshift hDp hD0 s.hcp s.hc0 s.hsplit hsep b hb
      (ConditionalAssembly231.notsoft_of_witness G p s b hb)
  obtain ⟨-, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hcyc : ShiftRootClassification230.CyclicClass N
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset := ⟨q, hq, rfl⟩
  have hgen := (ShiftRootClassification230.hardGenericExcept_of_separated G p s.a b hsepb _
    (ShiftRootClassification230.hardRange_of_class
      (ShiftRootClassification230.cyclicClass_props hcyc).1) hm).1
  refine lowerOrdinaryZero_of_cut G _ _ (N + 2) _ (by omega) (hNe.add even_two)
    (ShiftRootClassification230.cseg_std_nodup N q) ?_ ?_ hG
    (ShiftRootRegularity228.shift_hKnull G p s.a hnull b)
    (ShiftRootRegularity228.shift_hPnull G p s.a hnull b) ?_ hm hgen
  · intro i hi
    have := ShiftRootClassification230.mem_stdWord.mp (SourceDenominator.mem_of_mem_cseg hi)
    omega
  · rw [ShiftRootClassification230.cseg_std_length N q (by omega)]
    exact Nat.odd_iff.mpr hq2
  · rw [show N + 2 - 2 = N by omega]
    exact ShiftRootClassification230.shift_sum_Icc p s.a s.hshift b

end

/-! ### D. AJ3 — the `LowerOrdinaryZero` conjunct of `hcyc` is redundant -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AJ3 interface structure (not a closure).**  244 `InductionThreadedAssembly244.RowInputsLow`
verbatim (fields, binders, docstrings), except that the node-H field `hcyc` drops its conjunct
`HardCutRowReduction234.LowerOrdinaryZero …`, which AJ2 proves from the node-I fields.  Every field
is an unproved open obligation (or the carrier `Dp`, `hDp`).  Nothing here inhabits this
structure. -/
structure RowInputsOrd (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) where
  /-- The polynomial representative of the 143 presentation denominator (231 verbatim). -/
  Dp : K[X]
  /-- `Dp` represents the 143 presentation denominator of the shift `s.a` (231 verbatim). -/
  hDp : algebraMap K[X] (RatFunc K) Dp =
    DiskPresentationDenominator143.shiftPresentationDen G p s.a
  /-- Node I (open): `Dp ≠ 0` (231 verbatim). -/
  hD0 : Dp ≠ 0
  /-- Node I (open): `Dp` splits (231 verbatim). -/
  hDs : Dp.Splits
  /-- Node I (open): off-soft root separation (230 `hsep`; 231 verbatim). -/
  hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
      ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
    ShiftRootClassification230.RootSeparated G p s.a b
  /-- Node I (open): simple channel roots at separated roots (230 `hsimp`; 231 verbatim). -/
  hsimp : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ShiftRootClassification230.SimpleChannelRoots G p s.a b
  /-- Node E (open): leading regularity of the shifted disk words (034; 231 verbatim). -/
  hlead : DiskShiftDegree.DiskLeadingRegular G p s.a
  /-- Node F (open): endpoint channel genericity at the first pion point (227 `hother`; 231
  verbatim). -/
  hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
    T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
    T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
    DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
        (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
        (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0
  /-- Node F (open): Adler zeros at the other pion labels (227 `hrest`; 231 verbatim). -/
  hrest : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
    SourceShiftSoft.εr (s.a (some i))⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
      ChiralSoftRegular.inclusion (PowerSeries.X * A)
  /-- Node G/I (open): even mixed genericity at the singlet point (235 `SingletMixedGeneric`). -/
  hsingGen : SingletCubicZero235.SingletMixedGeneric G p s.a
  /-- Node D2 (open): the four 234 row-level identities at every on-shell spurious hard channel
  of a separated root (244 verbatim). -/
  hrows : ∀ b ∈ Dp.roots, ShiftRootClassification230.RootSeparated G p s.a b →
    ∀ T : Finset ℕ, ShiftRootClassification230.SpuriousClass N T →
    ShiftRootClassification230.hardMass G p s.a b T = 0 →
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = T ∧ ∃ bT : K,
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2) L,
        HardCutRowReduction234.OffDomainRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          HardCutRowReduction234.TDomainFactorisation G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT c ∧
          HardCutRowReduction234.HardLeadingRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L c ∧
          HardCutRowReduction234.HardCutRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) L bT c
  /-- Node H (open): the 234 cyclic row-level identities at every on-shell cyclic channel (244
  `RowInputsLow.hcyc` **without** its conjunct `LowerOrdinaryZero …`, which is proved by
  `lowerOrdinaryZero_at_root`). -/
  hcyc : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
    ShiftRootClassification230.hardMass G p s.a b
        (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
    ∃ bT : K,
      ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
        HardCutRowReduction234.OffDomainRowZero G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
          HardCutRowReduction234.TDomainFactorisation G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c ∧
          HardCutRowReduction234.CyclicLeadingRow G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
          HardCutRowReduction234.CyclicCutRow G
            (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
            (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) bT c

/-- **AJ3.**  `RowInputsOrd` gives 244 `RowInputsLow` (field copy; the removed `LowerOrdinaryZero`
conjunct of `hcyc` is supplied by AJ2 from the node-I fields `Dp hDp hD0 hsep`, `Even N`, `hG`,
`hnull`).  Together with `rowInputsOrd_of_low` this shows the two structures are interchangeable
under `Even N`, symmetry and nullness. -/
def rowInputsLow_of_ord (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (r : RowInputsOrd G p s hN) :
    InductionThreadedAssembly244.RowInputsLow G p s hN where
  Dp := r.Dp
  hDp := r.hDp
  hD0 := r.hD0
  hDs := r.hDs
  hsep := r.hsep
  hsimp := r.hsimp
  hlead := r.hlead
  hother := r.hother
  hrest := r.hrest
  hsingGen := r.hsingGen
  hrows := r.hrows
  hcyc := fun b hb q hq hm => by
    obtain ⟨bT, h⟩ := r.hcyc b hb q hq hm
    exact ⟨bT, h, lowerOrdinaryZero_at_root G p s hN hNe hG hnull r.Dp r.hDp r.hD0 r.hsep
      b hb q hq hm⟩

/-- 244 `RowInputsLow` gives `RowInputsOrd` (drop the conjunct): `RowInputsOrd` is never stronger
than `RowInputsLow`. -/
def rowInputsOrd_of_low (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N)
    (R : InductionThreadedAssembly244.RowInputsLow G p s hN) : RowInputsOrd G p s hN where
  Dp := R.Dp
  hDp := R.hDp
  hD0 := R.hD0
  hDs := R.hDs
  hsep := R.hsep
  hsimp := R.hsimp
  hlead := R.hlead
  hother := R.hother
  hrest := R.hrest
  hsingGen := R.hsingGen
  hrows := R.hrows
  hcyc := fun b hb q hq hm => by
    obtain ⟨bT, h, -⟩ := R.hcyc b hb q hq hm
    exact ⟨bT, h⟩

variable [DecidableEq K]

/-- **AJ3, assembly form.**  244 `theorem1_of_row_inputs_low_exists` with `RowInputsOrd` (no
`LowerOrdinaryZero` conjunct) in place of `RowInputsLow` in `hgood`; `Conf`, `G`, `hG`, `hconf` and
both closure clauses are 244's verbatim.  Proof: `rowInputsLow_of_ord` (with `hnull` from `hconf`)
and 244.  *Conditional*; **this does not close Theorem 1 of the paper, which remains open.** -/
theorem theorem1_of_row_inputs_ord_exists (Conf : (N : ℕ) → (Option (Fin N) → ι → K) → Prop)
    (G : Matrix ι ι K)
    (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hconf : ∀ N p, Conf N p →
      (∀ o, Matrix.toBilin' G (p o) (p o) = 0) ∧ (∑ o, p o = 0) ∧
      DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hgood : ∀ N p (h6 : 6 ≤ N), Even N → Conf N p →
      ∃ s : DiskFirstDifference.ShiftWitness G p, Nonempty (RowInputsOrd G p s (by omega)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (DiskFirstDifference.contracted p s.a b q)) ∧
      (∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, q.1 ≠ 0 → ∀ U : PowerSeries K,
        PowerSeries.constantCoeff U ≠ 0 →
        ChiralSoftRegular.seriesMetric G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
        (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
          CayleyPoleFactorization.Good G
            (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
        Conf (N - q.2 + 1) (InductionThreadedAssembly244.contractedLow p s.a b q))) :
    ∀ N p, 4 ≤ N → N % 2 = 0 → Conf N p →
      DiskShiftFamily.diskAt DiskActualPeriodFamily.family G p =
        ChiralAction.treeSum (Matrix.toBilin' G) (p none)
          ((DiskShiftFamily.hardWord N).map p) :=
  InductionThreadedAssembly244.theorem1_of_row_inputs_low_exists Conf G hG hconf
    fun N p h6 hNe hc => by
      obtain ⟨s, ⟨r⟩, hcl, hclLow⟩ := hgood N p h6 hNe hc
      exact ⟨s, ⟨rowInputsLow_of_ord G p s _ hNe hG (hconf N p hc).1 r⟩, hcl, hclLow⟩

end

end

end YMEYM.LowerOrdinaryZero250
