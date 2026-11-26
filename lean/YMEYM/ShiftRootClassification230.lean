import YMEYM.ShiftRootRegularity228

/-!
# 230 — root classification of the 143 presentation polynomial on the 031 shift

Component 228 proved `presentationPoly_eval`: if `Dp` represents the 143 presentation denominator
of the 031 shift, `Dp.eval b` is the product, over the columns `r` and the proper odd intervals `q`
of the power-series root-last word `(diskWordS q Q r).dropLast`, of the endpoint interval masses.
This file

* **L1** classifies those intervals: a proper odd interval of a column word is either a *hard
  block* (an odd contiguous block `S` of `1 :: r`, `3 ≤ |S| ≤ n − 3`) or a *mixed block* (an even
  suffix `S` of `1 :: r` followed by the half-parent letter, `2 ≤ |S| ≤ n − 4`, `1 ∉ S`), and
  conversely every odd hard channel and every even mixed channel with `1 ∉ J` occurs
  (`seg_classification`, `classification_complete_hard`, `classification_complete_mixed`);
  hence `Dp.eval b = 0` iff some such channel mass vanishes at `b` (`root_some_channel`,
  `eval_eq_zero_of_hard`, `eval_eq_zero_of_mixed`);
* **L2** defines the channel masses on the shift, `RootSeparated` (at most one channel on shell,
  mixed channels up to the forced complement identification `mixedMass_compl`) and the simple-cut
  condition `SimpleChannelRoots` (node I, a hypothesis);
* **L3** proves that separation supplies exactly the endpoint genericity of 220 / 223 at an
  on-shell channel;
* **L4** assembles 221 `hrep_of_root_regularity` from separation, `SimpleChannelRoots` and two
  named regularity inputs (`hD2`: non-cyclic, non-soft hard roots; `hsoft`: soft-channel roots),
  deriving the physical-channel identification `mem_chan_iff` instead of assuming it.

**Finding (J5 again).**  At a pion point `(a (some x))⁻¹` every pair channel through `x + 1` is on
shell, so `RootSeparated` fails there (`not_separated_of_pion`); pion points are roots of `Dp`
(228 J5e).  Hence the packet form `hrep_of_separated`, whose `hsep` asks for separation at every
root, is vacuous on every 031 `ShiftWitness` with `Dp ≠ 0` (`not_forall_rootSeparated_witness`).
The meaningful form is `hrep_of_separated_offSoft`, which asks for separation only at roots with
no soft channel on shell; the soft-on-shell roots are exactly the pion points and the singlet point
(`soft_root_is_pion`), covered by `hsoft`.

`hrep_of_separated_offSoft` is **not** `hrep`: `hsep`, `hsimp`, `hD2`, `hsoft` (and 221's `hDs`)
remain open hypotheses.  No paper statement is proved here and Theorem 1 of the paper is open.
-/

set_option autoImplicit false

namespace YMEYM.ShiftRootClassification230

noncomputable section

open scoped Polynomial
open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open PositionalDenominatorDictionary220 HardChannelSimplePole223

/-! ### A. Word combinatorics of the root-last column word -/

section

variable {V : Type*}

/-- The root-last word is the image of `1 :: r` followed by the half-parent letter. -/
theorem word_eq_map_append (q : ℕ → V) (hv : V) (r : List ℕ) :
    q 1 :: (r.map q ++ [hv]) = (1 :: r).map q ++ [hv] := by
  simp

/-- An interval ending before the last letter is the image of a contiguous block. -/
theorem seg_append_last_left (L : List ℕ) (q : ℕ → V) (hv : V) (s m : ℕ)
    (h : s + m ≤ L.length) :
    CayleyDenominator.seg (L.map q ++ [hv]) (s, m) = ((L.drop s).take m).map q := by
  simp only [CayleyDenominator.seg]
  rw [List.drop_append_of_le_length (by rw [List.length_map]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, List.length_map]; omega)]
  simp only [List.map_take, List.map_drop]

/-- An interval ending at the last letter is the image of a suffix followed by that letter. -/
theorem seg_append_last_right (L : List ℕ) (q : ℕ → V) (hv : V) (s m : ℕ)
    (h : s + m = L.length + 1) (hm : 1 ≤ m) :
    CayleyDenominator.seg (L.map q ++ [hv]) (s, m) = (L.drop s).map q ++ [hv] := by
  have hd : s ≤ (L.map q).length := by
    rw [List.length_map]
    omega
  have ht : ((L.map q).drop s ++ [hv]).length ≤ m := by
    simp only [List.length_append, List.length_drop, List.length_map, List.length_singleton]
    omega
  simp only [CayleyDenominator.seg]
  rw [List.drop_append_of_le_length hd, List.take_of_length_le ht]
  simp only [List.map_drop]

/-- The hard labels of `n = N + 2` are `2, …, N`. -/
theorem mem_hardLabels_two {N i : ℕ} (hN : 1 ≤ N) : i ∈ hardLabels (N + 2) ↔ 2 ≤ i ∧ i ≤ N := by
  simp only [hardLabels, List.mem_range'_1]
  omega

theorem column_perm {N : ℕ} {r : List ℕ} (hr : r ∈ columns (N + 2)) :
    r.Perm (hardLabels (N + 2)) :=
  List.mem_permutations'.mp hr

theorem column_length {N : ℕ} {r : List ℕ} (hr : r ∈ columns (N + 2)) : r.length = N - 1 := by
  rw [(column_perm hr).length_eq, length_hardLabels]
  omega

/-- A contiguous block of `1 :: r` is duplicate-free. -/
theorem infix_column_nodup {N : ℕ} {r : List ℕ} (hr : r ∈ columns (N + 2)) {S : List ℕ}
    (hS : S <:+: 1 :: r) : S.Nodup :=
  (column_nodup (column_perm hr)).sublist hS.sublist

/-- A contiguous block of `1 :: r` consists of labels in `{1, …, N}`. -/
theorem infix_column_subset {N : ℕ} (hN : 2 ≤ N) {r : List ℕ} (hr : r ∈ columns (N + 2))
    {S : List ℕ} (hS : S <:+: 1 :: r) : S.toFinset ⊆ Finset.Icc 1 (N + 2 - 2) :=
  toFinset_subset_Icc fun i hi => column_bounds (by omega) (column_perm hr) i (hS.subset hi)

/-- A proper suffix of `1 :: r` does not contain the label `1`. -/
theorem suffix_column_one {N : ℕ} {r : List ℕ} (hr : r ∈ columns (N + 2)) {S : List ℕ}
    (hS : S <:+ 1 :: r) (hlt : S.length < (1 :: r).length) : 1 ∉ S := by
  rcases List.suffix_cons_iff.mp hS with h | h
  · rw [h] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact fun h1 => one_not_mem_column (column_perm hr) (h.subset h1)

/-- **L1 (word form).** A proper odd interval of the root-last word of a column is a hard block or
a mixed block. -/
theorem seg_classification_word {N : ℕ} (hN : 1 ≤ N) (q : ℕ → V) (hv : V) {r : List ℕ}
    (hr : r ∈ columns (N + 2)) {qq : ℕ × ℕ}
    (hqq : qq ∈ CayleyDenominator.pivs (q 1 :: (r.map q ++ [hv])).length) :
    (∃ S : List ℕ, S <:+: 1 :: r ∧ Odd S.length ∧ 3 ≤ S.length ∧ S.length ≤ N + 2 - 3 ∧
      CayleyDenominator.seg (q 1 :: (r.map q ++ [hv])) qq = S.map q) ∨
    (∃ S : List ℕ, S <:+ 1 :: r ∧ Even S.length ∧ 2 ≤ S.length ∧ S.length ≤ N + 2 - 4 ∧
      CayleyDenominator.seg (q 1 :: (r.map q ++ [hv])) qq = S.map q ++ [hv]) := by
  have hlen := column_length hr
  have hL : (1 :: r).length = N := by
    rw [List.length_cons, hlen]
    omega
  rw [word_eq_map_append] at hqq ⊢
  obtain ⟨s, m⟩ := qq
  rw [CayleyDenominator.mem_pivs] at hqq
  simp only [List.length_append, List.length_map, List.length_singleton, hL] at hqq
  obtain ⟨h1, h2, h3, h4⟩ := hqq
  by_cases hsm : s + m ≤ (1 :: r).length
  · left
    have hSlen : (((1 :: r).drop s).take m).length = m := by
      rw [List.length_take, List.length_drop]
      omega
    refine ⟨((1 :: r).drop s).take m, CayleyDenominator.seg_infix (1 :: r) (s, m), ?_, ?_, ?_,
      seg_append_last_left _ q hv s m hsm⟩
    · rw [hSlen]
      exact Nat.odd_iff.mpr h2
    · rw [hSlen]
      exact h3
    · rw [hSlen]
      omega
  · right
    have hSlen : ((1 :: r).drop s).length = m - 1 := by
      rw [List.length_drop]
      omega
    refine ⟨(1 :: r).drop s, List.drop_suffix _ _, ?_, ?_, ?_,
      seg_append_last_right _ q hv s m (by omega) (by omega)⟩
    · rw [hSlen]
      exact ⟨(m - 1) / 2, by omega⟩
    · rw [hSlen]
      omega
    · rw [hSlen]
      omega

end

/-! ### B. The channel masses on the shift -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The endpoint mass of the hard channel `T` on the 031 shift at `b`:
`B₀ (∑_{i ∈ T} k_b i) (∑_{i ∈ T} k_b i)` with `k_b i = atZero (kOf (shiftSeries p a b) i)`. -/
def hardMass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (T : Finset ℕ) : K :=
  Matrix.toBilin' G (∑ i ∈ T, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
    (∑ i ∈ T, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))

/-- The endpoint mass of the mixed (half-parent) channel `J` on the 031 shift at `b`:
`B₀ (∑_{i ∈ J} k_b i + ½ P_b) (∑_{i ∈ J} k_b i + ½ P_b)` with `P_b = atZero (shiftSeries p a b none)`. -/
def mixedMass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K)
    (J : Finset ℕ) : K :=
  Matrix.toBilin' G
    ((∑ i ∈ J, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) +
      (1 / 2 : K) • atZero (SourceShiftSoft.shiftSeries p a b none))
    ((∑ i ∈ J, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) +
      (1 / 2 : K) • atZero (SourceShiftSoft.shiftSeries p a b none))

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint of the sum of a duplicate-free label list is the finset sum of the endpoints. -/
theorem atZero_list_sum (q : ℕ → ι → PowerSeries K) {S : List ℕ} (hS : S.Nodup) :
    atZero (S.map q).sum = ∑ i ∈ S.toFinset, atZero (q i) := by
  rw [← zero_sum, List.map_map, List.sum_toFinset _ hS]
  rfl

/-- The endpoint mass of a hard block is its `hardMass`. -/
theorem hard_block_mass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) {S : List ℕ} (hS : S.Nodup) :
    Matrix.toBilin' G (atZero (S.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum)
        (atZero (S.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum) =
      hardMass G p a b S.toFinset := by
  unfold hardMass
  rw [atZero_list_sum _ hS]

/-- The endpoint mass of a mixed block is its `mixedMass`. -/
theorem mixed_block_mass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) {S : List ℕ} (hS : S.Nodup) :
    Matrix.toBilin' G
        (atZero (S.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum)
        (atZero (S.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
          [halfVec (SourceShiftSoft.shiftSeries p a b none)]).sum) =
      mixedMass G p a b S.toFinset := by
  unfold mixedMass
  rw [List.sum_append, List.sum_singleton, CayleyPoleFactorization.atZero_add,
    atZero_list_sum _ hS, atZero_halfVec]

/-- **L1 (interval classification on the shift).**  Every proper odd interval of the root-last
word of a column `r` is a hard block `S.map q` (`S` a contiguous block of `1 :: r`, odd,
`3 ≤ |S| ≤ n − 3`; `|S| = n − 3` is the soft class) with endpoint mass `hardMass … S.toFinset`,
or a mixed block `S.map q ++ [½Q]` (`S` a suffix of `1 :: r`, even, `2 ≤ |S| ≤ n − 4`, `1 ∉ S`)
with endpoint mass `mixedMass … S.toFinset`. -/
theorem seg_classification (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 2 ≤ N) {r : List ℕ} (hr : r ∈ columns (N + 2))
    {qq : ℕ × ℕ}
    (hqq : qq ∈ CayleyDenominator.pivs (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) r).dropLast.length) :
    (∃ S : List ℕ, S <:+: 1 :: r ∧ S.Nodup ∧ S.toFinset ⊆ Finset.Icc 1 (N + 2 - 2) ∧
      Odd S.length ∧ 3 ≤ S.length ∧ S.length ≤ N + 2 - 3 ∧
      CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq =
          S.map (kOf (SourceShiftSoft.shiftSeries p a b)) ∧
      Matrix.toBilin' G
        (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq).sum)
        (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq).sum) =
        hardMass G p a b S.toFinset) ∨
    (∃ S : List ℕ, S <:+ 1 :: r ∧ S.Nodup ∧ S.toFinset ⊆ Finset.Icc 1 (N + 2 - 2) ∧ 1 ∉ S ∧
      Even S.length ∧ 2 ≤ S.length ∧ S.length ≤ N + 2 - 4 ∧
      CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq =
          S.map (kOf (SourceShiftSoft.shiftSeries p a b)) ++
            [halfVec (SourceShiftSoft.shiftSeries p a b none)] ∧
      Matrix.toBilin' G
        (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq).sum)
        (atZero (CayleyDenominator.seg (diskWordS (kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) r).dropLast qq).sum) =
        mixedMass G p a b S.toFinset) := by
  rw [ShiftRootRegularity228.diskWordS_dropLast] at hqq ⊢
  rcases seg_classification_word (by omega) (kOf (SourceShiftSoft.shiftSeries p a b))
      (halfVec (SourceShiftSoft.shiftSeries p a b none)) hr hqq with
    ⟨S, hS, hodd, h3, hle, hseg⟩ | ⟨S, hS, hev, h2, hle, hseg⟩
  · have hnd := infix_column_nodup hr hS
    refine Or.inl ⟨S, hS, hnd, infix_column_subset hN hr hS, hodd, h3, hle, hseg, ?_⟩
    rw [hseg]
    exact hard_block_mass G p a b hnd
  · have hnd := infix_column_nodup hr hS.isInfix
    have hlen : S.length < (1 :: r).length := by
      rw [List.length_cons, column_length hr]
      omega
    refine Or.inr ⟨S, hS, hnd, infix_column_subset hN hr hS.isInfix, suffix_column_one hr hS hlen,
      hev, h2, hle, hseg, ?_⟩
    rw [hseg]
    exact mixed_block_mass G p a b hnd

end

/-! ### C. Completeness: every odd hard channel and every even mixed channel occurs -/

section

variable {V : Type*}

theorem nodup_hardLabels (n : ℕ) : (hardLabels n).Nodup := List.nodup_range'

/-- The labels of `hardLabels (N + 2)` lying in `T` form the finset `T.erase 1`. -/
theorem toFinset_filter_mem {N : ℕ} (hN : 1 ≤ N) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 N) :
    ((hardLabels (N + 2)).filter (fun i => decide (i ∈ T))).toFinset = T.erase 1 := by
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_erase,
    mem_hardLabels_two hN]
  constructor
  · rintro ⟨⟨h2, -⟩, hi⟩
    exact ⟨by omega, hi⟩
  · rintro ⟨h1, hi⟩
    have := Finset.mem_Icc.mp (hT hi)
    exact ⟨⟨by omega, this.2⟩, hi⟩

/-- **L1 converse (hard).**  Every odd hard channel `T ⊆ {1,…,N}` with `3 ≤ |T| ≤ n − 3` is a
proper odd interval of the root-last word of some column. -/
theorem classification_complete_hard {N : ℕ} (hN : 2 ≤ N) (q : ℕ → V) (hv : V) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (N + 2 - 2)) (hodd : Odd T.card) (h3 : 3 ≤ T.card)
    (hle : T.card ≤ N + 2 - 3) :
    ∃ r ∈ columns (N + 2), ∃ qq ∈ CayleyDenominator.pivs (q 1 :: (r.map q ++ [hv])).length,
      ∃ S : List ℕ, S.Nodup ∧ S.toFinset = T ∧
        CayleyDenominator.seg (q 1 :: (r.map q ++ [hv])) qq = S.map q := by
  have hT' : T ⊆ Finset.Icc 1 N := by simpa using hT
  set F := (hardLabels (N + 2)).filter (fun i => decide (i ∈ T)) with hF
  set R := (hardLabels (N + 2)).filter (fun i => !decide (i ∈ T)) with hR
  have hperm : (F ++ R).Perm (hardLabels (N + 2)) := List.filter_append_perm _ _
  have hFR : F.length + R.length = N - 1 := by
    rw [← List.length_append, hperm.length_eq, length_hardLabels]
    omega
  have hFnd : F.Nodup := (nodup_hardLabels (N + 2)).filter _
  have hFfin : F.toFinset = T.erase 1 := toFinset_filter_mem (by omega) T hT'
  have hFlen : F.length = (T.erase 1).card := by
    rw [← hFfin, List.toFinset_card_of_nodup hFnd]
  have hF1 : 1 ∉ F := by
    intro h
    have := (mem_hardLabels_two (by omega)).mp (List.mem_filter.mp h).1
    omega
  have hoddm : T.card % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨F ++ R, List.mem_permutations'.mpr hperm, ?_⟩
  by_cases h1 : 1 ∈ T
  · have hcard : (T.erase 1).card = T.card - 1 := Finset.card_erase_of_mem h1
    refine ⟨(0, T.card), ?_, 1 :: F, List.nodup_cons.mpr ⟨hF1, hFnd⟩, ?_, ?_⟩
    · rw [CayleyDenominator.mem_pivs]
      simp only [List.length_cons, List.length_append, List.length_map]
      omega
    · rw [List.toFinset_cons, hFfin, Finset.insert_erase h1]
    · have hw : q 1 :: ((F ++ R).map q ++ [hv]) = (1 :: F).map q ++ (R.map q ++ [hv]) := by
        simp
      rw [hw]
      simp only [CayleyDenominator.seg, List.drop_zero]
      exact List.take_left' (by rw [List.length_map, List.length_cons]; omega)
  · have hcard : (T.erase 1).card = T.card := by rw [Finset.erase_eq_of_notMem h1]
    refine ⟨(1, T.card), ?_, F, hFnd, ?_, ?_⟩
    · rw [CayleyDenominator.mem_pivs]
      simp only [List.length_cons, List.length_append, List.length_map]
      omega
    · rw [hFfin, Finset.erase_eq_of_notMem h1]
    · have hw : q 1 :: ((F ++ R).map q ++ [hv]) = q 1 :: (F.map q ++ (R.map q ++ [hv])) := by
        simp
      rw [hw]
      simp only [CayleyDenominator.seg, List.drop_one, List.tail_cons]
      exact List.take_left' (by rw [List.length_map]; omega)

/-- **L1 converse (mixed).**  Every even mixed channel `J ⊆ {2,…,N}` (`1 ∉ J`) with
`2 ≤ |J| ≤ n − 4` is a proper odd interval `S.map q ++ [hv]` of the root-last word of some column.
(Mixed channels containing `1` are covered by the complement, `mixedMass_compl`.) -/
theorem classification_complete_mixed {N : ℕ} (hN : 2 ≤ N) (q : ℕ → V) (hv : V) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (N + 2 - 2)) (h1 : 1 ∉ J) (heven : Even J.card) (h2 : 2 ≤ J.card)
    (hle : J.card ≤ N + 2 - 4) :
    ∃ r ∈ columns (N + 2), ∃ qq ∈ CayleyDenominator.pivs (q 1 :: (r.map q ++ [hv])).length,
      ∃ S : List ℕ, S.Nodup ∧ S.toFinset = J ∧
        CayleyDenominator.seg (q 1 :: (r.map q ++ [hv])) qq = S.map q ++ [hv] := by
  have hJ' : J ⊆ Finset.Icc 1 N := by simpa using hJ
  set F := (hardLabels (N + 2)).filter (fun i => decide (i ∈ J)) with hF
  set R := (hardLabels (N + 2)).filter (fun i => !decide (i ∈ J)) with hR
  have hperm : (F ++ R).Perm (hardLabels (N + 2)) := List.filter_append_perm _ _
  have hperm' : (R ++ F).Perm (hardLabels (N + 2)) := List.perm_append_comm.trans hperm
  have hFR : F.length + R.length = N - 1 := by
    rw [← List.length_append, hperm.length_eq, length_hardLabels]
    omega
  have hFnd : F.Nodup := (nodup_hardLabels (N + 2)).filter _
  have hFfin : F.toFinset = J := by
    rw [toFinset_filter_mem (by omega) J hJ', Finset.erase_eq_of_notMem h1]
  have hFlen : F.length = J.card := by
    rw [← hFfin, List.toFinset_card_of_nodup hFnd]
  obtain ⟨m, hm⟩ := heven
  refine ⟨R ++ F, List.mem_permutations'.mpr hperm', (N - J.card, J.card + 1), ?_, F, hFnd, hFfin,
    ?_⟩
  · rw [CayleyDenominator.mem_pivs]
    simp only [List.length_cons, List.length_append, List.length_map]
    omega
  · have hw : q 1 :: ((R ++ F).map q ++ [hv]) = (1 :: R).map q ++ (F.map q ++ [hv]) := by
      simp
    rw [hw]
    have hd : ((1 :: R).map q).length = N - J.card := by
      rw [List.length_map, List.length_cons]
      omega
    have ht : (F.map q ++ [hv]).length ≤ J.card + 1 := by
      simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    simp only [CayleyDenominator.seg]
    rw [List.drop_left' hd, List.take_of_length_le ht]

end

/-! ### D. Conservation on the shift, the mixed complement, and roots of `Dp` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint conservation of the shift in finset form: `∑_{i=1}^N k_b i + P_b = 0`. -/
theorem shift_sum_Icc (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    (∑ i ∈ Finset.Icc 1 N, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) +
      atZero (SourceShiftSoft.shiftSeries p a b none) = 0 := by
  have h : (∑ i ∈ Finset.Icc 1 N, kOf (fun o => (1 - b * a o) • p o) i) +
      (1 - b * a none) • p none = 0 := by
    rw [DiskFirstDifference.sum_kOf_Icc (fun o => (1 - b * a o) • p o)]
    exact hshift b
  simp only [ShiftRootRegularity228.atZero_kOf_shift_apply, ShiftRootRegularity228.atZero_shift]
  exact h

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint total of the complement of a hard channel `T` is `-(P_b + ∑_T k_b)`. -/
theorem shift_sum_compl (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (N + 2 - 2)) :
    ∑ i ∈ Finset.Icc 1 (N + 2 - 2) \ T, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i) =
      -(atZero (SourceShiftSoft.shiftSeries p a b none) +
        ∑ i ∈ T, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) := by
  have hs := shift_sum_Icc p a hshift b
  have hsd := Finset.sum_sdiff hT (f := fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
  simp only [Nat.add_sub_cancel] at hsd ⊢
  rw [neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, hsd]
  exact eq_neg_of_add_eq_zero_left hs

/-- **Mixed complement.**  A mixed channel and its complement in `{1,…,N}` have the same mass on
the shift (this is why `RootSeparated` identifies mixed channels only up to complement). -/
theorem mixedMass_compl (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K)
    (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 (N + 2 - 2)) :
    mixedMass G p a b (Finset.Icc 1 (N + 2 - 2) \ J) = mixedMass G p a b J := by
  unfold mixedMass
  rw [shift_sum_compl p a hshift b J hJ]
  set P := atZero (SourceShiftSoft.shiftSeries p a b none)
  set x := ∑ i ∈ J, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)
  have h3 : -P + (1 / 2 : K) • P = -((1 / 2 : K) • P) :=
    neg_eq_iff_eq_neg.mp (neg_neg_add_half P)
  have hv : -(P + x) + (1 / 2 : K) • P = -(x + (1 / 2 : K) • P) := by
    calc -(P + x) + (1 / 2 : K) • P = (-P + (1 / 2 : K) • P) - x := by abel
      _ = -((1 / 2 : K) • P) - x := by rw [h3]
      _ = -(x + (1 / 2 : K) • P) := by abel
  rw [hv, bilin_neg_neg]

/-- The odd hard channel class of `root_some_channel`: `T ⊆ {1,…,N}`, `|T|` odd,
`3 ≤ |T| ≤ n − 3`. -/
def HardOddClass (N : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc 1 (N + 2 - 2) ∧ Odd T.card ∧ 3 ≤ T.card ∧ T.card ≤ N + 2 - 3

/-- The even mixed channel class of `root_some_channel`: `J ⊆ {1,…,N}`, `|J|` even,
`2 ≤ |J| ≤ n − 4`. -/
def MixedEvenClass (N : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.Icc 1 (N + 2 - 2) ∧ Even J.card ∧ 2 ≤ J.card ∧ J.card ≤ N + 2 - 4

/-- **Every odd hard channel is a factor of `Dp`**: if its mass vanishes at `b`, so does `Dp`. -/
theorem eval_eq_zero_of_hard (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (T : Finset ℕ) (hT : HardOddClass N T) (hm : hardMass G p a b T = 0) :
    Dp.eval b = 0 := by
  obtain ⟨hsub, hodd, h3, hle⟩ := hT
  obtain ⟨r, hr, qq, hqq, S, hSnd, hST, hseg⟩ := classification_complete_hard hN
    (kOf (SourceShiftSoft.shiftSeries p a b)) (halfVec (SourceShiftSoft.shiftSeries p a b none))
    T hsub hodd h3 hle
  rw [ShiftRootRegularity228.presentationPoly_eval G p a b Dp hDp]
  apply List.prod_eq_zero
  rw [List.mem_map]
  refine ⟨r, hr, ?_⟩
  simp only [ShiftRootRegularity228.diskWordS_dropLast]
  apply Finset.prod_eq_zero hqq
  rw [hseg, hard_block_mass G p a b hSnd, hST]
  exact hm

/-- **Every even mixed channel with `1 ∉ J` is a factor of `Dp`.** -/
theorem eval_eq_zero_of_mixed (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (J : Finset ℕ) (hJ : MixedEvenClass N J) (h1 : 1 ∉ J) (hm : mixedMass G p a b J = 0) :
    Dp.eval b = 0 := by
  obtain ⟨hsub, hev, h2, hle⟩ := hJ
  obtain ⟨r, hr, qq, hqq, S, hSnd, hSJ, hseg⟩ := classification_complete_mixed hN
    (kOf (SourceShiftSoft.shiftSeries p a b)) (halfVec (SourceShiftSoft.shiftSeries p a b none))
    J hsub h1 hev h2 hle
  rw [ShiftRootRegularity228.presentationPoly_eval G p a b Dp hDp]
  apply List.prod_eq_zero
  rw [List.mem_map]
  refine ⟨r, hr, ?_⟩
  simp only [ShiftRootRegularity228.diskWordS_dropLast]
  apply Finset.prod_eq_zero hqq
  rw [hseg, mixed_block_mass G p a b hSnd, hSJ]
  exact hm

/-- **Every even mixed channel is a factor of `Dp`** (a channel containing `1` through its
complement). -/
theorem eval_eq_zero_of_mixed_any (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (Dp : K[X]) (hN : 2 ≤ N) (hNe : Even N)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (J : Finset ℕ) (hJ : MixedEvenClass N J) (hm : mixedMass G p a b J = 0) :
    Dp.eval b = 0 := by
  by_cases h1 : 1 ∈ J
  · obtain ⟨hsub, hev, h2, hle⟩ := hJ
    have hcard := card_Icc_sdiff (n := N + 2) hsub
    have hsub' : Finset.Icc 1 (N + 2 - 2) \ J ⊆ Finset.Icc 1 (N + 2 - 2) := Finset.sdiff_subset
    refine eval_eq_zero_of_mixed G p a b Dp hN hDp (Finset.Icc 1 (N + 2 - 2) \ J)
      ⟨hsub', ?_, ?_, ?_⟩ ?_ ?_
    · rw [hcard]
      obtain ⟨m, hm'⟩ := hev
      obtain ⟨m', hm''⟩ := hNe
      exact ⟨m' - m, by omega⟩
    · rw [hcard]
      omega
    · rw [hcard]
      omega
    · rw [Finset.mem_sdiff]
      exact fun h => h.2 h1
    · rw [mixedMass_compl G p a hshift b J hsub]
      exact hm
  · exact eval_eq_zero_of_mixed G p a b Dp hN hDp J hJ h1 hm

/-- **L3 (`root_some_channel`, suffix form).**  At a root of `Dp ≠ 0` some odd hard channel or
some even mixed channel with `1 ∉ J` is on shell. -/
theorem root_some_channel_suffix (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (b : K) (hb : b ∈ Dp.roots) :
    (∃ T : Finset ℕ, HardOddClass N T ∧ hardMass G p a b T = 0) ∨
    (∃ J : Finset ℕ, MixedEvenClass N J ∧ 1 ∉ J ∧ mixedMass G p a b J = 0) := by
  have h0 : Dp.eval b = 0 := (Polynomial.mem_roots hD0).mp hb
  rw [ShiftRootRegularity228.presentationPoly_eval G p a b Dp hDp] at h0
  obtain ⟨r, hr, hr0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
  obtain ⟨qq, hqq, hq0⟩ := Finset.prod_eq_zero_iff.mp hr0
  rcases seg_classification G p a b hN hr hqq with
    ⟨S, -, hnd, hsub, hodd, h3, hle, -, hmass⟩ | ⟨S, -, hnd, hsub, h1, hev, h2, hle, -, hmass⟩
  · left
    refine ⟨S.toFinset, ⟨hsub, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.toFinset_card_of_nodup hnd]
      exact hodd
    · rw [List.toFinset_card_of_nodup hnd]
      exact h3
    · rw [List.toFinset_card_of_nodup hnd]
      exact hle
    · rw [← hmass]
      exact hq0
  · right
    refine ⟨S.toFinset, ⟨hsub, ?_, ?_, ?_⟩, fun h => h1 (List.mem_toFinset.mp h), ?_⟩
    · rw [List.toFinset_card_of_nodup hnd]
      exact hev
    · rw [List.toFinset_card_of_nodup hnd]
      exact h2
    · rw [List.toFinset_card_of_nodup hnd]
      exact hle
    · rw [← hmass]
      exact hq0

/-- **Roots of `Dp` (L1 + 228 `presentationPoly_eval`).**  For `Dp ≠ 0`, `b` is a root iff some odd
hard channel or some even mixed channel with `1 ∉ J` is on shell at `b`. -/
theorem mem_roots_iff (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (b : K) :
    b ∈ Dp.roots ↔ (∃ T : Finset ℕ, HardOddClass N T ∧ hardMass G p a b T = 0) ∨
      (∃ J : Finset ℕ, MixedEvenClass N J ∧ 1 ∉ J ∧ mixedMass G p a b J = 0) := by
  constructor
  · exact root_some_channel_suffix G p a Dp hN hDp hD0 b
  · rintro (⟨T, hT, hm⟩ | ⟨J, hJ, h1, hm⟩)
    · exact (Polynomial.mem_roots hD0).mpr (eval_eq_zero_of_hard G p a b Dp hN hDp T hT hm)
    · exact (Polynomial.mem_roots hD0).mpr (eval_eq_zero_of_mixed G p a b Dp hN hDp J hJ h1 hm)

/-- **L3 (`root_some_channel`, packet form).** -/
theorem root_some_channel (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (b : K) (hb : b ∈ Dp.roots) :
    (∃ T : Finset ℕ, Odd T.card ∧ 3 ≤ T.card ∧ T.card ≤ N + 2 - 3 ∧
      T ⊆ Finset.Icc 1 (N + 2 - 2) ∧ hardMass G p a b T = 0) ∨
    (∃ J : Finset ℕ, Even J.card ∧ 2 ≤ J.card ∧ J.card ≤ N + 2 - 4 ∧
      J ⊆ Finset.Icc 1 (N + 2 - 2) ∧ mixedMass G p a b J = 0) := by
  rcases root_some_channel_suffix G p a Dp hN hDp hD0 b hb with
    ⟨T, ⟨hsub, hodd, h3, hle⟩, hm⟩ | ⟨J, ⟨hsub, hev, h2, hle⟩, -, hm⟩
  · exact Or.inl ⟨T, hodd, h3, hle, hsub, hm⟩
  · exact Or.inr ⟨J, hev, h2, hle, hsub, hm⟩

end

/-! ### E. L2 — root separation and the simple-cut condition; L3 — separation gives genericity -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The hard channel range of 220 `HardGeneric` / 223 `HardGenericExcept`:
`T ⊆ {1,…,N}`, `2 ≤ |T| < N`. -/
def HardRange (N : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc 1 (N + 2 - 2) ∧ 2 ≤ T.card ∧ T.card < N + 2 - 2

/-- The mixed channel range of 220 `MixedGeneric` / 223 `MixedGenericAll`:
`J ⊆ {1,…,N}` nonempty and proper. -/
def MixedRange (N : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.Icc 1 (N + 2 - 2) ∧ J.Nonempty ∧ J ≠ Finset.Icc 1 (N + 2 - 2)

/-- **Root separation at `b` (L2).**  At most one channel is on shell at `b`: at most one hard
channel of the 220/223 hard range (all sizes `2 ≤ |T| < N`), at most one mixed channel of the
220/223 mixed range *up to the complement identification* `J ↦ {1,…,N} \ J` (forced by
`mixedMass_compl`), and never a hard and a mixed channel simultaneously.  Existence of an on-shell
channel at a root of `Dp` is `root_some_channel`; `separated_root_exactly_one` packages "exactly
one".  This is a condition on channel masses of the shift only (no statement about `diskAz`). -/
def RootSeparated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) : Prop :=
  (∀ T T' : Finset ℕ, HardRange N T → HardRange N T' → hardMass G p a b T = 0 →
      hardMass G p a b T' = 0 → T' = T) ∧
  (∀ J J' : Finset ℕ, MixedRange N J → MixedRange N J' → mixedMass G p a b J = 0 →
      mixedMass G p a b J' = 0 → J' = J ∨ J' = Finset.Icc 1 (N + 2 - 2) \ J) ∧
  (∀ T J : Finset ℕ, HardRange N T → MixedRange N J → hardMass G p a b T = 0 →
      mixedMass G p a b J ≠ 0)

/-- **Simple channel roots at `b` (node I, a hypothesis).**  Every on-shell odd hard channel and
every on-shell even mixed channel has a *simple* zero at `b` as a function of the shift variable:
its power-series mass at `z = b + X` is `X * U` with `U(0) ≠ 0` (i.e. `X ∣ …` and `¬ X² ∣ …`).
The constant coefficient of each series is the corresponding endpoint mass
(`constantCoeff_hard_series`, `constantCoeff_mixed_series`). -/
def SimpleChannelRoots (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) : Prop :=
  (∀ T : Finset ℕ, HardOddClass N T → hardMass G p a b T = 0 →
    ∃ U : PowerSeries K, PowerSeries.constantCoeff U ≠ 0 ∧
      seriesMetric G (∑ i ∈ T, kOf (SourceShiftSoft.shiftSeries p a b) i)
        (∑ i ∈ T, kOf (SourceShiftSoft.shiftSeries p a b) i) = PowerSeries.X * U) ∧
  (∀ J : Finset ℕ, MixedEvenClass N J → mixedMass G p a b J = 0 →
    ∃ U : PowerSeries K, PowerSeries.constantCoeff U ≠ 0 ∧
      seriesMetric G ((∑ i ∈ J, kOf (SourceShiftSoft.shiftSeries p a b) i) +
          halfVec (SourceShiftSoft.shiftSeries p a b none))
        ((∑ i ∈ J, kOf (SourceShiftSoft.shiftSeries p a b) i) +
          halfVec (SourceShiftSoft.shiftSeries p a b none)) = PowerSeries.X * U)

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_finset_sum (q : ℕ → ι → PowerSeries K) (T : Finset ℕ) :
    atZero (∑ i ∈ T, q i) = ∑ i ∈ T, atZero (q i) := by
  funext j
  simp only [atZero, Finset.sum_apply, map_sum]

/-- The series in `SimpleChannelRoots` (hard part) lifts `hardMass`. -/
theorem constantCoeff_hard_series (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (T : Finset ℕ) :
    PowerSeries.constantCoeff (seriesMetric G (∑ i ∈ T, kOf (SourceShiftSoft.shiftSeries p a b) i)
      (∑ i ∈ T, kOf (SourceShiftSoft.shiftSeries p a b) i)) = hardMass G p a b T := by
  rw [metric_zero, atZero_finset_sum]
  rfl

/-- The series in `SimpleChannelRoots` (mixed part) lifts `mixedMass`. -/
theorem constantCoeff_mixed_series (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (J : Finset ℕ) :
    PowerSeries.constantCoeff (seriesMetric G
      ((∑ i ∈ J, kOf (SourceShiftSoft.shiftSeries p a b) i) +
        halfVec (SourceShiftSoft.shiftSeries p a b none))
      ((∑ i ∈ J, kOf (SourceShiftSoft.shiftSeries p a b) i) +
        halfVec (SourceShiftSoft.shiftSeries p a b none))) = mixedMass G p a b J := by
  rw [metric_zero, CayleyPoleFactorization.atZero_add, atZero_finset_sum, atZero_halfVec]
  rfl

theorem hardRange_of_class {T : Finset ℕ} (hT : HardOddClass N T) : HardRange N T := by
  obtain ⟨hsub, -, h3, hle⟩ := hT
  exact ⟨hsub, by omega, by omega⟩

theorem mixedRange_of_class {J : Finset ℕ} (hJ : MixedEvenClass N J) : MixedRange N J := by
  obtain ⟨hsub, -, h2, hle⟩ := hJ
  refine ⟨hsub, Finset.card_pos.mp (by omega), fun h => ?_⟩
  have hc := congrArg Finset.card h
  rw [Nat.card_Icc] at hc
  omega

/-- **L3 (hard root).**  Separation at an on-shell hard channel `T` gives exactly the endpoint
genericity hypotheses of 223 / 228 J3. -/
theorem hardGenericExcept_of_separated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hsep : RootSeparated G p a b) (T : Finset ℕ)
    (hT : HardRange N T) (hm : hardMass G p a b T = 0) :
    HardGenericExcept (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T ∧
      MixedGenericAll (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) :=
  ⟨fun T' hsub h2 hlt hne hm' => hne (hsep.1 T T' hT ⟨hsub, h2, hlt⟩ hm hm'),
    fun J hsub hne hJ hm' => hsep.2.2 T J hT ⟨hsub, hne, hJ⟩ hm hm'⟩

/-- **L3 (mixed root).**  Separation at an on-shell mixed channel `J` gives exactly the endpoint
genericity hypotheses of 220 / 228 J2. -/
theorem generic_of_separated_mixed (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hsep : RootSeparated G p a b) (J : Finset ℕ)
    (hJ : MixedRange N J) (hm : mixedMass G p a b J = 0) :
    HardGeneric (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) ∧
      MixedGeneric (Matrix.toBilin' G)
        (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2) J := by
  refine ⟨fun T hsub h2 hlt hm' => hsep.2.2 T J ⟨hsub, h2, hlt⟩ hJ hm' hm, ?_⟩
  intro J' hsub hne hfull hJJ hJc hm'
  rcases hsep.2.1 J J' hJ ⟨hsub, hne, hfull⟩ hm hm' with h | h
  · exact hJJ h
  · exact hJc h

/-- **Exactly one channel at a separated root.**  At a root of `Dp ≠ 0` with `RootSeparated`,
either a unique odd hard channel is on shell and no mixed channel is, or an even mixed channel
with `1 ∉ J` is on shell, unique up to complement, and no hard channel is. -/
theorem separated_root_exactly_one [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 2 ≤ N)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (b : K) (hb : b ∈ Dp.roots) (hsep : RootSeparated G p a b) :
    (∃ T : Finset ℕ, HardOddClass N T ∧ hardMass G p a b T = 0 ∧
      (∀ T', HardRange N T' → hardMass G p a b T' = 0 → T' = T) ∧
      (∀ J, MixedRange N J → mixedMass G p a b J ≠ 0)) ∨
    (∃ J : Finset ℕ, MixedEvenClass N J ∧ 1 ∉ J ∧ mixedMass G p a b J = 0 ∧
      (∀ J', MixedRange N J' → mixedMass G p a b J' = 0 →
        J' = J ∨ J' = Finset.Icc 1 (N + 2 - 2) \ J) ∧
      (∀ T, HardRange N T → hardMass G p a b T ≠ 0)) := by
  rcases root_some_channel_suffix G p a Dp hN hDp hD0 b hb with ⟨T, hT, hm⟩ | ⟨J, hJ, h1, hm⟩
  · exact Or.inl ⟨T, hT, hm, fun T' hT' hm' => hsep.1 T T' (hardRange_of_class hT) hT' hm hm',
      fun J hJ => hsep.2.2 T J (hardRange_of_class hT) hJ hm⟩
  · exact Or.inr ⟨J, hJ, h1, hm, fun J' hJ' hm' => hsep.2.1 J J' (mixedRange_of_class hJ) hJ' hm hm',
      fun T hT hmT => hsep.2.2 T J hT (mixedRange_of_class hJ) hmT hm⟩

end

/-! ### F. The three hard classes and the physical channel set `chan` -/

section

/-- A hard channel is **cyclic** (physical) if it is the label set of a cyclic positional interval
of the standard hard word `(1, …, N)` of source-block length (`SourceDenominator.civs N`). -/
def CyclicClass (N : ℕ) (T : Finset ℕ) : Prop :=
  ∃ c ∈ SourceDenominator.civs N,
    T = (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset

/-- A hard channel is **soft** if it consists of all hard labels but one (`|T| = n − 3`).  The
condition `T ⊆ {1,…,N}` is part of the class: without it a junk set of labels `> N` (all of whose
momenta vanish) would be "on shell" at every `b`. -/
def SoftClass (N : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc 1 (N + 2 - 2) ∧ T.card = N + 2 - 3

/-- A hard channel is **spurious** if it is an odd hard channel of `root_some_channel` that is
neither cyclic nor soft (node D2). -/
def SpuriousClass (N : ℕ) (T : Finset ℕ) : Prop :=
  HardOddClass N T ∧ ¬ CyclicClass N T ∧ ¬ SoftClass N T

theorem stdWord_eq (N : ℕ) : DiskSource.stdWord (N + 2) = (List.range N).map (· + 1) := by
  simp [DiskSource.stdWord]

theorem stdWord_nodup (N : ℕ) : (DiskSource.stdWord (N + 2)).Nodup := by
  rw [stdWord_eq]
  exact List.nodup_range.map fun x y h => by simpa using h

theorem mem_stdWord {N i : ℕ} : i ∈ DiskSource.stdWord (N + 2) ↔ 1 ≤ i ∧ i ≤ N := by
  rw [stdWord_eq, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [List.mem_range] at hx
    omega
  · intro h
    exact ⟨i - 1, List.mem_range.mpr (by omega), by omega⟩

theorem cseg_std_nodup (N : ℕ) (c : ℕ × ℕ) :
    (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).Nodup := by
  unfold SourceDenominator.cseg
  exact (List.nodup_rotate.mpr (stdWord_nodup N)).sublist (List.take_sublist _ _)

theorem cseg_std_length (N : ℕ) (c : ℕ × ℕ) (hc : c.2 ≤ N) :
    (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).length = c.2 := by
  unfold SourceDenominator.cseg
  rw [List.length_take, List.length_rotate, stdWord_eq, List.length_map, List.length_range]
  omega

theorem cseg_std_subset (N : ℕ) (c : ℕ × ℕ) :
    (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset ⊆
      Finset.Icc 1 (N + 2 - 2) := by
  intro i hi
  have h := mem_stdWord.mp (SourceDenominator.mem_of_mem_cseg (List.mem_toFinset.mp hi))
  rw [Finset.mem_Icc]
  omega

/-- A cyclic channel is an odd hard channel of size at most `N − 3`. -/
theorem cyclicClass_props {N : ℕ} {T : Finset ℕ} (hT : CyclicClass N T) :
    HardOddClass N T ∧ T.card + 3 ≤ N := by
  obtain ⟨c, hc, rfl⟩ := hT
  obtain ⟨-, h2, h3, h4⟩ := SourceDenominator.mem_civs.mp hc
  have hcard : (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset.card = c.2 := by
    rw [List.toFinset_card_of_nodup (cseg_std_nodup N c), cseg_std_length N c (by omega)]
  refine ⟨⟨cseg_std_subset N c, ?_, ?_, ?_⟩, ?_⟩
  · rw [hcard]
    exact Nat.odd_iff.mpr h2
  · rw [hcard]
    exact h3
  · rw [hcard]
    omega
  · rw [hcard]
    exact h4

theorem soft_not_cyclic {N : ℕ} {T : Finset ℕ} (hT : SoftClass N T) : ¬ CyclicClass N T := by
  intro hc
  have h := (cyclicClass_props hc).2
  have h' := hT.2
  omega

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- The 028 hard word is the 029 image of the standard word. -/
theorem hardWord_map_eq (f : Option (Fin N) → ι → PowerSeries K) :
    (hardWord N).map f = (DiskSource.stdWord (N + 2)).map (kOf f) := by
  rw [stdWord_eq, List.map_map, ← range_map_kOf]
  rfl

/-- The value at `b` of the 031 cyclic interval factor `cq` is the `hardMass` of its label set. -/
theorem cq_eval_hardMass (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (c : ℕ × ℕ) :
    (SourceShiftResidue.cq G p a (hardWord N) c).eval b =
      hardMass G p a b (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset := by
  rw [SourceShiftResidue.cq_eval_eq]
  have hw : SourceShiftResidue.wS p a (hardWord N) b =
      (DiskSource.stdWord (N + 2)).map (kOf (SourceShiftSoft.shiftSeries p a b)) :=
    hardWord_map_eq _
  rw [hw, SourceHomogeneous.cseg_map, List.map_map]
  unfold hardMass
  rw [← List.sum_toFinset _ (cseg_std_nodup N c)]
  rfl

/-- The channel polynomial at `b` is the product of the cyclic channel masses. -/
theorem cpoly_eval (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (cpoly : K[X])
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))) (b : K) :
    cpoly.eval b = ∏ c ∈ SourceDenominator.civs N,
      hardMass G p a b (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).toFinset := by
  rw [SourceShiftResidue.cpoly_eq_prod G p a (hardWord N) cpoly hcp, Polynomial.eval_prod,
    length_hardWord]
  exact Finset.prod_congr rfl fun c _ => cq_eval_hardMass G p a b c

omit [Fintype ι] [DecidableEq ι] in
theorem eval_cpoly_eq_zero_iff (cpoly : K[X]) (c : K) (chan : Finset K) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b)) (b : K) :
    cpoly.eval b = 0 ↔ b ∈ chan := by
  rw [hsplit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_eq_zero,
    Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro (h | ⟨b', hb', h⟩)
    · exact absurd h hc0
    · rw [h]
      exact hb'
  · intro hb
    exact Or.inr ⟨b, hb, rfl⟩

/-- **The physical channel set (replaces `hchan`).**  From the 031 channel-polynomial data alone,
`b ∈ chan` iff some cyclic channel is on shell at `b`. -/
theorem mem_chan_iff (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (cpoly : K[X]) (c : K) (chan : Finset K)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (b : K) :
    b ∈ chan ↔ ∃ T : Finset ℕ, CyclicClass N T ∧ hardMass G p a b T = 0 := by
  rw [← eval_cpoly_eq_zero_iff cpoly c chan hc0 hsplit b, cpoly_eval G p a cpoly hcp b,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨_, ⟨q, hq, rfl⟩, h⟩
  · rintro ⟨T, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, h⟩

/-- Regularity at `b` implies the `hsimple` shape at `b`. -/
theorem simple_of_regular (f : RatFunc K) (b : K) (A : PowerSeries K)
    (h : SourceShiftSoft.εr b f = inclusion A) :
    ∃ A' : PowerSeries K, SourceShiftSoft.εr b
      (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A' :=
  ⟨A * PowerSeries.X, by
    rw [map_mul, h, SourceShiftSoft.εr_algebraMap, coe_X_sub_C_comp, map_mul]⟩

end

/-! ### G. L4 — `hrep` from separation, simple cuts and the two named regularity inputs -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **Mixed root.**  At a separated root where an even mixed channel `J` (`1 ∉ J`) is on shell
with a simple cut, the actual shifted disk source is regular (228 J2 through L3). -/
theorem mixed_root_regular (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hsep : RootSeparated G p a b) (hsimp : SimpleChannelRoots G p a b)
    (J : Finset ℕ) (hJ : MixedEvenClass N J) (hJ1 : 1 ∉ J) (hm : mixedMass G p a b J = 0) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A := by
  obtain ⟨U, hU, hcut⟩ := hsimp.2 J hJ hm
  obtain ⟨hhard, hmixed⟩ := generic_of_separated_mixed G p a b hsep J (mixedRange_of_class hJ) hm
  obtain ⟨hsub, hev, h2, hle⟩ := hJ
  obtain ⟨I, hIfin, hInd⟩ : ∃ I : List ℕ, I.toFinset = J ∧ I.Nodup :=
    ⟨J.toList, Finset.toList_toFinset J, Finset.nodup_toList J⟩
  have hIlen : I.length = J.card := by
    rw [← hIfin, List.toFinset_card_of_nodup hInd]
  have hsubp : I.Subperm (hardLabels (N + 2)) := hInd.subperm fun i hi => by
    have hiJ : i ∈ J := by
      rw [← hIfin]
      exact List.mem_toFinset.mpr hi
    have hiI := Finset.mem_Icc.mp (hsub hiJ)
    have hi1 : i ≠ 1 := fun h => hJ1 (by rw [← h]; exact hiJ)
    rw [mem_hardLabels_two (by omega)]
    omega
  refine ShiftRootRegularity228.hreg_half_parent_of_generic_core G p a b (hNe.add even_two)
    (by omega) hG hnull hshift I (by omega) hsubp ?_ hhard ?_ U hU ?_
  · rw [hIlen]
    obtain ⟨m, hm'⟩ := hev
    omega
  · rw [hIfin]
    exact hmixed
  · rw [List.sum_append, List.sum_singleton, ← List.sum_toFinset _ hInd, hIfin]
    exact hcut

/-- **Cyclic hard root.**  At a separated root where a cyclic channel `T` is on shell with a simple
cut, `(z − b) · diskAz` is regular at `b` (228 J3 through L3). -/
theorem cyclic_root_simple (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hsep : RootSeparated G p a b) (hsimp : SimpleChannelRoots G p a b)
    (T : Finset ℕ) (hcyc : CyclicClass N T) (hm : hardMass G p a b T = 0) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A := by
  obtain ⟨hT, hcard⟩ := cyclicClass_props hcyc
  obtain ⟨U, hU, hcut⟩ := hsimp.1 T hT hm
  obtain ⟨hhard, hmixed⟩ :=
    hardGenericExcept_of_separated G p a b hsep T (hardRange_of_class hT) hm
  obtain ⟨hsub, hodd, h3, hle⟩ := hT
  obtain ⟨L, hLfin, hLnd⟩ : ∃ L : List ℕ, L.toFinset = T ∧ L.Nodup :=
    ⟨T.toList, Finset.toList_toFinset T, Finset.nodup_toList T⟩
  have hLlen : L.length = T.card := by
    rw [← hLfin, List.toFinset_card_of_nodup hLnd]
  refine ShiftRootRegularity228.hsimple_hard_of_generic_core G p a b (hNe.add even_two)
    (by omega) hG hnull hshift L hLnd ?_ ?_ ?_ ?_ ?_ hmixed U hU ?_
  · intro i hi
    have hiT : i ∈ T := by
      rw [← hLfin]
      exact List.mem_toFinset.mpr hi
    exact Finset.mem_Icc.mp (hsub hiT)
  · rw [hLlen]
    exact hodd
  · omega
  · omega
  · rw [hLfin]
    exact hhard
  · rw [← List.sum_toFinset _ hLnd, hLfin]
    exact hcut

/-- **L4 (meaningful form).**  The exact `hrep` shape of `DiskShiftInputs` for the actual shifted
disk source from the 221 polynomial data and four named inputs:

* `hsep` — root separation, required **only at roots with no soft channel on shell**;
* `hsimp` (node I) — simple channel roots at separated roots;
* `hD2` (node D2) — regularity at separated roots where a spurious hard channel is on shell;
* `hsoft` — regularity at roots where a soft channel is on shell (pion and singlet points,
  `soft_root_is_pion`).

The physical-channel identification is derived (`mem_chan_iff`), not assumed.  **Not `hrep`**:
none of the four inputs is proved anywhere in this development. -/
theorem hrep_of_separated_offSoft (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, SoftClass N T → hardMass G p a b T ≠ 0) →
      RootSeparated G p a b)
    (hsimp : ∀ b ∈ Dp.roots, RootSeparated G p a b → SimpleChannelRoots G p a b)
    (hD2 : ∀ b ∈ Dp.roots, RootSeparated G p a b → ∀ T : Finset ℕ, SpuriousClass N T →
      hardMass G p a b T = 0 → ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A)
    (hsoft : ∀ b ∈ Dp.roots, ∀ T : Finset ℕ, SoftClass N T → hardMass G p a b T = 0 →
      ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)) := by
  have key : ∀ b ∈ Dp.roots, (∃ A : PowerSeries K,
      SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A) ∨
      (b ∈ chan ∧ ∃ A : PowerSeries K, SourceShiftSoft.εr b
        (diskAz DiskActualPeriodFamily.family G p a *
          algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A) := by
    intro b hb
    by_cases hs : ∃ T : Finset ℕ, SoftClass N T ∧ hardMass G p a b T = 0
    · obtain ⟨T, hT, hm⟩ := hs
      exact Or.inl (hsoft b hb T hT hm)
    · have hsepb : RootSeparated G p a b := hsep b hb fun T hT hm => hs ⟨T, hT, hm⟩
      have hsimpb := hsimp b hb hsepb
      rcases root_some_channel_suffix G p a Dp (by omega) hDp hD0 b hb with
        ⟨T, hT, hm⟩ | ⟨J, hJ, hJ1, hm⟩
      · by_cases hcyc : CyclicClass N T
        · exact Or.inr ⟨(mem_chan_iff G p a cpoly c chan hcp hc0 hsplit b).mpr ⟨T, hcyc, hm⟩,
            cyclic_root_simple G p a b hN hNe hG hnull hshift hsepb hsimpb T hcyc hm⟩
        · by_cases hsT : SoftClass N T
          · exact absurd ⟨T, hsT, hm⟩ hs
          · exact Or.inl (hD2 b hb hsepb T ⟨hT, hcyc, hsT⟩ hm)
      · exact Or.inl (mixed_root_regular G p a b hN hNe hG hnull hshift hsepb hsimpb J hJ hJ1 hm)
  refine ReducedDenominatorBridge221.hrep_of_root_regularity G p a Dp cpoly c chan hDp hD0 hDs
    hcp hc0 hsplit ?_ ?_
  · intro b hb hbc
    rcases key b hb with h | ⟨h, -⟩
    · exact h
    · exact absurd h hbc
  · intro b hb _
    rcases key b hb with ⟨A, h⟩ | ⟨-, h⟩
    · exact simple_of_regular _ b A h
    · exact h

/-- **L4 (packet form).**  As requested by the packet: separation and simple channel roots at
*every* root.  **Vacuous on the genuine domain**: `hsep` fails at every pion root
(`not_forall_rootSeparated`, `not_forall_rootSeparated_witness`); use
`hrep_of_separated_offSoft`. -/
theorem hrep_of_separated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K) (chan : Finset K)
    (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly = SourceDenominator.cden (CayleyDegree.metric G)
      ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0) (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hsep : ∀ b ∈ Dp.roots, RootSeparated G p a b)
    (hsimp : ∀ b ∈ Dp.roots, SimpleChannelRoots G p a b)
    (hD2 : ∀ b ∈ Dp.roots, ∀ T : Finset ℕ, SpuriousClass N T → hardMass G p a b T = 0 →
      ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A)
    (hsoft : ∀ b ∈ Dp.roots, ∀ T : Finset ℕ, SoftClass N T → hardMass G p a b T = 0 →
      ∃ A : PowerSeries K,
        SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a) = inclusion A) :
    ∃ numDisk : K[X], algebraMap K[X] (RatFunc K) numDisk =
      diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)) :=
  hrep_of_separated_offSoft G p a Dp cpoly c chan hN hNe hG hnull hshift hDp hD0 hDs hcp hc0
    hsplit (fun b hb _ => hsep b hb) (fun b hb _ => hsimp b hb) (fun b hb _ => hD2 b hb) hsoft

end

/-! ### H. Soft channels, pion and singlet points, and the obstruction to separation everywhere -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- At `b` with `b · a (some x) = 1` the endpoint momentum of label `x + 1` vanishes. -/
theorem shift_k_pion (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (x : Fin N)
    (hx : b * a (some x) = 1) :
    atZero (kOf (SourceShiftSoft.shiftSeries p a b) ((x : ℕ) + 1)) = 0 := by
  rw [ShiftRootRegularity228.atZero_kOf_shift_apply, DiskFirstDifference.kOf_some]
  simp only [hx, sub_self, zero_smul]

omit [CharZero K] in
/-- A pair channel through a vanished leg is on shell. -/
theorem pair_mass_zero (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (l y : ℕ)
    (hl : atZero (kOf (SourceShiftSoft.shiftSeries p a b) l) = 0) (hy : l ≠ y) :
    hardMass G p a b {l, y} = 0 := by
  unfold hardMass
  rw [Finset.sum_pair hy, hl, zero_add]
  exact ShiftRootRegularity228.shift_null_all G p a hnull b y

omit [CharZero K] in
/-- **Separation fails at every pion point** (`N ≥ 3`): two distinct pair channels through the
vanished leg are on shell. -/
theorem not_separated_of_pion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hN : 3 ≤ N) (x : Fin N) (hx : b * a (some x) = 1) : ¬ RootSeparated G p a b := by
  intro hsep
  have hk := shift_k_pion p a b x hx
  have hxN : (x : ℕ) < N := x.isLt
  obtain ⟨y, y', hy1, hyN, hy'1, hy'N, hyl, hy'l, hyy'⟩ : ∃ y y' : ℕ, 1 ≤ y ∧ y ≤ N ∧ 1 ≤ y' ∧
      y' ≤ N ∧ y ≠ (x : ℕ) + 1 ∧ y' ≠ (x : ℕ) + 1 ∧ y ≠ y' := by
    by_cases h1 : (x : ℕ) = 0
    · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : (x : ℕ) = 1
      · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hr : ∀ z : ℕ, 1 ≤ z → z ≤ N → z ≠ (x : ℕ) + 1 → HardRange N {(x : ℕ) + 1, z} := by
    intro z hz1 hzN hzl
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.card_pair (Ne.symm hzl)]
    · rw [Finset.card_pair (Ne.symm hzl)]
      omega
  have h := hsep.1 _ _ (hr y hy1 hyN hyl) (hr y' hy'1 hy'N hy'l)
    (pair_mass_zero G p a b hnull _ y hk (Ne.symm hyl))
    (pair_mass_zero G p a b hnull _ y' hk (Ne.symm hy'l))
  have hmem : y' ∈ ({(x : ℕ) + 1, y'} : Finset ℕ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self y')
  rw [h, Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- A soft channel `{1,…,N} \ {ℓ}` has endpoint total `-(P_b + k_b ℓ)`. -/
theorem soft_sum (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) (l : ℕ) (hl1 : 1 ≤ l) (hlN : l ≤ N) :
    ∑ i ∈ Finset.Icc 1 (N + 2 - 2) \ {l}, atZero (kOf (SourceShiftSoft.shiftSeries p a b) i) =
      -(atZero (SourceShiftSoft.shiftSeries p a b none) +
        atZero (kOf (SourceShiftSoft.shiftSeries p a b) l)) := by
  have hsub : ({l} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  rw [shift_sum_compl p a hshift b {l} hsub, Finset.sum_singleton]

omit [CharZero K] in
/-- **Separation fails at the singlet point** (`N ≥ 3`): with `P_b = 0` every soft channel is on
shell. -/
theorem not_separated_of_singlet (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (hN : 3 ≤ N) (hx : b * a none = 1) :
    ¬ RootSeparated G p a b := by
  intro hsep
  have hP : atZero (SourceShiftSoft.shiftSeries p a b none) = 0 := by
    rw [ShiftRootRegularity228.atZero_shift, hx, sub_self, zero_smul]
  have hsoft : ∀ l : ℕ, 1 ≤ l → l ≤ N → hardMass G p a b (Finset.Icc 1 (N + 2 - 2) \ {l}) = 0 := by
    intro l hl1 hlN
    unfold hardMass
    rw [soft_sum p a hshift b l hl1 hlN, hP, zero_add, bilin_neg_neg]
    exact ShiftRootRegularity228.shift_null_all G p a hnull b l
  have hr : ∀ l : ℕ, 1 ≤ l → l ≤ N → HardRange N (Finset.Icc 1 (N + 2 - 2) \ {l}) := by
    intro l hl1 hlN
    have hsub : ({l} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
      intro i hi
      rw [Finset.mem_singleton] at hi
      rw [Finset.mem_Icc]
      omega
    have hcard := card_Icc_sdiff (n := N + 2) hsub
    rw [Finset.card_singleton] at hcard
    refine ⟨Finset.sdiff_subset, ?_, ?_⟩
    · rw [hcard]
      omega
    · rw [hcard]
      omega
  have h := hsep.1 _ _ (hr 1 le_rfl (by omega)) (hr 2 (by omega) (by omega))
    (hsoft 1 le_rfl (by omega)) (hsoft 2 (by omega) (by omega))
  have hmem : (2 : ℕ) ∈ Finset.Icc 1 (N + 2 - 2) \ {1} := by
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [← h, Finset.mem_sdiff, Finset.mem_singleton] at hmem
  exact hmem.2 rfl

omit [CharZero K] in
/-- **The soft mass on the shift.**
`hardMass ({1,…,N} \ {x+1}) = 2 (1 − b a_∅)(1 − b a_x) B₀(p ∅, p x)`. -/
theorem soft_mass_eq (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (b : K) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (x : Fin N) :
    hardMass G p a b (Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1}) =
      2 * ((1 - b * a none) * (1 - b * a (some x)) *
        Matrix.toBilin' G (p none) (p (some x))) := by
  have hxN : (x : ℕ) < N := x.isLt
  unfold hardMass
  rw [soft_sum p a hshift b ((x : ℕ) + 1) (by omega) (by omega), bilin_neg_neg,
    ShiftRootRegularity228.atZero_shift, ShiftRootRegularity228.atZero_kOf_shift_apply,
    DiskFirstDifference.kOf_some]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hnull,
    mul_zero, add_zero, zero_add]
  rw [hG (p (some x)) (p none)]
  ring

/-- A soft channel is `{1,…,N} \ {x + 1}` for a unique hard index `x`. -/
theorem soft_eq_sdiff (hN : 1 ≤ N) {T : Finset ℕ} (hT : SoftClass N T) :
    ∃ x : Fin N, T = Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1} := by
  obtain ⟨hsub, hcard⟩ := hT
  have hc : (Finset.Icc 1 (N + 2 - 2) \ T).card = 1 := by
    rw [card_Icc_sdiff (n := N + 2) hsub, hcard]
    omega
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc
  have hlmem : l ∈ Finset.Icc 1 (N + 2 - 2) \ T := by
    rw [hl]
    exact Finset.mem_singleton_self l
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlmem).1
  have hlt : l - 1 < N := by omega
  refine ⟨⟨l - 1, hlt⟩, ?_⟩
  have hx1 : ((⟨l - 1, hlt⟩ : Fin N) : ℕ) + 1 = l := by
    show l - 1 + 1 = l
    omega
  rw [hx1, ← hl, Finset.sdiff_sdiff_eq_self hsub]

/-- **`soft_root_is_pion` (literal form).**  A soft channel `{1,…,N} \ {x+1}` is on shell at `b`
iff `b` is the pion point of `x`, or the singlet point, or the pairing `B₀(p ∅, p x)` vanishes. -/
theorem soft_root_is_pion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 1 ≤ N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (T : Finset ℕ) (hT : SoftClass N T)
    (hm : hardMass G p a b T = 0) :
    ∃ x : Fin N, T = Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1} ∧
      (b * a (some x) = 1 ∨ b * a none = 1 ∨ Matrix.toBilin' G (p none) (p (some x)) = 0) := by
  obtain ⟨x, rfl⟩ := soft_eq_sdiff hN hT
  refine ⟨x, rfl, ?_⟩
  rw [soft_mass_eq G p a b hG hnull hshift x] at hm
  rcases mul_eq_zero.mp hm with h | h
  · exact absurd h two_ne_zero
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h).symm)
      · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (Or.inr h)

/-- **Soft channels on shell, exactly.**  The soft channel `{1,…,N} \ {x+1}` is on shell at `b` iff
`b` is the pion point of `x`, or the singlet point, or `B₀(p ∅, p x) = 0` (excluded by `Dp ≠ 0`,
`pairing_ne_zero_of_D0`). -/
theorem soft_onShell_iff (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (x : Fin N) :
    hardMass G p a b (Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1}) = 0 ↔
      (b * a (some x) = 1 ∨ b * a none = 1 ∨ Matrix.toBilin' G (p none) (p (some x)) = 0) := by
  rw [soft_mass_eq G p a b hG hnull hshift x]
  constructor
  · intro hm
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd h two_ne_zero
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inr (Or.inl (sub_eq_zero.mp h).symm)
        · exact Or.inl (sub_eq_zero.mp h).symm
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · rw [h, sub_self]
      ring
    · rw [h, sub_self]
      ring
    · rw [h]
      ring

/-- With `Dp ≠ 0` the pairings `B₀(p ∅, p x)` are nonzero (otherwise the soft channel of `x + 1`,
a factor of `Dp`, would vanish identically). -/
theorem pairing_ne_zero_of_D0 (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (x : Fin N) : Matrix.toBilin' G (p none) (p (some x)) ≠ 0 := by
  intro h0
  apply hD0
  apply Polynomial.funext
  intro b
  rw [Polynomial.eval_zero]
  have hxN : (x : ℕ) < N := x.isLt
  have hsub : ({(x : ℕ) + 1} : Finset ℕ) ⊆ Finset.Icc 1 (N + 2 - 2) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  have hcard := card_Icc_sdiff (n := N + 2) hsub
  rw [Finset.card_singleton] at hcard
  refine eval_eq_zero_of_hard G p a b Dp (by omega) hDp (Finset.Icc 1 (N + 2 - 2) \ {(x : ℕ) + 1})
    ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩ ?_
  · rw [hcard]
    obtain ⟨m, hm⟩ := hNe
    exact ⟨m - 1, by omega⟩
  · rw [hcard]
    omega
  · rw [hcard]
    omega
  · rw [soft_mass_eq G p a b hG hnull hshift x, h0]
    ring

/-- **Under separation no soft channel is on shell** (given nondegenerate pairings `B₀(p ∅, p x)`,
e.g. from `pairing_ne_zero_of_D0`). -/
theorem soft_offShell_of_separated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hN : 4 ≤ N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (hsep : RootSeparated G p a b)
    (hB : ∀ x : Fin N, Matrix.toBilin' G (p none) (p (some x)) ≠ 0) (T : Finset ℕ)
    (hT : SoftClass N T) : hardMass G p a b T ≠ 0 := by
  intro hm
  obtain ⟨x, -, h⟩ := soft_root_is_pion G p a b (by omega) hG hnull hshift T hT hm
  rcases h with h | h | h
  · exact not_separated_of_pion G p a b hnull (by omega) x h hsep
  · exact not_separated_of_singlet G p a b hnull hshift (by omega) h hsep
  · exact hB x h

/-- Under the packet-form `hsep` (separation at every root) the premise of `hsoft` never holds:
`hsoft` is redundant there (and `hsep` itself is false on the genuine domain, see below). -/
theorem soft_offShell_of_forall_separated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hsep : ∀ b ∈ Dp.roots, RootSeparated G p a b) :
    ∀ b ∈ Dp.roots, ∀ T : Finset ℕ, SoftClass N T → hardMass G p a b T ≠ 0 :=
  fun b hb T hT => soft_offShell_of_separated G p a b hN hG hnull hshift (hsep b hb)
    (pairing_ne_zero_of_D0 G p a Dp hN hNe hG hnull hshift hDp hD0) T hT

/-- **Obstruction.**  If some hard shift coefficient is nonzero and `Dp ≠ 0` (`N ≥ 4` even),
separation fails at some root of `Dp` (the pion root of 228 J5e). -/
theorem not_forall_rootSeparated (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (x : Fin N) (hx : a (some x) ≠ 0) :
    ¬ ∀ b ∈ Dp.roots, RootSeparated G p a b := fun h =>
  not_separated_of_pion G p a _ hnull (by omega) x (inv_mul_cancel₀ hx)
    (h _ (ShiftRootRegularity228.pion_mem_roots G p a Dp hN hNe hnull hshift hDp hD0 x hx))

/-- **Obstruction (031 witness form).**  For every 031 `ShiftWitness` and every representative
`Dp ≠ 0` of its presentation denominator (`N ≥ 4` even), the packet-form `hsep` of
`hrep_of_separated` is false: that theorem is vacuous on the genuine domain. -/
theorem not_forall_rootSeparated_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (Dp : K[X]) (hN : 4 ≤ N) (hNe : Even N)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0) :
    ¬ ∀ b ∈ Dp.roots, RootSeparated G p s.a b :=
  not_forall_rootSeparated G p s.a Dp hN hNe hnull s.hshift hDp hD0 ⟨0, by omega⟩
    (s.ha0 (some ⟨0, by omega⟩))

end


end

end YMEYM.ShiftRootClassification230
