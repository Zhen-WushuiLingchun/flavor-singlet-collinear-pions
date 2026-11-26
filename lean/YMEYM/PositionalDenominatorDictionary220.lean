import YMEYM.HalfParentSourceRegular204
import YMEYM.HalfParentComplement207
import YMEYM.CayleyCurrentCut

/-!
# 220 — the actual positional denominator dictionary for 204

Two uniform endpoint genericity conditions — every hard channel off-shell (`HardGeneric`) and every
mixed half-parent channel other than the four unavoidable ones off-shell (`MixedGeneric`) — imply
the three positional denominator hypotheses `hpos`, `hother`, `hright` of
`HalfParentSourceRegular204.actual_source_half_parent_regular`, exactly as 204 states them.
The corollary `actual_source_half_parent_regular_of_generic` is 204 on this generic domain.

Everything is combinatorics of label words plus the bilinear mass dictionary; no paper statement
is proved here and Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.PositionalDenominatorDictionary220

noncomputable section

open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open ActualSourceCutSpecialization203 PhysicalMassDictionary160
open ActualCutVectorSource202 CayleyPoleFactorization CayleyMarkedCut CayleyCurrentCut

/-! ### A. The two uniform genericity conditions and their list forms -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Every hard channel of the endpoint configuration is off-shell: subsets of the hard labels
`{1,…,n−2}` with at least two and fewer than `n−2` elements. -/
def HardGeneric (B : LinearMap.BilinForm K V) (k : ℕ → V) (n : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (n - 2) → 2 ≤ T.card → T.card < n - 2 →
    B (∑ i ∈ T, k i) (∑ i ∈ T, k i) ≠ 0

/-- Every mixed half-parent channel except the four unavoidable ones is off-shell. -/
def MixedGeneric (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (I : Finset ℕ) : Prop :=
  ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - 2) → J.Nonempty → J ≠ Finset.Icc 1 (n - 2) →
    J ≠ I → J ≠ Finset.Icc 1 (n - 2) \ I →
    B ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ≠ 0

theorem bilin_neg_neg (B : LinearMap.BilinForm K V) (v : V) : B (-v) (-v) = B v v := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem sum_map_eq_finset (k : ℕ → V) {L : List ℕ} (hL : L.Nodup) :
    (L.map k).sum = ∑ i ∈ L.toFinset, k i :=
  (List.sum_toFinset k hL).symm

theorem toFinset_subset_Icc {n : ℕ} {L : List ℕ} (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) :
    L.toFinset ⊆ Finset.Icc 1 (n - 2) := by
  intro i hi
  exact Finset.mem_Icc.mpr (hb i (List.mem_toFinset.mp hi))

theorem card_Icc_sdiff {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 (n - 2)) :
    (Finset.Icc 1 (n - 2) \ s).card = n - 2 - s.card := by
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [Nat.card_Icc] at h
  omega

/-- The list form of `HardGeneric`. -/
theorem hard_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (n : ℕ)
    (hhard : HardGeneric B k n) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (h2 : 2 ≤ L.length) (hlt : L.length < n - 2) :
    B (L.map k).sum (L.map k).sum ≠ 0 := by
  rw [sum_map_eq_finset k hL]
  apply hhard _ (toFinset_subset_Icc hb)
  · rw [List.toFinset_card_of_nodup hL]; exact h2
  · rw [List.toFinset_card_of_nodup hL]; exact hlt

/-- The list form of `MixedGeneric`. -/
theorem mixed_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (I : Finset ℕ) (hmixed : MixedGeneric B k P n I) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (hne : L ≠ []) (hlt : L.length < n - 2)
    (hI : L.toFinset ≠ I) (hc : L.toFinset ≠ Finset.Icc 1 (n - 2) \ I) :
    B ((L.map k).sum + (1 / 2 : K) • P) ((L.map k).sum + (1 / 2 : K) • P) ≠ 0 := by
  rw [sum_map_eq_finset k hL]
  apply hmixed _ (toFinset_subset_Icc hb)
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · intro h
    have hc' := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hL, Nat.card_Icc] at hc'
    omega
  · exact hI
  · exact hc

end

/-! ### B. Labels, columns and the marked block -/

section

theorem mem_one_hardLabels {n : ℕ} (hn : 4 ≤ n) {i : ℕ} :
    i ∈ 1 :: hardLabels n ↔ 1 ≤ i ∧ i ≤ n - 2 := by
  simp only [List.mem_cons, hardLabels, List.mem_range'_1]
  omega

theorem nodup_one_hardLabels (n : ℕ) : (1 :: hardLabels n).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_range'⟩
  simp [hardLabels, List.mem_range'_1]

theorem toFinset_one_hardLabels {n : ℕ} (hn : 4 ≤ n) :
    (1 :: hardLabels n).toFinset = Finset.Icc 1 (n - 2) := by
  ext i
  rw [List.mem_toFinset, mem_one_hardLabels hn, Finset.mem_Icc]

theorem length_hardLabels (n : ℕ) : (hardLabels n).length = n - 3 := List.length_range'

theorem column_nodup {n : ℕ} {beta : List ℕ} (hb : beta.Perm (hardLabels n)) :
    (1 :: beta).Nodup :=
  ((hb.cons 1).nodup_iff).mpr (nodup_one_hardLabels n)

theorem column_bounds {n : ℕ} (hn : 4 ≤ n) {beta : List ℕ} (hb : beta.Perm (hardLabels n)) :
    ∀ i ∈ 1 :: beta, 1 ≤ i ∧ i ≤ n - 2 := by
  intro i hi
  exact (mem_one_hardLabels hn).mp ((hb.cons 1).subset hi)

theorem one_not_mem_column {n : ℕ} {beta : List ℕ} (hb : beta.Perm (hardLabels n)) :
    1 ∉ beta :=
  (List.nodup_cons.mp (column_nodup hb)).1

theorem marked_nodup {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) : I.Nodup := by
  obtain ⟨l, hl, hls⟩ := hsub
  exact hl.nodup_iff.mp (hls.nodup List.nodup_range')

theorem marked_bounds {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    ∀ i ∈ I, 2 ≤ i ∧ i ≤ n - 2 := by
  intro i hi
  have h := List.mem_range'_1.mp (hsub.subset hi)
  omega

theorem one_not_mem_marked {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    1 ∉ I := by
  intro h
  have := marked_bounds hsub 1 h
  omega

theorem marked_length_le {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    I.length ≤ n - 3 := by
  have h := hsub.length_le
  rw [length_hardLabels] at h
  exact h

theorem marked_toFinset_subset {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    I.toFinset ⊆ Finset.Icc 1 (n - 2) := by
  apply toFinset_subset_Icc
  intro i hi
  have := marked_bounds hsub i hi
  omega

theorem marked_card {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    I.toFinset.card = I.length :=
  List.toFinset_card_of_nodup (marked_nodup hsub)

theorem compl_card {n : ℕ} {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    (Finset.Icc 1 (n - 2) \ I.toFinset).card = n - 2 - I.length := by
  rw [card_Icc_sdiff (marked_toFinset_subset hsub), marked_card hsub]

theorem one_mem_compl {n : ℕ} (hn : 4 ≤ n) {I : List ℕ} (hsub : I.Subperm (hardLabels n)) :
    1 ∈ Finset.Icc 1 (n - 2) \ I.toFinset := by
  rw [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset]
  exact ⟨⟨le_refl 1, by omega⟩, one_not_mem_marked hsub⟩

theorem not_mem_compl_of_mem_marked {n : ℕ} {I : List ℕ} {x : ℕ} (hx : x ∈ I) :
    x ∉ Finset.Icc 1 (n - 2) \ I.toFinset := by
  rw [Finset.mem_sdiff, List.mem_toFinset]
  exact fun h => h.2 hx

theorem toFinset_ne_of_mem {L : List ℕ} {s : Finset ℕ} {x : ℕ} (hx : x ∈ L) (hs : x ∉ s) :
    L.toFinset ≠ s := by
  intro h
  apply hs
  rw [← h]
  exact List.mem_toFinset.mpr hx

theorem toFinset_ne_of_not_mem {L : List ℕ} {s : Finset ℕ} {x : ℕ} (hx : x ∉ L) (hs : x ∈ s) :
    L.toFinset ≠ s := by
  intro h
  apply hx
  rw [← h] at hs
  exact List.mem_toFinset.mp hs

theorem toFinset_ne_of_card {L : List ℕ} {s : Finset ℕ} (hL : L.Nodup)
    (hc : L.length ≠ s.card) : L.toFinset ≠ s := by
  intro h
  apply hc
  rw [← h, List.toFinset_card_of_nodup hL]

end

/-! ### C. Interval helpers -/

section

variable {α β : Type*}

/-- An infix of `l ++ [x]` is an infix of `l`, or a suffix of `l` followed by `x`. -/
theorem infix_append_singleton {T l : List α} {x : α} (h : T <:+: l ++ [x]) (hT : T ≠ []) :
    T <:+: l ∨ ∃ S, S <:+ l ∧ T = S ++ [x] := by
  obtain ⟨s, t, hst⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
  · right
    rcases List.eq_nil_or_concat T with rfl | ⟨T', z, rfl⟩
    · exact absurd rfl hT
    · rw [List.concat_eq_append, List.append_nil, ← List.append_assoc] at hst
      obtain ⟨h1, h2⟩ := List.append_inj' hst rfl
      rw [List.singleton_inj] at h2
      exact ⟨T', ⟨s, h1⟩, by rw [List.concat_eq_append, h2]⟩
  · left
    rw [List.concat_eq_append, ← List.append_assoc] at hst
    obtain ⟨h1, -⟩ := List.append_inj' hst rfl
    exact ⟨s, t', h1⟩

theorem head_mem_of_prefix_cons {E l : List α} {a : α} (h : E <+: a :: l) (hE : E ≠ []) :
    a ∈ E := by
  rcases List.prefix_cons_iff.mp h with h0 | ⟨t, rfl, -⟩
  · exact absurd h0 hE
  · exact List.mem_cons_self

theorem occurs_map (g : α → β) {w b : List α} {j : ℕ} (h : occurs w j b) :
    occurs (w.map g) j (b.map g) := by
  unfold occurs at h ⊢
  rw [List.length_map, ← List.map_drop, ← List.map_take, ← h]

theorem exists_label_of_occurs_map (f : α → β) (w : List α) {j : ℕ} {c : List β}
    (h : occurs (w.map f) j c) : ∃ T, occurs w j T ∧ c = T.map f := by
  have hc : c = ((w.drop j).take c.length).map f := by
    conv_lhs => rw [h]
    rw [List.map_take, List.map_drop]
  refine ⟨(w.drop j).take c.length, ?_, hc⟩
  have hl : ((w.drop j).take c.length).length = c.length := by
    have := congrArg List.length hc
    rw [List.length_map] at this
    exact this.symm
  unfold occurs
  rw [hl]

end

/-! ### D. Label-level cores -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

omit [AddCommGroup V] [Module K V] in
theorem map_f_eq_k {n : ℕ} (k f : ℕ → V) (hfk : ∀ i, 1 ≤ i → i ≤ n - 2 → f i = k i)
    {L : List ℕ} (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) : L.map f = L.map k :=
  List.map_congr_left (fun i hi => hfk i (hb i hi).1 (hb i hi).2)

theorem half_add_half [CharZero K] (P : V) : (1 / 2 : K) • P + (1 / 2 : K) • P = P := by
  rw [← add_smul]
  norm_num

theorem neg_neg_add_half [CharZero K] (P : V) : -(-P + (1 / 2 : K) • P) = (1 / 2 : K) • P := by
  have h : (1 / 2 : K) • P + (1 / 2 : K) • P = P := half_add_half P
  calc -(-P + (1 / 2 : K) • P) = P - (1 / 2 : K) • P := by abel
    _ = ((1 / 2 : K) • P + (1 / 2 : K) • P) - (1 / 2 : K) • P := by rw [h]
    _ = (1 / 2 : K) • P := by abel

/-- The complement channel: on the conserved slice a word plus the full parent is minus the
complementary hard word. -/
theorem complement_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hn : 4 ≤ n) (hhard : HardGeneric B k n)
    (hC : ((1 :: hardLabels n).map k).sum + P = 0) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ≤ L.length) (h4 : L.length + 4 ≤ n) :
    B ((L.map k).sum + P) ((L.map k).sum + P) ≠ 0 := by
  have hsub : L.toFinset ⊆ Finset.Icc 1 (n - 2) := toFinset_subset_Icc hb
  have htot : ∑ i ∈ Finset.Icc 1 (n - 2), k i = -P := by
    rw [← toFinset_one_hardLabels hn, ← sum_map_eq_finset k (nodup_one_hardLabels n)]
    exact eq_neg_of_add_eq_zero_left hC
  have hsplit := Finset.sum_sdiff hsub (f := k)
  rw [htot] at hsplit
  have heq : (L.map k).sum + P = -(∑ i ∈ Finset.Icc 1 (n - 2) \ L.toFinset, k i) := by
    rw [sum_map_eq_finset k hL, eq_neg_iff_add_eq_zero]
    calc (∑ i ∈ L.toFinset, k i) + P + ∑ i ∈ Finset.Icc 1 (n - 2) \ L.toFinset, k i
        = ((∑ i ∈ Finset.Icc 1 (n - 2) \ L.toFinset, k i) + ∑ i ∈ L.toFinset, k i) + P := by
          abel
      _ = 0 := by rw [hsplit, neg_add_cancel]
  rw [heq, bilin_neg_neg]
  have hcard := card_Icc_sdiff hsub
  rw [List.toFinset_card_of_nodup hL] at hcard
  apply hhard _ Finset.sdiff_subset
  · omega
  · omega

/-- **B2 core.** Every odd-type proper infix of the root-last label word `1 :: beta ++ [n−1]`
other than a permutation of `I ++ [n−1]` has nonzero endpoint norm — for every column. -/
theorem other_label_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (f : ℕ → V)
    (n : ℕ) (hn : 4 ≤ n) (hfk : ∀ i, 1 ≤ i → i ≤ n - 2 → f i = k i)
    (hfP : f (n - 1) = (1 / 2 : K) • P) (I : List ℕ) (hsub : I.Subperm (hardLabels n))
    (hhard : HardGeneric B k n) (hmixed : MixedGeneric B k P n I.toFinset)
    (beta : List ℕ) (hbeta : beta.Perm (hardLabels n)) (T : List ℕ)
    (hT : T <:+: 1 :: beta ++ [n - 1]) (h3 : 3 ≤ T.length) (hlen : T.length ≤ n - 3)
    (hperm : ¬ T.Perm (I ++ [n - 1])) :
    B (T.map f).sum (T.map f).sum ≠ 0 := by
  have hnd := column_nodup hbeta
  have hbd := column_bounds hn hbeta
  have hbl : beta.length = n - 3 := by rw [hbeta.length_eq, length_hardLabels]
  have hTne : T ≠ [] := by
    rintro rfl
    simp at h3
  rcases infix_append_singleton hT hTne with hin | ⟨S, hS, rfl⟩
  · have hsl := hin.sublist
    have hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hsl.subset hi)
    rw [map_f_eq_k k f hfk hTb]
    exact hard_list_ne_zero B k n hhard (hnd.sublist hsl) hTb (by omega) (by omega)
  · rw [List.length_append, List.length_singleton] at h3 hlen
    have hSb : S <:+ beta := by
      rcases List.suffix_cons_iff.mp hS with h | h
      · exfalso
        have := congrArg List.length h
        rw [List.length_cons] at this
        omega
      · exact h
    have hSsl : List.Sublist S (1 :: beta) := hSb.sublist.trans (List.sublist_cons_self 1 beta)
    have hSb' : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hSsl.subset hi)
    have hSnd : S.Nodup := hnd.sublist hSsl
    have h1S : 1 ∉ S := fun h => one_not_mem_column hbeta (hSb.subset h)
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hfP,
      map_f_eq_k k f hfk hSb']
    apply mixed_list_ne_zero B k P n I.toFinset hmixed hSnd hSb'
    · rintro rfl
      simp at h3
    · omega
    · intro h
      apply hperm
      exact (List.perm_of_nodup_nodup_toFinset_eq hSnd (marked_nodup hsub) h).append_right _
    · exact toFinset_ne_of_not_mem h1S (one_mem_compl hn hsub)

/-- **B1 core.** Every proper odd-type positional interval of the endpoint label word
`tau ++ [n−1] ++ ([n−1] ++ (1 :: eta).dropLast)` other than the marked prefix `tau ++ [n−1]`
has nonzero endpoint norm. -/
theorem pos_label_ne_zero [CharZero K] (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (f : ℕ → V) (n : ℕ) (hn : 4 ≤ n) (hfk : ∀ i, 1 ≤ i → i ≤ n - 2 → f i = k i)
    (hfP : f (n - 1) = (1 / 2 : K) • P) (I : List ℕ) (hsub : I.Subperm (hardLabels n))
    (hC : ((1 :: hardLabels n).map k).sum + P = 0)
    (hhard : HardGeneric B k n) (hmixed : MixedGeneric B k P n I.toFinset)
    (eta tau : List ℕ) (hbeta : (eta ++ tau).Perm (hardLabels n)) (htau : tau.Perm I)
    (j : ℕ) (T : List ℕ)
    (hocc : occurs (tau ++ [n - 1] ++ ([n - 1] ++ (1 :: eta).dropLast)) j T)
    (h3 : 3 ≤ T.length) (hlen : T.length + 2 ≤ n - 1)
    (hj : 0 < j ∨ T.length ≠ tau.length + 1) :
    B (T.map f).sum (T.map f).sum ≠ 0 := by
  have hnd := column_nodup hbeta
  have hbd := column_bounds hn hbeta
  have htl : tau.length = I.length := htau.length_eq
  have hel : eta.length + tau.length = n - 3 := by
    have := hbeta.length_eq
    rw [List.length_append, length_hardLabels] at this
    exact this
  have htsl : List.Sublist tau (1 :: (eta ++ tau)) :=
    (List.sublist_append_right eta tau).trans (List.sublist_cons_self 1 _)
  have hCsl : List.Sublist (1 :: eta).dropLast (1 :: (eta ++ tau)) :=
    (List.dropLast_sublist _).trans ((List.sublist_append_left eta tau).cons_cons 1)
  have hCl : ((1 :: eta).dropLast).length = eta.length := List.length_dropLast_cons
  have hwl : (tau ++ [n - 1] ++ ([n - 1] ++ (1 :: eta).dropLast)).length =
      tau.length + 2 + eta.length := by
    simp only [List.length_append, List.length_singleton, hCl]
    omega
  have hTend := occurs_length_le hocc (by omega)
  rw [hwl] at hTend
  rcases occurs_trichotomy tau ([n - 1] ++ (1 :: eta).dropLast) (n - 1) hocc with
    ⟨-, ha⟩ | ⟨hge, hd⟩ | ⟨hj1, hj2, hT⟩
  · -- (a) inside `tau`
    have hsl : List.Sublist T (1 :: (eta ++ tau)) := (occurs_infix ha).sublist.trans htsl
    have hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hsl.subset hi)
    rw [map_f_eq_k k f hfk hTb]
    exact hard_list_ne_zero B k n hhard (hnd.sublist hsl) hTb (by omega) (by omega)
  · have hd' : occurs ([] ++ [n - 1] ++ (1 :: eta).dropLast) (j - tau.length - 1) T := by
      rw [List.nil_append]
      exact hd
    rcases occurs_trichotomy [] ((1 :: eta).dropLast) (n - 1) hd' with
      ⟨hle, -⟩ | ⟨-, he⟩ | ⟨hj1', -, hT⟩
    · rw [List.length_nil] at hle
      omega
    · -- (e) inside `(1 :: eta).dropLast`
      have hsl : List.Sublist T (1 :: (eta ++ tau)) := (occurs_infix he).sublist.trans hCsl
      have hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hsl.subset hi)
      rw [map_f_eq_k k f hfk hTb]
      exact hard_list_ne_zero B k n hhard (hnd.sublist hsl) hTb (by omega) (by omega)
    · -- (d) the middle half-parent followed by a prefix of `(1 :: eta).dropLast`
      rw [List.length_nil] at hj1'
      have hj0 : j - tau.length - 1 = 0 := by omega
      rw [hj0, List.drop_nil, List.nil_append, List.length_nil, Nat.sub_zero,
        Nat.zero_add] at hT
      set E := ((1 :: eta).dropLast).take (T.length - 1) with hEdef
      have hEl : E.length = T.length - 1 := by
        have := congrArg List.length hT
        rw [List.length_append, List.length_singleton] at this
        omega
      have hEp : E <+: 1 :: eta := (List.take_prefix _ _).trans (List.dropLast_prefix _)
      have hEsl : List.Sublist E (1 :: (eta ++ tau)) := (List.take_sublist _ _).trans hCsl
      have hEb : ∀ i ∈ E, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hEsl.subset hi)
      have hEnd : E.Nodup := hnd.sublist hEsl
      have hEne : E ≠ [] := by
        rintro h
        rw [h, List.length_nil] at hEl
        omega
      have hEle : E.length ≤ eta.length := by
        have := (List.take_sublist (T.length - 1) ((1 :: eta).dropLast)).length_le
        rw [← hEdef, hCl] at this
        exact this
      rw [hT, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hfP,
        map_f_eq_k k f hfk hEb, add_comm ((1 / 2 : K) • P)]
      apply mixed_list_ne_zero B k P n I.toFinset hmixed hEnd hEb hEne (by omega)
      · exact toFinset_ne_of_mem (head_mem_of_prefix_cons hEp hEne)
          (fun h => one_not_mem_marked hsub (List.mem_toFinset.mp h))
      · apply toFinset_ne_of_card hEnd
        rw [compl_card hsub]
        omega
  · -- straddling the first half-parent
    rcases Nat.eq_zero_or_pos (j + T.length - tau.length - 1) with hm | hm
    · -- (b) a suffix of `tau` followed by the first half-parent
      rw [hm, List.take_zero, List.append_nil] at hT
      set S := tau.drop j with hSdef
      have hSl : S.length = tau.length - j := List.length_drop
      have hTl : T.length = S.length + 1 := by
        rw [hT, List.length_append, List.length_singleton]
      have hSsl : List.Sublist S (1 :: (eta ++ tau)) := (List.drop_sublist _ _).trans htsl
      have hSb : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hSsl.subset hi)
      have hSnd : S.Nodup := hnd.sublist hSsl
      have hSne : S ≠ [] := by
        rintro h
        rw [h, List.length_nil] at hSl
        omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hSne
      have hxI : x ∈ I := htau.subset ((List.drop_sublist j tau).subset hx)
      have hjpos : 0 < j := by
        rcases hj with hj | hj
        · exact hj
        · omega
      rw [hT, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hfP,
        map_f_eq_k k f hfk hSb]
      apply mixed_list_ne_zero B k P n I.toFinset hmixed hSnd hSb hSne (by omega)
      · apply toFinset_ne_of_card hSnd
        rw [marked_card hsub]
        omega
      · exact toFinset_ne_of_mem hx (not_mem_compl_of_mem_marked hxI)
    · -- (c) both half-parents: the complement channel
      obtain ⟨m, hmdef⟩ : ∃ m, j + T.length - tau.length - 1 = m + 1 :=
        ⟨j + T.length - tau.length - 1 - 1, by omega⟩
      rw [hmdef, List.singleton_append, List.take_succ_cons] at hT
      set S := tau.drop j with hSdef
      set E := ((1 :: eta).dropLast).take m with hEdef
      have hLsl : List.Sublist (S ++ E) (tau ++ (1 :: eta)) :=
        (List.drop_sublist _ _).append
          ((List.take_sublist _ _).trans (List.dropLast_sublist _))
      have hperm : (tau ++ (1 :: eta)).Perm (1 :: (eta ++ tau)) := List.perm_append_comm
      have hLnd : (S ++ E).Nodup := (hperm.nodup_iff.mpr hnd).sublist hLsl
      have hLb : ∀ i ∈ S ++ E, 1 ≤ i ∧ i ≤ n - 2 :=
        fun i hi => hbd i (hperm.subset (hLsl.subset hi))
      have hSb : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n - 2 :=
        fun i hi => hLb i (List.mem_append_left E hi)
      have hEb : ∀ i ∈ E, 1 ≤ i ∧ i ≤ n - 2 :=
        fun i hi => hLb i (List.mem_append_right S hi)
      have hTl : T.length = (S ++ E).length + 2 := by
        rw [hT]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hsum : (T.map f).sum = ((S ++ E).map k).sum + P := by
        rw [hT]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero, hfP, map_f_eq_k k f hfk hSb,
          map_f_eq_k k f hfk hEb]
        conv_rhs => rw [← half_add_half (K := K) P]
        abel
      rw [hsum]
      exact complement_list_ne_zero B k P n hn hhard hC hLnd hLb (by omega) (by omega)

end

/-! ### E. The actual right block: `hright` at the `sA` level -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **B3 core.** Every proper sublist of `I ++ [n−1]` of length at least two has nonzero
equal-split Mandelstam mass (pairs included). -/
theorem right_proper_regular (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hn : 4 ≤ n) (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) (hPnull : B P P = 0)
    (I : List ℕ) (hsub : I.Subperm (hardLabels n))
    (hhard : HardGeneric B k n) (hmixed : MixedGeneric B k P n I.toFinset) :
    DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) (I ++ [n - 1]) := by
  intro U hU hUl W hW hW2
  have hWs : List.Sublist W (I ++ [n - 1]) := hW.trans hU
  have hWl : W.length ≤ I.length := by
    have := hW.length_le
    rw [List.length_append, List.length_singleton] at hUl
    omega
  have hIl := marked_length_le hsub
  have hInd := marked_nodup hsub
  have hIb : ∀ i ∈ I, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    have := marked_bounds hsub i hi
    omega
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hWs
  have hr₁b : ∀ i ∈ r₁, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hIb i (h1.subset hi)
  have hr₁nd : r₁.Nodup := hInd.sublist h1
  have hr₂ : r₂ = [] ∨ r₂ = [n - 1] := by
    have hl := h2.length_le
    rw [List.length_singleton] at hl
    rcases Nat.lt_or_ge r₂.length 1 with h | h
    · left
      exact List.length_eq_zero_iff.mp (by omega)
    · right
      exact h2.eq_of_length (by rw [List.length_singleton]; omega)
  rcases hr₂ with rfl | rfl
  · rw [List.append_nil] at hW2 hWl ⊢
    rw [mass_mandelstam_hard B k P hsymm n r₁ hr₁b
      (fun i hi => hnull i (hr₁b i hi).1 (hr₁b i hi).2)]
    exact hard_list_ne_zero B k n hhard hr₁nd hr₁b hW2 (by omega)
  · rw [List.length_append, List.length_singleton] at hW2 hWl
    rw [HalfParentComplement207.mass_mandelstam_hard_half B k P n r₁ hn hsymm hr₁b
      (fun i hi => hnull i (hr₁b i hi).1 (hr₁b i hi).2) hPnull]
    have hne : r₁ ≠ [] := by
      rintro rfl
      rw [List.length_nil] at hW2
      omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r₁ hne
    unfold prop total
    rw [List.sum_append, List.sum_singleton]
    apply mixed_list_ne_zero B k P n I.toFinset hmixed hr₁nd hr₁b hne (by omega)
    · apply toFinset_ne_of_card hr₁nd
      rw [marked_card hsub]
      omega
    · exact toFinset_ne_of_mem hx (not_mem_compl_of_mem_marked (h1.subset hx))

end

/-! ### F. The actual objects of 204 -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem endpoint_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ n - 2) : atZero (legS q Q n i) = atZero (q i) := by
  have h : 1 ≤ i ∧ i ≤ n - 2 := ⟨h1, h2⟩
  simp only [legS, h, and_self, ite_true]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem endpoint_half (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hn : 4 ≤ n) : atZero (legS q Q n (n - 1)) = (1 / 2 : K) • atZero Q := by
  have h : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  simp only [legS, h, ite_false, true_or, ite_true]
  exact atZero_halfVec Q

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem conserve_sum (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0) :
    ((1 :: hardLabels n).map (fun i => atZero (q i))).sum + atZero Q = 0 := by
  simpa only [total, List.map_map, Function.comp_def] using hConserve

omit [Fintype ι] [DecidableEq ι] in
/-- At the endpoint, the rotated word of a support column reads
`tau ++ [½Q, ½Q] ++ (1 :: eta).dropLast` letter by letter: the middle letter
`−Σ(q 1 :: eta ++ tau ++ [½Q])` has constant term `½·atZero Q` by conservation. -/
theorem rotated_word_atZero (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hn : 4 ≤ n) (eta tau : List ℕ) (hbeta : (eta ++ tau).Perm (hardLabels n))
    (hC : ((1 :: hardLabels n).map (fun i => atZero (q i))).sum + atZero Q = 0) :
    ((tau.map q ++ [halfVec Q]) ++
        rotated (q 1) (eta.map q) (tau.map q ++ [halfVec Q]) []).map atZero =
      (tau ++ [n - 1] ++ ([n - 1] ++ (1 :: eta).dropLast)).map
        (fun i => atZero (legS q Q n i)) := by
  have hbd := column_bounds hn hbeta
  have hlab : ∀ L : List ℕ, (∀ i ∈ L, i ∈ 1 :: (eta ++ tau)) →
      (L.map q).map atZero = L.map (fun i => atZero (legS q Q n i)) := by
    intro L hL
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨h1, h2⟩ := hbd i (hL i hi)
    rw [Function.comp_apply, endpoint_hard q Q n h1 h2]
  have h1 : (tau.map q).map atZero = tau.map (fun i => atZero (legS q Q n i)) :=
    hlab tau (fun i hi => List.mem_cons_of_mem 1 (List.mem_append_right eta hi))
  have h2 : atZero (halfVec Q) = atZero (legS q Q n (n - 1)) := by
    rw [endpoint_half q Q n hn, atZero_halfVec]
  have h4 : ((q 1 :: eta.map q).dropLast).map atZero =
      ((1 :: eta).dropLast).map (fun i => atZero (legS q Q n i)) := by
    have he : q 1 :: eta.map q = (1 :: eta).map q := rfl
    rw [he, ← List.map_dropLast]
    apply hlab
    intro i hi
    rcases List.mem_cons.mp (List.dropLast_subset _ hi) with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem 1 (List.mem_append_left tau h)
  have h3 : atZero (-(q 1 :: eta.map q ++ (tau.map q ++ [halfVec Q]) ++ []).sum) =
      atZero (legS q Q n (n - 1)) := by
    rw [endpoint_half q Q n hn, atZero_neg, ← zero_sum]
    have hp := ((hbeta.cons 1).map (fun i => atZero (q i))).sum_eq
    have hs : ((q 1 :: eta.map q ++ (tau.map q ++ [halfVec Q]) ++ []).map atZero).sum =
        ((1 :: hardLabels n).map (fun i => atZero (q i))).sum + (1 / 2 : K) • atZero Q := by
      rw [← hp]
      simp only [List.append_nil, List.map_append, List.map_cons, List.map_map, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, Function.comp_def,
        atZero_halfVec]
      abel
    rw [hs, eq_neg_of_add_eq_zero_left hC]
    exact neg_neg_add_half (atZero Q)
  simp only [rotated, List.map_append, List.map_singleton, List.nil_append]
  rw [h1, h2, h3, h4]

/-- `hpos` for an arbitrary split `beta = eta ++ tau` with `tau` a permutation of `I`. -/
theorem hpos_core (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn4 : 4 ≤ n) (I : List ℕ) (hsub : I.Subperm (hardLabels n))
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) n)
    (hmixed : MixedGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n I.toFinset)
    (eta tau : List ℕ) (hbeta : (eta ++ tau).Perm (hardLabels n)) (htau : tau.Perm I) :
    PosGood G (tau.map q ++ [halfVec Q])
      (rotated (q 1) (eta.map q) (tau.map q ++ [halfVec Q]) []) := by
  intro j b hocc h3 _ hlen hj
  have hC := conserve_sum q Q n hConserve
  have hw := rotated_word_atZero q Q n hn4 eta tau hbeta hC
  have hocc' := occurs_map atZero hocc
  rw [hw] at hocc'
  obtain ⟨T, hT, hbT⟩ := exists_label_of_occurs_map _ _ hocc'
  have hTl : T.length = b.length := by
    have := congrArg List.length hbT
    rw [List.length_map, List.length_map] at this
    exact this.symm
  have hel : eta.length + tau.length = n - 3 := by
    have := hbeta.length_eq
    rw [List.length_append, length_hardLabels] at this
    exact this
  rw [List.length_append, length_rotated] at hlen
  simp only [List.length_append, List.length_map, List.length_singleton, List.length_nil]
    at hlen hj
  unfold Good
  rw [hbT]
  refine pos_label_ne_zero (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q)
    (fun i => atZero (legS q Q n i)) n hn4 (fun i h1 h2 => endpoint_hard q Q n h1 h2)
    (endpoint_half q Q n hn4) I hsub hC hhard hmixed eta tau hbeta htau j T hT
    (by omega) (by omega) ?_
  rcases hj with hj | hj
  · exact Or.inl hj
  · exact Or.inr (by omega)

/-- **B1.** 204's `hpos` from the two uniform genericity conditions. -/
theorem hpos_of_generic (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn4 : 4 ≤ n) (I : List ℕ) (hsub : I.Subperm (hardLabels n))
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) n)
    (hmixed : MixedGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n
      I.toFinset) :
    ∀ beta ∈ columns n, (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q])
        (rotated (q 1) ((beta.take (beta.length - I.length)).map q)
          ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q]) []) := by
  intro beta hbeta hs
  have hbp : beta.Perm (hardLabels n) := List.mem_permutations'.mp hbeta
  exact hpos_core G q Q n hn4 I hsub hConserve hhard hmixed _ _
    (by rw [List.take_append_drop]; exact hbp) hs

omit [CharZero K] in
/-- **B2.** 204's `hother` from the two uniform genericity conditions (it holds on every
column; the non-support hypothesis is not used). -/
theorem hother_of_generic (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (I : List ℕ)
    (hsub : I.Subperm (hardLabels n))
    (hhard : HardGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) n)
    (hmixed : MixedGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n
      I.toFinset) :
    ∀ beta ∈ columns n,
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map (legS q Q n)).map atZero) ≠ 0 := by
  intro beta hbeta _ T hT h3 hlen _ hperm
  have hbp : beta.Perm (hardLabels n) := List.mem_permutations'.mp hbeta
  have hbl : beta.length = n - 3 := by rw [hbp.length_eq, length_hardLabels]
  simp only [List.length_append, List.length_cons, List.length_nil, hbl] at hlen
  rw [List.map_map]
  exact other_label_ne_zero (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q)
    (fun i => atZero (legS q Q n i)) n hn4 (fun i h1 h2 => endpoint_hard q Q n h1 h2)
    (endpoint_half q Q n hn4) I hsub hhard hmixed beta hbp T hT h3 (by omega) hperm

/-- **B3.** 204's `hright` from the two uniform genericity conditions. -/
theorem hright_of_generic (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (I : List ℕ)
    (hsub : I.Subperm (hardLabels n))
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hhard : HardGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) n)
    (hmixed : MixedGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n
      I.toFinset) :
    DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
      (I ++ [n - 1]) :=
  right_proper_regular (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n hn4 hsymm
    hKnull hPnull I hsub hhard hmixed

/-- **B4.** 204 on the generic domain: the actual polynomial-period disk source has a power-series
representative on a simple marked half-parent cut whenever the endpoint is hard- and
mixed-generic. -/
theorem actual_source_half_parent_regular_of_generic (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels n))
    (hIodd : (I.length + 1) % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) n)
    (hmixed : MixedGeneric (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n
      I.toFinset)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (I.map q ++ [halfVec Q]).sum
      (I.map q ++ [halfVec Q]).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, sourceAlong G q Q n = inclusion A :=
  HalfParentSourceRegular204.actual_source_half_parent_regular G q Q n hn hn4 I hI2 hsub hIodd
    (hpos_of_generic G q Q n hn4 I hsub hConserve hhard hmixed)
    (hother_of_generic G q Q n hn4 I hsub hhard hmixed)
    hsymm hKnull hPnull hConserve
    (hright_of_generic G q Q n hn4 I hsub hsymm hKnull hPnull hhard hmixed)
    U hU hcut

end

end

end YMEYM.PositionalDenominatorDictionary220
