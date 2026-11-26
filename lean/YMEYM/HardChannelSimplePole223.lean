import YMEYM.PositionalDenominatorDictionary220
import YMEYM.ActualShiftHalfParent209

/-!
# 223 — at most a simple pole of the actual disk source at a hard channel

Along a power-series momentum path on which exactly one hard channel `T` goes on shell simply
(`seriesMetric G (Σ_T q) (Σ_T q) = X * U`, `U(0) ≠ 0`) and every other hard channel and every
mixed half-parent channel other than `∅` and the full set is off-shell at the endpoint, the
actual polynomial-period disk source `sourceAlong G q Q n` has at most a simple pole:
`inclusion (X * U) * sourceAlong G q Q n` is a power series.

Column by column: if `T` is a contiguous block of `1 :: beta`, the 026 interval cut theorem
(`cut_specializes'` at position 0, `cut_specializes_interval` otherwise) gives the scaled column a
finite limit; otherwise the column numerator itself is regular (026
`numerator_specializes_infix`). The positional regularity of the rotated word is obtained from
026 `posGood_rotated_of_cutGood`, so the only combinatorial input is the classification of the
proper odd intervals of the root-last column word `1 :: beta ++ [n − 1]`.

This is the per-column pole-order bound; the residue value is not computed and the regularity
at non-cyclic hard channels (node D2) is not addressed. No paper statement is proved here and
Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.HardChannelSimplePole223

noncomputable section

open scoped Polynomial
open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open ActualSourceCutSpecialization203 CayleyPoleFactorization CayleyMarkedCut CayleyCurrentCut
open PositionalDenominatorDictionary220

/-! ### A. The two genericity conditions at a hard cut and their list forms -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Every hard channel other than the marked one is off-shell. -/
def HardGenericExcept (B : LinearMap.BilinForm K V) (k : ℕ → V) (n : ℕ) (T : Finset ℕ) : Prop :=
  ∀ T' : Finset ℕ, T' ⊆ Finset.Icc 1 (n - 2) → 2 ≤ T'.card → T'.card < n - 2 → T' ≠ T →
    B (∑ i ∈ T', k i) (∑ i ∈ T', k i) ≠ 0

/-- Every mixed half-parent channel other than ∅ and the full set is off-shell. -/
def MixedGenericAll (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : Prop :=
  ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - 2) → J.Nonempty → J ≠ Finset.Icc 1 (n - 2) →
    B ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ≠ 0

/-- The list form of `HardGenericExcept`. -/
theorem hard_except_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (n : ℕ)
    (T : Finset ℕ) (hhard : HardGenericExcept B k n T) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (h2 : 2 ≤ L.length) (hlt : L.length < n - 2)
    (hT : L.toFinset ≠ T) :
    B (L.map k).sum (L.map k).sum ≠ 0 := by
  rw [sum_map_eq_finset k hL]
  apply hhard _ (toFinset_subset_Icc hb)
  · rw [List.toFinset_card_of_nodup hL]; exact h2
  · rw [List.toFinset_card_of_nodup hL]; exact hlt
  · exact hT

/-- The list form of `MixedGenericAll`. -/
theorem mixed_all_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hmixed : MixedGenericAll B k P n) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (hne : L ≠ []) (hlt : L.length < n - 2) :
    B ((L.map k).sum + (1 / 2 : K) • P) ((L.map k).sum + (1 / 2 : K) • P) ≠ 0 := by
  rw [sum_map_eq_finset k hL]
  apply hmixed _ (toFinset_subset_Icc hb)
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · intro h
    have hc' := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hL, Nat.card_Icc] at hc'
    omega

end

/-! ### B. Positions of intervals in a word without repetitions -/

section

variable {α : Type*}

/-- The letters of an interval at position `j` are the letters of the word at `j + t`. -/
theorem occurs_getElem {W u : List α} {j : ℕ} (h : occurs W j u) {t : ℕ} (ht : t < u.length) :
    ∃ hjt : j + t < W.length, u[t] = W[j + t] := by
  have hl := occurs_length_le h (by omega)
  refine ⟨by omega, ?_⟩
  have h1 : u[t] = ((W.drop j).take u.length)[t]'(by simp; omega) := List.getElem_of_eq h ht
  rw [h1, List.getElem_take, List.getElem_drop]

/-- In a word without repetitions, an interval whose letters all occur in a second interval
starts no earlier than the second one. -/
theorem occurs_pos_le_of_subset {W u v : List α} (hW : W.Nodup) {j j' : ℕ}
    (h : occurs W j u) (h' : occurs W j' v) (hu : u ≠ []) (hsub : u ⊆ v) : j' ≤ j := by
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  obtain ⟨hj, h0⟩ := occurs_getElem h hu0
  have hmem : u[0] ∈ v := hsub (List.getElem_mem hu0)
  obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hmem
  obtain ⟨hjt, h1⟩ := occurs_getElem h' ht
  have hWe : W[j' + t] = W[j + 0] := by rw [← h1, heq, h0]
  have := (hW.getElem_inj_iff).mp hWe
  omega

/-- **Position uniqueness.** In a word without repetitions, two nonempty intervals whose letters
are permutations of each other start at the same position. -/
theorem occurs_pos_eq_of_perm {W u v : List α} (hW : W.Nodup) {j j' : ℕ}
    (h : occurs W j u) (h' : occurs W j' v) (hu : u ≠ []) (hp : u.Perm v) : j = j' := by
  have hv : v ≠ [] := by
    intro he
    rw [he] at hp
    exact hu (List.Perm.eq_nil hp)
  have h1 := occurs_pos_le_of_subset hW h h' hu hp.subset
  have h2 := occurs_pos_le_of_subset hW h' h hv hp.symm.subset
  omega

/-- The middle block of `L₁ ++ I ++ R` occurs at position `|L₁|`. -/
theorem occurs_middle (L₁ I R : List α) : occurs (L₁ ++ I ++ R) L₁.length I := by
  have hI : occurs (I ++ R) 0 I := occurs_append_left R (by simp [occurs])
  have h := occurs_append_of_occurs_right (A := L₁) hI
  rw [Nat.add_zero, ← List.append_assoc] at h
  exact h

end

/-! ### C. The root-last column word at the label level -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The root-last label word `1 :: beta ++ [n − 1]` of a column has no repeated letter. -/
theorem column_word_nodup {n : ℕ} (hn : 4 ≤ n) {beta : List ℕ}
    (hb : beta.Perm (hardLabels n)) : (1 :: beta ++ [n - 1]).Nodup := by
  have hnd := column_nodup hb
  have hbd := column_bounds hn hb
  have hnot : n - 1 ∉ 1 :: beta := by
    intro h
    have := hbd _ h
    omega
  exact hnd.append (by simp) (by simpa using hnot)

/-- The root-last label word of a column has `n − 1` letters. -/
theorem column_word_length {n : ℕ} (hn : 4 ≤ n) {beta : List ℕ}
    (hb : beta.Perm (hardLabels n)) : (1 :: beta ++ [n - 1]).length = n - 1 := by
  have hbl : beta.length = n - 3 := by rw [hb.length_eq, length_hardLabels]
  simp only [List.length_append, List.length_cons, List.length_nil, hbl]
  omega

/-- **The interval classification at a hard cut.** Every infix `T'` of the root-last label word
`1 :: beta ++ [n − 1]` with `3 ≤ |T'| ≤ n − 3` whose letters are not a permutation of `T` has
nonzero endpoint norm: a hard infix by `HardGenericExcept`, a mixed infix `S ++ [n − 1]` by
`MixedGenericAll`. -/
theorem interval_label_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (f : ℕ → V)
    (n : ℕ) (hn : 4 ≤ n) (hfk : ∀ i, 1 ≤ i → i ≤ n - 2 → f i = k i)
    (hfP : f (n - 1) = (1 / 2 : K) • P) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept B k n T.toFinset) (hmixed : MixedGenericAll B k P n)
    (beta : List ℕ) (hbeta : beta.Perm (hardLabels n)) (T' : List ℕ)
    (hT' : T' <:+: 1 :: beta ++ [n - 1]) (h3 : 3 ≤ T'.length) (hlen : T'.length ≤ n - 3)
    (hperm : ¬ T'.Perm T) :
    B (T'.map f).sum (T'.map f).sum ≠ 0 := by
  have hnd := column_nodup hbeta
  have hbd := column_bounds hn hbeta
  have hTne : T' ≠ [] := by
    rintro rfl
    simp at h3
  rcases infix_append_singleton hT' hTne with hin | ⟨S, hS, rfl⟩
  · have hsl := hin.sublist
    have hTb : ∀ i ∈ T', 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hsl.subset hi)
    have hT'nd : T'.Nodup := hnd.sublist hsl
    rw [map_f_eq_k k f hfk hTb]
    refine hard_except_list_ne_zero B k n T.toFinset hhard hT'nd hTb (by omega) (by omega) ?_
    intro h
    exact hperm (List.perm_of_nodup_nodup_toFinset_eq hT'nd hTnd h)
  · rw [List.length_append, List.length_singleton] at h3 hlen
    have hSsl : List.Sublist S (1 :: beta) := hS.sublist
    have hSb : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hbd i (hSsl.subset hi)
    have hSnd : S.Nodup := hnd.sublist hSsl
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hfP,
      map_f_eq_k k f hfk hSb]
    apply mixed_all_list_ne_zero B k P n hmixed hSnd hSb
    · rintro rfl
      simp at h3
    · omega

end

/-! ### D. The actual column word -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- On hard labels the equal-split legs are the hard momenta. -/
theorem legS_map_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    {L : List ℕ} (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) : L.map (legS q Q n) = L.map q := by
  apply List.map_congr_left
  intro i hi
  have h := hb i hi
  simp only [legS, h, and_self, ite_true]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Local public copy of the **private** `HalfParentSourceRegular204.halfParent_eq_halfVec`
(same statement and proof). -/
theorem half_parent_eq_half_vec (Q : ι → PowerSeries K) :
    ActualCvecSuffixResidue200.halfParent Q = halfVec Q := by
  funext i
  change (1 / 2 : K) • Q i = PowerSeries.C (1 / 2 : K) * Q i
  rw [PowerSeries.smul_eq_C_mul]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The column word through the equal-split legs (cf. the private 204 `series_right_word`). -/
theorem column_word_map (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hn : 4 ≤ n) {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) :
    (1 :: beta ++ [n - 1]).map (legS q Q n) = q 1 :: beta.map q ++ [halfVec Q] := by
  have hbd := column_bounds hn hbeta
  have h1 : legS q Q n 1 = q 1 := by
    have h : 1 ≤ 1 ∧ 1 ≤ n - 2 := ⟨le_refl 1, by omega⟩
    simp only [legS, h, and_self, ite_true]
  have hm : beta.map (legS q Q n) = beta.map q :=
    legS_map_hard q Q n (fun i hi => hbd i (List.mem_cons_of_mem 1 hi))
  have ha : legS q Q n (n - 1) = halfVec Q := by
    have h : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
    simp only [legS, h, ite_false, true_or, ite_true]
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_cons, List.map_nil,
    h1, hm, ha]

/-- The actual 029 `Cvec` column is the actual Cayley numerator of the root-last column word
(200 `cvec_lift_word` with an empty suffix). -/
theorem Cvec_eq_column_numer (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n) {beta : List ℕ}
    (hbeta : beta.Perm (hardLabels n)) :
    DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta =
      numer (metric G) (((1 :: beta ++ [n - 1]).map (legS q Q n)).map lift) := by
  have h := ActualCvecSuffixResidue200.cvec_lift_word G q Q n beta []
  rw [List.append_nil] at h
  rw [h, column_word_map q Q n hn hbeta, half_parent_eq_half_vec]
  simp only [List.map_nil, List.nil_append]

omit [CharZero K] in
/-- The interval classification for the actual endpoint legs `atZero ∘ legS q Q n`. -/
theorem good_column_interval (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) (T' : List ℕ)
    (hT' : T' <:+: 1 :: beta ++ [n - 1]) (h3 : 3 ≤ T'.length) (hlen : T'.length ≤ n - 3)
    (hperm : ¬ T'.Perm T) :
    Good G (T'.map (legS q Q n)) := by
  unfold Good
  rw [List.map_map]
  exact interval_label_ne_zero (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q)
    (fun i => atZero (legS q Q n i)) n hn4 (fun i h1 h2 => endpoint_hard q Q n h1 h2)
    (endpoint_half q Q n hn4) T hTnd hhard hmixed beta hbeta T' hT' h3 hlen hperm

end

/-! ### E. Positional regularity of the actual column word -/

section

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block case.** If `T` is (as a set) the contiguous block `I` of `1 :: beta = L₁ ++ I ++ R`,
every proper odd interval of the actual column word other than the marked one (position `|L₁|`,
length `|I|`) has nonzero endpoint norm. -/
theorem cutGood_column_block (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) (L₁ I R : List ℕ)
    (hsplit : 1 :: beta = L₁ ++ I ++ R) (hIT : I.Perm T) :
    CutGood G ((1 :: beta ++ [n - 1]).map (legS q Q n)) L₁.length I.length := by
  intro j u hocc h3 _ hlen hne
  obtain ⟨T', hT'occ, rfl⟩ := exists_label_of_occurs_map _ _ hocc
  simp only [List.length_map] at h3 hlen hne
  rw [column_word_length hn4 hbeta] at hlen
  refine good_column_interval G q Q n hn4 T hTnd hhard hmixed hbeta T' (occurs_infix hT'occ) h3
    (by omega) ?_
  intro hp
  have hW : 1 :: beta ++ [n - 1] = L₁ ++ I ++ (R ++ [n - 1]) := by
    rw [hsplit]
    simp only [List.append_assoc]
  have hIocc : occurs (1 :: beta ++ [n - 1]) L₁.length I := by
    rw [hW]
    exact occurs_middle L₁ I (R ++ [n - 1])
  have hT'ne : T' ≠ [] := by
    rintro rfl
    simp at h3
  have hpI : T'.Perm I := hp.trans hIT.symm
  have hj := occurs_pos_eq_of_perm (column_word_nodup hn4 hbeta) hT'occ hIocc hT'ne hpI
  have hl : T'.length = I.length := hpI.length_eq
  rcases hne with hne | hne
  · exact hne hj
  · exact hne hl

/-- **Non-block case.** If `T` is not a contiguous block of `1 :: beta`, every proper odd
interval of the actual column word has nonzero endpoint norm. -/
theorem intervalGood_column_nonblock (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n))
    (hblock : ¬ ∃ L₁ I R : List ℕ, 1 :: beta = L₁ ++ I ++ R ∧ I.Perm T) :
    IntervalGood G ((1 :: beta ++ [n - 1]).map (legS q Q n))
      (((1 :: beta ++ [n - 1]).map (legS q Q n)).length - 2) := by
  intro u hu h3 hlen _
  obtain ⟨T', hT', rfl⟩ := List.infix_map_iff.mp hu
  simp only [List.length_map] at h3 hlen
  rw [column_word_length hn4 hbeta] at hlen
  refine good_column_interval G q Q n hn4 T hTnd hhard hmixed hbeta T' hT' h3 (by omega) ?_
  intro hp
  have hTne : T' ≠ [] := by
    rintro rfl
    simp at h3
  rcases infix_append_singleton hT' hTne with hin | ⟨S, -, rfl⟩
  · obtain ⟨s, t, hst⟩ := hin
    exact hblock ⟨s, T', t, hst.symm, hp⟩
  · have hmem : n - 1 ∈ T := hp.subset (List.mem_append_right S (List.mem_singleton_self _))
    have := hTb _ hmem
    omega

end

/-! ### F. E1 — every actual column has at most a simple pole at the hard cut -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **E1 (minimal hypotheses).** Every actual `Cvec` column times the marked hard mass `X * U`
has a finite endpoint limit. Only the endpoint genericity at the hard cut, the shape of `T`, the
simple cut and `Even n`, `4 ≤ n` are used (`|T| ≤ n − 3` follows from the parities). -/
theorem scaled_column_specializes_min (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (beta : List ℕ) (hbeta : beta ∈ columns n) :
    ∃ c : K, CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta) c := by
  have hbp : beta.Perm (hardLabels n) := List.mem_permutations'.mp hbeta
  have hne : n % 2 = 0 := Nat.even_iff.mp hn
  have hTo : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  rw [Cvec_eq_column_numer G q Q n hn4 hbp]
  by_cases hblock : ∃ L₁ I R : List ℕ, 1 :: beta = L₁ ++ I ++ R ∧ I.Perm T
  · obtain ⟨L₁, I, R, hsplit, hIT⟩ := hblock
    have hgood := cutGood_column_block G q Q n hn4 T hTnd hhard hmixed hbp L₁ I R hsplit hIT
    have hIb : ∀ i ∈ I, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hIT.subset hi)
    have hIl : I.length = T.length := hIT.length_eq
    have hIodd : (I.map (legS q Q n)).length % 2 = 1 := by
      rw [List.length_map, hIl]
      exact hTo
    have hI3 : 3 ≤ (I.map (legS q Q n)).length := by
      rw [List.length_map, hIl]
      exact hT3
    have hcutI : seriesMetric G (I.map (legS q Q n)).sum (I.map (legS q Q n)).sum =
        PowerSeries.X * U := by
      rw [legS_map_hard q Q n hIb, (hIT.map q).sum_eq]
      exact hcut
    have hprop : prop (metric G) ((I.map (legS q Q n)).map lift) =
        inclusion (PowerSeries.X * U) := by
      rw [prop_lift, hcutI]
    have hW : 1 :: beta ++ [n - 1] = L₁ ++ I ++ (R ++ [n - 1]) := by
      rw [hsplit]
      simp only [List.append_assoc]
    have hlen : L₁.length + I.length + R.length + 1 = n - 1 := by
      have h1 := congrArg List.length hW
      rw [column_word_length hn4 hbp] at h1
      simp only [List.length_append, List.length_singleton] at h1
      omega
    rcases L₁ with _ | ⟨a, L₁'⟩
    · -- the marked block starts at position `0`: 026 `cut_specializes'`
      have hW0 : (1 :: beta ++ [n - 1]).map (legS q Q n) =
          I.map (legS q Q n) ++ (R ++ [n - 1]).map (legS q Q n) := by
        rw [hW, List.nil_append, List.map_append]
      rw [hW0] at hgood
      have hgood' : CutGood G (I.map (legS q Q n) ++ (R ++ [n - 1]).map (legS q Q n)) 0
          (I.map (legS q Q n)).length := by
        simpa only [List.length_nil, List.length_map] using hgood
      have hpos := cutGood_posGood G _ _ hgood'
      simp only [List.length_nil] at hlen
      have hR : ((R ++ [n - 1]).map (legS q Q n)).length % 2 = 0 := by
        simp only [List.length_map, List.length_append, List.length_singleton]
        omega
      have hR2 : 2 ≤ ((R ++ [n - 1]).map (legS q Q n)).length := by
        simp only [List.length_map, List.length_append, List.length_singleton]
        omega
      have h := cut_specializes' G (I.map (legS q Q n)) ((R ++ [n - 1]).map (legS q Q n))
        hIodd hI3 hR hR2 hpos U hU hcutI
      rw [hprop] at h
      rw [hW0]
      exact ⟨_, h⟩
    · -- the marked block starts at a positive position: 026 `cut_specializes_interval`
      have hWa : (1 :: beta ++ [n - 1]).map (legS q Q n) =
          legS q Q n a :: L₁'.map (legS q Q n) ++ I.map (legS q Q n) ++
            (R ++ [n - 1]).map (legS q Q n) := by
        rw [hW]
        simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
          List.append_assoc]
      rw [hWa] at hgood
      simp only [List.length_cons] at hlen
      have hb : (legS q Q n a :: L₁'.map (legS q Q n) ++ I.map (legS q Q n) ++
          (R ++ [n - 1]).map (legS q Q n)).length % 2 = 1 := by
        simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
        omega
      have hgood' : CutGood G (legS q Q n a :: L₁'.map (legS q Q n) ++ I.map (legS q Q n) ++
          (R ++ [n - 1]).map (legS q Q n)) ((L₁'.map (legS q Q n)).length + 1)
          (I.map (legS q Q n)).length := by
        simpa only [List.length_cons, List.length_map] using hgood
      have hpos := posGood_rotated_of_cutGood G _ _ _ _ hb hgood'
      have h := cut_specializes_interval G _ _ _ _ hIodd hI3 hb hpos U hU hcutI
      rw [hprop] at h
      rw [hWa]
      exact ⟨_, h⟩
  · -- `T` is not a contiguous block: the column numerator itself is regular
    have hr := intervalGood_column_nonblock G q Q n hn4 T hTnd hTb hhard hmixed hbp hblock
    have hnum := numerator_specializes_infix G _ hr
    have hd : CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U)) (0 : K) :=
      ⟨PowerSeries.X * U, rfl, by simp⟩
    exact ⟨_, CayleySoftRegular.specializes_mul hd hnum⟩

set_option linter.unusedVariables false in
/-- **E1 (packet statement).** 204's kinematic hypotheses (`hsymm`, `hKnull`, `hPnull`,
`hConserve`) are part of the requested interface but are not used by the proof; see
`scaled_column_specializes_min`. -/
theorem scaled_column_specializes (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hTle : T.length ≤ n - 3)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (beta : List ℕ) (hbeta : beta ∈ columns n) :
    ∃ c : K, CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta) c :=
  scaled_column_specializes_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut
    beta hbeta

end

/-! ### G. E2 — the actual disk source has at most a simple pole at the hard cut -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **E2 (minimal hypotheses).** `inclusion (X * U) * sourceAlong G q Q n` is a power series:
203 `scaled_source_specializes` applied to the column limits of E1. -/
theorem actual_source_hard_cut_simple_pole_min (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, inclusion (PowerSeries.X * U) * sourceAlong G q Q n = inclusion A := by
  choose! C hC using fun (beta : List ℕ) (hbeta : beta ∈ columns n) =>
    scaled_column_specializes_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut
      beta hbeta
  obtain ⟨A, hA, -⟩ := scaled_source_specializes G q Q n (inclusion (PowerSeries.X * U)) C hC
  exact ⟨A, hA.symm⟩

set_option linter.unusedVariables false in
/-- **E2 (packet statement).** The actual polynomial-period disk source has at most a simple
pole at a simple hard cut. `hTle`, `hsymm`, `hKnull`, `hPnull`, `hConserve` are part of the
requested interface but are not used; see `actual_source_hard_cut_simple_pole_min`. -/
theorem actual_source_hard_cut_simple_pole (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hT3 : 3 ≤ T.length) (hTle : T.length ≤ n - 3)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, inclusion (PowerSeries.X * U) * sourceAlong G q Q n = inclusion A :=
  actual_source_hard_cut_simple_pole_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU
    hcut

end

/-! ### H. E3 — the `hsimple` clause of 221 at a hard channel root of the 031 shift -/

section

variable {K : Type*} [Field K]

/-- The linear factor `z − b` expanded at `z = b + X` is `X`. -/
theorem coe_X_sub_C_comp (b : K) :
    (((Polynomial.X - Polynomial.C b).comp (Polynomial.X + Polynomial.C b) : K[X]) :
      PowerSeries K) = PowerSeries.X := by
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
    Polynomial.coe_X]

/-- Dividing a simple-pole representative by the unit `U`. -/
theorem inclusion_X_mul_of_scaled (S : LaurentSeries K) (U A : PowerSeries K)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (hA : inclusion (PowerSeries.X * U) * S = inclusion A) :
    S * inclusion PowerSeries.X = inclusion (U⁻¹ * A) := by
  have hUU : inclusion U⁻¹ * inclusion U = (1 : LaurentSeries K) := by
    rw [← map_mul, PowerSeries.inv_mul_cancel U hU, map_one]
  rw [map_mul, ← hA, map_mul]
  calc S * inclusion PowerSeries.X
      = (inclusion U⁻¹ * inclusion U) * (inclusion PowerSeries.X * S) := by
        rw [hUU, one_mul, mul_comm]
    _ = inclusion U⁻¹ * (inclusion PowerSeries.X * inclusion U * S) := by ring

variable [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **E3 (minimal hypotheses).** The exact `hsimple` clause of 221 at a simple hard channel root
`b` of the actual 031 shift, from E2 on the 209 dictionary path. -/
theorem hsimple_of_hard_cut_min (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A := by
  obtain ⟨A, hA⟩ := actual_source_hard_cut_simple_pole_min G
    (kOf (SourceShiftSoft.shiftSeries p a b)) (SourceShiftSoft.shiftSeries p a b none) (N + 2)
    hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut
  refine ⟨U⁻¹ * A, ?_⟩
  rw [map_mul, ActualShiftHalfParent209.actual_shift_source_dictionary,
    SourceShiftSoft.εr_algebraMap, coe_X_sub_C_comp]
  exact inclusion_X_mul_of_scaled _ U A hU hA

set_option linter.unusedVariables false in
/-- **E3 (packet statement).** E2's hypotheses at `q := kOf (shiftSeries p a b)`,
`Q := shiftSeries p a b none`, `n := N + 2`; `hTle`, `hsymm`, `hKnull`, `hPnull`, `hConserve`
are part of the requested interface but are not used; see `hsimple_of_hard_cut_min`. -/
theorem hsimple_of_hard_cut (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length) (hTle : T.length ≤ (N + 2) - 3)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0)
    (hConserve : total (((1 :: hardLabels (N + 2)).map
      (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) +
        atZero (SourceShiftSoft.shiftSeries p a b none) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A :=
  hsimple_of_hard_cut_min G p a b hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut

end

/-! ### I. Restriction to proper hard channels (`|{1,…,n−2} \ T| ≥ 2`)

For `|T| = n − 3` the marked hard channel is a soft channel `{1,…,n−2} \ {x}`; with null legs,
null parent and conservation its cut forces the mixed mass of `J = {x}` to vanish, so
`MixedGenericAll` and `hcut` cannot hold together there (the paper treats that boundary case
separately). The statements above remain true but are vacuous for that length. The corollaries
below carry the explicit bound `T.length + 4 ≤ n`, i.e. `|{1,…,n−2} \ T| ≥ 2`; every physical
cyclic channel of the hard word (027 `civs`, odd length `≤ (n − 2) − 3`) satisfies it. -/

section

/-- `T.length + 4 ≤ n` says that the complement of the hard channel `T` in the hard labels has at
least two elements. -/
theorem two_le_compl_card_iff {n : ℕ} {T : List ℕ} (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    2 ≤ (Finset.Icc 1 (n - 2) \ T.toFinset).card ↔ T.length + 4 ≤ n := by
  rw [card_Icc_sdiff (toFinset_subset_Icc hTb), List.toFinset_card_of_nodup hTnd]
  omega

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **E1 on proper hard channels** (`T.length + 4 ≤ n` in place of `T.length ≤ n − 3`). -/
theorem scaled_column_specializes_proper (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hT4 : T.length + 4 ≤ n)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (beta : List ℕ) (hbeta : beta ∈ columns n) :
    ∃ c : K, CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta) c :=
  scaled_column_specializes G q Q n hn hn4 T hTnd hTb hTodd hT3 (by omega) hsymm hKnull hPnull
    hConserve hhard hmixed U hU hcut beta hbeta

/-- **E2 on proper hard channels** (`T.length + 4 ≤ n` in place of `T.length ≤ n − 3`). -/
theorem actual_source_hard_cut_simple_pole_proper (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hT3 : 3 ≤ T.length) (hT4 : T.length + 4 ≤ n)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, inclusion (PowerSeries.X * U) * sourceAlong G q Q n = inclusion A :=
  actual_source_hard_cut_simple_pole G q Q n hn hn4 T hTnd hTb hTodd hT3 (by omega) hsymm hKnull
    hPnull hConserve hhard hmixed U hU hcut

/-- **E3 on proper hard channels** (`T.length + 4 ≤ N + 2` in place of `T.length ≤ (N + 2) − 3`). -/
theorem hsimple_of_hard_cut_proper (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (b : K) (hn : Even (N + 2)) (hn4 : 4 ≤ N + 2)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ (N + 2) - 2)
    (hTodd : Odd T.length) (hT3 : 3 ≤ T.length) (hT4 : T.length + 4 ≤ N + 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ (N + 2) - 2 →
      Matrix.toBilin' G (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
        (atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero (SourceShiftSoft.shiftSeries p a b none))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) = 0)
    (hConserve : total (((1 :: hardLabels (N + 2)).map
      (kOf (SourceShiftSoft.shiftSeries p a b))).map atZero) +
        atZero (SourceShiftSoft.shiftSeries p a b none) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i)) (N + 2) T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G)
      (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a b) i))
      (atZero (SourceShiftSoft.shiftSeries p a b none)) (N + 2))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, SourceShiftSoft.εr b
      (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A :=
  hsimple_of_hard_cut G p a b hn hn4 T hTnd hTb hTodd hT3 (by omega) hsymm hKnull hPnull
    hConserve hhard hmixed U hU hcut

end

end

end YMEYM.HardChannelSimplePole223
