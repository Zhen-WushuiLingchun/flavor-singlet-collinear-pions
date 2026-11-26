import YMEYM.HardCutResidueFormula229

/-!
# 254 — the actual disk source is regular on the soft-boundary divisor

The soft-boundary divisor of the actual 029 disk source is the hard channel of size `n − 3`,
`T = {1, …, n−2} ∖ {j}`: by conservation and nullness its endpoint mass is
`B(Σ_T k, Σ_T k) = B(P + k_j, P + k_j) = 2 B(k_j, P) = s_{jP}`. On this hyperplane the frozen
theorems do not apply: 223 needs `T.length + 4 ≤ n` in its proper form and, in every form,
`MixedGenericAll`, which is false there (`J = {j}`: `B(k_j + ½P, k_j + ½P) = B(k_j, P) = 0`).

Along a power-series momentum path on which `T` goes on shell simply
(`seriesMetric G (Σ_T q) (Σ_T q) = X * U`, `U(0) ≠ 0`), with null hard legs and null parent and
momentum conservation at the endpoint, every other hard channel off-shell
(`HardGenericExcept … T`, 223) and every mixed channel `J + ½P` with `2 ≤ |J| ≤ n − 4` off-shell
(`MixedGenericMid`, new here; these are exactly the mixed denominators of the actual columns),
**every actual `Cvec` column is regular** and hence the actual polynomial-period disk source
`sourceAlong G q Q n` has no pole at all.

Mechanism (per column, no cancellation between columns): in a column where `T` is a contiguous
block of `1 :: β` it is a child of the top three-block split, and the 026 cut limit is
`−numer(T₀) · numer(w₀)` with the contracted three-letter endpoint word `w₀ = [Σ T₀, k_x, ½P]`
(`T` a prefix, `x` the last letter) or `[k_1, Σ T₀, ½P]` (`T = β`). By `numer_three` and the
identity `B(v + ½P, v + ½P) = ½ B(P + v, P + v) + ½ B(v, v) − ¼ B(P, P)` its value is
`−½ s_T(0) = 0`. In the other columns the numerator itself is regular.

The same mechanism at the level of 229's explicit endpoint objects: every 229 `cutColumn` of the
boundary channel vanishes and 229's open `NonCyclicCutVanishing G q Q n T` holds for
`T.length + 3 = n` from the endpoint kinematics alone (section G; 229's own bridge
`source_regular_of_cut_vanishing` needs `MixedGenericAll` and does not apply here, section F).
The companion module `SoftBoundaryFamily254` shows that the hypotheses are satisfiable for every
even `n ≥ 6` and every boundary channel.

No paper statement is proved here and Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.SoftBoundaryCut254

noncomputable section

open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open ActualSourceCutSpecialization203 CayleyPoleFactorization CayleyMarkedCut CayleyCurrentCut
open PositionalDenominatorDictionary220 HardChannelSimplePole223

/-! ### A. Mixed genericity away from the boundary, and the interval classification -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Every mixed half-parent channel `J + ½P` with `2 ≤ |J| ≤ n − 4` is off-shell. These are
exactly the mixed channels that occur as denominators of the actual columns; the two mixed
channels `J = {j}` and `J = {1,…,n−2} ∖ {j}` forced on shell by the soft boundary are not
included. -/
def MixedGenericMid (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) : Prop :=
  ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - 2) → 2 ≤ J.card → J.card + 4 ≤ n →
    B ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ((∑ i ∈ J, k i) + (1 / 2 : K) • P) ≠ 0

/-- 223's `MixedGenericAll` implies `MixedGenericMid`. -/
theorem mixedGenericMid_of_all (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hmixed : MixedGenericAll B k P n) : MixedGenericMid B k P n := by
  intro J hJ h2 h4
  apply hmixed J hJ
  · exact Finset.card_pos.mp (by omega)
  · intro h
    have hc := congrArg Finset.card h
    rw [Nat.card_Icc] at hc
    omega

/-- The list form of `MixedGenericMid`. -/
theorem mixed_mid_list_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hmixed : MixedGenericMid B k P n) {L : List ℕ} (hL : L.Nodup)
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) (h2 : 2 ≤ L.length) (h4 : L.length + 4 ≤ n) :
    B ((L.map k).sum + (1 / 2 : K) • P) ((L.map k).sum + (1 / 2 : K) • P) ≠ 0 := by
  rw [sum_map_eq_finset k hL]
  apply hmixed _ (toFinset_subset_Icc hb)
  · rw [List.toFinset_card_of_nodup hL]; exact h2
  · rw [List.toFinset_card_of_nodup hL]; exact h4

/-- **The interval classification with `MixedGenericMid`** (223 `interval_label_ne_zero` with
the weaker mixed hypothesis; same proof). Every infix `T'` of `1 :: beta ++ [n − 1]` with
`3 ≤ |T'| ≤ n − 3` whose letters are not a permutation of `T` has nonzero endpoint norm. -/
theorem interval_label_ne_zero_mid (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (f : ℕ → V) (n : ℕ) (hn : 4 ≤ n) (hfk : ∀ i, 1 ≤ i → i ≤ n - 2 → f i = k i)
    (hfP : f (n - 1) = (1 / 2 : K) • P) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept B k n T.toFinset) (hmixed : MixedGenericMid B k P n)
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
    exact mixed_mid_list_ne_zero B k P n hmixed hSnd hSb (by omega) (by omega)

end

/-! ### B. Positional regularity of the actual column word (223 section E with `MixedGenericMid`) -/

section

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interval classification for the actual endpoint legs `atZero ∘ legS q Q n`
(223 `good_column_interval` with `MixedGenericMid`; same proof). -/
theorem good_column_interval_mid (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) (T' : List ℕ)
    (hT' : T' <:+: 1 :: beta ++ [n - 1]) (h3 : 3 ≤ T'.length) (hlen : T'.length ≤ n - 3)
    (hperm : ¬ T'.Perm T) :
    Good G (T'.map (legS q Q n)) := by
  unfold Good
  rw [List.map_map]
  exact interval_label_ne_zero_mid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q)
    (fun i => atZero (legS q Q n i)) n hn4 (fun i h1 h2 => endpoint_hard q Q n h1 h2)
    (endpoint_half q Q n hn4) T hTnd hhard hmixed beta hbeta T' hT' h3 hlen hperm

/-- **Block case** (223 `cutGood_column_block` with `MixedGenericMid`; same proof). -/
theorem cutGood_column_block_mid (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) (L₁ I R : List ℕ)
    (hsplit : 1 :: beta = L₁ ++ I ++ R) (hIT : I.Perm T) :
    CutGood G ((1 :: beta ++ [n - 1]).map (legS q Q n)) L₁.length I.length := by
  intro j u hocc h3 _ hlen hne
  obtain ⟨T', hT'occ, rfl⟩ := exists_label_of_occurs_map _ _ hocc
  simp only [List.length_map] at h3 hlen hne
  rw [column_word_length hn4 hbeta] at hlen
  refine good_column_interval_mid G q Q n hn4 T hTnd hhard hmixed hbeta T'
    (occurs_infix hT'occ) h3 (by omega) ?_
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

/-- **Non-block case** (223 `intervalGood_column_nonblock` with `MixedGenericMid`; same
proof). -/
theorem intervalGood_column_nonblock_mid (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n))
    (hblock : ¬ ∃ L₁ I R : List ℕ, 1 :: beta = L₁ ++ I ++ R ∧ I.Perm T) :
    IntervalGood G ((1 :: beta ++ [n - 1]).map (legS q Q n))
      (((1 :: beta ++ [n - 1]).map (legS q Q n)).length - 2) := by
  intro u hu h3 hlen _
  obtain ⟨T', hT', rfl⟩ := List.infix_map_iff.mp hu
  simp only [List.length_map] at h3 hlen
  rw [column_word_length hn4 hbeta] at hlen
  refine good_column_interval_mid G q Q n hn4 T hTnd hhard hmixed hbeta T' hT' h3 (by omega) ?_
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

/-! ### C. The contracted three-letter vertex vanishes on the soft boundary -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **The half-parent vertex identity** (no symmetry, nullness or conservation used):
`B(v + ½P, v + ½P) = ½ B(P + v, P + v) + ½ B(v, v) − ¼ B(P, P)`. -/
theorem half_vertex_identity (B : LinearMap.BilinForm K V) (v P : V) :
    B (v + (1 / 2 : K) • P) (v + (1 / 2 : K) • P) =
      (1 / 2 : K) * B (P + v) (P + v) + (1 / 2 : K) * B v v - (1 / 4 : K) * B P P := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- On the soft boundary the half-parent vertex vanishes: null `v`, null `P` and
`B(P + v, P + v) = 0` give `B(v + ½P, v + ½P) = 0`. -/
theorem half_vertex_zero (B : LinearMap.BilinForm K V) (v P : V) (hv : B v v = 0)
    (hP : B P P = 0) (hvP : B (P + v) (P + v) = 0) :
    B (v + (1 / 2 : K) • P) (v + (1 / 2 : K) • P) = 0 := by
  rw [half_vertex_identity, hv, hP, hvP]
  ring

/-- The contracted endpoint word `[u, v, ½P]` of a prefix cut (`u = Σ T₀`, `v = k_x`) has zero
amputated numerator when `u + v + P = 0` and `u, v, P` are null. -/
theorem numer_prefix_contracted_zero (B : LinearMap.BilinForm K V) (u v P : V)
    (hu : B u u = 0) (hv : B v v = 0) (hP : B P P = 0) (hsum : u + v + P = 0) :
    numer B [u, v, (1 / 2 : K) • P] = 0 := by
  have hu' : u = -(P + v) := by
    rw [eq_neg_iff_add_eq_zero]
    have e : u + (P + v) = u + v + P := by abel
    rw [e]
    exact hsum
  have hvP : B (P + v) (P + v) = 0 := by
    rw [hu'] at hu
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hu
  have hw : u + (1 / 2 : K) • P = -(v + (1 / 2 : K) • P) := by
    rw [eq_neg_iff_add_eq_zero]
    have h2 : (1 / 2 : K) • P + (1 / 2 : K) • P = P := half_add_half P
    have e : u + (1 / 2 : K) • P + (v + (1 / 2 : K) • P) =
        u + v + ((1 / 2 : K) • P + (1 / 2 : K) • P) := by abel
    rw [e, h2]
    exact hsum
  rw [numer_three, hw]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [half_vertex_zero B v P hv hP hvP, neg_zero]

/-- The contracted endpoint word `[v, u, ½P]` of the cut `T = β` (`v = k₁`, `u = Σ T₀`) has zero
amputated numerator when `v + u + P = 0` and `u, v, P` are null. -/
theorem numer_interval_contracted_zero (B : LinearMap.BilinForm K V) (v u P : V)
    (hu : B u u = 0) (hv : B v v = 0) (hP : B P P = 0) (hsum : v + u + P = 0) :
    numer B [v, u, (1 / 2 : K) • P] = 0 := by
  have hu' : u = -(P + v) := by
    rw [eq_neg_iff_add_eq_zero]
    have e : u + (P + v) = v + u + P := by abel
    rw [e]
    exact hsum
  have hvP : B (P + v) (P + v) = 0 := by
    rw [hu'] at hu
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hu
  rw [numer_three, half_vertex_zero B v P hv hP hvP, neg_zero]

end

/-! ### D0. The two block positions of the soft-boundary channel -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Prefix position** `1 :: beta = I ++ [x]` (the missing label `x` is the last letter of the
column): the 026 cut limit `−numer(I₀) · numer([Σ I₀, k_x, ½P])` vanishes. -/
theorem boundary_prefix_case (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (I : List ℕ)
    (hIodd : (I.map (legS q Q n)).length % 2 = 1) (hI3 : 3 ≤ (I.map (legS q Q n)).length)
    (hIl3 : I.length + 3 = n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutI : seriesMetric G (I.map (legS q Q n)).sum (I.map (legS q Q n)).sum =
      PowerSeries.X * U)
    (hprop : prop (metric G) ((I.map (legS q Q n)).map lift) = inclusion (PowerSeries.X * U))
    (hu0 : ((I.map (legS q Q n)).map atZero).sum = (I.map (fun i => atZero (q i))).sum)
    (hu : Matrix.toBilin' G (I.map (fun i => atZero (q i))).sum
      (I.map (fun i => atZero (q i))).sum = 0)
    {beta : List ℕ}
    (hcol : ((1 :: beta).map (fun i => atZero (q i))).sum + atZero Q = 0)
    (hbd : ∀ i ∈ 1 :: beta, 1 ≤ i ∧ i ≤ n - 2)
    (R : List ℕ) (hsplit : 1 :: beta = [] ++ I ++ R)
    (hW : 1 :: beta ++ [n - 1] = [] ++ I ++ (R ++ [n - 1]))
    (hlen : ([] : List ℕ).length + I.length + R.length + 1 = n - 1)
    (hgood : CutGood G ((1 :: beta ++ [n - 1]).map (legS q Q n)) ([] : List ℕ).length
      I.length) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      numer (metric G) (((1 :: beta ++ [n - 1]).map (legS q Q n)).map lift)) 0 := by
  have hR1 : R.length = 1 := by
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨x, rfl⟩ : ∃ x, R = [x] := by
    rcases R with _ | ⟨x, _ | ⟨y, R'⟩⟩
    · simp at hR1
    · exact ⟨x, rfl⟩
    · simp at hR1
  have hW0 : (1 :: beta ++ [n - 1]).map (legS q Q n) =
      I.map (legS q Q n) ++ ([x] ++ [n - 1]).map (legS q Q n) := by
    rw [hW, List.nil_append, List.map_append]
  rw [hW0] at hgood
  have hgood' : CutGood G (I.map (legS q Q n) ++ ([x] ++ [n - 1]).map (legS q Q n)) 0
      (I.map (legS q Q n)).length := by
    simpa only [List.length_nil, List.length_map] using hgood
  have hpos := cutGood_posGood G _ _ hgood'
  have hR : (([x] ++ [n - 1]).map (legS q Q n)).length % 2 = 0 := by
    simp
  have hR2 : 2 ≤ (([x] ++ [n - 1]).map (legS q Q n)).length := by
    simp
  have h := cut_specializes' G (I.map (legS q Q n)) (([x] ++ [n - 1]).map (legS q Q n))
    hIodd hI3 hR hR2 hpos U hU hcutI
  rw [hprop] at h
  have hx : x ∈ 1 :: beta := by
    rw [hsplit]
    simp
  have hxb := hbd x hx
  have hsplit' : 1 :: beta = I ++ [x] := by simpa using hsplit
  have hsum : (I.map (fun i => atZero (q i))).sum + atZero (q x) + atZero Q = 0 := by
    rw [hsplit'] at hcol
    simpa only [List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] using hcol
  have hword : ((I.map (legS q Q n)).map atZero).sum ::
      (([x] ++ [n - 1]).map (legS q Q n)).map atZero =
      [(I.map (fun i => atZero (q i))).sum, atZero (q x), (1 / 2 : K) • atZero Q] := by
    rw [hu0]
    simp only [List.singleton_append, List.map_cons, List.map_nil]
    rw [endpoint_hard q Q n hxb.1 hxb.2, endpoint_half q Q n hn4]
  have hzero : numer (Matrix.toBilin' G) (((I.map (legS q Q n)).map atZero).sum ::
      (([x] ++ [n - 1]).map (legS q Q n)).map atZero) = 0 := by
    rw [hword]
    exact numer_prefix_contracted_zero _ _ _ _ hu (hKnull x hxb.1 hxb.2) hPnull hsum
  rw [hzero, mul_zero] at h
  rw [hW0]
  exact h

/-- **Position one** `1 :: beta = [a] ++ I` (the missing label is `a = 1`): the 026 interval cut
limit `−numer(I₀) · numer([k_a, Σ I₀, ½P])` vanishes. -/
theorem boundary_interval_case (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (I : List ℕ)
    (hIodd : (I.map (legS q Q n)).length % 2 = 1) (hI3 : 3 ≤ (I.map (legS q Q n)).length)
    (hIl3 : I.length + 3 = n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutI : seriesMetric G (I.map (legS q Q n)).sum (I.map (legS q Q n)).sum =
      PowerSeries.X * U)
    (hprop : prop (metric G) ((I.map (legS q Q n)).map lift) = inclusion (PowerSeries.X * U))
    (hu0 : ((I.map (legS q Q n)).map atZero).sum = (I.map (fun i => atZero (q i))).sum)
    (hu : Matrix.toBilin' G (I.map (fun i => atZero (q i))).sum
      (I.map (fun i => atZero (q i))).sum = 0)
    {beta : List ℕ}
    (hcol : ((1 :: beta).map (fun i => atZero (q i))).sum + atZero Q = 0)
    (hbd : ∀ i ∈ 1 :: beta, 1 ≤ i ∧ i ≤ n - 2)
    (a : ℕ) (L₀ R : List ℕ) (hsplit : 1 :: beta = a :: L₀ ++ I ++ R)
    (hW : 1 :: beta ++ [n - 1] = a :: L₀ ++ I ++ (R ++ [n - 1]))
    (hlen : (a :: L₀).length + I.length + R.length + 1 = n - 1)
    (hgood : CutGood G ((1 :: beta ++ [n - 1]).map (legS q Q n)) (a :: L₀).length I.length) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      numer (metric G) (((1 :: beta ++ [n - 1]).map (legS q Q n)).map lift)) 0 := by
  have hIo : I.length % 2 = 1 := by simpa using hIodd
  simp only [List.length_cons] at hlen
  have hL0 : L₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hL0
  subst hR0
  have hWa : (1 :: beta ++ [n - 1]).map (legS q Q n) =
      legS q Q n a :: ([] : List ℕ).map (legS q Q n) ++ I.map (legS q Q n) ++
        ([] ++ [n - 1]).map (legS q Q n) := by
    rw [hW]
    simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.append_assoc]
  rw [hWa] at hgood
  have hb : (legS q Q n a :: ([] : List ℕ).map (legS q Q n) ++ I.map (legS q Q n) ++
      ([] ++ [n - 1]).map (legS q Q n)).length % 2 = 1 := by
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
    omega
  have hgood' : CutGood G (legS q Q n a :: ([] : List ℕ).map (legS q Q n) ++
      I.map (legS q Q n) ++ ([] ++ [n - 1]).map (legS q Q n))
      ((([] : List ℕ).map (legS q Q n)).length + 1) (I.map (legS q Q n)).length := by
    simpa only [List.length_cons, List.length_map] using hgood
  have hpos := posGood_rotated_of_cutGood G _ _ _ _ hb hgood'
  have h := cut_specializes_interval G _ _ _ _ hIodd hI3 hb hpos U hU hcutI
  rw [hprop] at h
  have ha : a ∈ 1 :: beta := by
    rw [hsplit]
    simp
  have hab := hbd a ha
  have hsplit' : 1 :: beta = a :: I := by simpa using hsplit
  have hsum : atZero (q a) + (I.map (fun i => atZero (q i))).sum + atZero Q = 0 := by
    rw [hsplit'] at hcol
    simpa only [List.map_cons, List.sum_cons, add_assoc] using hcol
  have hword : (legS q Q n a :: ([] : List ℕ).map (legS q Q n) ++
      [(I.map (legS q Q n)).sum] ++ ([] ++ [n - 1]).map (legS q Q n)).map atZero =
      [atZero (q a), (I.map (fun i => atZero (q i))).sum, (1 / 2 : K) • atZero Q] := by
    simp only [List.map_nil, List.nil_append, List.cons_append, List.map_cons]
    rw [endpoint_hard q Q n hab.1 hab.2, endpoint_half q Q n hn4, ← zero_sum, hu0]
  have hzero : numer (Matrix.toBilin' G) ((legS q Q n a :: ([] : List ℕ).map (legS q Q n) ++
      [(I.map (legS q Q n)).sum] ++ ([] ++ [n - 1]).map (legS q Q n)).map atZero) = 0 := by
    rw [hword]
    exact numer_interval_contracted_zero _ _ _ _ hu (hKnull a hab.1 hab.2) hPnull hsum
  rw [hzero, mul_zero] at h
  rw [hWa]
  exact h

end

/-! ### D. Every actual column is regular on the soft boundary -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint sum of a hard word through the equal-split legs. -/
theorem endpoint_hard_word_sum (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    {L : List ℕ} (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) :
    ((L.map (legS q Q n)).map atZero).sum = (L.map (fun i => atZero (q i))).sum := by
  rw [legS_map_hard q Q n hb, List.map_map]
  rfl

omit [CharZero K] in
/-- The simple cut makes the endpoint mass of `T` vanish. -/
theorem endpoint_cut_mass (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (T : List ℕ)
    (U : PowerSeries K) (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    Matrix.toBilin' G (T.map (fun i => atZero (q i))).sum (T.map (fun i => atZero (q i))).sum
      = 0 := by
  have hz := congrArg PowerSeries.constantCoeff hcut
  rw [metric_zero, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hz
  have hs : atZero (T.map q).sum = (T.map (fun i => atZero (q i))).sum := by
    rw [← zero_sum, List.map_map]
    rfl
  rw [hs] at hz
  exact hz

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Endpoint conservation read on a column word `1 :: beta`. -/
theorem endpoint_column_conserve (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    {beta : List ℕ} (hbeta : beta.Perm (hardLabels n)) :
    ((1 :: beta).map (fun i => atZero (q i))).sum + atZero Q = 0 := by
  rw [((hbeta.cons 1).map _).sum_eq]
  exact conserve_sum q Q n hConserve

/-- **Every actual column times the boundary mass tends to zero.** On the soft-boundary cut
`T` (`T.length + 3 = n`), `inclusion (X * U) * Cvec β` specializes to `0` for every column. -/
theorem boundary_column_specializes_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (beta : List ℕ) (hbeta : beta ∈ columns n) :
    CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta) 0 := by
  have hn4 : 4 ≤ n := by omega
  have hbp : beta.Perm (hardLabels n) := List.mem_permutations'.mp hbeta
  have hne : n % 2 = 0 := Nat.even_iff.mp hn
  have hTo : T.length % 2 = 1 := by omega
  have hT3 : 3 ≤ T.length := by omega
  have hT0 := endpoint_cut_mass G q T U hcut
  have hcol := endpoint_column_conserve q Q n hConserve hbp
  have hbd := column_bounds hn4 hbp
  rw [Cvec_eq_column_numer G q Q n hn4 hbp]
  by_cases hblock : ∃ L₁ I R : List ℕ, 1 :: beta = L₁ ++ I ++ R ∧ I.Perm T
  · obtain ⟨L₁, I, R, hsplit, hIT⟩ := hblock
    have hgood := cutGood_column_block_mid G q Q n hn4 T hTnd hhard hmixed hbp L₁ I R hsplit hIT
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
    have hu0 : ((I.map (legS q Q n)).map atZero).sum = (I.map (fun i => atZero (q i))).sum :=
      endpoint_hard_word_sum q Q n hIb
    have hu : Matrix.toBilin' G (I.map (fun i => atZero (q i))).sum
        (I.map (fun i => atZero (q i))).sum = 0 := by
      rw [((hIT.map _).sum_eq)]
      exact hT0
    rcases L₁ with _ | ⟨a, L₀⟩
    · exact boundary_prefix_case G q Q n hn4 hKnull hPnull I hIodd hI3 (by omega) U hU hcutI
        hprop hu0 hu hcol hbd R hsplit hW hlen hgood
    · exact boundary_interval_case G q Q n hn4 hKnull hPnull I hIodd hI3 (by omega) U hU hcutI
        hprop hu0 hu hcol hbd a L₀ R hsplit hW hlen hgood
  · -- `T` is not a contiguous block: the column numerator itself is regular
    have hr := intervalGood_column_nonblock_mid G q Q n hn4 T hTnd hTb hhard hmixed hbp hblock
    have hnum := numerator_specializes_infix G _ hr
    have hd : CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U)) (0 : K) :=
      ⟨PowerSeries.X * U, rfl, by simp⟩
    have h := CayleySoftRegular.specializes_mul hd hnum
    rw [zero_mul] at h
    exact h

end

/-! ### E. The actual disk source is regular on the soft boundary -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Every actual column is regular on the soft boundary**: `Cvec β` is a power series. -/
theorem boundary_column_regular (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (beta : List ℕ) (hbeta : beta ∈ columns n) :
    ∃ A : PowerSeries K,
      DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta = inclusion A :=
  regular_of_scaled_zero _ U hU
    (boundary_column_specializes_zero G q Q n hn hn6 T hTnd hTb hTlen hKnull hPnull hConserve
      hhard hmixed U hU hcut beta hbeta)

/-- **The actual polynomial-period disk source has no pole on the soft-boundary divisor.**
Along a power-series path on which the hard channel `T` of size `n − 3` (the complement of one
hard label `j`, mass `s_{jP}` at the endpoint) goes on shell simply, with null legs, null parent
and conservation at the endpoint, every other hard channel off-shell and every mixed channel
`J + ½P` with `2 ≤ |J| ≤ n − 4` off-shell, `sourceAlong G q Q n` is a power series. -/
theorem actual_source_soft_boundary_regular (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, sourceAlong G q Q n = inclusion A := by
  have hS := scaled_source_specializes G q Q n (inclusion (PowerSeries.X * U))
    (fun _ => (0 : K))
    (fun beta hbeta => boundary_column_specializes_zero G q Q n hn hn6 T hTnd hTb hTlen hKnull
      hPnull hConserve hhard hmixed U hU hcut beta hbeta)
  have hz : ∀ (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K),
      diskSourceCanonical n s P2 (fun _ => (0 : K)) = 0 := by
    intro s P2
    simp [diskSourceCanonical]
  rw [hz] at hS
  exact regular_of_scaled_zero _ U hU hS

/-- The same regularity in the scaled form of 223 (`inclusion (X * U) * sourceAlong` is a power
series with zero constant term): the soft-boundary analogue of 223 E2 together with the vanishing
of its residue. -/
theorem scaled_source_soft_boundary_zero (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericMid (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) * sourceAlong G q Q n) 0 := by
  have hS := scaled_source_specializes G q Q n (inclusion (PowerSeries.X * U))
    (fun _ => (0 : K))
    (fun beta hbeta => boundary_column_specializes_zero G q Q n hn hn6 T hTnd hTb hTlen hKnull
      hPnull hConserve hhard hmixed U hU hcut beta hbeta)
  have hz : ∀ (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K),
      diskSourceCanonical n s P2 (fun _ => (0 : K)) = 0 := by
    intro s P2
    simp [diskSourceCanonical]
  rw [hz] at hS
  exact hS

end


/-! ### F. Why 223 does not apply: `MixedGenericAll` is false on the soft boundary -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- On the soft boundary (null `k_j` and `P`, conservation, null `Σ_{hard ∖ {j}} k`) the mixed
singleton channel `{j} + ½P` is on shell: `B(k_j + ½P, k_j + ½P) = ½ B(P + k_j, P + k_j) = 0`. -/
theorem soft_boundary_mixed_singleton_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 2))
    (hkj : B (k j) (k j) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (hcut0 : B (∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i)
      (∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i) = 0) :
    B ((∑ i ∈ ({j} : Finset ℕ), k i) + (1 / 2 : K) • P)
      ((∑ i ∈ ({j} : Finset ℕ), k i) + (1 / 2 : K) • P) = 0 := by
  rw [Finset.sum_singleton]
  apply half_vertex_zero B (k j) P hkj hP
  have hsplit := Finset.add_sum_erase (Finset.Icc 1 (n - 2)) k hj
  have hPk : P + k j = -(∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i) := by
    rw [eq_neg_iff_add_eq_zero]
    rw [← hsplit] at hcons
    have e : P + k j + ∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i =
        k j + ∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i + P := by abel
    rw [e]
    exact hcons
  rw [hPk]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact hcut0

/-- **223's `MixedGenericAll` is false on the soft boundary** (the witness is `J = {j}`), so none of
the 223/225 hard-cut theorems can be applied to the channel `T = hard ∖ {j}`. -/
theorem soft_boundary_not_mixedGenericAll (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n j : ℕ) (hn : 4 ≤ n) (hj : j ∈ Finset.Icc 1 (n - 2))
    (hkj : B (k j) (k j) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (hcut0 : B (∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i)
      (∑ i ∈ (Finset.Icc 1 (n - 2)).erase j, k i) = 0) :
    ¬ MixedGenericAll B k P n := by
  intro h
  refine h {j} (Finset.singleton_subset_iff.mpr hj) (Finset.singleton_nonempty j) ?_
    (soft_boundary_mixed_singleton_zero B k P n j hj hkj hP hcons hcut0)
  intro heq
  have hc := congrArg Finset.card heq
  rw [Finset.card_singleton, Nat.card_Icc] at hc
  omega

end


/-! ### G. The 229 cut value vanishes on the soft boundary (endpoint statement, no genericity) -/

section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open HardCutResidueFormula229 (k0 cutColumn cutColumn_block cutColumn_nonblock
  column_word_nodup_of_mem NonCyclicCutVanishing)

omit [CharZero K] in
/-- The canonical source only reads its column function on `columns n`. -/
theorem diskSourceCanonical_eq_zero_of_columns (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (C : List ℕ → K) (hC : ∀ r ∈ columns n, C r = 0) :
    diskSourceCanonical n s P2 C = 0 := by
  have h1 : ((columns n).map fun r => K3row n s r * C r) = (columns n).map fun _ => (0 : K) :=
    List.map_congr_left (fun r hr => by rw [hC r hr, mul_zero])
  have h2 : ∀ r, ((columns n).map fun r' => P2 r r' * C r') =
      (columns n).map fun _ => (0 : K) :=
    fun r => List.map_congr_left (fun r' hr' => by rw [hC r' hr', mul_zero])
  unfold diskSourceCanonical
  simp [h1, h2]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- On hard labels the 229 endpoint legs are the endpoint hard momenta. -/
theorem k0_map_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    {L : List ℕ} (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) :
    L.map (k0 q Q n) = L.map (fun i => atZero (q i)) :=
  List.map_congr_left (fun i hi => endpoint_hard q Q n (hb i hi).1 (hb i hi).2)

/-- **Every 229 cut column vanishes on the soft boundary.** For a hard list `T` with
`T.length + 3 = n` whose endpoint mass vanishes, at an endpoint with null legs, null parent and
conservation, `cutColumn (toBilin' G) (k0 q Q n) n T r = 0` for every column `r`: at a block column
the second factor is the numerator of the contracted three-letter word `[Σ τ₀, k_x, ½P]` or
`[k₁, Σ τ₀, ½P]`, which is `−½ s_T(0) = 0`. No genericity is used. -/
theorem cutColumn_soft_boundary_zero (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n)
    (T : List ℕ) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hT0 : Matrix.toBilin' G (T.map (fun i => atZero (q i))).sum
      (T.map (fun i => atZero (q i))).sum = 0)
    (r : List ℕ) (hr : r ∈ columns n) :
    cutColumn (Matrix.toBilin' G) (k0 q Q n) n T r = 0 := by
  have hbp : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hbd := column_bounds hn4 hbp
  have hcol := endpoint_column_conserve q Q n hConserve hbp
  have hTne : T ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hTlen
    omega
  by_cases hb : ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T
  · obtain ⟨L₁, τ, R, hw, hτ⟩ := hb
    rw [cutColumn_block _ _ hTne (column_word_nodup_of_mem hn4 hr) hw hτ]
    have hτb : ∀ i ∈ τ, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hτ.subset hi)
    have hτk := k0_map_hard q Q n hτb
    have hu : Matrix.toBilin' G (τ.map (fun i => atZero (q i))).sum
        (τ.map (fun i => atZero (q i))).sum = 0 := by
      rw [(hτ.map _).sum_eq]
      exact hT0
    have hτl : τ.length + 3 = n := by rw [hτ.length_eq]; exact hTlen
    have hnτ : n - 1 ∉ τ := fun h => by
      have := hτb _ h
      omega
    have hlen : L₁.length + τ.length + R.length = n - 1 := by
      have h1 := congrArg List.length hw
      rw [column_word_length hn4 hbp] at h1
      simp only [List.length_append] at h1
      omega
    have hτne : τ ≠ [] := by
      rintro rfl
      simp only [List.length_nil] at hτl
      omega
    obtain ⟨τ', t, rfl⟩ : ∃ τ' t, τ = τ' ++ [t] := by
      rcases List.eq_nil_or_concat τ with h | ⟨τ', t, h⟩
      · exact absurd h hτne
      · exact ⟨τ', t, by rw [h, List.concat_eq_append]⟩
    rcases L₁ with _ | ⟨a, L₀⟩
    · -- prefix position: `R = [x, n − 1]`
      have hR2 : R.length = 2 := by
        simp only [List.length_nil, List.length_append, List.length_singleton] at hlen hτl
        omega
      obtain ⟨x, y, rfl⟩ : ∃ x y, R = [x, y] := by
        rcases R with _ | ⟨x, _ | ⟨y, _ | ⟨z, R'⟩⟩⟩
        · simp at hR2
        · simp at hR2
        · exact ⟨x, y, rfl⟩
        · simp at hR2
      have hw' : (1 :: r) ++ [n - 1] = ((τ' ++ [t]) ++ [x]) ++ [y] := by
        rw [hw]
        simp
      obtain ⟨hw1, hw2⟩ := List.append_inj' hw' rfl
      have hy : y = n - 1 := (List.singleton_inj.mp hw2).symm
      subst hy
      have hx : x ∈ 1 :: r := by
        rw [hw1]
        simp
      have hxb := hbd x hx
      have hsum : ((τ' ++ [t]).map (fun i => atZero (q i))).sum + atZero (q x) + atZero Q = 0 := by
        rw [hw1] at hcol
        simpa only [List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] using hcol
      have hword : ([] : List ℕ).map (k0 q Q n) ++ [((τ' ++ [t]).map (k0 q Q n)).sum] ++
          [x, n - 1].map (k0 q Q n) =
          [((τ' ++ [t]).map (fun i => atZero (q i))).sum, atZero (q x),
            (1 / 2 : K) • atZero Q] := by
        rw [hτk]
        simp only [List.map_nil, List.nil_append, List.map_cons, List.singleton_append]
        rw [HardCutResidueFormula229.k0_apply, HardCutResidueFormula229.k0_apply,
          endpoint_hard q Q n hxb.1 hxb.2, endpoint_half q Q n hn4]
      rw [hword, numer_prefix_contracted_zero _ _ _ _ hu (hKnull x hxb.1 hxb.2) hPnull hsum,
        mul_zero]
    · -- position one: `L₁ = [a]`, `R = [n − 1]`
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen hτl
      have hL0 : L₀ = [] ∨ R = [] := by
        rcases L₀ with _ | ⟨z, L₀'⟩
        · exact Or.inl rfl
        · right
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hlen
          omega
      rcases hL0 with rfl | rfl
      · have hR1 : R.length = 1 := by
          simp only [List.length_nil] at hlen
          omega
        obtain ⟨y, rfl⟩ : ∃ y, R = [y] := by
          rcases R with _ | ⟨y, _ | ⟨z, R'⟩⟩
          · simp at hR1
          · exact ⟨y, rfl⟩
          · simp at hR1
        have hw' : (1 :: r) ++ [n - 1] = (a :: (τ' ++ [t])) ++ [y] := by
          rw [hw]
          simp
        obtain ⟨hw1, hw2⟩ := List.append_inj' hw' rfl
        have hy : y = n - 1 := (List.singleton_inj.mp hw2).symm
        subst hy
        have ha : a ∈ 1 :: r := by
          rw [hw1]
          simp
        have hab := hbd a ha
        have hsum : atZero (q a) + ((τ' ++ [t]).map (fun i => atZero (q i))).sum + atZero Q = 0 := by
          rw [hw1] at hcol
          simpa only [List.map_cons, List.sum_cons, add_assoc] using hcol
        have hword : [a].map (k0 q Q n) ++ [((τ' ++ [t]).map (k0 q Q n)).sum] ++
            [n - 1].map (k0 q Q n) =
            [atZero (q a), ((τ' ++ [t]).map (fun i => atZero (q i))).sum,
              (1 / 2 : K) • atZero Q] := by
          rw [hτk]
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          rw [HardCutResidueFormula229.k0_apply, HardCutResidueFormula229.k0_apply,
            endpoint_hard q Q n hab.1 hab.2, endpoint_half q Q n hn4]
        rw [hword, numer_interval_contracted_zero _ _ _ _ hu (hKnull a hab.1 hab.2) hPnull hsum,
          mul_zero]
      · -- `R = []` would put the half-parent label `n − 1` into the marked block
        exfalso
        have hw' : (1 :: r) ++ [n - 1] = (a :: L₀ ++ τ') ++ [t] := by
          rw [hw]
          simp
        obtain ⟨-, hw2⟩ := List.append_inj' hw' rfl
        have ht : t = n - 1 := (List.singleton_inj.mp hw2).symm
        exact hnτ (by rw [← ht]; simp)
  · exact cutColumn_nonblock _ _ hb

/-- **229's open `NonCyclicCutVanishing` holds on the soft boundary** (`T.length + 3 = n`), from the
endpoint kinematics alone (null legs, null parent, conservation, zero endpoint mass of `T`). -/
theorem nonCyclicCutVanishing_soft_boundary (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n)
    (T : List ℕ) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTlen : T.length + 3 = n)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hT0 : Matrix.toBilin' G (T.map (fun i => atZero (q i))).sum
      (T.map (fun i => atZero (q i))).sum = 0) :
    NonCyclicCutVanishing G q Q n T := by
  unfold NonCyclicCutVanishing
  exact diskSourceCanonical_eq_zero_of_columns _ _ _ _
    (fun r hr => cutColumn_soft_boundary_zero G q Q n hn4 T hTb hTlen hKnull hPnull hConserve
      hT0 r hr)

end

end

end YMEYM.SoftBoundaryCut254
