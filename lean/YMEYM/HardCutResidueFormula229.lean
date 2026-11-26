import YMEYM.HardChannelSimplePole223

/-!
# 229 — the explicit hard-cut residue of the actual disk source (223 with values)

Component 223 proves that at a simple hard cut `T` (with endpoint genericity) every actual `Cvec`
column scaled by the cut mass `X * U` has *some* finite endpoint limit. The 026 cut theorems it
applies give the value. Here:

* K1/K2: the explicit column limits: `− numer(τ₀) · numer(L₁₀ ++ [Σ τ₀] ++ R₀)` when the column
  word `1 :: r ++ [n − 1] = L₁ ++ τ ++ R` contains a permutation `τ` of `T` as a contiguous block,
  `0` otherwise;
* K3: that block decomposition is unique (for `T ≠ []`);
* K4: the explicit column function `cutColumn` and the explicit limit of the scaled actual source
  `inclusion (X * U) * sourceAlong` (203 `scaled_source_specializes`);
* K5: the Laurent `X⁻¹` coefficient of the expanded actual 031 shift source at a root `b`
  (209 dictionary) is that limit divided by `U(0)`.

The result is an explicit finite expression in 029 rows, the endpoint polynomial period and
Cayley numerators. It is **not** identified with `− numer(T) · (contracted disk source) / U(0)`
(031 `hres`, `eq:gd-sewing`) for cyclic `T`, nor shown to vanish for non-cyclic `T` (node D2):
those identities are stated below as `Prop`s (`CyclicCutResidueIdentity`,
`NonCyclicCutVanishing`) and are **not proved**. Theorem 1 remains open.
Author-side development, not accepted. No paper statement is proved here.
-/

set_option autoImplicit false

namespace YMEYM.HardCutResidueFormula229

noncomputable section

open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open ActualSourceCutSpecialization203 CayleyPoleFactorization CayleyMarkedCut CayleyCurrentCut
open DiskActualPeriodSpecialization (actualPeriod)
open CayleySoftRegular (specializes_mul)
open HardChannelSimplePole223 (HardGenericExcept MixedGenericAll occurs_pos_eq_of_perm occurs_middle
  column_word_nodup column_word_length legS_map_hard Cvec_eq_column_numer cutGood_column_block
  intervalGood_column_nonblock)

/-! ### A. Abbreviations and list lemmas -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- The endpoint equal-split legs `k₀ i = atZero (legS q Q n i)` (hard legs `1..n−2`, `½Q` at
`n − 1, n`). -/
def k0 (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) : ℕ → ι → K :=
  fun i => atZero (legS q Q n i)

theorem k0_apply (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n i : ℕ) :
    k0 q Q n i = atZero (legS q Q n i) := rfl

theorem map_k0 (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (L : List ℕ) :
    (L.map (legS q Q n)).map atZero = L.map (k0 q Q n) := by
  rw [List.map_map]
  rfl

/-- The endpoint of the contracted interval word. -/
theorem contracted_interval (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n a : ℕ)
    (L₁ τ R : List ℕ) :
    (legS q Q n a :: L₁.map (legS q Q n) ++ [(τ.map (legS q Q n)).sum] ++
        R.map (legS q Q n)).map atZero =
      (a :: L₁).map (k0 q Q n) ++ [(τ.map (k0 q Q n)).sum] ++ R.map (k0 q Q n) := by
  simp only [List.map_append, List.map_cons, List.map_nil, map_k0, ← zero_sum, k0_apply]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The endpoint Mandelstam table `s₀` read by 203 `scaled_source_specializes`. -/
def s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) :
    ℕ → ℕ → K :=
  DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n

end

/-- Splitting off the last letter of a word that does not lie in the marked block. -/
theorem split_last {A L₁ τ R : List ℕ} {x : ℕ} (hw : A ++ [x] = L₁ ++ τ ++ R) (hτ : τ ≠ [])
    (hx : x ∉ τ) : ∃ R', R = R' ++ [x] ∧ A = L₁ ++ τ ++ R' := by
  rcases List.eq_nil_or_concat R with rfl | ⟨R', y, rfl⟩
  · exfalso
    rcases List.eq_nil_or_concat τ with rfl | ⟨τ', t, rfl⟩
    · exact hτ rfl
    · simp only [List.concat_eq_append, List.append_nil] at hw hx
      rw [← List.append_assoc] at hw
      have h := (List.append_inj' hw rfl).2
      rw [List.singleton_inj] at h
      apply hx
      rw [h]
      exact List.mem_append_right τ' (List.mem_singleton_self t)
  · simp only [List.concat_eq_append] at hw
    rw [← List.append_assoc] at hw
    obtain ⟨h1, h2⟩ := List.append_inj' hw rfl
    rw [List.singleton_inj] at h2
    exact ⟨R', by rw [List.concat_eq_append, h2], h1⟩

/-! ### B. K3: uniqueness of the block decomposition -/

/-- **K3.** In a column word without repetitions, a block decomposition whose block is a
permutation of a nonempty `T` is unique. (`T ≠ []` is necessary:
`block_decomposition_needs_nonempty`.) -/
theorem block_decomposition_unique {n : ℕ} {r L₁ τ R L₁' τ' R' T : List ℕ} (hT : T ≠ [])
    (hnd : (1 :: r ++ [n - 1]).Nodup) (hw : 1 :: r ++ [n - 1] = L₁ ++ τ ++ R)
    (hw' : 1 :: r ++ [n - 1] = L₁' ++ τ' ++ R') (hτ : τ.Perm T) (hτ' : τ'.Perm T) :
    L₁ = L₁' ∧ τ = τ' ∧ R = R' := by
  have hτne : τ ≠ [] := by
    rintro rfl
    exact hT hτ.nil_eq.symm
  have h1 : occurs (1 :: r ++ [n - 1]) L₁.length τ := by
    rw [hw]
    exact occurs_middle L₁ τ R
  have h2 : occurs (1 :: r ++ [n - 1]) L₁'.length τ' := by
    rw [hw']
    exact occurs_middle L₁' τ' R'
  have hp : τ.Perm τ' := hτ.trans hτ'.symm
  have hpos := occurs_pos_eq_of_perm hnd h1 h2 hτne hp
  have hlen : τ.length = τ'.length := hp.length_eq
  have e := hw.symm.trans hw'
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [List.length_append, hpos, hlen])
  obtain ⟨e3, e4⟩ := List.append_inj e1 hpos
  exact ⟨e3, e4, e2⟩

/-- The nonemptiness hypothesis of K3 cannot be dropped: for `T = []` (word `[1, 2, 3]`,
`n = 4`, `r = [2]`) the splits `[] ++ [] ++ [1, 2, 3]` and `[1] ++ [] ++ [2, 3]` differ. -/
theorem block_decomposition_needs_nonempty :
    ¬ ∀ (L₁ τ R L₁' τ' R' : List ℕ), (1 :: [2] ++ [4 - 1]).Nodup →
      1 :: [2] ++ [4 - 1] = L₁ ++ τ ++ R → 1 :: [2] ++ [4 - 1] = L₁' ++ τ' ++ R' →
      τ.Perm [] → τ'.Perm [] → L₁ = L₁' ∧ τ = τ' ∧ R = R' := by
  intro h
  have := h [] [] [1, 2, 3] [1] [] [2, 3] (by decide) rfl rfl (List.Perm.refl _)
    (List.Perm.refl _)
  simp at this

/-- The root-last column word of a column has no repeated letter. -/
theorem column_word_nodup_of_mem {n : ℕ} (hn4 : 4 ≤ n) {r : List ℕ} (hr : r ∈ columns n) :
    (1 :: r ++ [n - 1]).Nodup :=
  column_word_nodup hn4 (List.mem_permutations'.mp hr)

/-! ### C. K1 and K2: the explicit column limits -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **K1 (minimal hypotheses).** If the column word `1 :: r ++ [n − 1] = L₁ ++ τ ++ R` contains a
permutation `τ` of `T` as a contiguous block, the scaled column specializes to
`− numer(τ₀) · numer(L₁₀ ++ [Σ τ₀] ++ R₀)` (endpoint legs `k0`). -/
theorem scaled_column_block_value_min (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (r : List ℕ) (hr : r ∈ columns n) (L₁ τ R : List ℕ)
    (hw : 1 :: r ++ [n - 1] = L₁ ++ τ ++ R) (hτ : τ.Perm T) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n r)
      (-numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) *
        numer (Matrix.toBilin' G)
          (L₁.map (k0 q Q n) ++ [(τ.map (k0 q Q n)).sum] ++ R.map (k0 q Q n))) := by
  have hbp : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hne : n % 2 = 0 := Nat.even_iff.mp hn
  have hTo : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hIl : τ.length = T.length := hτ.length_eq
  have hτne : τ ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hIl
    omega
  have hx : n - 1 ∉ τ := by
    intro h
    have := hTb _ (hτ.subset h)
    omega
  obtain ⟨R', rfl, hsplit⟩ := split_last hw hτne hx
  have hgood := cutGood_column_block G q Q n hn4 T hTnd hhard hmixed hbp L₁ τ R' hsplit hτ
  have hIb : ∀ i ∈ τ, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hτ.subset hi)
  have hIodd : (τ.map (legS q Q n)).length % 2 = 1 := by
    rw [List.length_map, hIl]
    exact hTo
  have hI3 : 3 ≤ (τ.map (legS q Q n)).length := by
    rw [List.length_map, hIl]
    exact hT3
  have hcutI : seriesMetric G (τ.map (legS q Q n)).sum (τ.map (legS q Q n)).sum =
      PowerSeries.X * U := by
    rw [legS_map_hard q Q n hIb, (hτ.map q).sum_eq]
    exact hcut
  have hprop : prop (metric G) ((τ.map (legS q Q n)).map lift) =
      inclusion (PowerSeries.X * U) := by
    rw [prop_lift, hcutI]
  have hlen : L₁.length + τ.length + R'.length + 1 = n - 1 := by
    have h1 := congrArg List.length hw
    rw [column_word_length hn4 hbp] at h1
    simp only [List.length_append, List.length_singleton] at h1
    omega
  rw [Cvec_eq_column_numer G q Q n hn4 hbp]
  rcases L₁ with _ | ⟨a, L₁'⟩
  · -- the block starts at position `0`: 026 `cut_specializes'`
    have hW0 : (1 :: r ++ [n - 1]).map (legS q Q n) =
        τ.map (legS q Q n) ++ (R' ++ [n - 1]).map (legS q Q n) := by
      rw [hw, List.nil_append, List.map_append]
    rw [hW0] at hgood
    have hgood' : CutGood G (τ.map (legS q Q n) ++ (R' ++ [n - 1]).map (legS q Q n)) 0
        (τ.map (legS q Q n)).length := by
      simpa only [List.length_nil, List.length_map] using hgood
    have hpos := cutGood_posGood G _ _ hgood'
    simp only [List.length_nil] at hlen
    have hR : ((R' ++ [n - 1]).map (legS q Q n)).length % 2 = 0 := by
      simp only [List.length_map, List.length_append, List.length_singleton]
      omega
    have hR2 : 2 ≤ ((R' ++ [n - 1]).map (legS q Q n)).length := by
      simp only [List.length_map, List.length_append, List.length_singleton]
      omega
    have h := cut_specializes' G (τ.map (legS q Q n)) ((R' ++ [n - 1]).map (legS q Q n))
      hIodd hI3 hR hR2 hpos U hU hcutI
    rw [hprop, map_k0, map_k0] at h
    rw [hW0]
    simpa only [List.map_nil, List.nil_append, List.singleton_append] using h
  · -- the block starts at a positive position: 026 `cut_specializes_interval`
    have hWa : (1 :: r ++ [n - 1]).map (legS q Q n) =
        legS q Q n a :: L₁'.map (legS q Q n) ++ τ.map (legS q Q n) ++
          (R' ++ [n - 1]).map (legS q Q n) := by
      rw [hw]
      simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
        List.append_assoc]
    rw [hWa] at hgood
    simp only [List.length_cons] at hlen
    have hb : (legS q Q n a :: L₁'.map (legS q Q n) ++ τ.map (legS q Q n) ++
        (R' ++ [n - 1]).map (legS q Q n)).length % 2 = 1 := by
      simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
      omega
    have hgood' : CutGood G (legS q Q n a :: L₁'.map (legS q Q n) ++ τ.map (legS q Q n) ++
        (R' ++ [n - 1]).map (legS q Q n)) ((L₁'.map (legS q Q n)).length + 1)
        (τ.map (legS q Q n)).length := by
      simpa only [List.length_cons, List.length_map] using hgood
    have hpos := posGood_rotated_of_cutGood G _ _ _ _ hb hgood'
    have h := cut_specializes_interval G _ _ _ _ hIodd hI3 hb hpos U hU hcutI
    rw [hprop, map_k0, contracted_interval] at h
    rw [hWa]
    exact h

/-- **K2 (minimal hypotheses).** If no permutation of `T` is a contiguous block of the column
word, the scaled column specializes to `0`. -/
theorem scaled_column_nonblock_value_min (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (r : List ℕ) (hr : r ∈ columns n)
    (hnb : ¬ ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n r) 0 := by
  have hbp : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hblock : ¬ ∃ L₁ I R : List ℕ, 1 :: r = L₁ ++ I ++ R ∧ I.Perm T := by
    rintro ⟨L₁, I, R, hsplit, hIT⟩
    refine hnb ⟨L₁, I, R ++ [n - 1], ?_, hIT⟩
    rw [hsplit]
    simp only [List.append_assoc]
  rw [Cvec_eq_column_numer G q Q n hn4 hbp]
  have hr' := intervalGood_column_nonblock G q Q n hn4 T hTnd hTb hhard hmixed hbp hblock
  have hnum := numerator_specializes_infix G _ hr'
  have hd : CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U)) (0 : K) :=
    ⟨PowerSeries.X * U, rfl, by simp⟩
  have h := specializes_mul hd hnum
  rw [zero_mul] at h
  exact h

end

/-! ### D. The column function `cutColumn` -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

open Classical in
/-- The `T`-cut column limit: `− numer(τ) · numer(L₁ ++ [Σ τ] ++ R)` (legs `k`) if the column word
`1 :: r ++ [n − 1] = L₁ ++ τ ++ R` contains a permutation `τ` of `T` as a contiguous block, `0`
otherwise (the decomposition is chosen classically; it is unique by K3 for `T ≠ []`). -/
def cutColumn (B : LinearMap.BilinForm K V) (k : ℕ → V) (n : ℕ) (T r : List ℕ) : K :=
  if h : ∃ p : List ℕ × List ℕ × List ℕ,
      1 :: r ++ [n - 1] = p.1 ++ p.2.1 ++ p.2.2 ∧ p.2.1.Perm T then
    -numer B (h.choose.2.1.map k) *
      numer B (h.choose.1.map k ++ [(h.choose.2.1.map k).sum] ++ h.choose.2.2.map k)
  else 0

/-- `cutColumn` at a block column. -/
theorem cutColumn_block (B : LinearMap.BilinForm K V) (k : ℕ → V) {n : ℕ}
    {T r L₁ τ R : List ℕ} (hT : T ≠ []) (hnd : (1 :: r ++ [n - 1]).Nodup)
    (hw : 1 :: r ++ [n - 1] = L₁ ++ τ ++ R) (hτ : τ.Perm T) :
    cutColumn B k n T r = -numer B (τ.map k) * numer B (L₁.map k ++ [(τ.map k).sum] ++ R.map k) := by
  have hex : ∃ p : List ℕ × List ℕ × List ℕ,
      1 :: r ++ [n - 1] = p.1 ++ p.2.1 ++ p.2.2 ∧ p.2.1.Perm T := ⟨(L₁, τ, R), hw, hτ⟩
  unfold cutColumn
  rw [dite_eq_left hex]
  obtain ⟨hw', hτ'⟩ := hex.choose_spec
  obtain ⟨h1, h2, h3⟩ := block_decomposition_unique hT hnd hw' hw hτ' hτ
  rw [h1, h2, h3]

/-- `cutColumn` at a non-block column. -/
theorem cutColumn_nonblock (B : LinearMap.BilinForm K V) (k : ℕ → V) {n : ℕ} {T r : List ℕ}
    (hnb : ¬ ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T) :
    cutColumn B k n T r = 0 := by
  have hne : ¬ ∃ p : List ℕ × List ℕ × List ℕ,
      1 :: r ++ [n - 1] = p.1 ++ p.2.1 ++ p.2.2 ∧ p.2.1.Perm T := by
    rintro ⟨⟨L₁, τ, R⟩, hw, hτ⟩
    exact hnb ⟨L₁, τ, R, hw, hτ⟩
  unfold cutColumn
  rw [dite_eq_right hne]

end

/-! ### E. K4: the explicit limit of the scaled actual source -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **K4 (minimal hypotheses).** `inclusion (X * U) * sourceAlong G q Q n` specializes to the
canonical disk source of the endpoint Mandelstam table and polynomial period on the explicit
column function `cutColumn`. -/
theorem scaled_source_cut_value_min (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) * sourceAlong G q Q n)
      (diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
        (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T)) := by
  have hTne : T ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hT3
    omega
  refine scaled_source_specializes G q Q n _ _ ?_
  intro r hr
  by_cases hb : ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T
  · obtain ⟨L₁, τ, R, hw, hτ⟩ := hb
    rw [cutColumn_block _ _ hTne (column_word_nodup_of_mem hn4 hr) hw hτ]
    exact scaled_column_block_value_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU
      hcut r hr L₁ τ R hw hτ
  · rw [cutColumn_nonblock _ _ hb]
    exact scaled_column_nonblock_value_min G q Q n hn4 T hTnd hTb hhard hmixed U r hr hb

end

/-! ### F. The packet forms (hypothesis block H of 223 `scaled_column_specializes_proper`)

`hT4`, `hsymm`, `hKnull`, `hPnull`, `hConserve` are part of H but are not used by the proofs; the
`_min` forms above carry only the hypotheses actually used. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedVariables false in
/-- **K1 (block column value), packet statement.** -/
theorem scaled_column_block_value (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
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
    (r : List ℕ) (hr : r ∈ columns n) (L₁ τ R : List ℕ)
    (hw : 1 :: r ++ [n - 1] = L₁ ++ τ ++ R) (hτ : τ.Perm T) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n r)
      (-numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) *
        numer (Matrix.toBilin' G)
          (L₁.map (k0 q Q n) ++ [(τ.map (k0 q Q n)).sum] ++ R.map (k0 q Q n))) :=
  scaled_column_block_value_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut r hr
    L₁ τ R hw hτ

set_option linter.unusedVariables false in
/-- **K2 (non-block column value), packet statement.** -/
theorem scaled_column_nonblock_value (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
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
    (r : List ℕ) (hr : r ∈ columns n)
    (hnb : ¬ ∃ L₁ τ R : List ℕ, 1 :: r ++ [n - 1] = L₁ ++ τ ++ R ∧ τ.Perm T) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n r) 0 :=
  scaled_column_nonblock_value_min G q Q n hn4 T hTnd hTb hhard hmixed U r hr hnb

set_option linter.unusedVariables false in
/-- **K4 (the explicit residue), packet statement.** -/
theorem scaled_source_cut_value (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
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
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) * sourceAlong G q Q n)
      (diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
        (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T)) :=
  scaled_source_cut_value_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut

end

/-! ### G. K5: the Laurent residue of the expanded actual 031 shift source -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **K5 (minimal hypotheses).** At a simple hard cut `T` of the 209 path of the 031 shift at the
root `b` (legs `kOf (shiftSeries p a b)`, parent `shiftSeries p a b none`, `n = N + 2`), the
`X⁻¹` coefficient of the expanded actual shifted disk source is the K4 limit divided by `U(0)`. -/
theorem laurent_residue_eq_cut_value_min (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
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
    (SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a)).coeff (-1) =
      diskSourceCanonical (N + 2)
          (s0 G (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2))
          (actualPeriod K (N + 2)
            (s0 G (kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)))
          (cutColumn (Matrix.toBilin' G)
            (k0 (kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (N + 2) T) /
        PowerSeries.constantCoeff U := by
  rw [ActualShiftHalfParent209.actual_shift_source_dictionary]
  exact (CayleyLaurentResidue.residue_of_specializes _ U _ hU
    (scaled_source_cut_value_min G _ _ (N + 2) hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU
      hcut)).2.1

set_option linter.unusedVariables false in
/-- **K5, packet statement** (the hypotheses of 223 `hsimple_of_hard_cut_proper`, i.e. H at the
031 shift path). -/
theorem laurent_residue_eq_cut_value (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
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
    (SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a)).coeff (-1) =
      diskSourceCanonical (N + 2)
          (s0 G (kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2))
          (actualPeriod K (N + 2)
            (s0 G (kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)))
          (cutColumn (Matrix.toBilin' G)
            (k0 (kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (N + 2) T) /
        PowerSeries.constantCoeff U :=
  laurent_residue_eq_cut_value_min G p a b hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut

end

/-! ### H. The remaining content, stated (NOT proved, never assumed)

The two `Prop`s below are the exact identities that K4/K5 leave open: at a cyclic hard channel the
031 `hres` / `eq:gd-sewing` shape of the explicit cut value, at a non-cyclic one its vanishing
(node D2). They are definitions only; no theorem of this file takes them as hypotheses. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Open (not proved).** The sewing identity of the explicit cut value at the cyclic interval
`c = (start, length)` of the standard hard word `stdWord n = [1, …, n − 2]`: the canonical disk
source on `cutColumn` equals `− numer(T₀)` times the actual disk source with `n − |T| + 1` legs of
the contracted word `(Σ T₀) :: (complement of T in the rotated word)₀` (the endpoint form of the
031 field `hres` numerator, `eq:gd-sewing`). -/
def CyclicCutResidueIdentity (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c : ℕ × ℕ) : Prop :=
  diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
      (cutColumn (Matrix.toBilin' G) (k0 q Q n) n
        (SourceDenominator.cseg (DiskSource.stdWord n) c)) =
    -numer (Matrix.toBilin' G)
        ((SourceDenominator.cseg (DiskSource.stdWord n) c).map (k0 q Q n)) *
      DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of DiskActualPeriodFamily.family K)
        (kOfList (((SourceDenominator.cseg (DiskSource.stdWord n) c).map (k0 q Q n)).sum ::
          (((DiskSource.stdWord n).rotate c.1).drop c.2).map (k0 q Q n)))
        (atZero Q) (n - c.2 + 1)

/-- **Open (node D2, not proved).** The explicit cut value vanishes. -/
def NonCyclicCutVanishing (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) : Prop :=
  diskSourceCanonical n (s0 G q Q n) (actualPeriod K n (s0 G q Q n))
    (cutColumn (Matrix.toBilin' G) (k0 q Q n) n T) = 0

end

/-! ### I. Conditional bridges (the open identities are exactly the remaining content)

These theorems take the open `Prop`s of section H as explicit hypotheses. They prove neither 031
`hres` nor node D2; they only show that the stated identities are what K4/K5 leave open. -/

theorem mem_stdWord {n i : ℕ} (h : i ∈ DiskSource.stdWord n) : 1 ≤ i ∧ i ≤ n - 2 := by
  simp only [DiskSource.stdWord, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

theorem stdWord_map_kOf {R : Type*} [Zero R] {κ : Type*} {N : ℕ} (s : Option (Fin N) → κ → R) :
    (DiskSource.stdWord (N + 2)).map (kOf s) = (hardWord N).map s := by
  rw [DiskSource.stdWord, List.map_map, Nat.add_sub_cancel]
  exact range_map_kOf s

theorem cseg_map {α β : Type*} (f : α → β) (w : List α) (c : ℕ × ℕ) :
    (SourceDenominator.cseg w c).map f = SourceDenominator.cseg (w.map f) c := by
  simp only [SourceDenominator.cseg, List.map_take, List.map_rotate]

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem map_k0_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) {L : List ℕ}
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) : L.map (k0 q Q n) = (L.map q).map atZero := by
  rw [← map_k0, legS_map_hard q Q n hb]

/-- **Conditional bridge (031 `hres` shape).** *If* the open identity
`CyclicCutResidueIdentity` holds at the cyclic interval `c` on the 031 shift path at `b`, *then*
the Laurent residue of the expanded actual shift source is the 031 `hres` value (with 226's
Laurent coefficient in place of `simpleResidue`). Not a proof of `hres`. -/
theorem laurent_residue_hres_shape_of_identity (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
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
      (T.map (kOf (SourceShiftSoft.shiftSeries p a b))).sum = PowerSeries.X * U)
    (c : ℕ × ℕ) (hc : c ∈ SourceDenominator.civs N)
    (hT : T = SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c)
    (hid : CyclicCutResidueIdentity G (kOf (SourceShiftSoft.shiftSeries p a b))
      (SourceShiftSoft.shiftSeries p a b none) (N + 2) c) :
    (SourceShiftSoft.εr b (diskAz DiskActualPeriodFamily.family G p a)).coeff (-1) =
      (-(numer (Matrix.toBilin' G) ((Iq p a b c).map atZero)) *
        DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of DiskActualPeriodFamily.family K)
          (kOfList (((Iq p a b c).sum :: Rq p a b c).map atZero))
          (atZero (SourceShiftSoft.shiftSeries p a b none)) (N - c.2 + 3)) /
        PowerSeries.constantCoeff U := by
  have hc' := SourceDenominator.mem_civs.mp hc
  rw [laurent_residue_eq_cut_value_min G p a b hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU
    hcut, hT]
  unfold CyclicCutResidueIdentity at hid
  rw [hid]
  have hI : (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c).map
      (k0 (kOf (SourceShiftSoft.shiftSeries p a b)) (SourceShiftSoft.shiftSeries p a b none)
        (N + 2)) = (Iq p a b c).map atZero := by
    rw [map_k0_hard _ _ _ (fun i hi => mem_stdWord (SourceDenominator.mem_of_mem_cseg hi)),
      cseg_map, stdWord_map_kOf]
    rfl
  have hR : (((DiskSource.stdWord (N + 2)).rotate c.1).drop c.2).map
      (k0 (kOf (SourceShiftSoft.shiftSeries p a b)) (SourceShiftSoft.shiftSeries p a b none)
        (N + 2)) = (Rq p a b c).map atZero := by
    rw [map_k0_hard _ _ _
      (fun i hi => mem_stdWord (List.mem_rotate.mp (List.mem_of_mem_drop hi))),
      List.map_drop, List.map_rotate, stdWord_map_kOf]
    rfl
  have hn' : N + 2 - c.2 + 1 = N - c.2 + 3 := by omega
  rw [hI, hR, hn', List.map_cons, zero_sum]

/-- **Conditional bridge (node D2 shape).** *If* the explicit cut value vanishes, the actual
source has a power-series representative on the path. Not a proof of D2. -/
theorem source_regular_of_cut_vanishing (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hmixed : MixedGenericAll (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (hvan : NonCyclicCutVanishing G q Q n T) :
    ∃ A : PowerSeries K, sourceAlong G q Q n = inclusion A := by
  have h := scaled_source_cut_value_min G q Q n hn hn4 T hTnd hTb hTodd hT3 hhard hmixed U hU hcut
  unfold NonCyclicCutVanishing at hvan
  rw [hvan] at h
  exact regular_of_scaled_zero _ U hU h

end

end

end YMEYM.HardCutResidueFormula229
