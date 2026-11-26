import YMEYM.SourceCutTransversal

/-!
# Physical single-pion sewing of the actual local source tree sum `ChiralAction.treeSum`

For the hard word `w = L ++ I ++ R` (`I` at position `|L|`, `|I| ≥ 3` odd) with the channel
`s_I = B(Σ I, Σ I) = X·U` cut (`U(0) ≠ 0`) and every other proper odd cyclic positional interval of
`w` regular at the endpoint (`CycGood`),

  `treeSum_cut : Specializes (s_I · treeSum (metric G) (lift P) (w.map lift))
                              (−numer(I)(0) · treeSum (toBilin' G) (atZero P) ((L ++ [Σ I] ++ R).map atZero))`

— the actual source amplitude has a simple pole at `s_I = 0` whose coefficient is the lower
amputated Cayley numerator of `I` (root `−Σ I` amputated, sign from `J = −numer/prop`) times the
actual source amplitude of the word with `I` contracted in place to the single pion `Σ I`
(the local source analogue of the paper's `eq:gluing`).

Route: the anchored transversal `ChiralPionSoft.treeSum_eq_sum_anchSet` at the anchor `q = |L|`
(both for the lifted word and for the endpoint contracted word), transported to presentations of
the power-series words (`sum_anchSet_map`); the anchored presentations split into those whose first
block contains `I` (`Inside`) and the rest. The rest have all block currents regular
(`current_specializes_infix`), so `s_I` times their weight specialises to `0`. The `Inside`
presentations are in bijection (`contrP`/`expP`) with the anchored presentations of the contracted
word, and `CayleyCurrentCut.curr_cut` applied to the first block gives the weight relation.
`treeSum_cut_coeff` is the Laurent-coefficient form (`CayleyLaurentResidue`).
-/

set_option autoImplicit false

namespace YMEYM.SourceCutSewing

open CayleyTrees ChiralAction ChiralSoftRegular CayleySoftRegular CayleyMarkedCut
  CayleyPoleFactorization CayleyCurrentCut SourceCyclicTrees ChiralPionSoft SourceCutTransversal

/-! ### A. The bijection between Inside presentations and presentations of the contracted word -/

section Bijection

variable {α : Type*}

theorem srcSplits_replace_head {w w' b c : List α} {T : List (List α)} (hp : b :: T ∈ srcSplits w)
    (hc : c ≠ []) (hodd : c.length % 2 = 1) (hflat : c ++ T.flatten = w') :
    c :: T ∈ srcSplits w' := by
  obtain ⟨-, hne, h4, heven, hbo⟩ := mem_srcSplits_iff.mp hp
  rw [mem_srcSplits_iff]
  refine ⟨by simpa using hflat, ?_, by simpa using h4, by simpa using heven, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hne d (List.mem_cons_of_mem _ hd)
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hodd
    · exact hbo d (List.mem_cons_of_mem _ hd)

theorem take_drop_split_single (X Y : List α) (v : α) :
    (X ++ [v] ++ Y).take X.length = X ∧ (X ++ [v] ++ Y).drop (X.length + 1) = Y :=
  ⟨(take_drop_split X [v] Y).1, by simp⟩

theorem append_take_drop_of_eq {Y Y' : List α} (h : Y' = Y.take Y'.length) :
    Y' ++ Y.drop Y'.length = Y := by
  have := List.take_append_drop Y'.length Y
  rwa [← h] at this

variable [DecidableEq α] (L I R : List α) (x : α) (hI1 : 1 ≤ I.length)
include hI1

/-- **Contraction lands in the anchored presentations of the contracted word.** -/
theorem contrP_mem (hI : I.length % 2 = 1) {y : Pres α} (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hin : SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) :
    contrP L I R x y ∈ anchSet L.length (L ++ [x] ++ R) := by
  obtain ⟨X, Y, Y', T, hy2, hX, hY', hT, h1, h2, h4, h5⟩ := inside_data L I R x hI1 hy hin
  obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
  obtain ⟨-, hp⟩ := mem_presSet_iff.mp hyP
  rw [hy2] at hp
  have hbodd := (mem_srcSplits_iff.mp hp).2.2.2.2 _ (List.mem_cons_self ..)
  have hk : (X ++ I ++ Y').length - X.length - I.length = Y'.length := by simp
  rw [hk] at hY' hT
  rw [mem_anchSet_iff, mem_presSet_iff]
  simp only [contrP, hy2, contractHead, ← hX, (take_drop_split X I Y').1, (take_drop_split X I Y').2]
  refine ⟨⟨h4, ?_⟩, ?_⟩
  · refine srcSplits_replace_head hp (by simp) ?_ ?_
    · simp only [List.length_append, List.length_singleton] at hbodd ⊢
      omega
    · rw [hT, h2, List.append_assoc (X ++ [x]), append_take_drop_of_eq hY']
  · unfold Anch
    rw [h5, off_one_cons', ← hX]
    simp

/-- **Expanding the contraction gives back the presentation.** -/
theorem expP_contrP {y : Pres α} (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hin : SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) :
    expP L I R x (contrP L I R x y) = y := by
  obtain ⟨X, Y, Y', T, hy2, hX, -, -, -, -, -, h5⟩ := inside_data L I R x hI1 hy hin
  obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, -⟩ := mem_presSet_iff.mp hyP
  obtain ⟨j, p⟩ := y
  simp only at hy2 hX h5 hj
  subst hy2
  simp only [expP, contrP, contractHead, expandHead, h5, ← hX, (take_drop_split X I Y').1,
    (take_drop_split X I Y').2, (take_drop_split_single X Y' x).1, (take_drop_split_single X Y' x).2,
    Sigma.mk.injEq, heq_eq_eq, and_true]
  exact je_jc hI1 (not_cut_of_inside L I R hy hin)

/-- The structure of an anchored presentation of the contracted word: first block `X ++ [x] ++ Y'`. -/
theorem contracted_data {y : Pres α} (hy : y ∈ anchSet L.length (L ++ [x] ++ R)) :
    ∃ (X Y Y' : List α) (T : List (List α)),
      y.2 = (X ++ [x] ++ Y') :: T ∧ X.length = posIn (L ++ [x] ++ R).length L.length y.1 ∧
      Y' = Y.take ((X ++ [x] ++ Y').length - X.length - 1) ∧
      T.flatten = Y.drop ((X ++ [x] ++ Y').length - X.length - 1) ∧
      (L ++ I ++ R).rotate (je L.length I.length y.1) = X ++ I ++ Y ∧
      (L ++ [x] ++ R).rotate y.1 = X ++ [x] ++ Y ∧
      je L.length I.length y.1 < (L ++ I ++ R).length ∧
      posIn (L ++ I ++ R).length L.length (je L.length I.length y.1) =
        posIn (L ++ [x] ++ R).length L.length y.1 := by
  obtain ⟨hyP, hA⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  have hje := je_lt L I R x hj hI1
  obtain ⟨X, Y, h1, h2, h3, -, h5⟩ := rot_dict L I R x hje hI1 (je_cases hI1)
  rw [jc_je hI1] at h2 h5
  obtain ⟨b, T, hyb⟩ : ∃ b T, y.2 = b :: T := by
    have := four_le_of_mem hyP
    cases h : y.2 with
    | nil => rw [h] at this; simp at this
    | cons b T => exact ⟨b, T, rfl⟩
  have hf := (mem_srcSplits_iff.mp hp).1
  rw [hyb, List.flatten_cons, h2] at hf
  unfold Anch at hA
  rw [hyb, off_one_cons'] at hA
  obtain ⟨hb, hT⟩ := decomp hf (by simp only [List.length_singleton]; omega)
  simp only [List.length_singleton] at hb hT
  refine ⟨X, Y, Y.take (b.length - X.length - 1), T, ?_, by rw [h3, h5], ?_, ?_, h1, h2, hje,
    h5.symm⟩
  · rw [hyb, ← hb]
  · rw [← hb]
  · rw [← hb]; exact hT

/-- **Expansion lands in the Inside anchored presentations of the original word.** -/
theorem expP_mem (hI : I.length % 2 = 1) {y : Pres α} (hy : y ∈ anchSet L.length (L ++ [x] ++ R)) :
    expP L I R x y ∈ anchSet L.length (L ++ I ++ R) ∧
      SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length (expP L I R x y) := by
  obtain ⟨X, Y, Y', T, hy2, hX, hY', hT, h1, h2, hje, h5⟩ := contracted_data L I R x hI1 hy
  obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
  obtain ⟨-, hp⟩ := mem_presSet_iff.mp hyP
  rw [hy2] at hp
  have hbodd := (mem_srcSplits_iff.mp hp).2.2.2.2 _ (List.mem_cons_self ..)
  have hk : (X ++ [x] ++ Y').length - X.length - 1 = Y'.length := by simp
  rw [hk] at hY' hT
  have hexp : expP L I R x y = ⟨je L.length I.length y.1, (X ++ I ++ Y') :: T⟩ := by
    simp only [expP, hy2, expandHead, ← hX, (take_drop_split_single X Y' x).1,
      (take_drop_split_single X Y' x).2]
  rw [hexp]
  refine ⟨?_, ?_⟩
  · rw [mem_anchSet_iff, mem_presSet_iff]
    refine ⟨⟨hje, ?_⟩, ?_⟩
    · refine srcSplits_replace_head hp
        (List.ne_nil_of_length_pos (by simp only [List.length_append]; omega)) ?_ ?_
      · simp only [List.length_append, List.length_singleton] at hbodd ⊢
        omega
      · rw [hT, h1, List.append_assoc (X ++ I), append_take_drop_of_eq hY']
    · unfold Anch
      rw [h5, off_one_cons', ← hX]
      simp only [List.length_append]
      omega
  · unfold SourceCutTransversal.Inside
    rw [h5, off_one_cons', ← hX]
    simp only [List.length_append]
    omega

/-- **Contracting the expansion gives back the presentation.** -/
theorem contrP_expP {y : Pres α} (hy : y ∈ anchSet L.length (L ++ [x] ++ R)) :
    contrP L I R x (expP L I R x y) = y := by
  obtain ⟨X, Y, Y', T, hy2, hX, -, -, -, -, -, h5⟩ := contracted_data L I R x hI1 hy
  obtain ⟨j, p⟩ := y
  simp only at hy2 hX h5
  subst hy2
  simp only [expP, contrP, contractHead, expandHead, h5, ← hX, (take_drop_split X I Y').1,
    (take_drop_split X I Y').2, (take_drop_split_single X Y' x).1, (take_drop_split_single X Y' x).2,
    Sigma.mk.injEq, heq_eq_eq, and_true]
  exact jc_je hI1

end Bijection

/-! ### B. Positional regularity of the blocks of an anchored presentation -/

/-- The classical equality test on momentum functions; this is the instance under which the
anchored transversal `ChiralPionSoft.treeSum_eq_sum_anchSet` is stated. -/
noncomputable abbrev decEqFun (α β : Type*) : DecidableEq (α → β) :=
  fun a b => Classical.propDecidable (a = b)

attribute [local instance] decEqFun

section Regularity

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cyclic positional regularity away from the marked interval** `(i₀, m)`: on every rotation
`w.rotate j` used by `treeSum`, every odd interval of length `3 ≤ n ≤ |w| − 3` at index `i` whose
cyclic position `(i + j) % |w|` and length are not those of the marked interval has nonzero
endpoint norm. -/
def CycGood (G : Matrix ι ι K) (w : List (ι → PowerSeries K)) (i₀ m : ℕ) : Prop :=
  ∀ j < w.length, ∀ (i : ℕ) (c : List (ι → PowerSeries K)), occurs (w.rotate j) i c →
    3 ≤ c.length → c.length % 2 = 1 → c.length + 3 ≤ w.length →
    ((i + j) % w.length ≠ i₀ ∨ c.length ≠ m) → Good G c

theorem posIn_iff {n q i j : ℕ} (hq : q < n) (hj : j < n) (hi : i < n) :
    (i + j) % n = q ↔ i = posIn n q j := by
  have key : (i + j) % n = if i + j < n then i + j else i + j - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact mod_eq_sub_of_between (by omega) (by omega)
  have key2 : posIn n q j = if j ≤ q then q - j else q + n - j := by
    split_ifs with h
    · exact posIn_of_le hq h
    · exact posIn_of_gt (by omega) hj
  rw [key, key2]
  split_ifs <;> omega

theorem occurs_of_mem_tail_flatten {α : Type*} {w b b' : List α} {T : List (List α)}
    (hf : b ++ T.flatten = w) (hb' : b' ∈ T) : ∃ i, b.length ≤ i ∧ occurs w i b' := by
  have hocc : occurs w b.length T.flatten := by
    rw [occurs, ← hf, List.drop_left, List.take_length]
  exact occurs_trans hocc (List.infix_of_mem_flatten hb')

variable (G : Matrix ι ι K) (L I R : List (ι → PowerSeries K))
variable (hI1 : 1 ≤ I.length) (hreg : CycGood G (L ++ I ++ R) L.length I.length)
include hI1 hreg

theorem good_rot {j : ℕ} (hj : j < (L ++ I ++ R).length) {i : ℕ} {c : List (ι → PowerSeries K)}
    (hocc : occurs ((L ++ I ++ R).rotate j) i c) (h3 : 3 ≤ c.length) (hodd : c.length % 2 = 1)
    (hlen : c.length + 3 ≤ (L ++ I ++ R).length)
    (hne : i ≠ posIn (L ++ I ++ R).length L.length j ∨ c.length ≠ I.length) : Good G c := by
  have hn : (L ++ I ++ R).length = L.length + I.length + R.length := by
    simp only [List.length_append]
  have hi : i < (L ++ I ++ R).length := by
    have := occurs_length_le hocc (by omega)
    rw [List.length_rotate] at this
    omega
  have hq : L.length < (L ++ I ++ R).length := by omega
  refine hreg j hj i c hocc h3 hodd hlen ?_
  rcases hne with hne | hne
  · left; intro h; exact hne ((posIn_iff hq hj hi).mp h)
  · right; exact hne

/-- Blocks after the first one of an anchored presentation are regular. -/
theorem tail_block_intervalGood {y : Pres (ι → PowerSeries K)}
    (hy : y ∈ anchSet L.length (L ++ I ++ R)) {b : List (ι → PowerSeries K)}
    {T : List (List (ι → PowerSeries K))} (hy2 : y.2 = b :: T) {b' : List (ι → PowerSeries K)}
    (hb' : b' ∈ T) : IntervalGood G b' b'.length := by
  obtain ⟨hyP, hA⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  have hf := (mem_srcSplits_iff.mp hp).1
  rw [hy2, List.flatten_cons] at hf
  have hlen := ChiralDegree.source_block_length hp (by rw [hy2]; exact List.mem_cons_of_mem _ hb')
  rw [List.length_rotate] at hlen
  unfold Anch at hA
  rw [hy2, off_one_cons'] at hA
  intro c hc h3 hcl hodd
  have hcl' := hc.length_le
  obtain ⟨i, hi, hocc⟩ := occurs_of_mem_tail_flatten hf hb'
  obtain ⟨i', hi', hocc'⟩ := occurs_trans hocc hc
  exact good_rot G L I R hI1 hreg hj hocc' h3 (Nat.odd_iff.mp hodd) (by omega) (Or.inl (by omega))

/-- The first block of an anchored presentation that does not contain the marked interval is
regular. -/
theorem head_block_intervalGood {y : Pres (ι → PowerSeries K)}
    (hy : y ∈ anchSet L.length (L ++ I ++ R)) {b : List (ι → PowerSeries K)}
    {T : List (List (ι → PowerSeries K))} (hy2 : y.2 = b :: T)
    (hnot : ¬ SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) :
    IntervalGood G b b.length := by
  obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  have hf := (mem_srcSplits_iff.mp hp).1
  rw [hy2, List.flatten_cons] at hf
  have hlen := ChiralDegree.source_block_length hp (by rw [hy2]; exact List.mem_cons_self ..)
  rw [List.length_rotate] at hlen
  unfold SourceCutTransversal.Inside at hnot
  rw [hy2, off_one_cons'] at hnot
  intro c hc h3 hcl hodd
  obtain ⟨i, hocc⟩ := occurs_of_infix hc
  have hocc' : occurs ((L ++ I ++ R).rotate y.1) i c := by
    rw [← hf]; exact occurs_append_left _ hocc
  have hic := occurs_length_le hocc (by omega)
  refine good_rot G L I R hI1 hreg hj hocc' h3 (Nat.odd_iff.mp hodd) (by omega) ?_
  by_cases hi : i = posIn (L ++ I ++ R).length L.length y.1
  · right; omega
  · left; exact hi

/-- The first block `X ++ I ++ Y'` of an Inside anchored presentation: regular away from `I`, and
of nonzero endpoint norm unless it is `I` itself. -/
theorem inside_block_cutGood {y : Pres (ι → PowerSeries K)}
    (hy : y ∈ anchSet L.length (L ++ I ++ R)) {X Y' : List (ι → PowerSeries K)}
    {T : List (List (ι → PowerSeries K))} (hy2 : y.2 = (X ++ I ++ Y') :: T)
    (hX : X.length = posIn (L ++ I ++ R).length L.length y.1) :
    CutGood G (X ++ I ++ Y') X.length I.length ∧
      (X ++ Y' ≠ [] → Good G (X ++ I ++ Y')) := by
  obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  have hf := (mem_srcSplits_iff.mp hp).1
  rw [hy2, List.flatten_cons] at hf
  have hlen := ChiralDegree.source_block_length hp (by rw [hy2]; exact List.mem_cons_self ..)
  rw [List.length_rotate] at hlen
  constructor
  · intro i c hocc h3 hodd hcl hne
    have hocc' : occurs ((L ++ I ++ R).rotate y.1) i c := by
      rw [← hf]; exact occurs_append_left _ hocc
    refine good_rot G L I R hI1 hreg hj hocc' h3 hodd (by omega) ?_
    rcases hne with hne | hne
    · left; rwa [← hX]
    · right; exact hne
  · intro hne
    have hXY := List.length_pos_of_ne_nil hne
    have hocc' : occurs ((L ++ I ++ R).rotate y.1) 0 (X ++ I ++ Y') := by
      rw [← hf, occurs, List.drop_zero, List.take_left]
    have hbodd := (mem_srcSplits_iff.mp hp).2.2.2.2 _ (by rw [hy2]; exact List.mem_cons_self ..)
    have h3 : 3 ≤ (X ++ I ++ Y').length := by
      simp only [List.length_append] at hXY hbodd ⊢
      omega
    refine good_rot G L I R hI1 hreg hj hocc' h3 hbodd hlen (Or.inr ?_)
    simp only [List.length_append] at hXY ⊢
    omega

end Regularity

/-! ### C. The single-pion sewing of the actual source tree sum -/

section Main

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : Matrix ι ι K) (L I R : List (ι → PowerSeries K)) (P : ι → PowerSeries K)

/-- The endpoint block variable does not see the contraction of `I`. -/
theorem tBlock_contracted (X Y' : List (ι → PowerSeries K)) :
    tBlock (Matrix.toBilin' G) (atZero P) ((X ++ [I.sum] ++ Y').map atZero) =
      tBlock (Matrix.toBilin' G) (atZero P) ((X ++ I ++ Y').map atZero) := by
  simp only [tBlock, total, zero_sum, List.sum_append, List.sum_singleton]

/-- Weight of a lifted presentation, first block split off. -/
theorem weight_lift_cons (b : List (ι → PowerSeries K)) (T : List (List (ι → PowerSeries K))) :
    weight (metric G) (lift P) ((b :: T).map (List.map lift)) =
      Vlist (((b :: T).map (List.map lift)).map (tBlock (metric G) (lift P))) *
        (curr (metric G) (b.map lift) * ((T.map (List.map lift)).map (curr (metric G))).prod) := by
  simp only [weight, List.map_cons, List.prod_cons]

/-- Weight of an endpoint presentation, first block split off. -/
theorem weight_zero_cons (b : List (ι → PowerSeries K)) (T : List (List (ι → PowerSeries K))) :
    weight (Matrix.toBilin' G) (atZero P) ((b :: T).map (List.map atZero)) =
      Vlist (((b :: T).map (List.map atZero)).map (tBlock (Matrix.toBilin' G) (atZero P))) *
        (curr (Matrix.toBilin' G) (b.map atZero) *
          ((T.map (List.map atZero)).map (curr (Matrix.toBilin' G))).prod) := by
  simp only [weight, List.map_cons, List.prod_cons]

variable (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length)
  (hreg : CycGood G (L ++ I ++ R) L.length I.length)
  (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
  (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U)

include hI3 hreg in
/-- A non-Inside anchored presentation: `s_I` times its weight specialises to `0`. -/
theorem outside_weight {y : Pres (ι → PowerSeries K)}
    (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hnot : ¬ SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      weight (metric G) (lift P) (y.2.map (List.map lift))) 0 := by
  apply specializes_XU_mul U _ (weight (Matrix.toBilin' G) (atZero P) (y.2.map (List.map atZero)))
  apply weight_specializes
  intro b hb
  obtain ⟨b₁, T, hy2⟩ : ∃ b₁ T, y.2 = b₁ :: T := by
    have := four_le_of_mem (mem_anchSet_iff.mp hy).1
    cases h : y.2 with
    | nil => rw [h] at this; simp at this
    | cons b₁ T => exact ⟨b₁, T, rfl⟩
  rw [hy2] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact current_specializes_infix G _ (head_block_intervalGood G L I R (by omega) hreg hy hy2 hnot)
  · exact current_specializes_infix G _ (tail_block_intervalGood G L I R (by omega) hreg hy hy2 hb)

include hI hI3 hreg hU hcut in
/-- An Inside anchored presentation: `s_I` times its weight specialises to `−numer(I)(0)` times the
endpoint weight of the contracted presentation. -/
theorem inside_weight {y : Pres (ι → PowerSeries K)}
    (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hin : SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
      weight (metric G) (lift P) (y.2.map (List.map lift)))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        weight (Matrix.toBilin' G) (atZero P) ((contrP L I R I.sum y).2.map (List.map atZero))) := by
  obtain ⟨X, Y, Y', T, hy2, hX, -, -, -, -, -, -⟩ := inside_data L I R I.sum (by omega) hy hin
  obtain ⟨hcg, hgood⟩ := inside_block_cutGood G L I R (by omega) hreg hy hy2 hX
  have hb : (X ++ I ++ Y').length % 2 = 1 := by
    obtain ⟨hyP, -⟩ := mem_anchSet_iff.mp hy
    obtain ⟨-, hp⟩ := mem_presSet_iff.mp hyP
    rw [hy2] at hp
    exact (mem_srcSplits_iff.mp hp).2.2.2.2 _ (List.mem_cons_self ..)
  have hcontr : (contrP L I R I.sum y).2 = (X ++ [I.sum] ++ Y') :: T := by
    simp only [contrP, hy2, contractHead, ← hX, (take_drop_split X I Y').1,
      (take_drop_split X I Y').2]
  rw [hcontr, hy2, weight_lift_cons, weight_zero_cons, ← prop_I_eq G I U hcut]
  -- the current of the first block: `curr_cut`
  have hcurr := curr_cut G X I Y' hI hI3 hb hcg hgood U hU hcut
  -- the tail currents
  have htail : CayleySoftRegular.Specializes ((T.map (List.map lift)).map (curr (metric G))).prod
      ((T.map (List.map atZero)).map (curr (Matrix.toBilin' G))).prod := by
    rw [List.map_map, List.map_map]
    exact specializes_prod T _ _ fun b hb =>
      current_specializes_infix G b (tail_block_intervalGood G L I R (by omega) hreg hy hy2 hb)
  -- the vertex
  have hV : CayleySoftRegular.Specializes
      (Vlist ((((X ++ I ++ Y') :: T).map (List.map lift)).map (tBlock (metric G) (lift P))))
      (Vlist ((((X ++ [I.sum] ++ Y') :: T).map (List.map atZero)).map
        (tBlock (Matrix.toBilin' G) (atZero P)))) := by
    have e : (((X ++ [I.sum] ++ Y') :: T).map (List.map atZero)).map
        (tBlock (Matrix.toBilin' G) (atZero P)) =
        (((X ++ I ++ Y') :: T).map (List.map atZero)).map
          (tBlock (Matrix.toBilin' G) (atZero P)) := by
      simp only [List.map_cons, tBlock_contracted]
    rw [e, List.map_map, List.map_map]
    apply specializes_Vlist _ _ (by simp only [List.length_map])
    intro i hi
    simp only [List.getElem_map, Function.comp_apply]
    exact tBlock_specializes G P _
  have := specializes_mul hV (specializes_mul hcurr htail)
  convert this using 1
  · ring
  · ring

variable [CharZero K]

/-- The anchored sum (anchor `|L|`) of the endpoint contracted word. -/
theorem treeSum_zero_eq :
    treeSum (Matrix.toBilin' G) (atZero P) ((L ++ [I.sum] ++ R).map atZero) =
      ∑ y ∈ anchSet L.length (L ++ [I.sum] ++ R),
        weight (Matrix.toBilin' G) (atZero P) (y.2.map (List.map atZero)) := by
  rw [treeSum_eq_sum_anchSet _ _ _ (q := L.length)
    (by simp only [List.length_map, List.length_append, List.length_singleton]; omega),
    sum_anchSet_map]
  rfl

/-- The anchored sum (anchor `|L|`) of the lifted word. -/
theorem treeSum_lift_eq (hI1 : 1 ≤ I.length) :
    treeSum (metric G) (lift P) ((L ++ I ++ R).map lift) =
      ∑ y ∈ anchSet L.length (L ++ I ++ R),
        weight (metric G) (lift P) (y.2.map (List.map lift)) := by
  have := charZero_laurent (K := K)
  rw [treeSum_eq_sum_anchSet _ _ _ (q := L.length)
    (by simp only [List.length_map, List.length_append]; omega), sum_anchSet_map]
  rfl

include hI hI3 hreg hU hcut in
/-- **Physical single-pion sewing of the actual local source tree sum.** -/
theorem treeSum_cut :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) *
        treeSum (metric G) (lift P) ((L ++ I ++ R).map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        treeSum (Matrix.toBilin' G) (atZero P) ((L ++ [I.sum] ++ R).map atZero)) := by
  rw [treeSum_lift_eq G L I R P (by omega), treeSum_zero_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (anchSet L.length (L ++ I ++ R))
      (SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length)]
  -- the Inside part is the contracted sum
  have hin : ∑ y ∈ anchSet L.length (L ++ [I.sum] ++ R),
      -numer (Matrix.toBilin' G) (I.map atZero) *
        weight (Matrix.toBilin' G) (atZero P) (y.2.map (List.map atZero)) =
      ∑ y ∈ (anchSet L.length (L ++ I ++ R)).filter
          (SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length),
        -numer (Matrix.toBilin' G) (I.map atZero) *
          weight (Matrix.toBilin' G) (atZero P)
            ((contrP L I R I.sum y).2.map (List.map atZero)) := by
    refine (Finset.sum_nbij' (contrP L I R I.sum) (expP L I R I.sum) ?_ ?_ ?_ ?_ ?_).symm
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact contrP_mem L I R I.sum (by omega) hI hy.1 hy.2
    · intro y hy
      rw [Finset.mem_filter]
      exact expP_mem L I R I.sum (by omega) hI hy
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact expP_contrP L I R I.sum (by omega) hy.1 hy.2
    · intro y hy
      exact contrP_expP L I R I.sum (by omega) hy
    · intro y _; rfl
  rw [hin]
  have h1 := specializes_finset_sum ((anchSet L.length (L ++ I ++ R)).filter
      (SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length)) _ _
    (fun y hy => inside_weight G L I R P hI hI3 hreg U hU hcut (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hy).2)
  have h2 := specializes_finset_sum ((anchSet L.length (L ++ I ++ R)).filter
      fun y => ¬ SourceCutTransversal.Inside (L ++ I ++ R).length L.length I.length y) _
    (fun _ => (0 : K))
    (fun y hy => outside_weight G L I R P hI3 hreg U (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hy).2)
  have := specializes_add h1 h2
  rw [Finset.sum_const_zero, add_zero] at this
  exact this

include hI hI3 hreg hU hcut in
/-- **The `X⁻¹`-coefficient of the actual source tree sum along the cut family.** -/
theorem treeSum_cut_coeff :
    (treeSum (metric G) (lift P) ((L ++ I ++ R).map lift)).coeff (-1) =
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        treeSum (Matrix.toBilin' G) (atZero P) ((L ++ [I.sum] ++ R).map atZero)) /
          PowerSeries.constantCoeff U ∧
    ∀ k : ℤ, k < -1 → (treeSum (metric G) (lift P) ((L ++ I ++ R).map lift)).coeff k = 0 :=
  (CayleyLaurentResidue.residue_of_specializes _ U _ hU
    (treeSum_cut G L I R P hI hI3 hreg U hU hcut)).2

end Main

end YMEYM.SourceCutSewing
