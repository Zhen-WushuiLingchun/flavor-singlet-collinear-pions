import YMEYM.DiskKernelRows
import YMEYM.BraidedPhaseDictionary111

/-!
# Component 132: support and phase of the literal canonical 029 row

Everything here is about the **literal 029 transcription** of `eq:master-phase`
(`YMEYM.DiskKernelRows`: `shuffles`, `lowerBlock`, `upperBlock`, `terms`, `termsOf`, `pos`,
`sgn`, `theta`, `oddInner`, `hardPairs`, `q`, `eta`, `E`, `K1row`, `K2row`, `K3row`) and the
literal 111 inversion phase `YMEYM.BraidedPhaseDictionary111.inversionExponent` (built from the
102 pair lists `internalPairs`, `invertedCrossPairs` and the 029 sorted table access
`YMEYM.DiskPeriodBG.sp`).  No paper equation is proved.

* **C1 (support).**  `(ℓ, ρ) ∈ terms n` iff `ℓ` is a hard label and `ρ = σ ++ [ℓ]` for a shuffle
  `σ` of the increasing block `2,…,ℓ−1` with the decreasing block `n−2,…,ℓ+1`; every column carries
  at most one signed term; the rows `K₁`, `K₂`, `K₃` are single terms on that support and vanish
  off it.
* **C2 (positions).**  On the support, `ℓ` is last, the lower block keeps its increasing order and
  the upper block its decreasing order.
* **C3 (phase).**  On the support the `Θ`-sum of `E` equals `Σ_{j ∈ upper} s_{ℓ j}` plus the 111
  inversion exponent, the odd-inner `sgn`-sum is the `ℓ`-constant `±1` pattern, hence
  `E = canonicalConstant + Σ_{j ∈ upper} s_{ℓ j} + inversionExponent`.
* **C4.**  Closed forms of `K₂`, `K₃` on the support.
* **C5.**  Exactly `2^{n−4}` columns carry a canonical term (for every `n ≥ 4`).
* **Bridge (not in the packet).**  `inversionExponent` does not see the orientation of the right
  word, so `E = canonicalConstant + exponent s ℓ σ (lowerBlock ℓ) (upperBlock n ℓ).reverse` with the
  literal 111 additive `exponent` in its 096(F) convention; the corresponding output word
  `lowerBlock ℓ ++ [ℓ] ++ (upperBlock n ℓ).reverse` is the identity hard word `2, …, n−2`, and
  `η_ℓ = (−1)^{|V|}` for that `V`.

The Mandelstam table `s : ℕ → ℕ → K` is arbitrary (no symmetry, no kinematics); the only new
definition is the explicit finite sum `canonicalConstant`.
-/

set_option autoImplicit false

namespace YMEYM.CanonicalRowSupport132

open YMEYM.DiskKernelRows
open YMEYM.BraidedShuffleCoefficient102 (internalPairs invertedCrossPairs)

/-! ### Order preservation and injectivity of the 029 `shuffles` -/

section

variable {α : Type*}

/-- The left input word is a sublist of every shuffle (its order is kept). -/
theorem sublist_left_of_mem_shuffles :
    ∀ (xs ys w : List α), w ∈ shuffles xs ys → xs.Sublist w := by
  intro xs
  induction xs with
  | nil => intro ys w _; exact List.nil_sublist w
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil =>
      intro w hw
      simp only [shuffles_nil_right, List.mem_singleton] at hw
      subst hw
      exact List.Sublist.refl _
    | cons y ys ih2 =>
      intro w hw
      rw [shuffles_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact (ih _ _ hu).cons_cons x
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact (ih2 _ hu).cons y

/-- The right input word is a sublist of every shuffle (its order is kept). -/
theorem sublist_right_of_mem_shuffles :
    ∀ (xs ys w : List α), w ∈ shuffles xs ys → ys.Sublist w := by
  intro xs
  induction xs with
  | nil =>
    intro ys w hw
    simp only [shuffles_nil_left, List.mem_singleton] at hw
    subst hw
    exact List.Sublist.refl _
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil => intro w _; exact List.nil_sublist w
    | cons y ys ih2 =>
      intro w hw
      rw [shuffles_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact (ih _ _ hu).cons x
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact (ih2 _ hu).cons_cons y

/-- Distinct interleavings of two letter-disjoint words are distinct lists. -/
theorem shuffles_nodup_of_disjoint :
    ∀ (xs ys : List α), (∀ x ∈ xs, x ∉ ys) → (shuffles xs ys).Nodup := by
  intro xs
  induction xs with
  | nil => intro ys _; simp
  | cons x xs ih =>
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih2 =>
      intro h
      rw [shuffles_cons_cons, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact (ih (y :: ys) fun z hz => h z (List.mem_cons_of_mem x hz)).map List.cons_injective
      · exact (ih2 fun z hz hzy => h z hz (List.mem_cons_of_mem y hzy)).map List.cons_injective
      · intro a ha b hb hab
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        have hxy : x ≠ y := by
          intro e
          exact h x (by simp) (by simp [e])
        exact hxy (List.cons.inj hab).1

/-- A nodup list, all of whose entries equal a member `a`, is `[a]`. -/
theorem eq_singleton_of_nodup {L : List α} {a : α} (hnd : L.Nodup) (hmem : a ∈ L)
    (hall : ∀ x ∈ L, x = a) : L = [a] := by
  cases L with
  | nil => simp at hmem
  | cons b L =>
    have hb : b = a := hall b (by simp)
    cases L with
    | nil => rw [hb]
    | cons c L =>
      have hc : c = a := hall c (by simp)
      exact absurd (by simp [hb, hc] : b ∈ c :: L) (List.nodup_cons.mp hnd).1

end

/-! ### The two blocks -/

theorem mem_hardLabels_iff (n x : ℕ) : x ∈ hardLabels n ↔ 2 ≤ x ∧ x < 2 + (n - 3) := by
  rw [hardLabels, List.mem_range'_1]

theorem mem_lowerBlock_iff (l x : ℕ) : x ∈ lowerBlock l ↔ 2 ≤ x ∧ x < 2 + (l - 2) := by
  rw [lowerBlock, List.mem_range'_1]

theorem mem_upperBlock_iff (n l x : ℕ) :
    x ∈ upperBlock n l ↔ l + 1 ≤ x ∧ x < l + 1 + (n - 2 - l) := by
  rw [upperBlock, List.mem_reverse, List.mem_range'_1]

theorem lowerBlock_disjoint_upperBlock (n l : ℕ) : ∀ x ∈ lowerBlock l, x ∉ upperBlock n l := by
  intro x hx hx'
  rw [mem_lowerBlock_iff] at hx
  rw [mem_upperBlock_iff] at hx'
  omega

theorem hardLabels_nodup (n : ℕ) : (hardLabels n).Nodup := by
  unfold hardLabels; exact List.nodup_range'

theorem lowerBlock_nodup (l : ℕ) : (lowerBlock l).Nodup := by
  unfold lowerBlock; exact List.nodup_range'

theorem upperBlock_nodup (n l : ℕ) : (upperBlock n l).Nodup := by
  unfold upperBlock; exact List.nodup_reverse.mpr List.nodup_range'

/-- The lower block is increasing. -/
theorem lowerBlock_pairwise (l : ℕ) : (lowerBlock l).Pairwise (fun a b => a < b) := by
  unfold lowerBlock; exact List.pairwise_lt_range'

/-- The upper block is decreasing. -/
theorem upperBlock_pairwise (n l : ℕ) : (upperBlock n l).Pairwise (fun a b => b < a) := by
  unfold upperBlock; exact List.pairwise_reverse.mpr List.pairwise_lt_range'

theorem mem_of_mem_shuffles_blocks {n l : ℕ} {σ : List ℕ}
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) (x : ℕ) :
    x ∈ σ ↔ x ∈ lowerBlock l ∨ x ∈ upperBlock n l := by
  rw [(perm_of_mem_shuffles _ _ _ hσ).mem_iff, List.mem_append]

theorem nodup_of_mem_shuffles_blocks (n l : ℕ) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) : σ.Nodup := by
  rw [(perm_of_mem_shuffles _ _ _ hσ).nodup_iff, List.nodup_append]
  refine ⟨lowerBlock_nodup l, upperBlock_nodup n l, ?_⟩
  rintro a ha b hb rfl
  exact lowerBlock_disjoint_upperBlock n l a ha hb

theorem not_mem_of_mem_shuffles_blocks {n l : ℕ} {σ : List ℕ}
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) : l ∉ σ := by
  intro h
  rcases (mem_of_mem_shuffles_blocks hσ l).mp h with h | h
  · rw [mem_lowerBlock_iff] at h; omega
  · rw [mem_upperBlock_iff] at h; omega

/-- Distinct interleavings of the two (disjoint) blocks are distinct lists. -/
theorem shuffles_blocks_nodup (n l : ℕ) : (shuffles (lowerBlock l) (upperBlock n l)).Nodup :=
  shuffles_nodup_of_disjoint _ _ (lowerBlock_disjoint_upperBlock n l)

/-! ### C1: membership and support of the signed terms -/

theorem mem_terms_iff (n l : ℕ) (r : List ℕ) :
    (l, r) ∈ terms n ↔
      l ∈ hardLabels n ∧ ∃ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r = σ ++ [l] := by
  constructor
  · intro h
    obtain ⟨l', hl', hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hl', σ, hσ, rfl⟩
  · rintro ⟨hl, σ, hσ, rfl⟩
    exact List.mem_flatMap.mpr
      ⟨l, hl, List.mem_map.mpr ⟨σ ++ [l], List.mem_map.mpr ⟨σ, hσ, rfl⟩, rfl⟩⟩

theorem mem_termsOf_iff (n : ℕ) (r : List ℕ) (t : ℕ × List ℕ) :
    t ∈ termsOf n r ↔ t ∈ terms n ∧ t.2 = r := by
  rw [termsOf, List.mem_filter, decide_eq_true_eq]

/-- Two signed terms with the same column coincide (the column determines `ℓ` as its last
letter). -/
theorem terms_snd_inj (n : ℕ) :
    ∀ t ∈ terms n, ∀ t' ∈ terms n, t.2 = t'.2 → t = t' := by
  rintro ⟨l, r⟩ ht ⟨l', r'⟩ ht' h
  change r = r' at h
  subst h
  obtain ⟨_, σ, _, hr⟩ := (mem_terms_iff n l r).mp ht
  obtain ⟨_, σ', _, hr'⟩ := (mem_terms_iff n l' r).mp ht'
  rw [hr] at hr'
  obtain ⟨_, h1⟩ := List.append_inj' hr' rfl
  simp only [List.cons.injEq, and_true] at h1
  rw [h1]

/-- `terms n` has no repeated signed term. -/
theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  unfold terms
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => ?_, ?_⟩
  · unfold orderings
    refine ((shuffles_blocks_nodup n l).map ?_).map ?_
    · intro a b hab
      exact List.append_cancel_right hab
    · intro a b hab
      exact (Prod.mk.inj hab).2
  · refine List.Pairwise.imp ?_ (hardLabels_nodup n)
    intro a b hab x hxa hxb
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨r', _, h⟩ := List.mem_map.mp hxb
    exact hab (Prod.mk.inj h).1.symm

theorem termsOf_eq_singleton (n l : ℕ) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    termsOf n (σ ++ [l]) = [(l, σ ++ [l])] := by
  have hmem0 : (l, σ ++ [l]) ∈ terms n := (mem_terms_iff n l _).mpr ⟨hl, σ, hσ, rfl⟩
  refine eq_singleton_of_nodup ((terms_nodup n).filter _)
    ((mem_termsOf_iff n _ _).mpr ⟨hmem0, rfl⟩) ?_
  intro t ht
  obtain ⟨ht1, ht2⟩ := (mem_termsOf_iff n _ _).mp ht
  exact terms_snd_inj n t ht1 _ hmem0 ht2

theorem termsOf_eq_nil (n : ℕ) (r : List ℕ)
    (h : ∀ l ∈ hardLabels n, ∀ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r ≠ σ ++ [l]) :
    termsOf n r = [] := by
  rw [termsOf, List.filter_eq_nil_iff]
  rintro ⟨l, r'⟩ ht hdec
  simp only [decide_eq_true_eq] at hdec
  subst hdec
  obtain ⟨hl, σ, hσ, hr⟩ := (mem_terms_iff n l _).mp ht
  exact h l hl σ hσ hr

theorem termsOf_length_le_one (n : ℕ) (r : List ℕ) : (termsOf n r).length ≤ 1 := by
  by_cases h : ∃ l ∈ hardLabels n, ∃ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r = σ ++ [l]
  · obtain ⟨l, hl, σ, hσ, rfl⟩ := h
    rw [termsOf_eq_singleton n l σ hl hσ]
    simp
  · push Not at h
    rw [termsOf_eq_nil n r h]
    simp

theorem termsOf_ne_nil_iff (n : ℕ) (r : List ℕ) :
    termsOf n r ≠ [] ↔ ∃ t ∈ terms n, t.2 = r := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨t, (mem_termsOf_iff n r t).mp ht⟩
  · rintro ⟨t, ht, htr⟩ hnil
    have hmem : t ∈ termsOf n r := (mem_termsOf_iff n r t).mpr ⟨ht, htr⟩
    rw [hnil] at hmem
    simp at hmem

/-! ### C1 consequences for the literal rows -/

section

variable {K : Type*} [Field K]

theorem K1row_support (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    K1row n s (σ ++ [l]) = (eta n l : K) * q n s l := by
  rw [K1row, termsOf_eq_singleton n l σ hl hσ]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem K1row_off_support (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ)
    (h : ∀ l ∈ hardLabels n, ∀ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r ≠ σ ++ [l]) :
    K1row n s r = 0 := by
  rw [K1row, termsOf_eq_nil n r h]
  simp only [List.map_nil, List.sum_nil]

theorem K2row_support_literal (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    K2row n s (σ ++ [l]) = (eta n l : K) * (q n s l * E n s l (σ ++ [l])) := by
  rw [K2row, termsOf_eq_singleton n l σ hl hσ]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem K2row_off_support (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ)
    (h : ∀ l ∈ hardLabels n, ∀ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r ≠ σ ++ [l]) :
    K2row n s r = 0 := by
  rw [K2row, termsOf_eq_nil n r h]
  simp only [List.map_nil, List.sum_nil]

theorem K3row_support_literal (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    K3row n s (σ ++ [l]) =
      (eta n l : K) * (-(q n s l) * E n s l (σ ++ [l]) ^ 2 / 2 - q n s l ^ 3 / 6) := by
  rw [K3row, termsOf_eq_singleton n l σ hl hσ]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem K3row_off_support (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ)
    (h : ∀ l ∈ hardLabels n, ∀ σ ∈ shuffles (lowerBlock l) (upperBlock n l), r ≠ σ ++ [l]) :
    K3row n s r = 0 := by
  rw [K3row, termsOf_eq_nil n r h]
  simp only [List.map_nil, List.sum_nil]

end

/-! ### Positions and two-letter sublists -/

theorem idxOf_lt_of_pair_sublist {w : List ℕ} (hw : w.Nodup) {x y : ℕ} (hxy : x ≠ y)
    (h : [x, y].Sublist w) : w.idxOf x < w.idxOf y := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [List.nodup_cons] at hw
    rw [List.idxOf_cons, List.idxOf_cons]
    rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
    · have hyw : y ∈ w := h'.subset (by simp)
      have hay : a ≠ y := fun e => hw.1 (by rw [e]; exact hyw)
      by_cases hax : a = x
      · simp [hax, hxy]
      · have hlt := ih hw.2 h'
        simp only [beq_iff_eq, hax, hay, ite_false]
        omega
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      simp [hxy]

theorem pair_sublist_of_idxOf_lt {w : List ℕ} {x y : ℕ} (hx : x ∈ w) (hy : y ∈ w)
    (h : w.idxOf x < w.idxOf y) : [x, y].Sublist w := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rw [List.idxOf_cons, List.idxOf_cons] at h
    by_cases hax : a = x
    · subst hax
      have hya : y ≠ a := by
        rintro rfl
        simp at h
      have hyw : y ∈ w := (List.mem_cons.mp hy).resolve_left hya
      exact (List.singleton_sublist.mpr hyw).cons_cons a
    · have hxw : x ∈ w := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      by_cases hay : a = y
      · subst hay
        simp at h
      · have hyw : y ∈ w := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        simp only [beq_iff_eq, hax, hay, ite_false] at h
        exact (ih hxw hyw (by omega)).cons a

theorem pair_sublist_iff_idxOf_lt {w : List ℕ} (hw : w.Nodup) {x y : ℕ} (hx : x ∈ w)
    (hy : y ∈ w) (hxy : x ≠ y) : [x, y].Sublist w ↔ w.idxOf x < w.idxOf y :=
  ⟨idxOf_lt_of_pair_sublist hw hxy, pair_sublist_of_idxOf_lt hx hy⟩

/-- In a list that is pairwise `R`, two distinct members `x, y` with `¬ R y x` occur in the
order `x, y`. -/
theorem pair_sublist_of_pairwise {R : ℕ → ℕ → Prop} {L : List ℕ} (hL : L.Pairwise R)
    {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) (hyx : ¬ R y x) : [x, y].Sublist L := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hax : a = x
    · subst hax
      have hyL : y ∈ L := (List.mem_cons.mp hy).resolve_left (Ne.symm hxy)
      exact (List.singleton_sublist.mpr hyL).cons_cons a
    · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      by_cases hay : a = y
      · subst hay
        exact absurd (hL.1 x hxL) hyx
      · have hyL : y ∈ L := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        exact (ih hL.2 hxL hyL).cons a

theorem idxOf_append_singleton_of_not_mem {σ : List ℕ} {l : ℕ} (h : l ∉ σ) :
    (σ ++ [l]).idxOf l = σ.length := by
  rw [List.idxOf_append]
  simp [h]

theorem pos_append_of_mem {σ : List ℕ} {l i : ℕ} (h : i ∈ σ) :
    pos (σ ++ [l]) i = σ.idxOf i + 1 := by
  unfold pos
  rw [List.idxOf_append_of_mem h]

/-! ### C2: the position facts on the canonical support -/

theorem pos_last (n l : ℕ) (σ : List ℕ) (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    pos (σ ++ [l]) l = σ.length + 1 := by
  unfold pos
  rw [idxOf_append_singleton_of_not_mem (not_mem_of_mem_shuffles_blocks hσ)]

theorem pos_lt_last (n l : ℕ) (σ : List ℕ) (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l))
    {i : ℕ} (hi : i ∈ σ) : pos (σ ++ [l]) i < pos (σ ++ [l]) l := by
  rw [pos_append_of_mem hi, pos_last n l σ hσ]
  have := List.idxOf_lt_length_iff.mpr hi
  omega

/-- The lower block keeps its increasing order in every canonical ordering. -/
theorem pos_lt_of_mem_lower_lower (n l : ℕ) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) {i j : ℕ}
    (hi : i ∈ lowerBlock l) (hj : j ∈ lowerBlock l) (hij : i < j) :
    pos (σ ++ [l]) i < pos (σ ++ [l]) j := by
  have hsub : [i, j].Sublist σ :=
    (pair_sublist_of_pairwise (lowerBlock_pairwise l) hi hj (Nat.ne_of_lt hij)
      (Nat.lt_asymm hij)).trans (sublist_left_of_mem_shuffles _ _ _ hσ)
  have hiσ : i ∈ σ := hsub.subset (by simp)
  have hjσ : j ∈ σ := hsub.subset (by simp)
  rw [pos_append_of_mem hiσ, pos_append_of_mem hjσ]
  have := idxOf_lt_of_pair_sublist (nodup_of_mem_shuffles_blocks n l σ hσ) (Nat.ne_of_lt hij) hsub
  omega

/-- The upper block keeps its decreasing order in every canonical ordering. -/
theorem pos_gt_of_mem_upper_upper (n l : ℕ) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) {i j : ℕ}
    (hi : i ∈ upperBlock n l) (hj : j ∈ upperBlock n l) (hij : i < j) :
    pos (σ ++ [l]) j < pos (σ ++ [l]) i := by
  have hsub : [j, i].Sublist σ :=
    (pair_sublist_of_pairwise (upperBlock_pairwise n l) hj hi (by omega)
      (Nat.lt_asymm hij)).trans (sublist_right_of_mem_shuffles _ _ _ hσ)
  have hiσ : i ∈ σ := hsub.subset (by simp)
  have hjσ : j ∈ σ := hsub.subset (by simp)
  rw [pos_append_of_mem hiσ, pos_append_of_mem hjσ]
  have := idxOf_lt_of_pair_sublist (nodup_of_mem_shuffles_blocks n l σ hσ) (by omega) hsub
  omega

/-- For two distinct letters of `σ`, `x` comes first in `σ ++ [ℓ]` iff `[x, y]` is a sublist
of `σ` (used for the cross pairs lower/upper). -/
theorem pos_lt_pos_iff_pair_sublist (n l : ℕ) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) {x y : ℕ} (hx : x ∈ σ) (hy : y ∈ σ)
    (hxy : x ≠ y) : pos (σ ++ [l]) x < pos (σ ++ [l]) y ↔ [x, y].Sublist σ := by
  rw [pos_append_of_mem hx, pos_append_of_mem hy,
    pair_sublist_iff_idxOf_lt (nodup_of_mem_shuffles_blocks n l σ hσ) hx hy hxy]
  omega

/-! ### The 102 pair lists as two-letter sublists -/

section

variable {β : Type*}

/-- `internalPairs V` lists exactly the ordered pairs `(x, y)` with `x` before `y` in `V`. -/
theorem mem_internalPairs_iff (V : List β) (x y : β) :
    (x, y) ∈ internalPairs V ↔ [x, y].Sublist V := by
  induction V with
  | nil => simp [internalPairs]
  | cons a V ih =>
    rw [BraidedShuffleCoefficient102.internalPairs.eq_2, List.mem_append, ih,
      List.sublist_cons_iff]
    constructor
    · rintro (h | h)
      · obtain ⟨b, hb, he⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact Or.inr ⟨[b], rfl, List.singleton_sublist.mpr hb⟩
      · exact Or.inl h
    · rintro (h | ⟨r, hr, hsub⟩)
      · exact Or.inr h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact Or.inl (List.mem_map.mpr ⟨y, List.singleton_sublist.mp hsub, rfl⟩)

theorem internalPairs_nodup {V : List β} (hV : V.Nodup) : (internalPairs V).Nodup := by
  induction V with
  | nil => simp [internalPairs]
  | cons a V ih =>
    rw [List.nodup_cons] at hV
    rw [BraidedShuffleCoefficient102.internalPairs.eq_2, List.nodup_append]
    refine ⟨hV.2.map ?_, ih hV.2, ?_⟩
    · intro x y h
      exact (Prod.mk.inj h).2
    · rintro p hp q hq rfl
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      exact hV.1 (((mem_internalPairs_iff V a b).mp hq).subset (by simp))

variable [DecidableEq β]

/-- `invertedCrossPairs P U` lists exactly the pairs `(x, y)` with `x` before `y` in `P`,
`x ∉ U` and `y ∈ U`. -/
theorem mem_invertedCrossPairs_iff (P U : List β) (x y : β) :
    (x, y) ∈ invertedCrossPairs P U ↔ [x, y].Sublist P ∧ x ∉ U ∧ y ∈ U := by
  induction P with
  | nil => simp [invertedCrossPairs]
  | cons a P ih =>
    rw [BraidedShuffleCoefficient102.invertedCrossPairs.eq_2, List.mem_append, ih,
      List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · split at h
        · simp at h
        · rename_i ha
          obtain ⟨b, hb, he⟩ := List.mem_map.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [List.mem_filter, decide_eq_true_eq] at hb
          exact ⟨Or.inr ⟨[b], rfl, List.singleton_sublist.mpr hb.1⟩, ha, hb.2⟩
      · exact ⟨Or.inl h1, h2, h3⟩
    · rintro ⟨h1 | ⟨r, hr, hsub⟩, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        left
        split
        · contradiction
        · exact List.mem_map.mpr
            ⟨y, List.mem_filter.mpr ⟨List.singleton_sublist.mp hsub, by simpa using h3⟩, rfl⟩

theorem invertedCrossPairs_nodup {P : List β} (hP : P.Nodup) (U : List β) :
    (invertedCrossPairs P U).Nodup := by
  induction P with
  | nil => simp [invertedCrossPairs]
  | cons a P ih =>
    rw [List.nodup_cons] at hP
    rw [BraidedShuffleCoefficient102.invertedCrossPairs.eq_2, List.nodup_append]
    refine ⟨?_, ih hP.2, ?_⟩
    · split
      · exact List.nodup_nil
      · refine (hP.2.filter _).map ?_
        intro x y h
        exact (Prod.mk.inj h).2
    · rintro p hp q hq rfl
      split at hp
      · simp at hp
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
        exact hP.1 (((mem_invertedCrossPairs_iff P U a b).mp hq).1.subset (by simp))

end

/-! ### The hard pairs -/

theorem mem_hardPairs_iff (n : ℕ) (p : ℕ × ℕ) :
    p ∈ hardPairs n ↔ p.1 ∈ hardLabels n ∧ p.2 ∈ hardLabels n ∧ p.1 < p.2 := by
  constructor
  · intro h
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_filter, decide_eq_true_eq] at hj
    exact ⟨hi, hj.1, hj.2⟩
  · obtain ⟨i, j⟩ := p
    rintro ⟨hi, hj, hij⟩
    exact List.mem_flatMap.mpr
      ⟨i, hi, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, decide_eq_true hij⟩, rfl⟩⟩

theorem hardPairs_nodup (n : ℕ) : (hardPairs n).Nodup := by
  unfold hardPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine ((hardLabels_nodup n).filter _).map ?_
    intro a b hab
    exact (Prod.mk.inj hab).2
  · refine List.Pairwise.imp ?_ (hardLabels_nodup n)
    intro a b hab x hxa hxb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨j', _, h⟩ := List.mem_map.mp hxb
    exact hab (Prod.mk.inj h).1.symm

/-- The hard pairs `(ℓ, j)` with `j` in the upper block are the pairs `(ℓ, j)`, `j ∈ upper`. -/
theorem hardPairs_filter_anchor_perm (n l : ℕ) (hl : l ∈ hardLabels n) :
    ((hardPairs n).filter fun p => decide (p.1 = l ∧ p.2 ∈ upperBlock n l)).Perm
      ((upperBlock n l).map fun j => (l, j)) := by
  rw [List.perm_ext_iff_of_nodup ((hardPairs_nodup n).filter _)
    ((upperBlock_nodup n l).map (by intro a b h; exact (Prod.mk.inj h).2))]
  rintro ⟨i, j⟩
  rw [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨_, hi, hj⟩
    exact ⟨j, hj, Prod.ext hi.symm rfl⟩
  · rintro ⟨j', hj', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hl' := (mem_hardLabels_iff n l).mp hl
    have hj'' := (mem_upperBlock_iff n l j').mp hj'
    refine ⟨(mem_hardPairs_iff n (l, j')).mpr ⟨hl, (mem_hardLabels_iff n j').mpr ⟨?_, ?_⟩, ?_⟩,
      rfl, hj'⟩
    · omega
    · omega
    · show l < j'
      omega

/-- Swapping the internal pairs of the decreasing upper block gives exactly the hard pairs with
both letters in the upper block. -/
theorem hardPairs_filter_internal_perm (n l : ℕ) (hl : l ∈ hardLabels n) :
    ((hardPairs n).filter fun p => decide ((p.2, p.1) ∈ internalPairs (upperBlock n l))).Perm
      ((internalPairs (upperBlock n l)).map Prod.swap) := by
  rw [List.perm_ext_iff_of_nodup ((hardPairs_nodup n).filter _)
    ((internalPairs_nodup (upperBlock_nodup n l)).map Prod.swap_injective)]
  rintro ⟨i, j⟩
  rw [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨(j, i), h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, he⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hsub := (mem_internalPairs_iff _ a b).mp h
    have ha := (mem_upperBlock_iff n l a).mp (hsub.subset (by simp))
    have hb := (mem_upperBlock_iff n l b).mp (hsub.subset (by simp))
    have hba0 := List.pairwise_pair.mp ((upperBlock_pairwise n l).sublist hsub)
    have hba : b < a := hba0
    have hl' := (mem_hardLabels_iff n l).mp hl
    exact ⟨(mem_hardPairs_iff n (b, a)).mpr ⟨(mem_hardLabels_iff n b).mpr ⟨by omega, by omega⟩,
      (mem_hardLabels_iff n a).mpr ⟨by omega, by omega⟩, hba⟩, h⟩

/-- Swapping the inverted cross pairs of `σ` gives exactly the hard pairs `(i, j)` with `i` in the
lower block, `j` in the upper block and `j` before `i` in `σ`. -/
theorem hardPairs_filter_cross_perm (n l : ℕ) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    ((hardPairs n).filter fun p =>
        decide ((p.2, p.1) ∈ invertedCrossPairs σ (lowerBlock l))).Perm
      ((invertedCrossPairs σ (lowerBlock l)).map Prod.swap) := by
  rw [List.perm_ext_iff_of_nodup ((hardPairs_nodup n).filter _)
    ((invertedCrossPairs_nodup (nodup_of_mem_shuffles_blocks n l σ hσ) _).map
      Prod.swap_injective)]
  rintro ⟨i, j⟩
  rw [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨(j, i), h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, he⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hsub, ha, hb⟩ := (mem_invertedCrossPairs_iff σ (lowerBlock l) a b).mp h
    have haσ : a ∈ σ := hsub.subset (by simp)
    have haU : a ∈ upperBlock n l := ((mem_of_mem_shuffles_blocks hσ a).mp haσ).resolve_left ha
    have ha' := (mem_upperBlock_iff n l a).mp haU
    have hb' := (mem_lowerBlock_iff l b).mp hb
    have hl' := (mem_hardLabels_iff n l).mp hl
    exact ⟨(mem_hardPairs_iff n (b, a)).mpr ⟨(mem_hardLabels_iff n b).mpr ⟨by omega, by omega⟩,
      (mem_hardLabels_iff n a).mpr ⟨by omega, by omega⟩, show b < a by omega⟩, h⟩

/-! ### `Θ` and `sgn` of position differences -/

theorem theta_natSub (a b : ℕ) : theta ((a : ℤ) - (b : ℤ)) = if b < a then 1 else 0 := by
  unfold theta
  split_ifs <;> omega

theorem sgn_natSub_of_lt {a b : ℕ} (h : a < b) : sgn ((a : ℤ) - (b : ℤ)) = -1 := by
  unfold sgn
  split_ifs <;> omega

theorem sgn_natSub_of_gt {a b : ℕ} (h : b < a) : sgn ((a : ℤ) - (b : ℤ)) = 1 := by
  unfold sgn
  split_ifs <;> omega

/-! ### C3, pointwise: the `Θ` weight of a hard pair on the canonical support -/

/-- On the canonical support, the `Θ` weight of a hard pair `(i, j)`, `i < j`, is the sum of three
mutually exclusive indicators: `(i, j) = (ℓ, upper)`; `(j, i)` an internal pair of the upper block;
`(j, i)` an inverted cross pair of `σ` relative to the lower block. -/
theorem theta_pointwise (n l : ℕ) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) (p : ℕ × ℕ) (hp : p ∈ hardPairs n) :
    theta ((pos (σ ++ [l]) p.1 : ℤ) - (pos (σ ++ [l]) p.2 : ℤ)) =
      ((if p.1 = l ∧ p.2 ∈ upperBlock n l then 1 else 0) +
        (if (p.2, p.1) ∈ internalPairs (upperBlock n l) then 1 else 0)) +
        (if (p.2, p.1) ∈ invertedCrossPairs σ (lowerBlock l) then 1 else 0) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨hi, hj, hij⟩ : i ∈ hardLabels n ∧ j ∈ hardLabels n ∧ i < j :=
    (mem_hardPairs_iff n (i, j)).mp hp
  dsimp only
  rw [mem_hardLabels_iff] at hi hj
  have hl' := (mem_hardLabels_iff n l).mp hl
  rw [theta_natSub]
  simp only [mem_internalPairs_iff, mem_invertedCrossPairs_iff]
  have lowOf : ∀ x, 2 ≤ x → x < l → x ∈ lowerBlock l := fun x h1 h2 =>
    (mem_lowerBlock_iff l x).mpr ⟨h1, by omega⟩
  have upOf : ∀ x, l < x → x < 2 + (n - 3) → x ∈ upperBlock n l := fun x h1 h2 =>
    (mem_upperBlock_iff n l x).mpr ⟨h1, by omega⟩
  have notLow : ∀ x, l ≤ x → x ∉ lowerBlock l := fun x h hx => by
    rw [mem_lowerBlock_iff] at hx; omega
  have notUp : ∀ x, x ≤ l → x ∉ upperBlock n l := fun x h hx => by
    rw [mem_upperBlock_iff] at hx; omega
  have inσ : ∀ x, x ∈ lowerBlock l ∨ x ∈ upperBlock n l → x ∈ σ := fun x hx =>
    (mem_of_mem_shuffles_blocks hσ x).mpr hx
  have hlσ := not_mem_of_mem_shuffles_blocks hσ
  rcases lt_trichotomy i l with hil | hil | hil
  · have hiL := lowOf i hi.1 hil
    have hne : i ≠ l := Nat.ne_of_lt hil
    rcases lt_trichotomy j l with hjl | hjl | hjl
    · -- both letters in the lower block: `Θ = 0`
      have hjL := lowOf j hj.1 hjl
      have hpos := pos_lt_of_mem_lower_lower n l σ hσ hiL hjL hij
      have c0 : ¬ pos (σ ++ [l]) j < pos (σ ++ [l]) i := by omega
      have c2 : ¬ [j, i].Sublist (upperBlock n l) := fun h => notUp j hjl.le (h.subset (by simp))
      simp [c0, hne, c2, hjL]
    · -- `i` lower, `j = ℓ` (last): `Θ = 0`
      rw [hjl]
      have hpos := pos_lt_last n l σ hσ (inσ i (Or.inl hiL))
      have c0 : ¬ pos (σ ++ [l]) l < pos (σ ++ [l]) i := by omega
      have c2 : ¬ [l, i].Sublist (upperBlock n l) := fun h => notUp l le_rfl (h.subset (by simp))
      have c3 : ¬ [l, i].Sublist σ := fun h => hlσ (h.subset (by simp))
      simp [c0, hne, c2, c3]
    · -- `i` lower, `j` upper: `Θ = 1` iff `j` precedes `i` in `σ` (an inverted cross pair)
      have hjU := upOf j hjl hj.2
      have hiσ := inσ i (Or.inl hiL)
      have hjσ := inσ j (Or.inr hjU)
      have key := pos_lt_pos_iff_pair_sublist n l σ hσ hjσ hiσ (by omega)
      have c2 : ¬ [j, i].Sublist (upperBlock n l) := fun h => notUp i hil.le (h.subset (by simp))
      have hjnL := notLow j hjl.le
      by_cases hP : pos (σ ++ [l]) j < pos (σ ++ [l]) i
      · have c3 : [j, i].Sublist σ := key.mp hP
        simp [hP, hne, c2, c3, hjnL, hiL]
      · have c3 : ¬ [j, i].Sublist σ := fun h => hP (key.mpr h)
        simp [hP, hne, c2, c3]
  · -- `i = ℓ`, `j` upper: `Θ = 1` (`ℓ` is last)
    rw [hil]
    have hjl : l < j := by omega
    have hjU := upOf j hjl hj.2
    have hpos := pos_lt_last n l σ hσ (inσ j (Or.inr hjU))
    have c2 : ¬ [j, l].Sublist (upperBlock n l) := fun h => notUp l le_rfl (h.subset (by simp))
    have c3 := notLow l le_rfl
    simp [hpos, hjU, c2, c3]
  · -- both letters in the upper block: `Θ = 1` (an internal pair of the upper block)
    have hjl : l < j := by omega
    have hiU := upOf i hil hi.2
    have hjU := upOf j hjl hj.2
    have hpos := pos_gt_of_mem_upper_upper n l σ hσ hiU hjU hij
    have c2 : [j, i].Sublist (upperBlock n l) :=
      pair_sublist_of_pairwise (upperBlock_pairwise n l) hjU hiU (by omega) (Nat.lt_asymm hij)
    have hne : i ≠ l := by omega
    have c3 := notLow i hil.le
    simp [hpos, hne, c2, c3]

/-- On the canonical support the odd-inner `sgn` depends only on `ℓ`: it is `−1` when `j, j+1`
lie in the increasing lower block or `j + 1 = ℓ`, and `+1` when `j = ℓ` or `j, j+1` lie in the
decreasing upper block. -/
theorem sgn_pointwise (n l : ℕ) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) (j : ℕ) (hj : j ∈ oddInner n) :
    sgn ((pos (σ ++ [l]) j : ℤ) - (pos (σ ++ [l]) (j + 1) : ℤ)) = if l ≤ j then 1 else -1 := by
  obtain ⟨m, hm, hjm⟩ : ∃ m, m < (n - 4) / 2 ∧ j = 3 + 2 * m := by
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hj
    exact ⟨m, List.mem_range.mp hm, e.symm⟩
  have hl' := (mem_hardLabels_iff n l).mp hl
  have inσ : ∀ x, x ∈ lowerBlock l ∨ x ∈ upperBlock n l → x ∈ σ := fun x hx =>
    (mem_of_mem_shuffles_blocks hσ x).mpr hx
  rcases lt_trichotomy (j + 1) l with h | h | h
  · -- `j, j+1` both in the lower block
    have h1 : j ∈ lowerBlock l := (mem_lowerBlock_iff l j).mpr ⟨by omega, by omega⟩
    have h2 : j + 1 ∈ lowerBlock l := (mem_lowerBlock_iff l (j + 1)).mpr ⟨by omega, by omega⟩
    rw [sgn_natSub_of_lt (pos_lt_of_mem_lower_lower n l σ hσ h1 h2 (by omega))]
    split_ifs <;> omega
  · -- `j + 1 = ℓ`
    have h1 : j ∈ lowerBlock l := (mem_lowerBlock_iff l j).mpr ⟨by omega, by omega⟩
    rw [h, sgn_natSub_of_lt (pos_lt_last n l σ hσ (inσ j (Or.inl h1)))]
    split_ifs <;> omega
  · rcases Nat.lt_or_ge l j with h' | h'
    · -- `j, j+1` both in the upper block
      have h1 : j ∈ upperBlock n l := (mem_upperBlock_iff n l j).mpr ⟨by omega, by omega⟩
      have h2 : j + 1 ∈ upperBlock n l :=
        (mem_upperBlock_iff n l (j + 1)).mpr ⟨by omega, by omega⟩
      rw [sgn_natSub_of_gt (pos_gt_of_mem_upper_upper n l σ hσ h1 h2 (by omega))]
      split_ifs <;> omega
    · -- `j = ℓ`
      have hjl : j = l := by omega
      have h2 : j + 1 ∈ upperBlock n l :=
        (mem_upperBlock_iff n l (j + 1)).mpr ⟨by omega, by omega⟩
      have hpos := pos_lt_last n l σ hσ (inσ (j + 1) (Or.inr h2))
      rw [hjl] at hpos ⊢
      rw [sgn_natSub_of_gt hpos]
      split_ifs <;> omega

/-! ### Reindexing the three indicator sums -/

section

variable {K : Type*} [Field K]

theorem sum_map_ite_zero {γ : Type*} (L : List γ) (P : γ → Prop) [DecidablePred P]
    (f : γ → K) :
    (L.map fun p => if P p then f p else 0).sum = ((L.filter fun p => decide (P p)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem sum_anchor (n l : ℕ) (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) :
    ((hardPairs n).map fun p =>
        if p.1 = l ∧ p.2 ∈ upperBlock n l then s p.1 p.2 else 0).sum =
      ((upperBlock n l).map fun j => s l j).sum := by
  rw [sum_map_ite_zero, ((hardPairs_filter_anchor_perm n l hl).map _).sum_eq, List.map_map]
  rfl

theorem sum_internal (n l : ℕ) (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) :
    ((hardPairs n).map fun p =>
        if (p.2, p.1) ∈ internalPairs (upperBlock n l) then s p.1 p.2 else 0).sum =
      ((internalPairs (upperBlock n l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  rw [sum_map_ite_zero, ((hardPairs_filter_internal_perm n l hl).map _).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ h
  have hba0 := List.pairwise_pair.mp
    ((upperBlock_pairwise n l).sublist ((mem_internalPairs_iff _ a b).mp h))
  have hba : b < a := hba0
  simp only [Function.comp_apply, Prod.swap_prod_mk, DiskPeriodBG.sp]
  split_ifs <;> first | rfl | omega

theorem sum_cross (n l : ℕ) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) (s : ℕ → ℕ → K) :
    ((hardPairs n).map fun p =>
        if (p.2, p.1) ∈ invertedCrossPairs σ (lowerBlock l) then s p.1 p.2 else 0).sum =
      ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  rw [sum_map_ite_zero, ((hardPairs_filter_cross_perm n l σ hl hσ).map _).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ h
  obtain ⟨hsub, ha, hb⟩ := (mem_invertedCrossPairs_iff σ (lowerBlock l) a b).mp h
  have haσ : a ∈ σ := hsub.subset (by simp)
  have haU : a ∈ upperBlock n l := ((mem_of_mem_shuffles_blocks hσ a).mp haσ).resolve_left ha
  have ha' := (mem_upperBlock_iff n l a).mp haU
  have hb' := (mem_lowerBlock_iff l b).mp hb
  simp only [Function.comp_apply, Prod.swap_prod_mk, DiskPeriodBG.sp]
  split_ifs <;> first | rfl | omega

/-- The part of `E` that depends only on `ℓ` on the canonical support: the odd-inner `sgn` is `−1`
when both `j, j+1` lie in the increasing lower block or `j+1 = ℓ`, and `+1` when `j = ℓ` or both lie in
the decreasing upper block. -/
def canonicalConstant (n : ℕ) (s : ℕ → ℕ → K) (l : ℕ) : K :=
  -s 1 n - s 2 (n - 1) + (-1 : K) ^ l * s l (n - 1)
    + ((oddInner n).map fun j => (if l ≤ j then (1 : K) else -1) * (s j (n - 1) + s (j + 1) (n - 1))).sum

/-! ### C3: the canonical phase on the support -/

/-- **The `Θ`-sum of `E` on the canonical support** is the anchor sum `Σ_{j ∈ upper} s_{ℓ j}` plus
the literal 111 inversion exponent of `σ` relative to `(lowerBlock ℓ, upperBlock n ℓ)`. -/
theorem theta_sum_eq_inversionExponent (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ)
    (hl : l ∈ hardLabels n) (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    ((hardPairs n).map fun p =>
        (theta ((pos (σ ++ [l]) p.1 : ℤ) - (pos (σ ++ [l]) p.2 : ℤ)) : K) * s p.1 p.2).sum =
      ((upperBlock n l).map fun j => s l j).sum +
        BraidedPhaseDictionary111.inversionExponent s σ (lowerBlock l) (upperBlock n l) := by
  have hpt : ((hardPairs n).map fun p =>
        (theta ((pos (σ ++ [l]) p.1 : ℤ) - (pos (σ ++ [l]) p.2 : ℤ)) : K) * s p.1 p.2) =
      (hardPairs n).map fun p =>
        ((if p.1 = l ∧ p.2 ∈ upperBlock n l then s p.1 p.2 else 0) +
          (if (p.2, p.1) ∈ internalPairs (upperBlock n l) then s p.1 p.2 else 0)) +
          (if (p.2, p.1) ∈ invertedCrossPairs σ (lowerBlock l) then s p.1 p.2 else 0) := by
    apply List.map_congr_left
    intro p hp
    rw [theta_pointwise n l σ hl hσ p hp]
    push_cast
    split_ifs <;> ring
  rw [hpt, List.sum_map_add, List.sum_map_add, sum_anchor n l hl s, sum_internal n l hl s,
    sum_cross n l σ hl hσ s, BraidedPhaseDictionary111.inversionExponent, add_assoc]

/-- **The odd-inner `sgn`-sum of `E` on the canonical support** is the `ℓ`-constant pattern. -/
theorem sgn_sum_eq_constant (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    ((oddInner n).map fun j =>
        (sgn ((pos (σ ++ [l]) j : ℤ) - (pos (σ ++ [l]) (j + 1) : ℤ)) : K) *
          (s j (n - 1) + s (j + 1) (n - 1))).sum =
      ((oddInner n).map fun j =>
        (if l ≤ j then (1 : K) else -1) * (s j (n - 1) + s (j + 1) (n - 1))).sum := by
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [sgn_pointwise n l σ hl hσ j hj]
  split_ifs <;> simp

/-- **The literal 029 exponent `E` on the canonical support**: an `ℓ`-constant, the anchor sum
`Σ_{j ∈ upper} s_{ℓ j}`, and the 111 inversion exponent. -/
theorem E_on_support (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    E n s l (σ ++ [l]) =
      canonicalConstant n s l + ((upperBlock n l).map fun j => s l j).sum +
        BraidedPhaseDictionary111.inversionExponent s σ (lowerBlock l) (upperBlock n l) := by
  unfold E
  rw [sgn_sum_eq_constant n l s σ hl hσ, theta_sum_eq_inversionExponent n l s σ hl hσ]
  unfold canonicalConstant
  ring

/-! ### C4: closed forms of the rows on the support -/

theorem K2row_support (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    K2row n s (σ ++ [l]) =
      (eta n l : K) * (q n s l * (canonicalConstant n s l + ((upperBlock n l).map fun j => s l j).sum +
        BraidedPhaseDictionary111.inversionExponent s σ (lowerBlock l) (upperBlock n l))) := by
  rw [K2row_support_literal n l s σ hl hσ, E_on_support n l s σ hl hσ]

theorem K3row_support (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    K3row n s (σ ++ [l]) =
      (eta n l : K) * (-(q n s l) * (canonicalConstant n s l + ((upperBlock n l).map fun j => s l j).sum +
        BraidedPhaseDictionary111.inversionExponent s σ (lowerBlock l) (upperBlock n l)) ^ 2 / 2 -
          q n s l ^ 3 / 6) := by
  rw [K3row_support_literal n l s σ hl hσ, E_on_support n l s σ hl hσ]

/-! ### Bridge to the 111 / 096(F) convention (right word `V = (upperBlock n ℓ).reverse`)

111's `g_coefficient_F` sums `inversionExponent s P U V` over `P` interleaving `U` with `V.reverse`.
Here `σ` interleaves `lowerBlock ℓ` with `upperBlock n ℓ`, so in that convention
`V = (upperBlock n ℓ).reverse`; the output word `U ++ [ℓ] ++ V` is then the identity hard word. -/

theorem internalPairs_reverse_sum (s : ℕ → ℕ → K) {V : List ℕ} (hV : V.Nodup) :
    ((internalPairs V.reverse).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
      ((internalPairs V).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  have hperm : (internalPairs V.reverse).Perm ((internalPairs V).map Prod.swap) := by
    rw [List.perm_ext_iff_of_nodup (internalPairs_nodup (List.nodup_reverse.mpr hV))
      ((internalPairs_nodup hV).map Prod.swap_injective)]
    rintro ⟨x, y⟩
    rw [mem_internalPairs_iff, List.mem_map]
    constructor
    · intro h
      refine ⟨(y, x), (mem_internalPairs_iff V y x).mpr ?_, rfl⟩
      simpa using List.reverse_sublist.mpr h
    · rintro ⟨⟨a, b⟩, h, he⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hab := (mem_internalPairs_iff V a b).mp h
      simpa using List.reverse_sublist.mpr hab
  rw [(hperm.map _).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  exact DiskPeriodBG.sp_comm s b a

/-- The 111 inversion exponent does not see the orientation of the right word. -/
theorem inversionExponent_reverse_right (s : ℕ → ℕ → K) (P U : List ℕ) {V : List ℕ}
    (hV : V.Nodup) :
    BraidedPhaseDictionary111.inversionExponent s P U V.reverse =
      BraidedPhaseDictionary111.inversionExponent s P U V := by
  unfold BraidedPhaseDictionary111.inversionExponent
  rw [internalPairs_reverse_sum s hV]

/-- `E` on the canonical support in terms of the literal 111 additive exponent
`exponent s ℓ σ U V` with `U = lowerBlock ℓ`, `V = (upperBlock n ℓ).reverse`. -/
theorem E_on_support_exponent (n l : ℕ) (s : ℕ → ℕ → K) (σ : List ℕ) (hl : l ∈ hardLabels n)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    E n s l (σ ++ [l]) =
      canonicalConstant n s l +
        BraidedPhaseDictionary111.exponent s l σ (lowerBlock l) (upperBlock n l).reverse := by
  have hanchor : (((upperBlock n l).reverse).map (DiskPeriodBG.sp s l)).sum =
      ((upperBlock n l).map fun j => s l j).sum := by
    rw [List.map_reverse, List.sum_reverse]
    congr 1
    apply List.map_congr_left
    intro j hj
    have := (mem_upperBlock_iff n l j).mp hj
    simp only [DiskPeriodBG.sp]
    split_ifs <;> first | rfl | omega
  rw [E_on_support n l s σ hl hσ,
    ← inversionExponent_reverse_right s σ (lowerBlock l) (upperBlock_nodup n l)]
  unfold BraidedPhaseDictionary111.exponent BraidedPhaseDictionary111.inversionExponent
  rw [hanchor]
  ring

/-- In the 111 convention the output word `U ++ [ℓ] ++ V` of the canonical row is the identity hard
word `2, …, n−2`. -/
theorem canonical_output_word (n l : ℕ) (hl : l ∈ hardLabels n) :
    lowerBlock l ++ [l] ++ (upperBlock n l).reverse = hardLabels n := by
  have hl' := (mem_hardLabels_iff n l).mp hl
  rw [upperBlock, List.reverse_reverse, List.append_assoc, List.singleton_append]
  have e1 : l :: List.range' (l + 1) (n - 2 - l) = List.range' l (n - 1 - l) := by
    rw [show n - 1 - l = (n - 2 - l) + 1 by omega, List.range'_succ]
  have h2 : (2 : ℕ) + (l - 2) = l := by omega
  have h3 : l - 2 + (n - 1 - l) = n - 3 := by omega
  rw [e1, lowerBlock, hardLabels, ← h3, ← List.range'_append_1, h2]

/-- The row sign `η_ℓ = (−1)^{n+ℓ}` is the 111 sign `(−1)^{|V|}` with `V = (upperBlock n ℓ).reverse`
(this is not the split-cut parity `(−1)^{r−p}` of 096 CUT-REDUCTION). -/
theorem eta_eq_neg_one_pow_upper_length (n l : ℕ) (hl : l ∈ hardLabels n) :
    eta n l = (-1) ^ ((upperBlock n l).reverse).length := by
  have hl' := (mem_hardLabels_iff n l).mp hl
  rw [eta, upperBlock, List.reverse_reverse, List.length_range']
  have h : n + l = (n - 2 - l) + 2 * (l + 1) := by omega
  rw [h, pow_add, pow_mul]
  norm_num

end

/-! ### C5: exactly `2^{n−4}` columns carry a canonical term -/

theorem columns_nodup (n : ℕ) : (columns n).Nodup :=
  (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (hardLabels_nodup n))

theorem mem_columns_of_mem_terms (n l : ℕ) (r : List ℕ) (h : (l, r) ∈ terms n) :
    r ∈ columns n := by
  obtain ⟨hl, σ, hσ, rfl⟩ := (mem_terms_iff n l r).mp h
  have hl' := (mem_hardLabels_iff n l).mp hl
  exact List.mem_permutations'.mpr
    (perm_hardLabels_of_mem_orderings n l (by omega) (by omega) _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩))

theorem card_support (n : ℕ) (hn : 4 ≤ n) :
    ((columns n).filter fun r => termsOf n r ≠ []).length = 2 ^ (n - 4) := by
  have hsnd : ((terms n).map Prod.snd).Nodup :=
    (terms_nodup n).map_on (fun t ht t' ht' h => terms_snd_inj n t ht t' ht' h)
  have hperm : ((columns n).filter fun r => termsOf n r ≠ []).Perm ((terms n).map Prod.snd) := by
    rw [List.perm_ext_iff_of_nodup ((columns_nodup n).filter _) hsnd]
    intro r
    rw [List.mem_filter, decide_eq_true_eq, termsOf_ne_nil_iff, List.mem_map]
    constructor
    · rintro ⟨_, t, ht, htr⟩
      exact ⟨t, ht, htr⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_columns_of_mem_terms n t.1 t.2 ht, t, ht, rfl⟩
  rw [hperm.length_eq, List.length_map, length_terms n hn]

end YMEYM.CanonicalRowSupport132
