import YMEYM.CayleyCollinearDomain

/-!
# From the positional domain to the recursion's channel conditions

Literal derivations, from `PositionalDomain G Q l M r` alone, of

* `SafeRootChannels G l M r` (`safeRootChannels`): in a root partition other than the two
  exceptional ones, no descendant interval is (as a list) one of the two exceptional intervals.
  A block of the maximal length `R − 1` leaves exactly two singleton siblings
  (`shape_of_long_block`), which forces the left or the right partition
  (`eq_partition_of_leftWord_mem`, `eq_partition_of_rightWord_mem`; a periodic word lands on the
  other one, so repeated momentum values are handled without merging positions);
* the two order-`X` propagators `D_L`, `D_R` are nonzero (`CayleyCollinearDomain.left_pole_ne_zero`,
  `right_pole_ne_zero`);
* `Reg (metric G) (H.map lift ++ [0])` (`reg_original`) and
  `Reg (metric G) (H.tail.map lift ++ [P] ++ [0])` (`reg_rotated`): every proper odd interval is
  either positional-nonexceptional (nonzero endpoint norm ⇒ nonzero Laurent propagator), or one of
  `D_L`, `D_R` (nonzero of order one, not a unit). For the rotated word the intervals reaching the
  final zero are converted to complementary prefixes by exact Laurent conservation.
-/

set_option autoImplicit false

namespace YMEYM.CayleyCollinearDomain

open YMEYM.CayleyTrees YMEYM.ChiralSoftRegular YMEYM.CayleyCollinearInterpolation
  YMEYM.CayleyJetRecursion

/-! ### Pure list bookkeeping -/

section Lists

variable {α : Type*}

theorem length_le_flatten_length : ∀ (l : List (List α)), (∀ c ∈ l, c ≠ []) →
    l.length ≤ l.flatten.length
  | [], _ => by simp
  | c :: l, h => by
    have hc : 0 < c.length := List.length_pos_of_ne_nil (h c (List.mem_cons_self ..))
    have ih := length_le_flatten_length l (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem all_singleton_of_length_eq : ∀ (l : List (List α)), (∀ c ∈ l, c ≠ []) →
    l.flatten.length = l.length → ∀ c ∈ l, c.length = 1
  | [], _, _ => by simp
  | c :: l, h, hl => by
    have hc : 0 < c.length := List.length_pos_of_ne_nil (h c (List.mem_cons_self ..))
    have h1 := length_le_flatten_length l (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.length_cons, List.flatten_cons, List.length_append] at hl
    have hc1 : c.length = 1 := by omega
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hc1
    · exact all_singleton_of_length_eq l (fun d hd => h d (List.mem_cons_of_mem _ hd)) (by omega)
        d hd

/-- A block two shorter than the word leaves exactly two singleton siblings. -/
theorem shape_of_long_block {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w)
    {b : List α} (hb : b ∈ p) (hlen : b.length + 2 = w.length) :
    ∃ x y : α, p = [b, [x], [y]] ∨ p = [[x], b, [y]] ∨ p = [[x], [y], b] := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hb
  obtain ⟨hf, hne, -, h3, -⟩ := mem_oddSplits_iff.mp hp
  have hne₁ : ∀ c ∈ p₁, c ≠ [] := fun c hc => hne c (by simp [hc])
  have hne₂ : ∀ c ∈ p₂, c ≠ [] := fun c hc => hne c (by simp [hc])
  have hl₁ := length_le_flatten_length p₁ hne₁
  have hl₂ := length_le_flatten_length p₂ hne₂
  have hw : w.length = p₁.flatten.length + b.length + p₂.flatten.length := by
    rw [← hf]; simp only [List.flatten_append, List.flatten_cons, List.length_append]; omega
  simp only [List.length_append, List.length_cons] at h3
  have hs₁ := all_singleton_of_length_eq p₁ hne₁ (by omega)
  have hs₂ := all_singleton_of_length_eq p₂ hne₂ (by omega)
  have hsum : p₁.length + p₂.length = 2 := by omega
  rcases p₁ with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, p₁'⟩⟩⟩ <;>
    rcases p₂ with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, p₂'⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hsum <;> try omega
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hs₂ d₁ (by simp))
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (hs₂ d₂ (by simp))
    exact ⟨x, y, Or.inl rfl⟩
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hs₁ c₁ (by simp))
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (hs₂ d₁ (by simp))
    exact ⟨x, y, Or.inr (Or.inl rfl)⟩
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hs₁ c₁ (by simp))
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (hs₁ c₂ (by simp))
    exact ⟨x, y, Or.inr (Or.inr rfl)⟩

end Lists

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The word and its two exceptional intervals -/

section Words

variable (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem leftWord_length : (leftWord (K := K) l M).length = M.length + 1 := by
  simp [leftWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem rightWord_length : (rightWord (K := K) M r).length = M.length + 1 := by
  simp [rightWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem word_eq_left : word l M r = leftWord l M ++ [some r, none] := by
  simp [word, hardWord, leftWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem word_eq_right : word l M r = some l :: (rightWord M r ++ [none]) := by
  simp [word, hardWord, rightWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem none_notMem_leftWord : (none : Label (K := K) (ι := ι)) ∉ leftWord l M := by
  simp [leftWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem none_notMem_rightWord : (none : Label (K := K) (ι := ι)) ∉ rightWord M r := by
  simp [rightWord]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem word_take_left : (word l M r).take (M.length + 1) = leftWord l M := by
  rw [word_eq_left, List.take_left' (leftWord_length l M)]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem word_drop_take_right : ((word l M r).drop 1).take (M.length + 1) = rightWord M r := by
  rw [word_eq_right, List.drop_succ_cons, List.drop_zero, List.take_left' (rightWord_length M r)]

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem leftWord_isInfix : leftWord l M <:+: word l M r := by
  rw [word_eq_left]; exact (List.prefix_append _ _).isInfix

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem rightWord_isInfix : rightWord M r <:+: word l M r := by
  rw [word_eq_right]
  exact ((List.prefix_append _ _).isInfix).trans (List.suffix_cons _ _).isInfix

end Words

/-! ### Lemma A: non-exceptional intervals have nonzero endpoint norm -/

theorem interval_ne_zero {G : Matrix ι ι K} {Q : ι → K}
    {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}
    (D : PositionalDomain G Q l M r) {u : List (Label (K := K) (ι := ι))}
    (hu : u <:+: word l M r) (h3 : 3 ≤ u.length) (hodd : u.length % 2 = 1)
    (hle : u.length + 1 ≤ (hardWord l M r).length)
    (hL : u ≠ leftWord l M) (hR : u ≠ rightWord M r) :
    prop (Matrix.toBilin' G) (u.map endpoint) ≠ 0 := by
  obtain ⟨s, hs, hu'⟩ := (isInfix_iff_drop_take _ _).mp hu
  rw [word_length] at hs
  rw [hardWord_length] at hle
  have key := D.interval s u.length hodd h3 (by rw [hardWord_length]; exact hle)
    (by rw [hardWord_length]; omega) ?_ ?_
  · rw [← hu'] at key
    exact key
  · rintro ⟨rfl, hd⟩
    apply hL
    rw [hu', List.drop_zero, ← word_take_left l M r]
    congr 1
    rw [hardWord_length] at hd
    omega
  · rintro ⟨rfl, hd⟩
    apply hR
    rw [hu', ← word_drop_take_right l M r]
    congr 1
    rw [hardWord_length] at hd
    omega

/-! ### Lemma B: an exceptional block forces an exceptional root partition -/

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem eq_partition_of_leftWord_mem
    {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}
    {p : List (List (Label (K := K) (ι := ι)))} (hp : p ∈ oddSplits (word l M r))
    (hb : leftWord l M ∈ p) :
    p = leftPartition l M r ∨ p = rightPartition l M r := by
  obtain ⟨x, y, h⟩ := shape_of_long_block hp hb (by rw [leftWord_length, word_length])
  have hf := flatten_of_mem_oddSplits hp
  rcases h with rfl | rfl | rfl
  · left
    rw [word_eq_left] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append] at hf
    have := List.append_cancel_left hf
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · right
    rw [word_eq_left] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append] at hf
    -- hf : x :: (leftWord l M ++ [y]) = leftWord l M ++ some r :: [none]
    have h2 := List.append_inj' (s₁ := x :: leftWord l M) (t₁ := [y])
      (s₂ := leftWord l M ++ [some r]) (t₂ := [none]) (by simpa using hf) (by simp)
    obtain ⟨h21, h22⟩ := h2
    simp only [List.cons.injEq, and_true] at h22
    subst h22
    have hx : x = some l := by
      have := congrArg (fun t => t.head?) h21
      simpa [leftWord] using this
    have hlr : leftWord l M = rightWord M r := by
      have := congrArg List.tail h21
      simpa [leftWord, rightWord] using this
    subst hx
    rw [hlr]
    rfl
  · exfalso
    rw [word_eq_left] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append] at hf
    have := congrArg List.getLast? hf
    simp only [List.getLast?_append, List.getLast?_cons, List.getLast?_nil,
      leftWord, List.getLast?_map] at this
    cases M.getLast? <;> simp at this

omit [Field K] [Fintype ι] [DecidableEq ι] in
theorem eq_partition_of_rightWord_mem
    {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}
    {p : List (List (Label (K := K) (ι := ι)))} (hp : p ∈ oddSplits (word l M r))
    (hb : rightWord M r ∈ p) :
    p = leftPartition l M r ∨ p = rightPartition l M r := by
  obtain ⟨x, y, h⟩ := shape_of_long_block hp hb (by rw [rightWord_length, word_length])
  have hf := flatten_of_mem_oddSplits hp
  have hlast : (rightWord (K := K) M r).getLast? = some (some r) := by
    simp [rightWord]
  rcases h with rfl | rfl | rfl
  · left
    rw [word_eq_right] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append] at hf
    -- hf : rightWord M r ++ x :: [y] = some l :: (rightWord M r ++ [none])
    have h2 := List.append_inj' (s₁ := rightWord M r ++ [x]) (t₁ := [y])
      (s₂ := some l :: rightWord M r) (t₂ := [none]) (by simpa using hf) (by simp)
    obtain ⟨h21, h22⟩ := h2
    simp only [List.cons.injEq, and_true] at h22
    subst h22
    have hx : x = some r := by
      have := congrArg List.getLast? h21
      rw [List.getLast?_append, List.getLast?_singleton, List.getLast?_cons, hlast] at this
      simpa using this
    have hlr : rightWord M r = leftWord l M := by
      have := congrArg (fun t => t.take (M.length + 1)) h21
      rw [List.take_append_of_le_length (by rw [rightWord_length]),
        List.take_of_length_le (by rw [rightWord_length]), List.take_succ_cons] at this
      rw [this, leftWord, rightWord, List.map_append, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp), List.map_cons]
    subst hx
    rw [hlr]
    rfl
  · right
    rw [word_eq_right] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append,
      List.cons.injEq] at hf
    obtain ⟨rfl, hf⟩ := hf
    have := List.append_cancel_left hf
    simp only [List.cons.injEq, and_true] at this
    subst this
    rfl
  · exfalso
    rw [word_eq_right] at hf
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append] at hf
    have := congrArg List.getLast? hf
    simp [List.getLast?_cons, hlast] at this

/-! ### `SafeRootChannels` from the positional domain -/

theorem safeRootChannels {G : Matrix ι ι K} {Q : ι → K}
    {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}
    (D : PositionalDomain G Q l M r) : SafeRootChannels G l M r where
  left := by
    intro u hu h3 hL hodd
    rw [leftWord_length] at hL
    apply interval_ne_zero D (hu.trans (leftWord_isInfix l M r)) h3 (Nat.odd_iff.mp hodd)
    · rw [hardWord_length]; omega
    · intro h; rw [h, leftWord_length] at hL; omega
    · intro h; rw [h, rightWord_length] at hL; omega
  right := by
    intro u hu h3 hL hodd
    rw [rightWord_length] at hL
    apply interval_ne_zero D (hu.trans (rightWord_isInfix l M r)) h3 (Nat.odd_iff.mp hodd)
    · rw [hardWord_length]; omega
    · intro h; rw [h, leftWord_length] at hL; omega
    · intro h; rw [h, rightWord_length] at hL; omega
  other := by
    intro p hp hL hR b hb u hu h3 hlen hodd
    have hbw := CayleySingleSoft.block_infix hp hb
    have hblen := length_add_two_le_of_mem_oddSplits hp hb
    rw [word_length] at hblen
    apply interval_ne_zero D (hu.trans hbw) h3 (Nat.odd_iff.mp hodd)
    · rw [hardWord_length]; omega
    · intro hul
      have hul' : u.length = M.length + 1 := by rw [hul, leftWord_length]
      have hlen' : u.length = b.length := by omega
      have hub : u = b := hu.eq_of_length hlen'
      rw [hul] at hub
      rcases eq_partition_of_leftWord_mem hp (hub ▸ hb) with h | h
      · exact hL h
      · exact hR h
    · intro hur
      have hur' : u.length = M.length + 1 := by rw [hur, rightWord_length]
      have hlen' : u.length = b.length := by omega
      have hub : u = b := hu.eq_of_length hlen'
      rw [hur] at hub
      rcases eq_partition_of_rightWord_mem hp (hub ▸ hb) with h | h
      · exact hL h
      · exact hR h

/-! ### `Reg` of the original and of the rotated word -/

section Reg

variable {G : Matrix ι ι K} {Q : ι → K}
variable {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}

omit [Fintype ι] [DecidableEq ι] in
/-- Positional intervals of the label word, in series form. -/
theorem interval_endpoint_eq (s d : ℕ) :
    (((word l M r).drop s).take d).map endpoint =
      (((hardWord l M r ++ [0]).drop s).take d).map atZero := by
  rw [List.map_take, List.map_drop, word_map_endpoint, ← List.map_drop, ← List.map_take]

theorem PositionalDomain.interval' (D : PositionalDomain G Q l M r) (s d : ℕ) (hodd : d % 2 = 1)
    (h3 : 3 ≤ d) (hd : d + 1 ≤ M.length + 2) (hs : s + d ≤ M.length + 3)
    (hL : ¬ (s = 0 ∧ d + 1 = M.length + 2)) (hR : ¬ (s = 1 ∧ d + 1 = M.length + 2)) :
    prop (Matrix.toBilin' G) ((((hardWord l M r ++ [0]).drop s).take d).map atZero) ≠ 0 := by
  rw [← interval_endpoint_eq]
  exact D.interval s d hodd h3 (by rw [hardWord_length]; exact hd) (by rw [hardWord_length]; exact hs)
    (by rw [hardWord_length]; exact hL) (by rw [hardWord_length]; exact hR)

omit [Fintype ι] [DecidableEq ι] in
theorem hardWord_take_left : (hardWord l M r ++ [0]).take (M.length + 1) = l :: M := by
  simp only [hardWord, List.cons_append, List.take_succ_cons, List.append_assoc]
  rw [List.take_append_of_le_length le_rfl, List.take_length]

omit [Fintype ι] [DecidableEq ι] in
theorem hardWord_drop_take_right :
    ((hardWord l M r ++ [0]).drop 1).take (M.length + 1) = M ++ [r] := by
  simp only [hardWord, List.cons_append, List.drop_succ_cons, List.drop_zero]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_parent : atZero (parent Q) = 0 := by
  funext i; simp [atZero, parent, soft]

/-- **`Reg` of the original word `H.map lift ++ [0]`** from the positional domain. -/
theorem reg_original [CharZero K] (hG : ∀ i j, G i j = G j i) (D : PositionalDomain G Q l M r)
    (heven : M.length % 2 = 0)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hl : seriesMetric G l l = 0) (hr : seriesMetric G r r = 0)
    (hQ : Matrix.toBilin' G Q Q = 0) :
    CayleySingleSoft.Reg (metric G) ((hardWord l M r).map lift ++ [0]) := by
  intro u hu hodd h3 hlt
  have hw : (hardWord l M r).map lift ++ [0] = (hardWord l M r ++ [0]).map lift := by
    simp [lift_zero]
  rw [hw] at hu hlt
  simp only [List.length_map, List.length_append, hardWord_length, List.length_singleton] at hlt
  obtain ⟨s, hs, hu'⟩ := (isInfix_iff_drop_take _ _).mp hu
  simp only [List.length_map, List.length_append, hardWord_length, List.length_singleton] at hs
  rw [← List.map_drop, ← List.map_take] at hu'
  by_cases hex : (s = 0 ∧ u.length + 1 = M.length + 2) ∨ (s = 1 ∧ u.length + 1 = M.length + 2)
  · rcases hex with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · rw [hu', List.drop_zero, show u.length = M.length + 1 by omega, hardWord_take_left]
      exact left_pole_ne_zero G hG Q l M r hcons hr hQ D.right
    · rw [hu', show u.length = M.length + 1 by omega, hardWord_drop_take_right]
      exact right_pole_ne_zero G hG Q l M r hcons hl hQ D.left
  · rw [hu']
    apply prop_ne_zero_of_endpoint
    exact D.interval' s u.length hodd h3 (by omega) (by omega) (fun h => hex (Or.inl h))
      (fun h => hex (Or.inr h))

/-- The rotated series word `H.tail ++ [P] ++ [0]`. -/
noncomputable def rotated (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (Q : ι → K) : List (ι → PowerSeries K) := (M ++ [r]) ++ [parent Q] ++ [0]

omit [Fintype ι] [DecidableEq ι] in
theorem rotated_length : (rotated M r Q).length = M.length + 3 := by
  simp [rotated]

omit [Fintype ι] [DecidableEq ι] in
theorem rotated_map_lift :
    ((M ++ [r]).map lift ++ [lift (parent Q)]) ++ 0 :: [] = (rotated M r Q).map lift := by
  simp [rotated, lift_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Intervals of the rotated word not reaching the final zero have the endpoint values of the
original intervals shifted by one position. -/
theorem rotated_interval_atZero (s d : ℕ) (hsd : s + d ≤ M.length + 2) :
    (((rotated M r Q).drop s).take d).map atZero =
      (((hardWord l M r ++ [0]).drop (s + 1)).take d).map atZero := by
  rw [List.map_take, List.map_drop, List.map_take, List.map_drop]
  have h1 : (rotated M r Q).map atZero = ((M ++ [r]).map atZero ++ [0]) ++ [0] := by
    simp [rotated, atZero_parent, atZero_zero]
  have h2 : (hardWord l M r ++ [0]).map atZero = atZero l :: ((M ++ [r]).map atZero ++ [0]) := by
    simp [hardWord, atZero_zero]
  rw [h1, h2, List.drop_succ_cons]
  have hlen : s ≤ ((M ++ [r]).map atZero ++ [0]).length := by simp; omega
  rw [List.drop_append_of_le_length hlen, List.take_append_of_le_length]
  simp only [List.length_drop, List.length_append, List.length_map, List.length_singleton]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem lift_neg (v : ι → PowerSeries K) : lift (-v) = -lift v := by
  funext i; simp [lift]

/-- **`Reg` of the rotated word `H.tail.map lift ++ [P] ++ [0]`** from the positional domain.
Intervals reaching the final zero are handled by exact conservation: their Laurent momentum is
minus that of the complementary prefix of the original word. -/
theorem reg_rotated [CharZero K] (hG : ∀ i j, G i j = G j i) (D : PositionalDomain G Q l M r)
    (heven : M.length % 2 = 0)
    (hcons : (hardWord l M r).sum + parent Q = 0)
    (hl : seriesMetric G l l = 0) (hr : seriesMetric G r r = 0)
    (hQ : Matrix.toBilin' G Q Q = 0) :
    CayleySingleSoft.Reg (metric G) (((M ++ [r]).map lift ++ [lift (parent Q)]) ++ 0 :: []) := by
  intro u hu hodd h3 hlt
  rw [rotated_map_lift] at hu hlt
  simp only [List.length_map, rotated_length] at hlt
  obtain ⟨s, hs, hu'⟩ := (isInfix_iff_drop_take _ _).mp hu
  simp only [List.length_map, rotated_length] at hs
  rw [← List.map_drop, ← List.map_take] at hu'
  by_cases hend : s + u.length ≤ M.length + 2
  · -- not reaching the final zero: shift by one
    by_cases hex : s = 0 ∧ u.length + 1 = M.length + 2
    · obtain ⟨rfl, hd⟩ := hex
      have hR : ((rotated M r Q).drop 0).take u.length = M ++ [r] := by
        rw [List.drop_zero, show u.length = M.length + 1 by omega, rotated,
          List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp),
          List.take_of_length_le (by simp)]
      rw [hu', hR]
      exact right_pole_ne_zero G hG Q l M r hcons hl hQ D.left
    · rw [hu']
      apply prop_ne_zero_of_endpoint
      rw [rotated_interval_atZero s u.length hend]
      exact D.interval' (s + 1) u.length hodd h3 (by omega) (by omega) (by omega)
        (fun h => hex ⟨by omega, h.2⟩)
  · -- reaching the final zero: complementary prefix
    have hsd : s + u.length = M.length + 3 := by omega
    have htake : ((rotated M r Q).drop s).take u.length = (rotated M r Q).drop s :=
      List.take_of_length_le (by rw [List.length_drop, rotated_length]; omega)
    rw [hu', htake]
    -- series-level conservation
    have hTs : (rotated M r Q).sum = -l := by
      simp only [rotated, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      simp only [hardWord, List.sum_cons, List.sum_append, List.sum_nil, add_zero] at hcons
      calc M.sum + r + parent Q = (l + (M.sum + r) + parent Q) - l := by abel
        _ = -l := by rw [hcons]; abel
    have hpre : (hardWord l M r).take (s + 1) = l :: (M ++ [r]).take s := by
      simp [hardWord]
    have hTtake : (rotated M r Q).take s = (M ++ [r]).take s := by
      rw [rotated, List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
    have hsum : ((rotated M r Q).drop s).sum = -((hardWord l M r).take (s + 1)).sum := by
      have h := CayleyReroot.sum_take_add_sum_drop (rotated M r Q) s
      rw [hTs, hTtake] at h
      rw [hpre, List.sum_cons]
      calc ((rotated M r Q).drop s).sum
          = (((M ++ [r]).take s).sum + ((rotated M r Q).drop s).sum) - ((M ++ [r]).take s).sum := by
            abel
        _ = -(l + ((M ++ [r]).take s).sum) := by rw [h]; abel
    have hprop : prop (metric G) (((rotated M r Q).drop s).map lift) =
        prop (metric G) (((hardWord l M r).take (s + 1)).map lift) := by
      simp only [prop, total, lift_sum, hsum, lift_neg, map_neg, LinearMap.neg_apply, neg_neg]
    rw [hprop]
    by_cases hex : s + 1 = M.length + 1
    · have hL : (hardWord l M r).take (s + 1) = l :: M := by
        rw [hex, hardWord, List.take_succ_cons, List.take_append_of_le_length le_rfl,
          List.take_length]
      rw [hL]
      exact left_pole_ne_zero G hG Q l M r hcons hr hQ D.right
    · apply prop_ne_zero_of_endpoint
      have h0 : (hardWord l M r).take (s + 1) =
          ((hardWord l M r ++ [0]).drop 0).take (s + 1) := by
        rw [List.drop_zero, List.take_append_of_le_length (by rw [hardWord_length]; omega)]
      rw [h0]
      exact D.interval' 0 (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Reg

end YMEYM.CayleyCollinearDomain

