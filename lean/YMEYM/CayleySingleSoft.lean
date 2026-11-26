/-
# The single-soft (Adler) identity for the actual Cayley numerator, at the zero-soft endpoint

For the ordered Cayley generator of `YMEYM.CayleyTrees` (vertex `(-1)^m B(P_odd,P_odd)`, current
`J(W) = -(∑ V ∏ J)/B(P_W,P_W)`, `J(leaf) = 1`), we prove for a word `w = L ++ [0] ++ R` of odd
length `≥ 3`, with all other letters null (`B v v = 0`) and all *proper* odd internal intervals of
length `≥ 3` regular (`B(P_u,P_u) ≠ 0`):

* `L.length` even (soft letter at an odd one-based position): `numer B w = 0`;
* `L.length` odd: `numer B w = -(prop B w) * curr B L * curr B R`.

This is the exact `τ⁰` statement of R68 (Du–Luo, arXiv:1505.04411, eq. (1.9), §2.2.1–2.2.2) for the
current defined by the recursion, with R68's leg parity reversed (R68 numbers external legs from 2).
The proof follows R68's recursive cancellations with explicit bijections on the generated partition
lists: the block containing the soft position is isolated (`splitAt`/`glue`, a two-sided inverse
pair), soft-containing proper blocks are handled by induction, the "soft attached to the root"
terms are paired with "soft in an odd-prefix block" terms (`pairMap`/`unpairMap`), and the boundary
terms are paired by expanding the quartic-root child once; the single unpaired quartic term is
`-(prop w) J(L) J(R)`.

Corollaries: the current soft law (adding `prop B w ≠ 0`) and the on-shell amputated Adler zero
for any non-root soft position (`prop B w = 0`), for `CayleyTrees.amplitude` (root = last leg).
-/
import Mathlib.Tactic
import YMEYM.CayleyTrees

namespace YMEYM.CayleySingleSoft

open YMEYM.CayleyTrees

/-! ### A. Odd-position children of concatenations -/

section Alt

variable {α : Type*}

theorem alt_nil : alt ([] : List α) = [] := rfl

theorem alt_singleton (a : α) : alt [a] = [a] := rfl

theorem alt_cons_cons (a b : α) (l : List α) : alt (a :: b :: l) = a :: alt l := rfl

theorem alt_cons (a : α) (l : List α) : alt (a :: l) = a :: alt l.tail := by
  cases l <;> rfl

/-- `alt` of a concatenation: the second part is read from its first or second element according
to the parity of the first part. -/
theorem alt_append : ∀ (l₁ l₂ : List α),
    alt (l₁ ++ l₂) = alt l₁ ++ (if l₁.length % 2 = 0 then alt l₂ else alt l₂.tail)
  | [], l₂ => by simp [alt_nil]
  | [a], l₂ => by simp [alt_cons, alt_nil]
  | a :: b :: rest, l₂ => by
    rw [List.cons_append, List.cons_append, alt_cons_cons, alt_cons_cons, alt_append rest l₂,
      List.cons_append]
    have : (a :: b :: rest).length % 2 = rest.length % 2 := by simp; omega
    rw [this]

end Alt

/-! ### B. Isolating the block that contains a given word position -/

section Decomp

variable {α : Type*}

/-- Split a partition `p` (a list of blocks) at the letter sitting at word position `n` of
`p.flatten`: the blocks before it, the part of its block before it, the part after it, and the
blocks after it. -/
def splitAt : List (List α) → ℕ → List (List α) × List α × List α × List (List α)
  | [], _ => ([], [], [], [])
  | b :: rest, n =>
    if n < b.length then ([], b.take n, b.drop (n + 1), rest)
    else
      (b :: (splitAt rest (n - b.length)).1, (splitAt rest (n - b.length)).2.1,
        (splitAt rest (n - b.length)).2.2.1, (splitAt rest (n - b.length)).2.2.2)

/-- Reassemble a partition around the letter `x`. -/
def glue (x : α) (d : List (List α) × List α × List α × List (List α)) : List (List α) :=
  d.1 ++ (d.2.1 ++ x :: d.2.2.1) :: d.2.2.2

theorem splitAt_nil (n : ℕ) : splitAt ([] : List (List α)) n = ([], [], [], []) := rfl

theorem splitAt_cons_lt {b : List α} {rest : List (List α)} {n : ℕ} (h : n < b.length) :
    splitAt (b :: rest) n = ([], b.take n, b.drop (n + 1), rest) := by
  simp [splitAt, h]

theorem splitAt_cons_ge {b : List α} {rest : List (List α)} {n : ℕ} (h : ¬ n < b.length) :
    splitAt (b :: rest) n =
      (b :: (splitAt rest (n - b.length)).1, (splitAt rest (n - b.length)).2.1,
        (splitAt rest (n - b.length)).2.2.1, (splitAt rest (n - b.length)).2.2.2) := by
  simp [splitAt, h]

theorem glue_def (x : α) (P1 : List (List α)) (L' R' : List α) (P2 : List (List α)) :
    glue x (P1, L', R', P2) = P1 ++ (L' ++ x :: R') :: P2 := rfl

theorem flatten_glue (x : α) (P1 : List (List α)) (L' R' : List α) (P2 : List (List α)) :
    (glue x (P1, L', R', P2)).flatten = (P1.flatten ++ L') ++ x :: (R' ++ P2.flatten) := by
  simp [glue]

/-- The prefix isolated by `splitAt p n` has length exactly `n` (when `n` is a position). -/
theorem length_prefix_splitAt : ∀ (p : List (List α)) (n : ℕ), n < p.flatten.length →
    ((splitAt p n).1.flatten ++ (splitAt p n).2.1).length = n
  | [], n, h => by simp at h
  | b :: rest, n, h => by
    rw [List.flatten_cons, List.length_append] at h
    by_cases hb : n < b.length
    · rw [splitAt_cons_lt hb]
      simp [List.length_take, Nat.min_eq_left hb.le]
    · rw [splitAt_cons_ge hb]
      have ih := length_prefix_splitAt rest (n - b.length) (by omega)
      simp only [List.flatten_cons, List.append_assoc, List.length_append] at ih ⊢
      omega

/-- **Round trip 1**: reassembling the split of a partition of `L ++ x :: R` at position
`L.length` gives the partition back. -/
theorem glue_splitAt (x : α) : ∀ (p : List (List α)) (L R : List α),
    p.flatten = L ++ x :: R → glue x (splitAt p L.length) = p
  | [], L, R, h => by simp at h
  | b :: rest, L, R, h => by
    rw [List.flatten_cons] at h
    by_cases hb : L.length < b.length
    · rw [splitAt_cons_lt hb, glue_def, List.nil_append]
      congr 1
      have hx : b[L.length]? = some x := by
        have h1 : (b ++ rest.flatten)[L.length]? = (L ++ x :: R)[L.length]? := by rw [h]
        rw [List.getElem?_append_left hb, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero] at h1
        exact h1
      have hx' : b[L.length] = x := by
        rw [List.getElem?_eq_some_iff] at hx
        obtain ⟨_, hx⟩ := hx
        exact hx
      conv_rhs => rw [← List.take_append_drop L.length b, List.drop_eq_getElem_cons hb, hx']
    · rw [splitAt_cons_ge hb]
      push Not at hb
      have hbL : b = L.take b.length := by
        have h1 := congrArg (List.take b.length) h
        rw [List.take_left, List.take_append_of_le_length hb] at h1
        exact h1
      have hF : rest.flatten = L.drop b.length ++ x :: R := by
        have h1 := congrArg (List.drop b.length) h
        rw [List.drop_left, List.drop_append_of_le_length hb] at h1
        exact h1
      have ih := glue_splitAt x rest (L.drop b.length) R hF
      rw [List.length_drop] at ih
      simp only [glue] at ih ⊢
      rw [List.cons_append, ih]

/-- **Round trip 2**: splitting a reassembled partition at the position of `x` gives the data
back. -/
theorem splitAt_glue (x : α) : ∀ (P1 : List (List α)) (L' R' : List α) (P2 : List (List α)),
    splitAt (glue x (P1, L', R', P2)) (P1.flatten ++ L').length = (P1, L', R', P2)
  | [], L', R', P2 => by
    simp only [glue_def, List.flatten_nil, List.nil_append]
    rw [splitAt_cons_lt (by simp), List.take_left,
      show L' ++ x :: R' = (L' ++ [x]) ++ R' by simp, List.drop_left' (by simp)]
  | b :: P1, L', R', P2 => by
    simp only [glue_def, List.flatten_cons, List.cons_append]
    rw [splitAt_cons_ge (by simp)]
    have ih := splitAt_glue x P1 L' R' P2
    simp only [glue_def] at ih
    have hn : (b ++ P1.flatten ++ L').length - b.length = (P1.flatten ++ L').length := by
      simp
    rw [hn, ih]

end Decomp

/-! ### C. Terms, regularity, and the shape of a term around the soft position -/

section Soft

open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The summand `V · ∏ J` of the amputated numerator attached to a partition. -/
noncomputable def term (p : List (List V)) : K := vertex B p * (p.map (curr B)).prod

theorem numer_eq_sum_toFinset (w : List V) :
    numer B w = ∑ p ∈ (oddSplits w).toFinset, term B p := by
  rw [numer_eq, ← List.sum_toFinset _ (nodup_oddSplits w)]
  rfl

/-- **Interval regularity**: every proper internal interval of odd length `≥ 3` has a nonzero
propagator. (Nothing is assumed about `w` itself.) -/
def Reg (w : List V) : Prop :=
  ∀ u : List V, u <:+: w → u.length % 2 = 1 → 3 ≤ u.length → u.length < w.length → prop B u ≠ 0

/-- Regularity propagates to every sub-interval. -/
theorem Reg.mono {w u : List V} (h : Reg B w) (hu : u <:+: w) : Reg B u :=
  fun v hv ho h3 hl => h v (hv.trans hu) ho h3 (by have := hu.length_le; omega)

/-- The claimed value of the numerator at the zero-soft endpoint. -/
noncomputable def softNumer (L R : List V) : K :=
  if L.length % 2 = 1 then -(prop B (L ++ 0 :: R)) * curr B L * curr B R else 0

/-- Two partitions with the same odd-position momentum and two more blocks have opposite
vertices. -/
theorem vertex_add_two {p q : List (List V)} (hS : oddSum q = oddSum p)
    (hl : q.length = p.length + 2) (hp : 1 ≤ p.length) : vertex B q = -vertex B p := by
  unfold vertex
  rw [hS, hl]
  have : (p.length + 2 - 1) / 2 = (p.length - 1) / 2 + 1 := by omega
  rw [this, pow_succ]
  ring

/-- Splitting the soft block `L' ++ 0 :: R'` into `L', [0], R'` does not change the odd-position
momentum (the soft momentum is zero). -/
theorem oddSum_pair (P1 : List (List V)) (L' R' : List V) (P2 : List (List V)) :
    oddSum (P1 ++ L' :: [0] :: R' :: P2) = oddSum (P1 ++ (L' ++ 0 :: R') :: P2) := by
  unfold oddSum
  rw [alt_append, alt_append]
  by_cases h : P1.length % 2 = 0
  · simp only [h, if_true, alt_cons, List.tail_cons, List.flatten_append,
      List.flatten_cons, List.sum_append, List.sum_cons, zero_add]
    abel
  · simp only [h, if_false, List.tail_cons, alt_cons, List.flatten_append,
      List.flatten_cons, List.sum_append, List.sum_cons, List.sum_nil, zero_add]

theorem oddSum_soft_first (A : List V) (q : List (List V)) :
    oddSum ([0] :: A :: q) = oddSum q := by
  simp [oddSum, alt_cons_cons]

theorem oddSum_soft_last (q : List (List V)) (A : List V) (hq : q.length % 2 = 1) :
    oddSum (q ++ [A, [0]]) = oddSum q := by
  unfold oddSum
  rw [alt_append, if_neg (by omega)]
  simp [alt_singleton]

theorem oddSum_three_first (A C : List V) : oddSum [[0], A, C] = total C := by
  simp [oddSum, total, alt_cons_cons, alt_singleton]

theorem oddSum_three_last (C A : List V) : oddSum [C, A, [0]] = total C := by
  simp [oddSum, total, alt_cons_cons, alt_singleton]

theorem oddSum_three_mid (L R : List V) : oddSum [L, [0], R] = total L + total R := by
  simp [oddSum, total, alt_cons_cons, alt_singleton]

theorem total_soft (L R : List V) : total (L ++ 0 :: R) = total L + total R := by
  simp [total]

/-- The term of a soft-in-block partition in terms of the split data. -/
theorem term_glue (P1 : List (List V)) (L' R' : List V) (P2 : List (List V)) :
    term B (glue 0 (P1, L', R', P2)) =
      vertex B (glue 0 (P1, L', R', P2)) *
        ((P1.map (curr B)).prod * curr B (L' ++ 0 :: R') * (P2.map (curr B)).prod) := by
  simp [term, glue_def, List.prod_append, mul_assoc]

/-- The paired partition `P1 ++ L' :: [0] :: R' :: P2` has the opposite term when
`J(L' ++ 0 :: R') = J(L') J(R')`. -/
theorem term_pair (P1 : List (List V)) (L' R' : List V) (P2 : List (List V))
    (hJ : curr B (L' ++ 0 :: R') = curr B L' * curr B R') :
    term B (P1 ++ L' :: [0] :: R' :: P2) = -term B (glue 0 (P1, L', R', P2)) := by
  rw [term_glue, term, vertex_add_two B (oddSum_pair P1 L' R' P2) (by simp; omega)
    (by simp; omega), hJ]
  simp only [glue_def, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    curr_singleton]
  ring

theorem term_soft_first (A : List V) (q : List (List V)) (hq : 1 ≤ q.length) :
    term B ([0] :: A :: q) = -(curr B A * term B q) := by
  rw [term, term, vertex_add_two B (oddSum_soft_first A q) (by simp) hq]
  simp [curr_singleton]
  ring

theorem term_soft_last (q : List (List V)) (A : List V) (hq : q.length % 2 = 1) :
    term B (q ++ [A, [0]]) = -(curr B A * term B q) := by
  rw [term, term, vertex_add_two B (oddSum_soft_last q A hq) (by simp) (by omega)]
  simp [curr_singleton, List.prod_append]
  ring

theorem term_three_first (A C : List V) :
    term B [[0], A, C] = -(prop B C) * curr B A * curr B C := by
  simp [term, vertex, oddSum_three_first, prop, curr_singleton]
  ring

theorem term_three_last (C A : List V) :
    term B [C, A, [0]] = -(prop B C) * curr B C * curr B A := by
  simp [term, vertex, oddSum_three_last, prop, curr_singleton]
  ring

theorem term_three_mid (L R : List V) :
    term B [L, [0], R] = -(prop B (L ++ 0 :: R)) * curr B L * curr B R := by
  simp [term, vertex, oddSum_three_mid, prop, total_soft, curr_singleton]
  ring

/-! ### D. The data of a member of `oddSplits (L ++ 0 :: R)` -/

/-- Everything `mem_oddSplits_iff` says, read off the split at the soft position. -/
theorem spec_of_mem {L R : List V} {p : List (List V)} (hp : p ∈ oddSplits (L ++ 0 :: R))
    {P1 : List (List V)} {L' R' : List V} {P2 : List (List V)}
    (hd : splitAt p L.length = (P1, L', R', P2)) :
    p = glue 0 (P1, L', R', P2) ∧ P1.flatten ++ L' = L ∧ R' ++ P2.flatten = R ∧
      (∀ b ∈ P1, b ≠ [] ∧ b.length % 2 = 1) ∧ (∀ b ∈ P2, b ≠ [] ∧ b.length % 2 = 1) ∧
      (L' ++ 0 :: R').length % 2 = 1 ∧ (P1.length + 1 + P2.length) % 2 = 1 ∧
      3 ≤ P1.length + 1 + P2.length := by
  obtain ⟨hf, hne, hodd, h3, hb⟩ := mem_oddSplits_iff.mp hp
  have hg : p = glue 0 (P1, L', R', P2) := by rw [← hd, glue_splitAt 0 p L R hf]
  have hlen : (P1.flatten ++ L').length = L.length := by
    have := length_prefix_splitAt p L.length (by rw [hf]; simp)
    rwa [hd] at this
  have hfl : (P1.flatten ++ L') ++ 0 :: (R' ++ P2.flatten) = L ++ 0 :: R := by
    rw [← flatten_glue, ← hg, hf]
  obtain ⟨h1, h2⟩ := List.append_inj hfl hlen
  refine ⟨hg, h1, List.cons_injective h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    have hm : b ∈ p := by rw [hg, glue_def]; simp [hb']
    exact ⟨hne b hm, hb b hm⟩
  · intro b hb'
    have hm : b ∈ p := by rw [hg, glue_def]; simp [hb']
    exact ⟨hne b hm, hb b hm⟩
  · exact hb _ (by rw [hg, glue_def]; simp)
  · rw [hg, glue_def] at hodd; simp at hodd; omega
  · rw [hg, glue_def] at h3; simp at h3; omega

/-- Conversely, split data with the right shape reassembles to a member. -/
theorem mem_of_data {L R : List V} {P1 : List (List V)} {L' R' : List V} {P2 : List (List V)}
    (h1 : P1.flatten ++ L' = L) (h2 : R' ++ P2.flatten = R)
    (hP1 : ∀ b ∈ P1, b ≠ [] ∧ b.length % 2 = 1) (hP2 : ∀ b ∈ P2, b ≠ [] ∧ b.length % 2 = 1)
    (hb : (L' ++ 0 :: R').length % 2 = 1) (hodd : (P1.length + 1 + P2.length) % 2 = 1)
    (h3 : 3 ≤ P1.length + 1 + P2.length) :
    glue 0 (P1, L', R', P2) ∈ oddSplits (L ++ 0 :: R) := by
  rw [mem_oddSplits_iff, flatten_glue, h1, h2]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    simp only [glue_def, List.mem_append, List.mem_cons] at hb'
    rcases hb' with h | h | h
    · exact (hP1 b h).1
    · subst h; simp
    · exact (hP2 b h).1
  · simp [glue_def]; omega
  · simp [glue_def]; omega
  · intro b hb'
    simp only [glue_def, List.mem_append, List.mem_cons] at hb'
    rcases hb' with h | h | h
    · exact (hP1 b h).2
    · subst h; exact hb
    · exact (hP2 b h).2

omit [AddCommGroup V] [Module K V] in
/-- A block of a member is an interval of the word. -/
theorem block_infix {w : List V} {p : List (List V)} (hp : p ∈ oddSplits w) {b : List V}
    (hb : b ∈ p) : b <:+: w := by
  have hf := (mem_oddSplits_iff.mp hp).1
  rw [← hf]
  exact List.infix_of_mem_flatten hb

end Soft

/-! ### E. The classes of partitions and their sums -/

section Main

open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The inductive hypothesis: the identity for all strictly shorter soft words. -/
def IH (L R : List V) : Prop :=
  ∀ L' R' : List V, L'.length + R'.length < L.length + R.length →
    (∀ v ∈ L' ++ R', B v v = 0) → Reg B (L' ++ 0 :: R') → (L' ++ 0 :: R').length % 2 = 1 →
    3 ≤ (L' ++ 0 :: R').length → numer B (L' ++ 0 :: R') = softNumer B L' R'

/-- The soft letter sits alone in its block. -/
def isAlone (n : ℕ) (p : List (List V)) : Prop :=
  (splitAt p n).2.1 = [] ∧ (splitAt p n).2.2.1 = []

/-- The part of the soft block before the soft letter has odd length. -/
def oddL (n : ℕ) (p : List (List V)) : Prop := (splitAt p n).2.1.length % 2 = 1

variable {B}

/-- **Soft-containing proper block**: the induction hypothesis applies to it. -/
theorem numer_block {L R : List V} (ih : IH B L R) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) {p : List (List V)} (hp : p ∈ oddSplits (L ++ 0 :: R))
    {P1 : List (List V)} {L' R' : List V} {P2 : List (List V)}
    (hd : splitAt p L.length = (P1, L', R', P2)) (hne : ¬ (L' = [] ∧ R' = [])) :
    numer B (L' ++ 0 :: R') = softNumer B L' R' ∧ prop B (L' ++ 0 :: R') ≠ 0 := by
  obtain ⟨hg, h1, h2, -, -, hb, -, -⟩ := spec_of_mem hp hd
  have hmem : (L' ++ 0 :: R') ∈ p := by rw [hg, glue_def]; simp
  have hinf : (L' ++ 0 :: R') <:+: (L ++ 0 :: R) := block_infix hp hmem
  have hlt : (L' ++ 0 :: R').length < (L ++ 0 :: R).length := length_lt_of_mem_oddSplits hp hmem
  have h3 : 3 ≤ (L' ++ 0 :: R').length := by
    simp only [List.length_append, List.length_cons] at hb ⊢
    rcases Nat.eq_zero_or_pos L'.length with hL0 | hL0 <;>
      rcases Nat.eq_zero_or_pos R'.length with hR0 | hR0
    · exact absurd ⟨List.eq_nil_of_length_eq_zero hL0, List.eq_nil_of_length_eq_zero hR0⟩ hne
    all_goals omega
  refine ⟨ih L' R' (by simp at hlt ⊢; omega) ?_ (Reg.mono B hreg hinf) hb h3, hreg _ hinf hb h3 hlt⟩
  intro v hv
  apply hnull
  rw [List.mem_append] at hv ⊢
  rcases hv with hv | hv
  · left; rw [← h1]; exact List.mem_append_right _ hv
  · right; rw [← h2]; exact List.mem_append_left _ hv

/-- Soft letter inside a proper block at an odd one-based position: the block's current vanishes. -/
theorem curr_block_even {L R : List V} (ih : IH B L R) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) {p : List (List V)} (hp : p ∈ oddSplits (L ++ 0 :: R))
    {P1 : List (List V)} {L' R' : List V} {P2 : List (List V)}
    (hd : splitAt p L.length = (P1, L', R', P2)) (hne : ¬ (L' = [] ∧ R' = []))
    (hev : ¬ L'.length % 2 = 1) : curr B (L' ++ 0 :: R') = 0 := by
  obtain ⟨hnum, -⟩ := numer_block ih hnull hreg hp hd hne
  rw [curr_of_length_ne_one, hnum, softNumer, if_neg hev, neg_zero, zero_div]
  obtain ⟨-, -, -, -, -, hb, -, -⟩ := spec_of_mem hp hd
  intro h1
  simp only [List.length_append, List.length_cons] at h1 hb
  have : L' = [] ∧ R' = [] := ⟨List.eq_nil_of_length_eq_zero (by omega),
    List.eq_nil_of_length_eq_zero (by omega)⟩
  exact hne this

/-- Soft letter inside a proper block at an even one-based position: the block's current
factorises, `J(L' ++ 0 :: R') = J(L') J(R')`. -/
theorem curr_block_odd {L R : List V} (ih : IH B L R) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) {p : List (List V)} (hp : p ∈ oddSplits (L ++ 0 :: R))
    {P1 : List (List V)} {L' R' : List V} {P2 : List (List V)}
    (hd : splitAt p L.length = (P1, L', R', P2)) (hod : L'.length % 2 = 1) :
    curr B (L' ++ 0 :: R') = curr B L' * curr B R' := by
  have hne : ¬ (L' = [] ∧ R' = []) := by
    rintro ⟨rfl, -⟩; simp at hod
  obtain ⟨hnum, hprop⟩ := numer_block ih hnull hreg hp hd hne
  rw [curr_of_length_ne_one, hnum, softNumer, if_pos hod]
  · field_simp
  · obtain ⟨-, -, -, -, -, hb, -, -⟩ := spec_of_mem hp hd
    intro h1
    simp only [List.length_append, List.length_cons] at h1 hb
    omega

/-- **Class `evenIn`**: soft letter inside a proper block at an odd position — every term is zero. -/
theorem sum_evenIn_eq_zero {L R : List V} (ih : IH B L R) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (T : Finset (List (List V)))
    (hT : ∀ p ∈ T, p ∈ oddSplits (L ++ 0 :: R) ∧ ¬ isAlone L.length p ∧ ¬ oddL L.length p) :
    ∑ p ∈ T, term B p = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨hpS, hna, hno⟩ := hT p hp
  rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
  have hne : ¬ (L' = [] ∧ R' = []) := by
    intro h; apply hna; unfold isAlone; rw [hd]; exact h
  have hev : ¬ L'.length % 2 = 1 := by
    intro h; apply hno; unfold oddL; rw [hd]; exact h
  obtain ⟨hg, -⟩ := spec_of_mem hpS hd
  rw [hg, term_glue, curr_block_even ih hnull hreg hpS hd hne hev]
  ring

/-! #### The pairing `oddIn ↔ pairable` -/

/-- Split the soft block `L' ++ 0 :: R'` into three blocks `L', [0], R'`. -/
def pairMap (n : ℕ) (p : List (List V)) : List (List V) :=
  (splitAt p n).1 ++ (splitAt p n).2.1 :: [0] :: (splitAt p n).2.2.1 :: (splitAt p n).2.2.2

/-- Merge the two blocks adjacent to a lone soft block into it. -/
def unpairMap (n : ℕ) (p : List (List V)) : List (List V) :=
  glue 0 ((splitAt p n).1.dropLast, (splitAt p n).1.getLastD [], (splitAt p n).2.2.2.headD [],
    (splitAt p n).2.2.2.tail)

theorem dropLast_append_getLastD {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.dropLast ++ [l.getLastD d] = l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · exact absurd rfl h
  · simp

theorem getLastD_mem {α : Type*} {l : List α} (h : l ≠ []) (d : α) : l.getLastD d ∈ l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · exact absurd rfl h
  · simp

theorem headD_cons_tail {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem headD_mem {α : Type*} {l : List α} (h : l ≠ []) (d : α) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

theorem pairMap_eq_glue (n : ℕ) (p : List (List V)) {P1 : List (List V)} {L' R' : List V}
    {P2 : List (List V)} (hd : splitAt p n = (P1, L', R', P2)) :
    pairMap n p = glue 0 (P1 ++ [L'], [], [], R' :: P2) := by
  simp [pairMap, hd, glue_def]

theorem splitAt_pairMap {L : List V} (p : List (List V)) {P1 : List (List V)} {L' R' : List V}
    {P2 : List (List V)} (hd : splitAt p L.length = (P1, L', R', P2))
    (hlen : P1.flatten ++ L' = L) :
    splitAt (pairMap L.length p) L.length = (P1 ++ [L'], [], [], R' :: P2) := by
  rw [pairMap_eq_glue _ _ hd]
  have h := splitAt_glue 0 (P1 ++ [L']) [] [] (R' :: P2)
  rwa [List.flatten_append, List.flatten_singleton, List.append_nil, hlen] at h

theorem unpairMap_pairMap {L : List V} (p : List (List V)) {P1 : List (List V)} {L' R' : List V}
    {P2 : List (List V)} (hd : splitAt p L.length = (P1, L', R', P2))
    (hlen : P1.flatten ++ L' = L) (hg : p = glue 0 (P1, L', R', P2)) :
    unpairMap L.length (pairMap L.length p) = p := by
  rw [unpairMap, splitAt_pairMap p hd hlen]
  simp only [List.dropLast_concat, List.getLastD_concat, List.headD_cons, List.tail_cons]
  exact hg.symm

theorem splitAt_unpairMap {L : List V} (p : List (List V)) {P1 P2 : List (List V)}
    (hd : splitAt p L.length = (P1, [], [], P2)) (hlen : P1.flatten ++ [] = L) (hP1 : P1 ≠ []) :
    splitAt (unpairMap L.length p) L.length =
      (P1.dropLast, P1.getLastD [], P2.headD [], P2.tail) := by
  rw [unpairMap, hd]
  have h := splitAt_glue 0 P1.dropLast (P1.getLastD []) (P2.headD []) P2.tail
  have hl : P1.dropLast.flatten ++ P1.getLastD [] = L := by
    rw [← hlen, List.append_nil]
    conv_rhs => rw [← dropLast_append_getLastD hP1 []]
    simp
  rwa [hl] at h

theorem pairMap_unpairMap {L : List V} (p : List (List V)) {P1 P2 : List (List V)}
    (hd : splitAt p L.length = (P1, [], [], P2)) (hlen : P1.flatten ++ [] = L) (hP1 : P1 ≠ [])
    (hP2 : P2 ≠ []) (hg : p = glue 0 (P1, [], [], P2)) :
    pairMap L.length (unpairMap L.length p) = p := by
  rw [pairMap, splitAt_unpairMap p hd hlen hP1]
  simp only
  rw [hg, glue_def]
  conv_rhs => rw [← dropLast_append_getLastD hP1 [], ← headD_cons_tail hP2 []]
  simp

/-- **Class `oddIn` pairs with class `pairable`**, term by term with opposite signs. -/
theorem sum_pairable_eq_neg_sum_oddIn {L R : List V} (ih : IH B L R)
    (hnull : ∀ v ∈ L ++ R, B v v = 0) (hreg : Reg B (L ++ 0 :: R))
    (T₁ T₂ : Finset (List (List V)))
    (h₁ : ∀ p, p ∈ T₁ ↔ p ∈ oddSplits (L ++ 0 :: R) ∧ ¬ isAlone L.length p ∧ oddL L.length p)
    (h₂ : ∀ p, p ∈ T₂ ↔ p ∈ oddSplits (L ++ 0 :: R) ∧ isAlone L.length p ∧
      (splitAt p L.length).1 ≠ [] ∧ (splitAt p L.length).2.2.2 ≠ [] ∧
      4 ≤ (splitAt p L.length).1.length + (splitAt p L.length).2.2.2.length) :
    ∑ p ∈ T₂, term B p = -∑ p ∈ T₁, term B p := by
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_nbij' (pairMap L.length) (unpairMap L.length) ?_ ?_ ?_ ?_ ?_
  · -- pairMap maps oddIn into pairable
    intro p hp
    rw [h₁] at hp
    obtain ⟨hpS, hna, hod⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold oddL at hod; rw [hd] at hod
    change L'.length % 2 = 1 at hod
    obtain ⟨-, h1, h2, hP1, hP2, hb, hcnt, h3⟩ := spec_of_mem hpS hd
    simp only [List.length_append, List.length_cons] at hb
    have hR' : R'.length % 2 = 1 := by omega
    rw [h₂]
    unfold isAlone
    rw [splitAt_pairMap p hd h1]
    refine ⟨?_, ⟨rfl, rfl⟩, by simp, by simp, ?_⟩
    · rw [pairMap_eq_glue _ _ hd]
      refine mem_of_data ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa using h1
      · simpa using h2
      · intro b hb'
        rw [List.mem_append, List.mem_singleton] at hb'
        rcases hb' with hb' | rfl
        · exact hP1 b hb'
        · exact ⟨List.ne_nil_of_length_pos (by omega), hod⟩
      · intro b hb'
        rw [List.mem_cons] at hb'
        rcases hb' with rfl | hb'
        · exact ⟨List.ne_nil_of_length_pos (by omega), hR'⟩
        · exact hP2 b hb'
      · simp
      · simp only [List.length_append, List.length_nil, List.length_cons]; omega
      · simp only [List.length_append, List.length_nil, List.length_cons]; omega
    · simp only [List.length_append, List.length_nil, List.length_cons]; omega
  · -- unpairMap maps pairable into oddIn
    intro p hp
    rw [h₂] at hp
    obtain ⟨hpS, hal, hP1ne, hP2ne, h4⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold isAlone at hal; rw [hd] at hal
    change L' = [] ∧ R' = [] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rw [hd] at hP1ne hP2ne h4
    simp only at hP1ne hP2ne h4
    obtain ⟨hg, h1, h2, hP1, hP2, -, hcnt, -⟩ := spec_of_mem hpS hd
    have hlast := hP1 _ (getLastD_mem hP1ne [])
    have hhead := hP2 _ (headD_mem hP2ne [])
    have hl2 := hlast.2
    have hh2 := hhead.2
    have hP1pos := List.length_pos_of_ne_nil hP1ne
    have hP2pos := List.length_pos_of_ne_nil hP2ne
    rw [h₁]
    unfold isAlone oddL
    rw [splitAt_unpairMap p hd h1 hP1ne]
    refine ⟨?_, ?_, hlast.2⟩
    · rw [unpairMap, hd]
      simp only
      refine mem_of_data ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← h1, List.append_nil]
        conv_rhs => rw [← dropLast_append_getLastD hP1ne []]
        simp
      · rw [← h2, List.nil_append]
        conv_rhs => rw [← headD_cons_tail hP2ne []]
        simp
      · intro b hb'; exact hP1 b (List.mem_of_mem_dropLast hb')
      · intro b hb'; exact hP2 b (List.mem_of_mem_tail hb')
      · simp only [List.length_append, List.length_cons]; omega
      · have e1 : P1.dropLast.length = P1.length - 1 := List.length_dropLast
        have e2 : P2.tail.length = P2.length - 1 := List.length_tail
        omega
      · have e1 : P1.dropLast.length = P1.length - 1 := List.length_dropLast
        have e2 : P2.tail.length = P2.length - 1 := List.length_tail
        omega
    · intro hal
      exact hlast.1 hal.1
  · -- left inverse
    intro p hp
    rw [h₁] at hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    obtain ⟨hg, h1, -⟩ := spec_of_mem hp.1 hd
    exact unpairMap_pairMap p hd h1 hg
  · -- right inverse
    intro p hp
    rw [h₂] at hp
    obtain ⟨hpS, hal, hP1ne, hP2ne, -⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold isAlone at hal; rw [hd] at hal
    change L' = [] ∧ R' = [] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rw [hd] at hP1ne hP2ne
    obtain ⟨hg, h1, -⟩ := spec_of_mem hpS hd
    exact pairMap_unpairMap p hd h1 hP1ne hP2ne hg
  · -- the terms
    intro p hp
    rw [h₁] at hp
    obtain ⟨hpS, -, hod⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold oddL at hod; rw [hd] at hod
    change L'.length % 2 = 1 at hod
    obtain ⟨hg, -⟩ := spec_of_mem hpS hd
    rw [pairMap, hd]
    simp only
    rw [term_pair B P1 L' R' P2 (curr_block_odd ih hnull hreg hpS hd hod), ← hg]

end Main

section Main2

open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {B : V →ₗ[K] V →ₗ[K] K}

/-! #### The unpaired quartic term `[L, [0], R]` -/

theorem mem_mid_iff {L R : List V} (hodd : (L ++ 0 :: R).length % 2 = 1) (p : List (List V)) :
    (p ∈ oddSplits (L ++ 0 :: R) ∧ isAlone L.length p ∧ (splitAt p L.length).1 ≠ [] ∧
      (splitAt p L.length).2.2.2 ≠ [] ∧
      ¬ 4 ≤ (splitAt p L.length).1.length + (splitAt p L.length).2.2.2.length) ↔
    (L.length % 2 = 1 ∧ p = [L, [0], R]) := by
  constructor
  · rintro ⟨hpS, hal, hP1ne, hP2ne, h4⟩
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold isAlone at hal; rw [hd] at hal
    change L' = [] ∧ R' = [] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rw [hd] at hP1ne hP2ne h4
    simp only at hP1ne hP2ne h4
    obtain ⟨hg, h1, h2, hP1, -, -, hcnt, -⟩ := spec_of_mem hpS hd
    have hP1pos := List.length_pos_of_ne_nil hP1ne
    have hP2pos := List.length_pos_of_ne_nil hP2ne
    have hP1len : P1.length = 1 := by omega
    have hP2len : P2.length = 1 := by omega
    obtain ⟨b1, rfl⟩ := List.length_eq_one_iff.mp hP1len
    obtain ⟨b2, rfl⟩ := List.length_eq_one_iff.mp hP2len
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append] at h1 h2
    subst h1 h2
    exact ⟨(hP1 _ (by simp)).2, by rw [hg, glue_def]; rfl⟩
  · rintro ⟨hL, rfl⟩
    have hR : R.length % 2 = 1 := by simp at hodd; omega
    have hg : ([L, [0], R] : List (List V)) = glue 0 ([L], [], [], [R]) := by simp [glue_def]
    have hd : splitAt [L, [0], R] L.length = ([L], [], [], [R]) := by
      rw [hg]
      have := splitAt_glue 0 [L] [] [] [R]
      simpa using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hg]
      refine mem_of_data (by simp) (by simp) ?_ ?_ (by simp) (by simp) (by simp)
      · intro b hb; rw [List.mem_singleton] at hb; subst hb
        exact ⟨List.ne_nil_of_length_pos (by omega), hL⟩
      · intro b hb; rw [List.mem_singleton] at hb; subst hb
        exact ⟨List.ne_nil_of_length_pos (by omega), hR⟩
    · unfold isAlone; rw [hd]; exact ⟨rfl, rfl⟩
    · rw [hd]; simp
    · rw [hd]; simp
    · rw [hd]; simp

/-- **Class `mid`**: the only possible member is `[L, [0], R]` (present iff `L.length` is odd),
contributing `-(prop w) J(L) J(R)`. -/
theorem sum_mid_eq {L R : List V} (hodd : (L ++ 0 :: R).length % 2 = 1)
    (T : Finset (List (List V)))
    (hT : ∀ p, p ∈ T ↔ p ∈ oddSplits (L ++ 0 :: R) ∧ isAlone L.length p ∧
      (splitAt p L.length).1 ≠ [] ∧ (splitAt p L.length).2.2.2 ≠ [] ∧
      ¬ 4 ≤ (splitAt p L.length).1.length + (splitAt p L.length).2.2.2.length) :
    ∑ p ∈ T, term B p = softNumer B L R := by
  by_cases hL : L.length % 2 = 1
  · have : T = {[L, [0], R]} := by
      ext p; rw [hT, mem_mid_iff hodd, Finset.mem_singleton]; simp [hL]
    rw [this, Finset.sum_singleton, term_three_mid, softNumer, if_pos hL]
  · have : T = ∅ := by
      ext p; rw [hT, mem_mid_iff hodd]; simp [hL]
    rw [this, Finset.sum_empty, softNumer, if_neg hL]

/-! #### Boundary terms: the soft leaf next to the root -/

/-- All odd partitions of `C`, including the trivial one-block partition `[C]`. -/
def oddParts (C : List V) : List (List (List V)) := [C] :: oddSplits C

omit [AddCommGroup V] [Module K V] in
theorem mem_oddParts_iff {C : List V} (hC : C.length % 2 = 1) {q : List (List V)} :
    q ∈ oddParts C ↔
      q.flatten = C ∧ (∀ b ∈ q, b ≠ []) ∧ q.length % 2 = 1 ∧ ∀ b ∈ q, b.length % 2 = 1 := by
  simp only [oddParts, List.mem_cons, mem_oddSplits_iff]
  constructor
  · rintro (rfl | ⟨hf, hne, ho, -, hb⟩)
    · have hC0 : C ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨by simp, ?_, by simp, ?_⟩
      · intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hC0
      · intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hC
    · exact ⟨hf, hne, ho, hb⟩
  · rintro ⟨hf, hne, ho, hb⟩
    by_cases h3 : 3 ≤ q.length
    · right; exact ⟨hf, hne, ho, h3, hb⟩
    · left
      have : q.length = 1 := by omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp this
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      rw [hf]

omit [AddCommGroup V] [Module K V] in
theorem nodup_oddParts (C : List V) : (oddParts C).Nodup := by
  rw [oddParts, List.nodup_cons]
  refine ⟨fun h => ?_, nodup_oddSplits C⟩
  have := three_le_card_of_mem_oddSplits h
  simp at this

theorem numer_eq_sum_term (C : List V) : numer B C = ((oddSplits C).map (term B)).sum :=
  numer_eq B C

omit [AddCommGroup V] [Module K V] in
theorem sum_oddParts (C : List V) (f : List (List V) → K) :
    ∑ q ∈ (oddParts C).toFinset, f q = f [C] + ((oddSplits C).map f).sum := by
  rw [List.sum_toFinset _ (nodup_oddParts C), oddParts, List.map_cons, List.sum_cons]

omit [AddCommGroup V] [Module K V] in
theorem oddSplits_of_length_lt_three {w : List V} (h : w.length < 3) : oddSplits w = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  have h3 := three_le_card_of_mem_oddSplits hp
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil p (by rintro rfl; simp at h3)
  have := length_add_two_le_of_mem_oddSplits hp hb
  have := List.length_pos_of_ne_nil ((mem_oddSplits_iff.mp hp).2.1 b hb)
  omega

/-- The quartic-root term `[[0], A, C]` cancels against the expansion of `J(C)` in all the
higher-valence terms `[0] :: A :: q`, `q` an odd partition of `C`; for a single leaf `C = [c]` both
vanish by masslessness. -/
theorem inner_left_eq_zero {R : List V} (hnull : ∀ v ∈ R, B v v = 0) (hreg : Reg B (0 :: R))
    (hR : R.length % 2 = 0) (k : ℕ) (hk : k % 2 = 1) (hkR : k < R.length) :
    ∑ q ∈ (oddParts (R.drop k)).toFinset, term B ([0] :: R.take k :: q) = 0 := by
  have hClen : (R.drop k).length = R.length - k := List.length_drop ..
  have hCodd : (R.drop k).length % 2 = 1 := by omega
  rw [sum_oddParts, term_three_first]
  have hmap : ((oddSplits (R.drop k)).map fun q => term B ([0] :: R.take k :: q)).sum =
      -(curr B (R.take k)) * numer B (R.drop k) := by
    rw [numer_eq_sum_term, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [term_soft_first _ _ _ (by have := three_le_card_of_mem_oddSplits hq; omega)]
    ring
  rw [hmap]
  by_cases h3 : 3 ≤ (R.drop k).length
  · have hinf : R.drop k <:+: 0 :: R :=
      ((List.drop_suffix k R).trans (List.suffix_cons 0 R)).isInfix
    have hp := hreg _ hinf hCodd h3 (by simp only [List.length_drop, List.length_cons]; omega)
    rw [curr_of_length_ne_one B (w := R.drop k) (by omega)]
    field_simp
    ring
  · have h1 : (R.drop k).length = 1 := by omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
    have hc0 : B c c = 0 := hnull c (List.drop_subset k R (by rw [hc]; simp))
    have hprop : prop B (R.drop k) = 0 := by simp [prop, total, hc, hc0]
    rw [hprop, numer_eq_sum_term, oddSplits_of_length_lt_three (by omega)]
    simp

/-- The data of a member of class `left` when `L = []`: it is `[0] :: A :: q`. -/
theorem left_data {R : List V} {p : List (List V)} (hpS : p ∈ oddSplits ([] ++ 0 :: R))
    (hal : isAlone ([] : List V).length p) (hP1 : (splitAt p ([] : List V).length).1 = []) :
    ∃ A q, p = [0] :: A :: q ∧ A ++ q.flatten = R ∧ (A ≠ [] ∧ A.length % 2 = 1) ∧
      (∀ b ∈ q, b ≠ [] ∧ b.length % 2 = 1) ∧ q.length % 2 = 1 := by
  rcases hd : splitAt p ([] : List V).length with ⟨P1, L', R', P2⟩
  unfold isAlone at hal; rw [hd] at hal
  change L' = [] ∧ R' = [] at hal
  obtain ⟨rfl, rfl⟩ := hal
  rw [hd] at hP1
  change P1 = [] at hP1
  subst hP1
  obtain ⟨hg, -, h2, -, hP2, -, hcnt, h3⟩ := spec_of_mem hpS hd
  simp only [List.nil_append] at h2
  simp only [List.length_nil, zero_add] at hcnt h3
  obtain ⟨A, q, rfl⟩ : ∃ A q, P2 = A :: q := by
    cases P2 with
    | nil => simp at h3
    | cons A q => exact ⟨A, q, rfl⟩
  refine ⟨A, q, ?_, ?_, hP2 A (by simp), fun b hb => hP2 b (by simp [hb]), ?_⟩
  · rw [hg, glue_def]; simp
  · simpa using h2
  · simp only [List.length_cons] at hcnt; omega

/-- **Class `left`** (soft leaf first, next to the root): the sum vanishes. -/
theorem sum_left_eq_zero {L R : List V} (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (T : Finset (List (List V)))
    (hT : ∀ p, p ∈ T ↔ p ∈ oddSplits (L ++ 0 :: R) ∧ isAlone L.length p ∧
      (splitAt p L.length).1 = []) :
    ∑ p ∈ T, term B p = 0 := by
  by_cases hL : L = []
  · subst hL
    have hR : R.length % 2 = 0 := by simp at hodd; omega
    have hbij : ∑ p ∈ T, term B p =
        ∑ x ∈ ((Finset.range R.length).filter fun k => k % 2 = 1).sigma
          (fun k => (oddParts (R.drop k)).toFinset), term B ([0] :: R.take x.1 :: x.2) := by
      refine Finset.sum_nbij' (fun p => ⟨(p.tail.headD []).length, p.tail.tail⟩)
        (fun x => [0] :: R.take x.1 :: x.2) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [hT] at hp
        obtain ⟨A, q, rfl, h2, ⟨hAne, hAodd⟩, hq, hqodd⟩ := left_data hp.1 hp.2.1 hp.2.2
        simp only [List.tail_cons, List.headD_cons, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_range]
        obtain ⟨q1, q', rfl⟩ : ∃ q1 q', q = q1 :: q' := by
          cases q with
          | nil => simp at hqodd
          | cons q1 q' => exact ⟨q1, q', rfl⟩
        have hq1 := (hq q1 (by simp)).1
        have hqf : 0 < (q1 :: q').flatten.length := by
          simp only [List.flatten_cons, List.length_append]
          have := List.length_pos_of_ne_nil hq1; omega
        have hCodd : (q1 :: q').flatten.length % 2 = 1 := by
          rw [← h2, List.length_append] at hR; omega
        refine ⟨⟨?_, hAodd⟩, ?_⟩
        · rw [← h2, List.length_append]; omega
        · rw [← h2, List.drop_left, List.mem_toFinset, mem_oddParts_iff hCodd]
          exact ⟨rfl, fun b hb => (hq b hb).1, hqodd, fun b hb => (hq b hb).2⟩
      · rintro ⟨k, q⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hx
        obtain ⟨⟨hkR, hk⟩, hq⟩ := hx
        have hCodd : (R.drop k).length % 2 = 1 := by simp; omega
        rw [mem_oddParts_iff hCodd] at hq
        obtain ⟨hqf, hqne, hqodd, hqb⟩ := hq
        have hg : ([0] :: R.take k :: q : List (List V)) = glue 0 ([], [], [], R.take k :: q) := by
          simp [glue_def]
        rw [hT]
        refine ⟨?_, ?_, ?_⟩
        · rw [hg]
          refine mem_of_data ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · simp
          · simp [hqf]
          · simp
          · intro b hb
            rw [List.mem_cons] at hb
            rcases hb with rfl | hb
            · refine ⟨List.ne_nil_of_length_pos ?_, ?_⟩
              · simp; omega
              · simp [hkR.le]; omega
            · exact ⟨hqne b hb, hqb b hb⟩
          · simp
          · simp; omega
          · simp; omega
        · unfold isAlone
          rw [splitAt_cons_lt (by simp)]
          simp
        · rw [splitAt_cons_lt (by simp)]
      · intro p hp
        rw [hT] at hp
        obtain ⟨A, q, rfl, h2, -, -, -⟩ := left_data hp.1 hp.2.1 hp.2.2
        simp only [List.tail_cons, List.headD_cons]
        rw [← h2, List.take_left]
      · rintro ⟨k, q⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
        simp only [List.tail_cons, List.headD_cons, List.length_take, Sigma.mk.injEq,
          heq_eq_eq, and_true]
        omega
      · intro p hp
        rw [hT] at hp
        obtain ⟨A, q, rfl, h2, -, -, -⟩ := left_data hp.1 hp.2.1 hp.2.2
        simp only [List.tail_cons, List.headD_cons]
        rw [← h2, List.take_left]
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact inner_left_eq_zero (by simpa using hnull) (by simpa using hreg) hR k hk.2 hk.1
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [hT] at hp
    obtain ⟨hpS, hal, hP1⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold isAlone at hal; rw [hd] at hal
    change L' = [] ∧ R' = [] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rw [hd] at hP1
    change P1 = [] at hP1
    subst hP1
    obtain ⟨-, h1, -⟩ := spec_of_mem hpS hd
    simp at h1
    exact absurd h1 hL

end Main2

section Main3

open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {B : V →ₗ[K] V →ₗ[K] K}

/-! #### Boundary terms: the soft leaf last (adjacent to the root on the other side) -/

/-- The quartic-root term `[C, A, [0]]` cancels against the expansion of `J(C)` in the terms
`q ++ [A, [0]]`, `q` an odd partition of `C`; for a single leaf both vanish by masslessness. -/
theorem inner_right_eq_zero {L : List V} (hnull : ∀ v ∈ L, B v v = 0) (hreg : Reg B (L ++ [0]))
    (hL : L.length % 2 = 0) (k : ℕ) (hk : k % 2 = 1) (hkL : k < L.length) :
    ∑ q ∈ (oddParts (L.take k)).toFinset, term B (q ++ [L.drop k, [0]]) = 0 := by
  have hClen : (L.take k).length = k := by simp [hkL.le]
  have hCodd : (L.take k).length % 2 = 1 := by omega
  rw [sum_oddParts, List.singleton_append, term_three_last]
  have hmap : ((oddSplits (L.take k)).map fun q => term B (q ++ [L.drop k, [0]])).sum =
      -(curr B (L.drop k)) * numer B (L.take k) := by
    rw [numer_eq_sum_term, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [term_soft_last _ _ _ (mem_oddSplits_iff.mp hq).2.2.1]
    ring
  rw [hmap]
  by_cases h3 : 3 ≤ (L.take k).length
  · have hinf : L.take k <:+: L ++ [0] :=
      ((List.take_prefix k L).trans (List.prefix_append L [0])).isInfix
    have hp := hreg _ hinf hCodd h3 (by simp only [List.length_append, List.length_singleton]; omega)
    rw [curr_of_length_ne_one B (w := L.take k) (by omega)]
    field_simp
    ring
  · have h1 : (L.take k).length = 1 := by omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
    have hc0 : B c c = 0 := hnull c (List.take_subset k L (by rw [hc]; simp))
    have hprop : prop B (L.take k) = 0 := by simp [prop, total, hc, hc0]
    rw [hprop, numer_eq_sum_term, oddSplits_of_length_lt_three (by omega)]
    simp

/-- The data of a member of class `right` when `R = []`: it is `q ++ [A, [0]]`. -/
theorem right_data {L : List V} {p : List (List V)} (hpS : p ∈ oddSplits (L ++ 0 :: []))
    (hal : isAlone L.length p) (hP1 : (splitAt p L.length).1 ≠ [])
    (hP2 : (splitAt p L.length).2.2.2 = []) :
    ∃ q A, p = q ++ [A, [0]] ∧ q.flatten ++ A = L ∧ (A ≠ [] ∧ A.length % 2 = 1) ∧
      (∀ b ∈ q, b ≠ [] ∧ b.length % 2 = 1) ∧ q.length % 2 = 1 := by
  rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
  unfold isAlone at hal; rw [hd] at hal
  change L' = [] ∧ R' = [] at hal
  obtain ⟨rfl, rfl⟩ := hal
  rw [hd] at hP1 hP2
  change P1 ≠ [] at hP1
  change P2 = [] at hP2
  subst hP2
  obtain ⟨hg, h1, -, hP1b, -, -, hcnt, h3⟩ := spec_of_mem hpS hd
  simp only [List.append_nil] at h1
  simp only [List.length_nil, add_zero] at hcnt h3
  rcases List.eq_nil_or_concat P1 with rfl | ⟨q, A, rfl⟩
  · exact absurd rfl hP1
  rw [List.concat_eq_append] at hg hP1b h1 hcnt h3
  refine ⟨q, A, ?_, ?_, hP1b A (by simp), fun b hb => hP1b b (by simp [hb]), ?_⟩
  · rw [hg, glue_def]; simp
  · rwa [List.flatten_concat] at h1
  · simp only [List.length_append, List.length_singleton] at hcnt; omega

/-- **Class `right`** (soft leaf last, next to the root): the sum vanishes. -/
theorem sum_right_eq_zero {L R : List V} (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (T : Finset (List (List V)))
    (hT : ∀ p, p ∈ T ↔ p ∈ oddSplits (L ++ 0 :: R) ∧ isAlone L.length p ∧
      (splitAt p L.length).1 ≠ [] ∧ (splitAt p L.length).2.2.2 = []) :
    ∑ p ∈ T, term B p = 0 := by
  by_cases hR : R = []
  · subst hR
    have hL : L.length % 2 = 0 := by simp at hodd; omega
    have hbij : ∑ p ∈ T, term B p =
        ∑ x ∈ ((Finset.range L.length).filter fun k => k % 2 = 1).sigma
          (fun k => (oddParts (L.take k)).toFinset), term B (x.2 ++ [L.drop x.1, [0]]) := by
      refine Finset.sum_nbij' (fun p => ⟨p.dropLast.dropLast.flatten.length, p.dropLast.dropLast⟩)
        (fun x => x.2 ++ [L.drop x.1, [0]]) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [hT] at hp
        obtain ⟨q, A, rfl, h1, ⟨hAne, hAodd⟩, hq, hqodd⟩ := right_data hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        have hdl : (q ++ [A, [0]]).dropLast.dropLast = q := by
          rw [show q ++ [A, [0]] = (q ++ [A]) ++ [[0]] by simp, List.dropLast_concat,
            List.dropLast_concat]
        simp only [hdl, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
        have hApos := List.length_pos_of_ne_nil hAne
        have hCodd : q.flatten.length % 2 = 1 := by
          rw [← h1, List.length_append] at hL; omega
        refine ⟨⟨?_, hCodd⟩, ?_⟩
        · rw [← h1, List.length_append]; omega
        · rw [← h1, List.take_left, mem_oddParts_iff hCodd]
          exact ⟨rfl, fun b hb => (hq b hb).1, hqodd, fun b hb => (hq b hb).2⟩
      · rintro ⟨k, q⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hx
        obtain ⟨⟨hkL, hk⟩, hq⟩ := hx
        have hCodd : (L.take k).length % 2 = 1 := by simp [hkL.le]; omega
        rw [mem_oddParts_iff hCodd] at hq
        obtain ⟨hqf, hqne, hqodd, hqb⟩ := hq
        have hg : (q ++ [L.drop k, [0]] : List (List V)) = glue 0 (q ++ [L.drop k], [], [], []) := by
          simp [glue_def]
        have hpos : ((q ++ [L.drop k]).flatten ++ []).length = L.length := by
          rw [List.flatten_concat, hqf, List.append_nil, List.take_append_drop]
        have hd : splitAt (q ++ [L.drop k, [0]]) L.length = (q ++ [L.drop k], [], [], []) := by
          rw [hg]
          have := splitAt_glue 0 (q ++ [L.drop k]) [] [] []
          rwa [hpos] at this
        rw [hT]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hg]
          refine mem_of_data ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [List.flatten_concat, hqf, List.append_nil, List.take_append_drop]
          · simp
          · intro b hb
            rw [List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact ⟨hqne b hb, hqb b hb⟩
            · refine ⟨List.ne_nil_of_length_pos ?_, ?_⟩
              · simp; omega
              · simp; omega
          · simp
          · simp
          · simp; omega
          · simp; omega
        · unfold isAlone; rw [hd]; exact ⟨rfl, rfl⟩
        · rw [hd]; simp
        · rw [hd]
      · intro p hp
        rw [hT] at hp
        obtain ⟨q, A, rfl, h1, -, -, -⟩ := right_data hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        have hdl : (q ++ [A, [0]]).dropLast.dropLast = q := by
          rw [show q ++ [A, [0]] = (q ++ [A]) ++ [[0]] by simp, List.dropLast_concat,
            List.dropLast_concat]
        simp only [hdl]
        rw [← h1, List.drop_left]
      · rintro ⟨k, q⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hx
        obtain ⟨⟨hkL, hk⟩, hq⟩ := hx
        have hCodd : (L.take k).length % 2 = 1 := by simp [hkL.le]; omega
        rw [mem_oddParts_iff hCodd] at hq
        have hdl : (q ++ [L.drop k, [0]]).dropLast.dropLast = q := by
          rw [show q ++ [L.drop k, [0]] = (q ++ [L.drop k]) ++ [[0]] by simp, List.dropLast_concat,
            List.dropLast_concat]
        simp only [hdl, hq.1, List.length_take, Sigma.mk.injEq, heq_eq_eq, and_true]
        omega
      · intro p hp
        rw [hT] at hp
        obtain ⟨q, A, rfl, h1, -, -, -⟩ := right_data hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        have hdl : (q ++ [A, [0]]).dropLast.dropLast = q := by
          rw [show q ++ [A, [0]] = (q ++ [A]) ++ [[0]] by simp, List.dropLast_concat,
            List.dropLast_concat]
        simp only [hdl]
        rw [← h1, List.drop_left]
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact inner_right_eq_zero (by simpa using hnull) (by simpa using hreg) hL k hk.2 hk.1
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [hT] at hp
    obtain ⟨hpS, hal, -, hP2⟩ := hp
    rcases hd : splitAt p L.length with ⟨P1, L', R', P2⟩
    unfold isAlone at hal; rw [hd] at hal
    change L' = [] ∧ R' = [] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rw [hd] at hP2
    change P2 = [] at hP2
    subst hP2
    obtain ⟨-, -, h2, -⟩ := spec_of_mem hpS hd
    simp at h2
    exact absurd h2 hR

/-! ### F. Assembly: the single-soft numerator identity -/

/-- The recursive step: all classes together. -/
theorem numer_soft_of_IH {L R : List V} (ih : IH B L R) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1) :
    numer B (L ++ 0 :: R) = softNumer B L R := by
  rw [numer_eq_sum_toFinset]
  set S := (oddSplits (L ++ 0 :: R)).toFinset with hS
  set n := L.length with hn
  have hmem : ∀ p, p ∈ S ↔ p ∈ oddSplits (L ++ 0 :: R) := fun p => List.mem_toFinset
  set A1 := S.filter (fun p => isAlone n p) with hA1
  set NA := S.filter (fun p => ¬ isAlone n p) with hNA
  set A1L := A1.filter (fun p => (splitAt p n).1 = []) with hA1L
  set A1N := A1.filter (fun p => ¬ (splitAt p n).1 = []) with hA1N
  set A1NR := A1N.filter (fun p => (splitAt p n).2.2.2 = []) with hA1NR
  set A1NN := A1N.filter (fun p => ¬ (splitAt p n).2.2.2 = []) with hA1NN
  set Pair := A1NN.filter (fun p => 4 ≤ (splitAt p n).1.length + (splitAt p n).2.2.2.length)
    with hPair
  set Mid := A1NN.filter (fun p => ¬ 4 ≤ (splitAt p n).1.length + (splitAt p n).2.2.2.length)
    with hMid
  set OddIn := NA.filter (fun p => oddL n p) with hOddIn
  set EvenIn := NA.filter (fun p => ¬ oddL n p) with hEvenIn
  have e0 : ∑ p ∈ S, term B p = ∑ p ∈ A1, term B p + ∑ p ∈ NA, term B p :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have e1 : ∑ p ∈ A1, term B p = ∑ p ∈ A1L, term B p + ∑ p ∈ A1N, term B p :=
    (Finset.sum_filter_add_sum_filter_not A1 _ _).symm
  have e2 : ∑ p ∈ A1N, term B p = ∑ p ∈ A1NR, term B p + ∑ p ∈ A1NN, term B p :=
    (Finset.sum_filter_add_sum_filter_not A1N _ _).symm
  have e3 : ∑ p ∈ A1NN, term B p = ∑ p ∈ Pair, term B p + ∑ p ∈ Mid, term B p :=
    (Finset.sum_filter_add_sum_filter_not A1NN _ _).symm
  have e4 : ∑ p ∈ NA, term B p = ∑ p ∈ OddIn, term B p + ∑ p ∈ EvenIn, term B p :=
    (Finset.sum_filter_add_sum_filter_not NA _ _).symm
  have hL : ∑ p ∈ A1L, term B p = 0 :=
    sum_left_eq_zero hnull hreg hodd A1L (fun p => by
      simp only [hA1L, hA1, Finset.mem_filter, hmem, hn]; tauto)
  have hRt : ∑ p ∈ A1NR, term B p = 0 :=
    sum_right_eq_zero hnull hreg hodd A1NR (fun p => by
      simp only [hA1NR, hA1N, hA1, Finset.mem_filter, hmem, hn]; tauto)
  have hM : ∑ p ∈ Mid, term B p = softNumer B L R :=
    sum_mid_eq hodd Mid (fun p => by
      simp only [hMid, hA1NN, hA1N, hA1, Finset.mem_filter, hmem, hn]; tauto)
  have hP : ∑ p ∈ Pair, term B p = -∑ p ∈ OddIn, term B p :=
    sum_pairable_eq_neg_sum_oddIn ih hnull hreg OddIn Pair
      (fun p => by simp only [hOddIn, hNA, Finset.mem_filter, hmem, hn]; tauto)
      (fun p => by simp only [hPair, hA1NN, hA1N, hA1, Finset.mem_filter, hmem, hn]; tauto)
  have hE : ∑ p ∈ EvenIn, term B p = 0 :=
    sum_evenIn_eq_zero ih hnull hreg EvenIn (fun p hp => by
      simp only [hEvenIn, hNA, Finset.mem_filter, hmem, hn] at hp; tauto)
  rw [e0, e1, e2, e3, e4, hL, hRt, hM, hP, hE]
  ring

/-- Strong induction on the number of hard letters. -/
theorem numer_soft_aux : ∀ (N : ℕ) (L R : List V), L.length + R.length ≤ N →
    (∀ v ∈ L ++ R, B v v = 0) → Reg B (L ++ 0 :: R) → (L ++ 0 :: R).length % 2 = 1 →
    numer B (L ++ 0 :: R) = softNumer B L R := by
  intro N
  induction N with
  | zero =>
    intro L R hN hnull hreg hodd
    exact numer_soft_of_IH (fun L' R' hlt => by omega) hnull hreg hodd
  | succ N ihN =>
    intro L R hN hnull hreg hodd
    refine numer_soft_of_IH (fun L' R' hlt hnull' hreg' hodd' _ => ?_) hnull hreg hodd
    exact ihN L' R' (by omega) hnull' hreg' hodd'

/-- **Single-soft numerator identity at the zero-soft endpoint.** For `w = L ++ 0 :: R` of odd
length, all other letters null and all proper odd internal intervals of length `≥ 3` regular,
`numer B w = if L.length odd then -(prop B w) J(L) J(R) else 0`. (`prop B w` itself is not
assumed nonzero; `w = [0]` is allowed and gives `0 = 0`.) -/
theorem numer_soft (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1) :
    numer B (L ++ 0 :: R) =
      if L.length % 2 = 1 then -(prop B (L ++ 0 :: R)) * curr B L * curr B R else 0 :=
  numer_soft_aux _ L R le_rfl hnull hreg hodd

/-- Soft letter at an odd one-based position (`L.length` even): the numerator vanishes. -/
theorem numer_soft_even (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (hL : L.length % 2 = 0) : numer B (L ++ 0 :: R) = 0 := by
  rw [numer_soft L R hnull hreg hodd, if_neg (by omega)]

/-- Soft letter at an even one-based position (`L.length` odd): the numerator factorises. -/
theorem numer_soft_odd (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (hL : L.length % 2 = 1) :
    numer B (L ++ 0 :: R) = -(prop B (L ++ 0 :: R)) * curr B L * curr B R := by
  rw [numer_soft L R hnull hreg hodd, if_pos hL]

/-- **Current soft law** (R68 eq. (1.9) at `τ⁰`, parity reversed): with `prop B w ≠ 0`,
`J(L ++ 0 :: R) = J(L) J(R)` if `L.length` is odd and `0` if it is even. -/
theorem curr_soft (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (h3 : 3 ≤ (L ++ 0 :: R).length) (hprop : prop B (L ++ 0 :: R) ≠ 0) :
    curr B (L ++ 0 :: R) = if L.length % 2 = 1 then curr B L * curr B R else 0 := by
  rw [curr_of_length_ne_one B (by omega), numer_soft L R hnull hreg hodd]
  split_ifs
  · field_simp
  · simp

/-- **On-shell Adler zero for any non-root soft position.** For the amputated amplitude with
root = last leg (`CayleyTrees.amplitude`), `A(L, 0, R, k) = 0` whenever the amputated propagator
`B(P_{L0R}, P_{L0R})` vanishes (momentum conservation with a null root), the other pion legs are
null, and the proper odd internal intervals of `L ++ 0 :: R` are regular. -/
theorem amplitude_soft_zero (L R : List V) (k : V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : Reg B (L ++ 0 :: R)) (hodd : (L ++ 0 :: R).length % 2 = 1)
    (hprop : prop B (L ++ 0 :: R) = 0) :
    amplitude B (L ++ 0 :: (R ++ [k])) = 0 := by
  have hdl : (L ++ 0 :: (R ++ [k])).dropLast = L ++ 0 :: R := by
    rw [show L ++ 0 :: (R ++ [k]) = (L ++ 0 :: R) ++ [k] by simp, List.dropLast_concat]
  rw [amplitude, hdl, numer_soft L R hnull hreg hodd, hprop]
  split_ifs <;> simp

/-- The same with the on-shell condition spelled out: root momentum `k` null and total momentum
conservation `P_L + 0 + P_R + k = 0`. -/
theorem amplitude_soft_zero_of_conservation (L R : List V) (k : V)
    (hnull : ∀ v ∈ L ++ R, B v v = 0) (hreg : Reg B (L ++ 0 :: R))
    (hodd : (L ++ 0 :: R).length % 2 = 1) (hk : B k k = 0)
    (hcons : total (L ++ 0 :: R) + k = 0) :
    amplitude B (L ++ 0 :: (R ++ [k])) = 0 := by
  apply amplitude_soft_zero L R k hnull hreg hodd
  have : total (L ++ 0 :: R) = -k := eq_neg_of_add_eq_zero_left hcons
  rw [prop, this]
  simp [hk]

/-! ### G. Positional form, vacuous regularity for short words, and a consistency check -/

/-- Regularity is vacuous for words of length `≤ 3` (there are no proper odd intervals of
length `≥ 3`). -/
theorem Reg_of_length_le_three {w : List V} (h : w.length ≤ 3) : Reg B w :=
  fun _ _ _ h3 hl => absurd (lt_of_le_of_lt h3 hl) (by omega)

/-- **Positional form.** For a word `w` of odd length with `w[i] = 0` at position `i`
(zero-based; one-based position `i+1`), all other letters null and `Reg B w`:
`numer B w = if i odd then -(prop B w) J(w.take i) J(w.drop (i+1)) else 0`. -/
theorem numer_soft_at (w : List V) (i : ℕ) (hi : i < w.length) (h0 : w[i] = 0)
    (hnull : ∀ v ∈ w.take i ++ w.drop (i + 1), B v v = 0) (hreg : Reg B w)
    (hodd : w.length % 2 = 1) :
    numer B w = if i % 2 = 1 then -(prop B w) * curr B (w.take i) * curr B (w.drop (i + 1))
      else 0 := by
  have hw : w = w.take i ++ 0 :: w.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i w, List.drop_eq_getElem_cons hi, h0]
  have hlen : (w.take i).length = i := by simp [hi.le]
  have h := numer_soft (w.take i) (w.drop (i + 1)) hnull (hw ▸ hreg) (hw ▸ hodd)
  rw [← hw, hlen] at h
  exact h

/-- Consistency with the explicit three-point value `CayleyTrees.numer_three`:
`numer B [a, 0, b] = -B(a+b, a+b)` both ways. -/
theorem numer_soft_three_check (a b : V) (ha : B a a = 0) (hb : B b b = 0) :
    numer B ([a] ++ 0 :: [b]) = -(prop B ([a] ++ 0 :: [b])) * curr B [a] * curr B [b] ∧
      numer B [a, 0, b] = -B (a + b) (a + b) := by
  refine ⟨?_, numer_three B a 0 b ▸ by simp⟩
  rw [numer_soft_odd [a] [b] ?_ (Reg_of_length_le_three (by simp)) (by simp) (by simp)]
  intro v hv
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

end Main3

end YMEYM.CayleySingleSoft
