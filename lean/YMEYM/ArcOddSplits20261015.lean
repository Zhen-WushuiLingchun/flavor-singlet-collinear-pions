import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Restated list semantics of the historical (4.33, archival) `CayleyTrees.splits`
and `CayleyTrees.oddSplits` generators, with exactly the same defining equations.
The old module is not imported. New here: the first-block decomposition of finite
sums over `splits`, parity of all-odd partitions and the strict-shortening bound.
No Cayley object, coefficient, vertex or amplitude appears in this module. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators

namespace YMEYM.ArcOddSplits20261015

variable {α : Type*}

/-- All ordered partitions of a list into nonempty consecutive blocks
(verbatim restatement of the historical generator). -/
def splits : List α → List (List (List α))
  | [] => [[]]
  | a :: w => (splits w).flatMap fun p =>
      match p with
      | [] => [[[a]]]
      | b :: bs => [[a] :: b :: bs, (a :: b) :: bs]

/-- Odd Cayley partitions: an odd number at least three of odd-length blocks
(verbatim restatement of the historical filter). -/
def oddSplits (w : List α) : List (List (List α)) :=
  (splits w).filter fun p => p.length % 2 = 1 && 3 ≤ p.length && p.all fun b => b.length % 2 = 1

theorem splits_nil : splits ([] : List α) = [[]] := rfl

theorem splits_cons (a : α) (w : List α) :
    splits (a :: w) = (splits w).flatMap fun p =>
      match p with
      | [] => [[[a]]]
      | b :: bs => [[a] :: b :: bs, (a :: b) :: bs] := rfl

/-- Forward list semantics: a listed partition flattens to the word and has
only nonempty blocks. -/
theorem flatten_of_mem_splits : ∀ {w : List α} {p : List (List α)}, p ∈ splits w →
    p.flatten = w ∧ ∀ b ∈ p, b ≠ []
  | [], p, hp => by
      simp only [splits_nil, List.mem_singleton] at hp
      subst hp
      simp
  | a :: w, p, hp => by
      rw [splits_cons, List.mem_flatMap] at hp
      obtain ⟨q, hq, hp⟩ := hp
      obtain ⟨hqf, hqne⟩ := flatten_of_mem_splits hq
      cases q with
      | nil =>
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [List.flatten_nil] at hqf
        subst hqf
        simp
      | cons b bs =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by simp [← hqf], ?_⟩
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · simp
          · exact hqne _ List.mem_cons_self
          · exact hqne _ (List.mem_cons_of_mem _ hc)
        · refine ⟨by simp [← hqf], ?_⟩
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · simp
          · exact hqne _ (List.mem_cons_of_mem _ hc)

theorem ne_nil_of_mem_splits {w : List α} (hw : w ≠ []) {p : List (List α)}
    (hp : p ∈ splits w) : p ≠ [] := by
  intro h
  apply hw
  rw [← (flatten_of_mem_splits hp).1, h, List.flatten_nil]

theorem mem_oddSplits {w : List α} {p : List (List α)} :
    p ∈ oddSplits w ↔ p ∈ splits w ∧ p.length % 2 = 1 ∧ 3 ≤ p.length ∧
      ∀ b ∈ p, b.length % 2 = 1 := by
  simp only [oddSplits, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

/-- Exact list semantics of `oddSplits`, as in the historical module. -/
theorem mem_oddSplits_iff_forward {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) :
    p.flatten = w ∧ (∀ b ∈ p, b ≠ []) ∧ p.length % 2 = 1 ∧ 3 ≤ p.length ∧
      ∀ b ∈ p, b.length % 2 = 1 := by
  obtain ⟨hs, h1, h2, h3⟩ := mem_oddSplits.mp hp
  exact ⟨(flatten_of_mem_splits hs).1, (flatten_of_mem_splits hs).2, h1, h2, h3⟩

theorem flatten_length_mod_two : ∀ (p : List (List α)), (∀ b ∈ p, b.length % 2 = 1) →
    p.flatten.length % 2 = p.length % 2
  | [], _ => by simp
  | b :: bs, hp => by
      have hb := hp b List.mem_cons_self
      have ih := flatten_length_mod_two bs (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega

/-- All-odd partitions of a word have the parity of the word. -/
theorem splits_parity {w : List α} {p : List (List α)} (hp : p ∈ splits w)
    (hodd : ∀ b ∈ p, b.length % 2 = 1) : w.length % 2 = p.length % 2 := by
  rw [← (flatten_of_mem_splits hp).1]
  exact flatten_length_mod_two p hodd

theorem oddSplits_word_odd {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) :
    w.length % 2 = 1 := by
  obtain ⟨hs, h1, _, h3⟩ := mem_oddSplits.mp hp
  rw [splits_parity hs h3, h1]

theorem oddSplits_eq_nil_of_even {w : List α} (hw : w.length % 2 = 0) : oddSplits w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have := oddSplits_word_odd hp
  omega

theorem splits_length_le {w : List α} {p : List (List α)} (hp : p ∈ splits w) :
    p.length ≤ w.length := by
  obtain ⟨hf, hne⟩ := flatten_of_mem_splits hp
  rw [← hf, List.length_flatten]
  have h := List.length_le_sum_of_one_le (p.map List.length) (by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact List.length_pos_iff.mpr (hne b hb))
  simpa using h

theorem mem_add_length_le_sum : ∀ {L : List ℕ} {x : ℕ}, (∀ y ∈ L, 1 ≤ y) → x ∈ L →
    x + L.length ≤ L.sum + 1
  | [], _, _, hx => absurd hx List.not_mem_nil
  | y :: L, x, hL, hx => by
      have hsum : L.length ≤ L.sum :=
        List.length_le_sum_of_one_le L (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_cons, List.sum_cons]
        omega
      · have ih := mem_add_length_le_sum (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hx
        have hy := hL y List.mem_cons_self
        simp only [List.length_cons, List.sum_cons]
        omega

/-- Every block of an odd Cayley partition is strictly shorter by at least two. -/
theorem length_add_two_le_of_mem_oddSplits {w : List α} {p : List (List α)}
    (hp : p ∈ oddSplits w) {b : List α} (hb : b ∈ p) : b.length + 2 ≤ w.length := by
  obtain ⟨hf, hne, _, h3, _⟩ := mem_oddSplits_iff_forward hp
  have hall : ∀ y ∈ p.map List.length, 1 ≤ y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    exact List.length_pos_iff.mpr (hne c hc)
  have h := mem_add_length_le_sum hall (List.mem_map_of_mem hb)
  rw [List.length_map] at h
  rw [← hf, List.length_flatten]
  omega

section Sums
variable {M : Type*} [AddCommMonoid M]

theorem sum_map_flatMap {β γ : Type*} (L : List β) (f : β → List γ) (G : γ → M) :
    ((L.flatMap f).map G).sum = (L.map fun x => ((f x).map G).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem list_sum_comm {β γ : Type*} (l1 : List β) (l2 : List γ) (f : β → γ → M) :
    (l1.map fun x => (l2.map (f x)).sum).sum = (l2.map fun y => (l1.map fun x => f x y).sum).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    rfl
  | cons x l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

theorem sum_map_filter_of_zero {β : Type*} (l : List β) (P : β → Bool) (X : β → M)
    (h : ∀ x ∈ l, P x = false → X x = 0) : ((l.filter P).map X).sum = (l.map X).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hx : P x = true
    · simp [hx, ih']
    · have hx' : P x = false := by simpa using hx
      simp [hx', ih', h x List.mem_cons_self hx']

/-- The contribution of the second alternative of the head-insertion step. -/
def headJoin (G : List (List α) → M) (a : α) : List (List α) → M
  | [] => 0
  | b :: bs => G ((a :: b) :: bs)

theorem sum_splits_cons (G : List (List α) → M) (a : α) (w : List α) :
    ((splits (a :: w)).map G).sum =
      ((splits w).map fun p => G ([a] :: p)).sum + ((splits w).map (headJoin G a)).sum := by
  rw [splits_cons, sum_map_flatMap, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p with
  | nil => simp [headJoin]
  | cons b bs => simp [headJoin]

/-- First-block decomposition of a finite sum over the restated `splits`. -/
theorem sum_splits_first_block : ∀ (w : List α) (G : List (List α) → M), w ≠ [] →
    ((splits w).map G).sum = ∑ ell ∈ Finset.range w.length,
      ((splits (w.drop (ell + 1))).map fun p => G (w.take (ell + 1) :: p)).sum
  | [], _, hw => absurd rfl hw
  | a :: w, G, _ => by
      rw [sum_splits_cons, List.length_cons, Finset.sum_range_succ']
      have h0 : ((splits ((a :: w).drop (0 + 1))).map fun p => G ((a :: w).take (0 + 1) :: p)).sum =
          ((splits w).map fun p => G ([a] :: p)).sum := rfl
      rw [h0, add_comm]
      congr 1
      by_cases hw : w = []
      · subst hw
        simp [splits_nil, headJoin]
      · rw [sum_splits_first_block w (headJoin G a) hw]
        rfl

end Sums

end YMEYM.ArcOddSplits20261015
