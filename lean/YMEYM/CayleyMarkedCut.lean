import YMEYM.CayleyTrees

/-!
# Contracting the prefix channel of an odd Cayley partition

For a word `I ++ S` and the prefix channel `I` (`|I|` odd), the odd partitions whose first block
contains `I` correspond bijectively to the odd partitions of the contracted word `x :: S`,
`x = I.sum` (the channel momentum as a single leaf): `contract` replaces the first block `I ++ d`
by `x :: d`, `expand` is the inverse (`contract_mem`, `expand_mem`, `contract_perm`). The Cayley
vertex only sees block momenta, so it is unchanged (`vertex_contract`).

Consequently the actual recursive numerator splits (`numer_split`) as

  `numer (I ++ S) = Σ_{p' ∈ oddSplits (x :: S)} V(p') · J(I ++ tail(first block of p')) · ∏ J(other blocks)
                  + Σ_{p ∈ oddSplits (I ++ S), first block shorter than I} V(p) ∏ J(blocks)`.

Everything is an identity of the actual `CayleyTrees` objects; positions of blocks are tracked by
`occurs` (a block is the interval `(w.drop j).take n`).
-/

set_option autoImplicit false

namespace YMEYM.CayleyMarkedCut

open CayleyTrees

section Lists

variable {α : Type*}

/-- The first block of a partition (`[]` if none). -/
def hd (p : List (List α)) : List α := p.headD []

/-- Contract the prefix `I` of the first block to the single leaf `x`. -/
def contract (I : List α) (x : α) : List (List α) → List (List α)
  | [] => []
  | b :: q => (x :: b.drop I.length) :: q

/-- Expand the leaf heading the first block back to the prefix `I`. -/
def expand (I : List α) : List (List α) → List (List α)
  | [] => []
  | b :: q => (I ++ b.tail) :: q

theorem alt_cons (b : List α) (q : List (List α)) : alt (b :: q) = b :: alt (q.drop 1) := by
  cases q with
  | nil => rfl
  | cons c rest => rfl

/-- The first block of a partition of `w` is a prefix of `w`. -/
theorem hd_prefix {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) : hd p <+: w := by
  have hf := flatten_of_mem_oddSplits hp
  cases p with
  | nil => exact List.nil_prefix
  | cons b q =>
    rw [← hf]
    exact ⟨q.flatten, by simp [hd]⟩

theorem ne_nil_of_mem_oddSplits {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) : p ≠ [] := by
  intro h
  have := three_le_card_of_mem_oddSplits hp
  simp [h] at this

/-- First block containing the prefix `I`: it is `I ++ d`. -/
theorem hd_eq_append {I S : List α} {p : List (List α)} (hp : p ∈ oddSplits (I ++ S))
    (hlen : I.length ≤ (hd p).length) : I <+: hd p := by
  have h1 := hd_prefix hp
  have h2 : I <+: I ++ S := List.prefix_append I S
  exact List.prefix_of_prefix_length_le h2 h1 hlen

theorem oddSplits_cons_shape {x : α} {S : List α} {p : List (List α)} (hp : p ∈ oddSplits (x :: S)) :
    ∃ d q, p = (x :: d) :: q := by
  obtain ⟨hf, hne, -, -, -⟩ := mem_oddSplits_iff.mp hp
  cases p with
  | nil => simp at hf
  | cons b q =>
    cases b with
    | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
    | cons y d =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hf
      exact ⟨d, q, by rw [hf.1]⟩

/-- **Contraction lands in the odd partitions of the contracted word.** -/
theorem contract_mem {I S : List α} (hI : I.length % 2 = 1) (x : α) {p : List (List α)}
    (hp : p ∈ oddSplits (I ++ S)) (hlen : I.length ≤ (hd p).length) :
    contract I x p ∈ oddSplits (x :: S) := by
  obtain ⟨hf, hne, hodd, h3, hb⟩ := mem_oddSplits_iff.mp hp
  cases p with
  | nil => simp at h3
  | cons b q =>
    obtain ⟨d, hd'⟩ := hd_eq_append hp hlen
    simp only [hd, List.headD_cons] at hd'
    subst hd'
    simp only [contract, List.drop_left]
    rw [mem_oddSplits_iff]
    refine ⟨?_, ?_, by simpa using hodd, by simpa using h3, ?_⟩
    · simp only [List.flatten_cons, List.cons_append, List.cons.injEq, true_and]
      simp only [List.flatten_cons, List.append_assoc, List.append_cancel_left_eq] at hf
      exact hf
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp
      · exact hne c (List.mem_cons_of_mem _ hc)
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · have := hb (I ++ d) (List.mem_cons_self ..)
        simp only [List.length_append] at this
        simp only [List.length_cons]
        omega
      · exact hb c (List.mem_cons_of_mem _ hc)

theorem expand_contract {I S : List α} (x : α) {p : List (List α)} (hp : p ∈ oddSplits (I ++ S))
    (hlen : I.length ≤ (hd p).length) : expand I (contract I x p) = p := by
  cases p with
  | nil => rfl
  | cons b q =>
    obtain ⟨d, hd'⟩ := hd_eq_append hp hlen
    simp only [hd, List.headD_cons] at hd'
    subst hd'
    simp [contract, expand]

/-- **Expansion lands in the odd partitions of the original word, with a long first block.** -/
theorem expand_mem {I S : List α} (hI : I.length % 2 = 1) {x : α} {p : List (List α)}
    (hp : p ∈ oddSplits (x :: S)) :
    expand I p ∈ oddSplits (I ++ S) ∧ I.length ≤ (hd (expand I p)).length := by
  obtain ⟨d, q, rfl⟩ := oddSplits_cons_shape hp
  obtain ⟨hf, hne, hodd, h3, hb⟩ := mem_oddSplits_iff.mp hp
  simp only [expand, List.tail_cons]
  refine ⟨?_, by simp [hd]⟩
  rw [mem_oddSplits_iff]
  refine ⟨?_, ?_, by simpa using hodd, by simpa using h3, ?_⟩
  · simp only [List.flatten_cons, List.cons_append, List.cons.injEq, true_and] at hf
    simp [hf]
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
    · exact hne c (List.mem_cons_of_mem _ hc)
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · have := hb (x :: d) (List.mem_cons_self ..)
      simp only [List.length_cons] at this
      simp only [List.length_append]
      omega
    · exact hb c (List.mem_cons_of_mem _ hc)

theorem contract_expand {I : List α} {x : α} {S : List α} {p : List (List α)}
    (hp : p ∈ oddSplits (x :: S)) : contract I x (expand I p) = p := by
  obtain ⟨d, q, rfl⟩ := oddSplits_cons_shape hp
  simp [contract, expand]

/-- **The contraction is a bijection onto the odd partitions of the contracted word.** -/
theorem contract_perm {I S : List α} (hI : I.length % 2 = 1) (x : α) :
    (((oddSplits (I ++ S)).filter fun p => decide (I.length ≤ (hd p).length)).map
      (contract I x)).Perm (oddSplits (x :: S)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro p'
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, hlen⟩, rfl⟩
      exact contract_mem hI x hp hlen
    · intro hp'
      obtain ⟨h1, h2⟩ := expand_mem (I := I) hI hp'
      exact ⟨expand I p', ⟨h1, h2⟩, contract_expand hp'⟩
  · refine List.Nodup.map_on ?_ ((nodup_oddSplits _).filter _)
    intro p hp p' hp' h
    simp only [List.mem_filter, decide_eq_true_eq] at hp hp'
    rw [← expand_contract x hp.1 hp.2, ← expand_contract x hp'.1 hp'.2, h]
  · exact nodup_oddSplits _

end Lists

/-! ### The vertex and the split of the numerator -/

section Vertex

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem oddSum_cons (b : List V) (q : List (List V)) :
    oddSum (b :: q) = b.sum + oddSum (q.drop 1) := by
  simp [oddSum, alt_cons]

/-- The Cayley vertex only depends on block momenta: it is unchanged by the contraction. -/
theorem vertex_contract {I S : List V} {p : List (List V)} (hp : p ∈ oddSplits (I ++ S))
    (hlen : I.length ≤ (hd p).length) : vertex B (contract I I.sum p) = vertex B p := by
  cases p with
  | nil => rfl
  | cons b q =>
    obtain ⟨d, hd'⟩ := hd_eq_append hp hlen
    simp only [hd, List.headD_cons] at hd'
    subst hd'
    simp [vertex, contract, oddSum_cons]

theorem map_curr_contract {I S : List V} {p : List (List V)} (hp : p ∈ oddSplits (I ++ S))
    (hlen : I.length ≤ (hd p).length) :
    (p.map (curr B)).prod =
      curr B (I ++ (hd (contract I I.sum p)).tail) * ((contract I I.sum p).tail.map (curr B)).prod := by
  cases p with
  | nil => exact absurd rfl (ne_nil_of_mem_oddSplits hp)
  | cons b q =>
    obtain ⟨d, hd'⟩ := hd_eq_append hp hlen
    simp only [hd, List.headD_cons] at hd'
    subst hd'
    simp [contract, hd]

/-- **The numerator splits along the prefix channel.** The first sum runs over the partitions of
the contracted word (the first block `x :: d` re-expanded to `I ++ d`), the second over the
partitions whose first block is shorter than `I`. -/
theorem numer_split (I S : List V) (hI : I.length % 2 = 1) :
    numer B (I ++ S) =
      ((oddSplits (I.sum :: S)).map fun p' =>
          vertex B p' * (curr B (I ++ (hd p').tail) * (p'.tail.map (curr B)).prod)).sum +
      (((oddSplits (I ++ S)).filter fun p => decide ((hd p).length < I.length)).map fun p =>
          vertex B p * (p.map (curr B)).prod).sum := by
  rw [numer_eq]
  have hsplit := (List.filter_append_perm (fun p : List (List V) =>
    decide (I.length ≤ (hd p).length)) (oddSplits (I ++ S))).map
    (fun p => vertex B p * (p.map (curr B)).prod)
  rw [← hsplit.sum_eq, List.map_append, List.sum_append]
  congr 1
  · have hperm := (contract_perm (S := S) hI I.sum).map fun p' =>
      vertex B p' * (curr B (I ++ (hd p').tail) * (p'.tail.map (curr B)).prod)
    rw [← hperm.sum_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    simp only [Function.comp]
    rw [vertex_contract B hp.1 hp.2, map_curr_contract B hp.1 hp.2]
  · congr 2
    apply List.filter_congr
    intro p _
    by_cases h : I.length ≤ (hd p).length
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]

end Vertex

/-! ### Positions of blocks -/

section Occurs

variable {α : Type*}

/-- `b` is the interval of `w` starting at position `j`. -/
def occurs (w : List α) (j : ℕ) (b : List α) : Prop := b = (w.drop j).take b.length

theorem occurs_of_infix {w b : List α} (h : b <:+: w) : ∃ j, occurs w j b := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, ?_⟩
  simp [occurs]

theorem occurs_infix {w b : List α} {j : ℕ} (h : occurs w j b) : b <:+: w := by
  rw [occurs] at h
  rw [h]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- An interval of an interval at position `j` is at a position `≥ j`. -/
theorem occurs_trans {w b c : List α} {j : ℕ} (hb : occurs w j b) (hc : c <:+: b) :
    ∃ j', j ≤ j' ∧ occurs w j' c := by
  obtain ⟨s, t, hst⟩ := hc
  refine ⟨j + s.length, by omega, ?_⟩
  rw [occurs] at hb ⊢
  have hb' : (w.drop j).take b.length = s ++ c ++ t := by rw [← hb, hst]
  have h1 : (w.drop j).drop s.length = c ++ t ++ (w.drop j).drop b.length := by
    conv_lhs => rw [← List.take_append_drop b.length (w.drop j), hb']
    rw [List.drop_append_of_le_length (by simp)]
    simp
  rw [← List.drop_drop, h1]
  simp

/-- Blocks of a partition of `w` occur in `w`; the blocks after the first occur at positions
`≥` the length of the first block. -/
theorem occurs_of_mem_tail {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) {b : List α}
    (hb : b ∈ p.tail) : ∃ j, (hd p).length ≤ j ∧ occurs w j b := by
  have hf := flatten_of_mem_oddSplits hp
  cases p with
  | nil => simp at hb
  | cons c q =>
    simp only [List.tail_cons] at hb
    simp only [List.flatten_cons] at hf
    have hocc : occurs w c.length q.flatten := by
      rw [occurs, ← hf]
      simp
    obtain ⟨j', hj', h⟩ := occurs_trans hocc (List.infix_of_mem_flatten hb)
    exact ⟨j', by simpa [hd] using hj', h⟩

theorem occurs_hd {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) : occurs w 0 (hd p) := by
  have h := hd_prefix hp
  rw [occurs, List.drop_zero]
  exact List.prefix_iff_eq_take.mp h

theorem occurs_append_left {w : List α} {j : ℕ} {b : List α} (S : List α) (h : occurs w j b) :
    occurs (w ++ S) j b := by
  rw [occurs] at h ⊢
  rcases Nat.eq_zero_or_pos b.length with h0 | h0
  · rw [List.length_eq_zero_iff] at h0
    simp [h0]
  · have hj : j + b.length ≤ w.length := by
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop] at this
      omega
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact h

end Occurs

end YMEYM.CayleyMarkedCut
