import YMEYM.CayleyRemainderSpecialization

/-! Pure word combinatorics: the full hard block occurs only in the removed
root partition, so every surviving channel is a different proper subword. -/
set_option autoImplicit false
namespace YMEYM.CayleyRemainingBlocks
open CayleyTrees CayleyRemainderShape
variable {α : Type*}

theorem head_mem_of_append_eq {r s t : List α} {x : α}
    (hr : r ≠ []) (h : r ++ s = x :: t) : x ∈ r := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons y ys => simp only [List.cons_append,List.cons.injEq] at h; simp [h.1]

theorem middle_mem_shape (x a : α) (r : List α) (hr : r ≠ [])
    (hx : x ∉ r) (ha : a ∉ r) (p : List (List α))
    (hp : p ∈ oddSplits (x :: (r ++ [a]))) (hm : r ∈ p) :
    overlapShape r.length p := by
  obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem hm
  obtain ⟨hf,hne,_,_,_⟩ := mem_oddSplits_iff.mp hp
  have hf' : l₁.flatten ++ r ++ l₂.flatten = x :: (r ++ [a]) := by simpa using hf
  have hleft : l₁ ≠ [] := by
    intro hz
    simp only [hz,List.flatten_nil,List.nil_append] at hf'
    exact hx (head_mem_of_append_eq hr hf')
  have hright : l₂ ≠ [] := by
    intro hz
    simp only [hz,List.flatten_nil,List.append_nil] at hf'
    have he := congrArg List.reverse hf'
    simp only [List.reverse_append,List.reverse_cons,List.reverse_singleton,List.singleton_append] at he
    exact ha (List.mem_reverse.mp (head_mem_of_append_eq (by simpa using hr) he))
  have bounds (l : List (List α)) (hh : ∀ b∈l, b≠[]) : l.length ≤ l.flatten.length := by
    rw [List.length_flatten]
    have h := List.length_le_sum_of_one_le (l.map List.length) (by
      intro m hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact List.length_pos_of_ne_nil (hh b hb))
    simpa using h
  have h1 := bounds l₁ (by intro b hb; exact hne b (by simp [hb]))
  have h2 := bounds l₂ (by intro b hb; exact hne b (by simp [hb]))
  have hlen := congrArg List.length hf'
  simp only [List.length_append,List.length_cons,List.length_singleton,List.length_nil] at hlen
  have hn1 := List.length_pos_of_ne_nil hleft
  have hn2 := List.length_pos_of_ne_nil hright
  have he1 : l₁.length = 1 := by omega
  have he2 : l₂.length = 1 := by omega
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp he1
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp he2
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil] at hlen h1 h2
  have hu : u.length = 1 := by omega
  have hv : v.length = 1 := by omega
  simp [overlapShape,hu,hv]

theorem remaining_block_ne (x a : α) (r : List α) (hr : r ≠ [])
    (hx : x ∉ r) (ha : a ∉ r) (p : List (List α))
    (hp : p ∈ otherPartitions (x :: (r ++ [a]))) : r ∉ p := by
  classical
  intro hm
  have h := List.mem_filter.mp hp
  have hs := middle_mem_shape x a r hr hx ha p h.1 hm
  have hn := h.2
  simp only [List.length_cons,List.length_append,List.length_singleton] at hn
  have hlen : r.length+1+1-2=r.length := by omega
  simp only [hlen,Bool.not_eq_true',decide_eq_false_iff_not] at hn
  exact hn hs

end YMEYM.CayleyRemainingBlocks
