import YMEYM.HiddenZerosBase
import YMEYM.QTDSQuarticRecursion131

/-! The three ordered odd blocks, using a triple for finite sums. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM YMEYM.QTDSQuarticRecursion131

abbrev RootedTriple (A : Type*) := List A × List A × List A

def rootedTriples {A : Type*} [DecidableEq A] (w : List A) : Finset (RootedTriple A) :=
  (triples w).toFinset.filter fun p =>
    p.1.length % 2 = 1 ∧ p.2.1.length % 2 = 1 ∧ p.2.2.length % 2 = 1

theorem mem_rootedTriples {A : Type*} [DecidableEq A] {w : List A} {p : RootedTriple A} :
    p ∈ rootedTriples w ↔
      p.1 ++ p.2.1 ++ p.2.2 = w ∧
      p.1.length % 2 = 1 ∧ p.2.1.length % 2 = 1 ∧ p.2.2.length % 2 = 1 := by
  simp only [rootedTriples, Finset.mem_filter, List.mem_toFinset, mem_triples_iff]
  constructor
  · rintro ⟨⟨_, _, _, hf⟩, hl, hm, hr⟩
    exact ⟨hf, hl, hm, hr⟩
  · rintro ⟨hf, hl, hm, hr⟩
    have ne (b : List A) (h : b.length % 2 = 1) : b ≠ [] := by
      intro eq
      simp [eq] at h
    exact ⟨⟨ne _ hl, ne _ hm, ne _ hr, hf⟩, hl, hm, hr⟩

private def tripleBlocks {A : Type*} (p : RootedTriple A) : List (List A) :=
  [p.1, p.2.1, p.2.2]

private theorem threeBlock_membership {r : ℕ} {w : List (Fin r)} {p : RootedTriple (Fin r)} :
    tripleBlocks p ∈ threeBlocks r w ↔ p ∈ rootedTriples w := by
  rw [mem_rootedTriples]
  simp only [tripleBlocks, threeBlocks, List.mem_filter, decide_eq_true_eq,
    CayleyTrees.mem_oddSplits_iff, List.length_cons, List.length_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨hf, _, _, _, h⟩, _⟩
    exact ⟨by simpa only [List.append_assoc] using hf,
      h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨hf, hl, hm, hr⟩
    have odd : ∀ b : List (Fin r), b = p.1 ∨ b = p.2.1 ∨ b = p.2.2 → b.length % 2 = 1 := by
      rintro b (rfl | rfl | rfl) <;> assumption
    refine ⟨⟨by simpa only [List.append_assoc] using hf, ?_, by decide, by decide, odd⟩,
      by decide⟩
    intro b hb he
    simpa [he] using odd b hb

private theorem decode_three {A : Type*} (p : List (List A)) (h : p.length = 3) :
    ∃ q : RootedTriple A, tripleBlocks q = p := by
  rcases p with _ | ⟨l, _ | ⟨m, _ | ⟨r, p⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h
  any_goals omega
  have ht : p.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp ht]
  exact ⟨(l, m, r), rfl⟩

/-- The outer sum over triples is the exact frozen list sum over `threeBlocks`. -/
theorem rootedTriples_sum_eq_threeBlocks {r : ℕ} {K : Type*} [AddCommMonoid K]
    (w : List (Fin r)) (f : List (Fin r) → List (Fin r) → List (Fin r) → K) :
    (∑ p ∈ rootedTriples w, f p.1 p.2.1 p.2.2) =
      ((threeBlocks r w).map fun p => f (p.getD 0 []) (p.getD 1 []) (p.getD 2 [])).sum := by
  have nd : (threeBlocks r w).Nodup := (CayleyTrees.nodup_oddSplits w).filter _
  rw [← List.sum_toFinset _ nd]
  refine Finset.sum_bij (fun p _ => tripleBlocks p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact List.mem_toFinset.mpr (threeBlock_membership.mpr hp)
  · rintro ⟨l, m, n⟩ _ ⟨l', m', n'⟩ _ eq
    simpa [tripleBlocks, and_assoc] using eq
  · intro p hp
    have hp' : p ∈ threeBlocks r w := List.mem_toFinset.mp hp
    have h : p.length = 3 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hp').2
    obtain ⟨q, rfl⟩ := decode_three p h
    exact ⟨q, threeBlock_membership.mp hp', rfl⟩

end PionProjection.HiddenZeros.Spine
