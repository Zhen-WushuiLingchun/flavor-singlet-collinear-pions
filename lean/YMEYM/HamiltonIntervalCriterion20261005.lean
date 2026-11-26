import YMEYM.HamiltonPathDensity20261005

/-! Equality in the actual internal Hamilton-edge count. Coverage of V by Q
is explicit: points missing from the path must not alter the right-hand count.
The proof uses the literal edge positions and a finite minimum argument. -/

namespace YMEYM.HamiltonIntervalCriterion20261005

set_option autoImplicit false
noncomputable section
open YMEYM.HamiltonPathDensity20261005

def visitedPositions {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => Q j ∈ V)

def occupiesInterval {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) : Prop :=
  ∃ lo hi : Fin (n + 1), lo ≤ hi ∧ ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi

theorem visitedPositions_nonempty {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (hV : V.Nonempty)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a) : (visitedPositions Q V).Nonempty := by
  obtain ⟨a, ha⟩ := hV
  obtain ⟨j, rfl⟩ := hcover a ha
  exact ⟨j, by simpa [visitedPositions] using ha⟩

theorem predecessor_closed_interval {n : ℕ} (P : Finset (Fin (n + 1)))
    (hP : P.Nonempty)
    (hpred : ∀ j ∈ P, j ≠ P.min' hP →
      ∃ e : Fin n, e.castSucc ∈ P ∧ e.succ = j) :
    ∀ j : Fin (n + 1), j ∈ P ↔ P.min' hP ≤ j ∧ j ≤ P.max' hP := by
  intro j
  constructor
  · intro hj
    exact ⟨P.min'_le j hj, P.le_max' j hj⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hj
    have hjlast : j ≠ P.max' hP := by
      intro he
      exact hj (he ▸ P.max'_mem hP)
    have hlt : j < P.max' hP := lt_of_le_of_ne hhi hjlast
    let T := P.filter (fun k => j < k)
    have hT : T.Nonempty := ⟨P.max' hP, Finset.mem_filter.mpr ⟨P.max'_mem hP, hlt⟩⟩
    let next := T.min' hT
    have hn : next ∈ T := T.min'_mem hT
    have hnP : next ∈ P := (Finset.mem_filter.mp hn).1
    have hjn : j < next := (Finset.mem_filter.mp hn).2
    have hnfirst : next ≠ P.min' hP := by
      intro he
      have h : next ≤ j := he ▸ hlo
      exact (not_lt_of_ge h) hjn
    obtain ⟨e, heP, he⟩ := hpred next hnP hnfirst
    have helo : e.castSucc ≤ j := by
      by_contra h
      have heT : e.castSucc ∈ T := Finset.mem_filter.mpr ⟨heP, lt_of_not_ge h⟩
      have hm : next ≤ e.castSucc := T.min'_le _ heT
      rw [← he] at hm
      change e.val + 1 ≤ e.val at hm
      omega
    have hej : e.castSucc = j := by
      apply Fin.ext
      change e.val = j.val
      have hv := congrArg Fin.val he
      change e.val + 1 = next.val at hv
      change e.val ≤ j.val at helo
      change j.val < next.val at hjn
      omega
    exact hj (hej ▸ heP)

theorem internalEdge_heads_subset_erase_min {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (hP : (visitedPositions Q V).Nonempty) :
    (internalEdgePositions Q V).image (fun e => Q e.succ) ⊆
      V.erase (Q ((visitedPositions Q V).min' hP)) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  have hedges := (Finset.mem_filter.mp he).2
  refine Finset.mem_erase.mpr ⟨?_, hedges.2⟩
  intro heq
  have hidx := hQ heq
  have htail : e.castSucc ∈ visitedPositions Q V := by
    simpa [visitedPositions] using hedges.1
  have hle := (visitedPositions Q V).min'_le _ htail
  rw [← hidx] at hle
  change e.val + 1 ≤ e.val at hle
  omega

theorem internalEdge_card_eq_implies_interval {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (hV : V.Nonempty) (hcover : ∀ a ∈ V, ∃ j, Q j = a)
    (hcount : (internalEdgePositions Q V).card = V.card - 1) : occupiesInterval Q V := by
  classical
  let P := visitedPositions Q V
  have hP : P.Nonempty := visitedPositions_nonempty Q V hV hcover
  have hf : Q (P.min' hP) ∈ V := by
    simpa [P, visitedPositions] using P.min'_mem hP
  have hinj : Function.Injective (fun e : Fin n => Q e.succ) :=
    fun _ _ h => Fin.succ_injective _ (hQ h)
  have himage : (internalEdgePositions Q V).image (fun e => Q e.succ) =
      V.erase (Q (P.min' hP)) := by
    apply Finset.eq_of_subset_of_card_le (internalEdge_heads_subset_erase_min Q hQ V hP)
    rw [Finset.card_erase_of_mem hf, Finset.card_image_of_injective _ hinj, hcount]
  have hpred : ∀ j ∈ P, j ≠ P.min' hP →
      ∃ e : Fin n, e.castSucc ∈ P ∧ e.succ = j := by
    intro j hj hjf
    have hjV : Q j ∈ V := by simpa [P, visitedPositions] using hj
    have hjhead : Q j ∈ (internalEdgePositions Q V).image (fun e => Q e.succ) := by
      rw [himage]
      exact Finset.mem_erase.mpr ⟨fun he => hjf (hQ he), hjV⟩
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hjhead
    refine ⟨e, ?_, hQ heq⟩
    simpa [P, visitedPositions] using (Finset.mem_filter.mp he).2.1
  refine ⟨P.min' hP, P.max' hP, P.min'_le_max' hP, ?_⟩
  intro j
  have h := predecessor_closed_interval P hP hpred j
  simpa [P, visitedPositions] using h

theorem interval_implies_internalEdge_card_eq {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a) (hinterval : occupiesInterval Q V) :
    (internalEdgePositions Q V).card = V.card - 1 := by
  classical
  obtain ⟨lo, hi, hlohi, hmem⟩ := hinterval
  have hloV : Q lo ∈ V := (hmem lo).mpr ⟨le_rfl, hlohi⟩
  have hinj : Function.Injective (fun e : Fin n => Q e.succ) :=
    fun _ _ h => Fin.succ_injective _ (hQ h)
  have himage : (internalEdgePositions Q V).image (fun e => Q e.succ) = V.erase (Q lo) := by
    ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      have hedges := (Finset.mem_filter.mp he).2
      refine Finset.mem_erase.mpr ⟨?_, hedges.2⟩
      intro heq
      have hidx := hQ heq
      have hleft := (hmem e.castSucc).mp hedges.1
      rw [← hidx] at hleft
      change e.val + 1 ≤ e.val ∧ e.val ≤ hi.val at hleft
      omega
    · intro ha
      obtain ⟨hne, haV⟩ := Finset.mem_erase.mp ha
      obtain ⟨j, rfl⟩ := hcover a haV
      have hjbounds := (hmem j).mp haV
      have hjne : j ≠ lo := fun he => hne (congrArg Q he)
      have hlj : lo < j := lt_of_le_of_ne hjbounds.1 hjne.symm
      have hjpos : 0 < j.val := by change lo.val < j.val at hlj; omega
      let e : Fin n := ⟨j.val - 1, by have hj := j.isLt; omega⟩
      have hej : e.succ = j := by apply Fin.ext; dsimp [e]; omega
      refine Finset.mem_image.mpr ⟨e, ?_, congrArg Q hej⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ e, ?_, hej ▸ haV⟩
      apply (hmem e.castSucc).mpr
      change lo.val ≤ e.val ∧ e.val ≤ hi.val
      dsimp [e]
      change lo.val < j.val at hlj
      have hjhi : j.val ≤ hi.val := hjbounds.2
      omega
  calc
    (internalEdgePositions Q V).card =
        ((internalEdgePositions Q V).image (fun e => Q e.succ)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ = (V.erase (Q lo)).card := congrArg Finset.card himage
    _ = V.card - 1 := Finset.card_erase_of_mem hloV

theorem internalEdge_card_eq_iff_interval {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (hV : V.Nonempty) (hcover : ∀ a ∈ V, ∃ j, Q j = a) :
    (internalEdgePositions Q V).card = V.card - 1 ↔ occupiesInterval Q V :=
  ⟨internalEdge_card_eq_implies_interval Q hQ V hV hcover,
    interval_implies_internalEdge_card_eq Q hQ V hcover⟩

theorem internalEdge_empty {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) : internalEdgePositions Q ∅ = ∅ := by
  simp [internalEdgePositions]

theorem empty_not_interval {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) : ¬ occupiesInterval Q ∅ := by
  rintro ⟨lo, hi, hlohi, hmem⟩
  have h := (hmem lo).mpr ⟨le_rfl, hlohi⟩
  exact Finset.notMem_empty _ h

theorem singleton_interval {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (j : Fin (n + 1)) :
    occupiesInterval Q {Q j} := by
  refine ⟨j, j, le_rfl, ?_⟩
  intro k
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    have hk := hQ h
    subst k
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨hjk, hkj⟩
    exact congrArg Q (le_antisymm hkj hjk)

end
end YMEYM.HamiltonIntervalCriterion20261005
