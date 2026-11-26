import YMEYM.HiddenZerosRootedSumBlocks
import YMEYM.HiddenZerosSourceZipper
import YMEYM.HiddenZerosOrdinaryEnumeration

/-! Reindex a finite sum of marked source diagrams by the position of the source among
the three branches incident to the marked pion. All weights are arbitrary. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

abbrev RootedBranches (A : Type*) := Tree A × Tree A × Diagram A

/-- The ordered words of the two ordinary branches, followed by the sourced branch word. -/
def rootedBranchWords {A : Type*} (p : RootedTriple A) (source : Fin 3) : RootedTriple A :=
  match source.val with
  | 0 => (p.2.1, p.2.2, p.1)
  | 1 => (p.1, p.2.2, p.2.1)
  | _ => p

def rootedBranchChoices {A : Type*} [DecidableEq A] (diagrams : List A → Finset (Diagram A))
    (p : RootedTriple A) (source : Fin 3) : Finset (RootedBranches A) :=
  let w := rootedBranchWords p source
  (ordinaryTrees w.1).toFinset ×ˢ ((ordinaryTrees w.2.1).toFinset ×ˢ diagrams w.2.2)

theorem mem_rootedBranchChoices {A : Type*} [DecidableEq A] (diagrams : List A → Finset (Diagram A))
    (p : RootedTriple A) (source : Fin 3) (q : RootedBranches A) :
    q ∈ rootedBranchChoices diagrams p source ↔
      q.1.word = (rootedBranchWords p source).1 ∧
      q.2.1.word = (rootedBranchWords p source).2.1 ∧
      q.2.2 ∈ diagrams (rootedBranchWords p source).2.2 := by
  simp only [rootedBranchChoices, Finset.mem_product, List.mem_toFinset, mem_ordinaryTrees]

/-- The two ordinary trees appear here in their order around the marked leaf. The
corner is stored in the original source-rooted order. -/
def prependRootCorner {A : Type*} (source : Fin 3) (q : RootedBranches A) : Diagram A :=
  let corner := match source.val with
    | 0 => Corner.right q.1 q.2.1
    | 1 => Corner.middle q.2.1 q.1
    | _ => Corner.left q.1 q.2.1
  ⟨corner :: q.2.2.path, q.2.2.branches⟩

private def rootTripleOf {A : Type*} (source : Fin 3) (q : RootedBranches A) : RootedTriple A :=
  match source.val with
  | 0 => (q.2.2.cut.tail, q.1.word, q.2.1.word)
  | 1 => (q.1.word, q.2.2.cut.tail, q.2.1.word)
  | _ => (q.1.word, q.2.1.word, q.2.2.cut.tail)

private def detachRootCorner {A : Type*} (d : Diagram A) : Option (Fin 3 × RootedBranches A) :=
  match d.path with
  | [] => none
  | .right m r :: t => some (0, m, r, ⟨t, d.branches⟩)
  | .middle r l :: t => some (1, l, r, ⟨t, d.branches⟩)
  | .left l m :: t => some (2, l, m, ⟨t, d.branches⟩)

@[simp] private theorem detach_prepend {A : Type*} (source : Fin 3) (q : RootedBranches A) :
    detachRootCorner (prependRootCorner source q) = some (source, q) := by
  rcases q with ⟨l, m, ⟨path, branches⟩⟩
  fin_cases source <;> rfl

private theorem prepend_injective {A : Type*} {s s' : Fin 3} {q q' : RootedBranches A}
    (eq : prependRootCorner s q = prependRootCorner s' q') : s = s' ∧ q = q' := by
  have h := congrArg detachRootCorner eq
  simp only [detach_prepend, Option.some.injEq, Prod.mk.injEq] at h
  exact h

private theorem prepend_surjective {A : Type*} (d : Diagram A) (h : d.path ≠ []) :
    ∃ s : Fin 3, ∃ q : RootedBranches A, prependRootCorner s q = d := by
  rcases d with ⟨path, branches⟩
  cases path with
  | nil => exact False.elim (h rfl)
  | cons c t =>
    cases c with
    | left l m => exact ⟨2, (l, m, ⟨t, branches⟩), rfl⟩
    | middle r l => exact ⟨1, (l, r, ⟨t, branches⟩), rfl⟩
    | right m r => exact ⟨0, (m, r, ⟨t, branches⟩), rfl⟩

private theorem prepend_tail {A : Type*} (source : Fin 3) (q : RootedBranches A) :
    (prependRootCorner source q).cut.tail =
      (rootTripleOf source q).1 ++ (rootTripleOf source q).2.1 ++ (rootTripleOf source q).2.2 := by
  rw [prependRootCorner, boundary_step]
  fin_cases source <;> simp [Corner.before, Corner.afterMark, rootTripleOf, List.append_assoc]

private theorem source_branches_parity {A : Type*} (branches : List (Tree A)) :
    ((branches.map Tree.word).flatten).length % 2 = branches.length % 2 := by
  induction branches with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h := word_length_odd t
    omega

private theorem source_tail_odd {A : Type*} (d : Diagram A) (h : d.branches.length % 2 = 1) :
    d.cut.tail.length % 2 = 1 := by
  rcases d with ⟨path, branches⟩
  change branches.length % 2 = 1 at h
  induction path with
  | nil =>
    simpa [Diagram.cut, Cut.tail, beforePath, afterPath] using (source_branches_parity branches).trans h
  | cons c path ih =>
    rw [boundary_step c (Diagram.mk path branches)]
    cases c with
    | left m r =>
      have hm := word_length_odd m
      have hr := word_length_odd r
      simp only [Corner.before, Corner.afterMark, List.length_append, List.length_nil]
      omega
    | middle l r =>
      have hl := word_length_odd l
      have hr := word_length_odd r
      simp only [Corner.before, Corner.afterMark, List.length_append]
      omega
    | right l m =>
      have hl := word_length_odd l
      have hm := word_length_odd m
      simp only [Corner.before, Corner.afterMark, List.length_append, List.length_nil]
      omega

section

variable {A : Type*} [DecidableEq A]
variable (diagrams : List A → Finset (Diagram A))
variable (mem_diagrams : ∀ w d, d ∈ diagrams w ↔ Valid w d)

include mem_diagrams in
private theorem rootedTriple_of_choice (p : RootedTriple A) (source : Fin 3) (q : RootedBranches A)
    (hq : q ∈ rootedBranchChoices diagrams p source) : rootTripleOf source q = p := by
  obtain ⟨h1, h2, hq⟩ := (mem_rootedBranchChoices diagrams p source q).mp hq
  have h3 := ((mem_diagrams _ _).mp hq).2.2
  rcases p with ⟨l, m, r⟩
  fin_cases source <;>
    simp only [rootedBranchWords] at h1 h2 h3 <;>
    simp only [rootTripleOf, h1, h2, h3]

private theorem is_rooted_choice (source : Fin 3) (q : RootedBranches A)
    (hq : q.2.2 ∈ diagrams q.2.2.cut.tail) :
    q ∈ rootedBranchChoices diagrams (rootTripleOf source q) source := by
  rw [mem_rootedBranchChoices]
  fin_cases source <;> exact ⟨rfl, rfl, hq⟩

include mem_diagrams in
private theorem prepend_member {w : List A} {p : RootedTriple A} (hp : p ∈ rootedTriples w)
    (source : Fin 3) (q : RootedBranches A) (hq : q ∈ rootedBranchChoices diagrams p source) :
    prependRootCorner source q ∈ (diagrams w).filter fun d => d.path ≠ [] := by
  have inner := ((mem_diagrams _ _).mp ((mem_rootedBranchChoices diagrams p source q).mp hq).2.2)
  refine Finset.mem_filter.mpr ⟨(mem_diagrams _ _).mpr ⟨inner.1, inner.2.1, ?_⟩, ?_⟩
  · rw [prepend_tail, rootedTriple_of_choice diagrams mem_diagrams p source q hq]
    exact (mem_rootedTriples.mp hp).1
  · simp [prependRootCorner]

include mem_diagrams in
private theorem prepend_index {w : List A} (source : Fin 3) (q : RootedBranches A)
    (h : prependRootCorner source q ∈ diagrams w) :
    rootTripleOf source q ∈ rootedTriples w ∧
      q ∈ rootedBranchChoices diagrams (rootTripleOf source q) source := by
  have valid := (mem_diagrams _ _).mp h
  have inner : q.2.2 ∈ diagrams q.2.2.cut.tail :=
    (mem_diagrams _ _).mpr ⟨valid.1, valid.2.1, rfl⟩
  have ho := source_tail_odd q.2.2 valid.2.1
  have h1 := word_length_odd q.1
  have h2 := word_length_odd q.2.1
  refine ⟨mem_rootedTriples.mpr ⟨(prepend_tail source q).symm.trans valid.2.2, ?_⟩,
    is_rooted_choice diagrams source q inner⟩
  fin_cases source
  · exact ⟨ho, h1, h2⟩
  · exact ⟨h1, ho, h2⟩
  · exact ⟨h1, h2, ho⟩

private abbrev RootedIndex (A : Type*) := (Σ _ : RootedTriple A, Σ _ : Fin 3, RootedBranches A)

private def rootIndices (w : List A) : Finset (RootedIndex A) :=
  (rootedTriples w).sigma fun p =>
    (Finset.univ : Finset (Fin 3)).sigma (rootedBranchChoices diagrams p)

private theorem mem_rootIndices {w : List A} {p : RootedIndex A} :
    p ∈ rootIndices diagrams w ↔
      p.1 ∈ rootedTriples w ∧ p.2.2 ∈ rootedBranchChoices diagrams p.1 p.2.1 := by
  simp only [rootIndices, Finset.mem_sigma, Finset.mem_univ, true_and]

include mem_diagrams in
private theorem sum_indirect {K : Type*} [AddCommMonoid K]
    (weight : Diagram A → K) (w : List A) :
    (∑ p ∈ rootIndices diagrams w, weight (prependRootCorner p.2.1 p.2.2)) =
      ∑ d ∈ (diagrams w).filter (fun d => d.path ≠ []), weight d := by
  refine Finset.sum_bij (fun p _ => prependRootCorner p.2.1 p.2.2)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨ht, hq⟩ := (mem_rootIndices diagrams).mp hp
    exact prepend_member diagrams mem_diagrams ht _ _ hq
  · rintro ⟨p, source, q⟩ hp ⟨p', source', q'⟩ hp' eq
    obtain ⟨rfl, rfl⟩ := prepend_injective eq
    have hq := ((mem_rootIndices diagrams).mp hp).2
    have hq' := ((mem_rootIndices diagrams).mp hp').2
    have eq := (rootedTriple_of_choice diagrams mem_diagrams p source q hq).symm.trans
      (rootedTriple_of_choice diagrams mem_diagrams p' source q hq')
    cases eq
    rfl
  · intro d hd
    obtain ⟨hmem, hpath⟩ := Finset.mem_filter.mp hd
    obtain ⟨s, q, rfl⟩ := prepend_surjective d hpath
    refine ⟨⟨rootTripleOf s q, s, q⟩, (mem_rootIndices diagrams).mpr ?_, rfl⟩
    exact prepend_index diagrams mem_diagrams s q hmem

include mem_diagrams in
/-- Direct diagrams and the three indirect classes partition the original finite sum.
Each indirect class enumerates both ordinary trees and the shorter sourced diagram exactly once. -/
theorem rootedDiagramSum {K : Type*} [AddCommMonoid K] (weight : Diagram A → K) (w : List A) :
    (∑ d ∈ diagrams w, weight d) =
      (∑ d ∈ (diagrams w).filter (fun d => d.path = []), weight d) +
        ∑ p ∈ rootedTriples w, ∑ source : Fin 3, ∑ q ∈ rootedBranchChoices diagrams p source,
          weight (prependRootCorner source q) := by
  calc
    _ = (∑ d ∈ (diagrams w).filter (fun d => d.path = []), weight d) +
        ∑ d ∈ (diagrams w).filter (fun d => d.path ≠ []), weight d :=
      (Finset.sum_filter_add_sum_filter_not (diagrams w) (fun d => d.path = []) weight).symm
    _ = _ := by
      rw [← sum_indirect diagrams mem_diagrams weight w]
      simp only [rootIndices, Finset.sum_sigma']

end
end PionProjection.HiddenZeros.Spine
