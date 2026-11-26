import YMEYM.HiddenZerosRootedDirectDiagramsCanonical
import YMEYM.HiddenZerosDiagramSum

/-! The direct source cuts are precisely the diagrams where the marked leg
is already attached to the source. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM SourceCyclicTrees QTDSQuarticTreeSum237
open scoped Classical BigOperators

noncomputable section

private theorem singleton_iff_direct {A : Type*} [DecidableEq A] (tip : A) (w : List A)
    (unmarked : tip ∉ w) (d : Diagram A) (hv : Valid w d) :
    [tip] ∈ (d.cut.presentation tip).2 ↔ d.path = [] := by
  have sides : [tip] ∉ d.cut.sides := by
    intro h
    apply unmarked
    have hh : tip ∈ d.cut.sides.flatten := List.mem_flatten.mpr ⟨[tip], h, by simp⟩
    rw [← hv.2.2]
    simp [Cut.tail, hh]
  have mark : [tip] ∈ (d.cut.presentation tip).2 ↔ d.cut.around tip = [tip] := by
    unfold Cut.presentation
    split <;> simp [sides, eq_comm]
  rw [mark]
  rcases d with ⟨path, branches⟩
  cases path with
  | nil => simp [Cut.around, Diagram.cut, beforePath, afterPath]
  | cons c path =>
    constructor
    · intro h
      exfalso
      have len := congrArg List.length h
      simp only [Cut.around, Diagram.cut, beforePath_cons, afterPath_cons, List.length_append,
        List.length_cons, List.length_nil] at len
      cases c with
      | left m r =>
        have hm := word_length_odd m
        simp only [Corner.before, Corner.afterMark, List.length_append, List.length_nil] at len
        omega
      | middle l r =>
        have hl := word_length_odd l
        simp only [Corner.before, Corner.afterMark] at len
        omega
      | right l m =>
        have hl := word_length_odd l
        simp only [Corner.before, Corner.afterMark, List.length_append, List.length_nil] at len
        omega
    · intro h
      cases h

private theorem positiveForestSum {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι K) (symm : g.IsSymm) (im : K) (phase : im ^ 2 = -1)
    (P : ι → K) (c : Pres (ι → K)) :
    let B := Matrix.toBilin' g
    let pos := altPattern (startPol true c.1) c.2.length
    wVertex (c.2.map (ChiralAction.tBlock B P)) pos *
      polProd (fun w => (QTDSQuarticAction238.quarticCurrents g im w).1)
        (fun w => (QTDSQuarticAction238.quarticCurrents g im w).2) c.2 pos =
      ∑ f ∈ (forests c.2).toFinset, forestWeight B P (startPol true c.1) f := by
  dsimp only
  let pos := altPattern (startPol true c.1) c.2.length
  have h := branches_actual g symm im phase id c.2 pos (length_altPattern ..)
  simp only [List.map_id] at h
  rw [← h, ← List.sum_map_mul_left, List.sum_toFinset _ (forests_nodup _)]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  have words := (mem_forests f c.2).mp hf
  simp [forestWeight, momentum, CayleyTrees.total, ChiralAction.tBlock, pos, ← words,
    Function.comp_def, List.map_map]

/-- The direct term in the frozen rooted equation uses source diagrams with an empty path. -/
theorem directSum_eq_sourceWeight {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1) (i : Fin r)
    (table : IsTable r s) :
    directSum r s im i false =
      ∑ d ∈ (diagrams (leg K r i) (vec K r (cyc r i.val).tail)).filter (fun d => d.path = []),
        d.sourceWeight (form r s) (src K r) true (leg K r i) := by
  classical
  let B := form r s
  let P := src K r
  let tip := leg K r i
  let w := vec K r (cyc r i.val).tail
  let W (c : Pres (Fin r → K)) (f : List (Tree (Fin r → K))) :=
    if [tip] ∈ c.2 then forestWeight B P (startPol true c.1) f else 0
  have symm : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  have start (n : ℕ) : decide (n % 2 = 0) = startPol true n := by
    by_cases h : n % 2 = 0 <;> simp [startPol, h]
  rw [directSum_eq_canonical, marked_cyclic_vectors]
  calc
    _ = ∑ c ∈ canonSet (tip :: w), ∑ f ∈ (forests c.2).toFinset, W c f := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hm : [tip] ∈ c.2
      · simp only [directCutValue, W, tip, hm, ite_true, start]
        exact positiveForestSum (gmat r s) symm im him P c
      · simp [directCutValue, W, tip, hm]
    _ = ∑ d ∈ diagrams tip w, W (d.cut.presentation tip) (d.forest tip) :=
      sum_decorated tip w W
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hv := (mem_diagrams tip w d).mp hd
      have mark := singleton_iff_direct tip w (mark_not_mem_cyclic_vectors r i) d hv
      simp only [W, mark, presented_weight B P tip true w d hv] <;> rfl

end
end PionProjection.HiddenZeros.Spine
