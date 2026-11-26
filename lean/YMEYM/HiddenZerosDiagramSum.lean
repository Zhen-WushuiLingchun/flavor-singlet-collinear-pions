import YMEYM.HiddenZerosDiagramWeights

namespace PionProjection.HiddenZeros.Spine
open YMEYM SourceCyclicTrees QTDSQuarticTreeSum237
open scoped Classical BigOperators
noncomputable section

def packDiagram {A : Type*} (tip : A) (d : Diagram A) : (Pres A) × List (Tree A) :=
  (d.cut.presentation tip,d.forest tip)

def decorated {A : Type*} [DecidableEq A] (tip : A) (w : List A) :
    Finset (Pres A × List (Tree A)) :=
  (canonSet (tip::w)).biUnion fun c => ({c} : Finset (Pres A)) ×ˢ (forests c.2).toFinset

theorem mem_decorated {A : Type*} [DecidableEq A] (tip : A) (w : List A) (q : Pres A × List (Tree A)) :
    q ∈ decorated tip w ↔ q.1 ∈ canonSet (tip::w) ∧ q.2.map Tree.word=q.1.2 := by
  classical
  obtain ⟨c,f⟩ := q
  simp [decorated,mem_forests, eq_comm (a := c)]

theorem sum_decorated {A M : Type*} [DecidableEq A] [AddCommMonoid M] (tip : A) (w : List A)
    (W : Pres A → List (Tree A) → M) :
    (∑ c ∈ canonSet (tip::w), ∑ f ∈ (forests c.2).toFinset, W c f) =
    ∑ d ∈ diagrams tip w, W (d.cut.presentation tip) (d.forest tip) := by
  classical
  calc
    _ = ∑ q ∈ decorated tip w, W q.1 q.2 := by
      unfold decorated
      rw [Finset.sum_biUnion]
      · simp [Finset.sum_product]
      · intro a _ b _ h
        change Disjoint (({a} : Finset (Pres A)) ×ˢ (forests a.2).toFinset)
          (({b} : Finset (Pres A)) ×ˢ (forests b.2).toFinset)
        rw [Finset.disjoint_left]
        intro q qa qb
        exact h (((Finset.mem_singleton.mp (Finset.mem_product.mp qa).1).symm).trans
          (Finset.mem_singleton.mp (Finset.mem_product.mp qb).1))
    _ = _ := by
      refine Finset.sum_nbij' (fun q => decodeForest tip q.1.1 q.2)
        (packDiagram tip) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨c,f⟩ h
        obtain ⟨hc,hf⟩ := (mem_decorated ..).mp h
        obtain ⟨d,hv,rfl,rfl⟩ := forest_surjective tip w c hc f hf
        simpa [decode_forest] using (mem_diagrams tip w d).mpr hv
      · intro d hd
        have hv := (mem_diagrams ..).mp hd
        have hc := d.cut.presentation_valid tip (cut_shape hv tip)
        rw [hv.2.2] at hc
        exact (mem_decorated ..).mpr ⟨hc,forest_words d tip⟩
      · rintro ⟨c,f⟩ h
        obtain ⟨hc,hf⟩ := (mem_decorated ..).mp h
        obtain ⟨d,_,rfl,rfl⟩ := forest_surjective tip w c hc f hf
        simp [decode_forest,packDiagram]
      · intro d _; exact decode_forest tip d
      · rintro ⟨c,f⟩ h
        obtain ⟨hc,hf⟩ := (mem_decorated ..).mp h
        obtain ⟨d,_,rfl,rfl⟩ := forest_surjective tip w c hc f hf
        simp [decode_forest]

section
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
local notation "V" => (ι → K)

theorem actual_source_at_mark (g : Matrix ι ι K) (symm : g.IsSymm) (im : K) (phase : im^2 = -1)
    (P i : V) (w : List V) (b : Bool) :
    quarticSourceTreeSum (Matrix.toBilin' g) P
      (fun v => (QTDSQuarticAction238.quarticCurrents g im v).1)
      (fun v => (QTDSQuarticAction238.quarticCurrents g im v).2)
      (if b then 0 else 1) (i::w) =
    ∑ d ∈ diagrams i w, Diagram.sourceWeight (Matrix.toBilin' g) P b i d := by
  classical
  let B := Matrix.toBilin' g
  let W := weight id (ordinaryVertexWeight B)
  have parity (j : ℕ) : decide (j%2 = (if b then 0 else 1)) = startPol b j := by
    rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;> cases b <;> simp [hj,startPol]
  have raw := quarticSourceTreeSum_map_eq_canon B id P
    (fun v => (QTDSQuarticAction238.quarticCurrents g im v).1)
    (fun v => (QTDSQuarticAction238.quarticCurrents g im v).2) (i::w)
    (if b then 0 else 1) (by cases b <;> decide)
  simp only [List.map_id_fun,id_eq,List.map_id,parity] at raw
  rw [raw]
  calc
    _ = ∑ c ∈ canonSet (i::w), ∑ f ∈ (forests c.2).toFinset,
        forestWeight B P (startPol b c.1) f := by
      refine Finset.sum_congr rfl fun c hc => ?_
      let pos := altPattern (startPol b c.1) c.2.length
      have h := branches_actual g symm im phase id c.2 pos (length_altPattern ..)
      simp only [List.map_id_fun,id_eq,List.map_id] at h
      rw [← h, ← List.sum_map_mul_left, List.sum_toFinset _ (forests_nodup _)]
      refine List.map_congr_left (fun f hf => ?_) |> congrArg List.sum
      have words := (mem_forests f c.2).mp hf
      subst_vars
      simp [forestWeight,momentum,CayleyTrees.total,ChiralAction.tBlock,pos,B,← words,
        Function.comp_def,List.map_map]
    _ = ∑ d ∈ diagrams i w, forestWeight B P (startPol b (d.cut.presentation i).1) (d.forest i) :=
      sum_decorated i w _
    _ = _ := Finset.sum_congr rfl fun d hd => presented_weight B P i b w d ((mem_diagrams ..).mp hd)
end
end
end PionProjection.HiddenZeros.Spine
