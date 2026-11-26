import YMEYM.HiddenZerosSourceForest
import YMEYM.HiddenZerosMarkedForest

namespace PionProjection.HiddenZeros.Spine
open YMEYM SourceCyclicTrees QTDSQuarticTreeSum237
open scoped Classical BigOperators
noncomputable section

def diagrams {A : Type*} [DecidableEq A] (tip : A) (w : List A) : Finset (Diagram A) :=
  (canonSet (tip :: w)).biUnion fun c =>
    ((forests c.2).toFinset).image (decodeForest tip c.1)

theorem cut_shape {A : Type*} {w : List A} {d : Diagram A} (hv : Valid w d) (i : A) :
    d.cut.Shape := by
  obtain ⟨hn,he,_⟩ := hv
  have ho := word_length_odd (d.mark i).erase
  rw [marked_branch_word] at ho
  simp only [Cut.around,List.length_append,List.length_cons] at ho
  refine ⟨by simpa [Diagram.cut] using hn, by simpa [Diagram.cut] using he,by omega,?_⟩
  intro b hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  exact word_length_odd t

theorem mem_diagrams {A : Type*} [DecidableEq A] (tip : A) (w : List A) (d : Diagram A) :
    d ∈ diagrams tip w ↔ Valid w d := by
  simp only [diagrams,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset,mem_forests]
  constructor
  · rintro ⟨c,hc,f,hf,rfl⟩
    obtain ⟨d,hv,e,p⟩ := forest_surjective tip w c hc f hf
    simpa [← e,← p,decode_forest] using hv
  · intro hv
    have e := d.cut.presentation_valid tip (cut_shape hv tip)
    rw [hv.2.2] at e
    exact ⟨d.cut.presentation tip,e,d.forest tip,forest_words d tip,decode_forest tip d⟩

def Diagram.sourceWeight {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (P : V) (positive : Bool) (tip : V) (d : Diagram V) : K :=
  let f := (d.mark tip).erase :: d.branches
  let b := d.branchPol positive
  let pos := altPattern b f.length
  wVertex (f.map fun t => 2 * B (momentum id t) P) pos *
      branchProduct (weight id (ordinaryVertexWeight B)) pos f

end
end PionProjection.HiddenZeros.Spine
