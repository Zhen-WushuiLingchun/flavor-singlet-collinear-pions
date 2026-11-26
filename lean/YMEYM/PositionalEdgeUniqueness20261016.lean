import YMEYM.PlanarTreeCore20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/PositionalEdgeUniqueness20261016.lean`.
Original SHA-256 `73ffdb513370293f3650f181e546bbc6021aef9c682efdff91e3824bc97b801c`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped Classical

namespace YMEYM.PositionalEdgeUniqueness20261016

open YMEYM.PlanarTreeCore20261015

variable {α : Type*}

mutual

def treeEdges : PlanarTree α → List (List α)
  | .leaf _ => []
  | .node f => forestWord f :: forestEdges f

def forestEdges : PlanarForest α → List (List α)
  | .nil => []
  | .cons t f => treeEdges t ++ forestEdges f

end

mutual

theorem tree_edge_support : ∀ (t : PlanarTree α), Admissible t →
    ∀ w ∈ treeEdges t,
      1≤w.length ∧ w.length≤(leafWord t).length ∧ w.IsInfix (leafWord t)
  | .leaf _,_,w,hw => by simp [treeEdges] at hw
  | .node f,ht,w,hw => by
    simp only [treeEdges,List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨(tree_bounds (.node f) ht).1,le_refl _,List.infix_refl _⟩
    · obtain ⟨hp,hl,hi⟩ := forest_edge_support f ht.2.2 w hw
      have h3 := ht.2.1
      exact ⟨hp,by simp only [leafWord]; omega,hi⟩

theorem forest_edge_support : ∀ (f : PlanarForest α), AdmissibleForest f →
    ∀ w ∈ forestEdges f,
      1≤w.length ∧ w.length+arity f≤(forestWord f).length+1 ∧
        w.IsInfix (forestWord f)
  | .nil,_,w,hw => by simp [forestEdges] at hw
  | .cons t f,hf,w,hw => by
    simp only [forestEdges,List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨hp,hl,hi⟩ := tree_edge_support t hf.1 w hw
      have hb := (forest_bounds f hf.2).1
      refine ⟨hp,?_,List.infix_append_of_infix_left hi⟩
      simp only [arity,forestWord,List.length_append]
      omega
    · obtain ⟨hp,hl,hi⟩ := forest_edge_support f hf.2 w hw
      have hb := (tree_bounds t hf.1).1
      refine ⟨hp,?_,List.infix_append_of_infix_right hi⟩
      simp only [arity,forestWord,List.length_append]
      omega

end

end YMEYM.PositionalEdgeUniqueness20261016

