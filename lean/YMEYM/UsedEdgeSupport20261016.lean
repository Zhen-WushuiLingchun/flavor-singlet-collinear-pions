import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeWeights20261015
import YMEYM.PositionalEdgeUniqueness20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/UsedEdgeSupport20261016.lean`.
Original SHA-256 `ec6851e0fff47ddb9db1595b48091fcd384f9d0cdd3526f69c05ffb4e187390d`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

open scoped BigOperators Classical

namespace YMEYM.UsedEdgeSupport20261016

open YMEYM.PlanarTreeCore20261015
open YMEYM.PlanarTreeWeights20261015
open YMEYM.PlanarTreeEnumeration20261015
open YMEYM.PositionalEdgeUniqueness20261016

noncomputable section

variable {h : ℕ} [NeZero h]

variable {α : Type*}

mutual

theorem tree_edge_odd : ∀ (t : PlanarTree α), Admissible t →
    ∀w∈treeEdges t, 3≤w.length ∧ w.length%2=1
  | .leaf _,_,w,hw => by simp [treeEdges] at hw
  | .node f,hf,w,hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨?_,tree_parity (.node f) hf⟩
      have hb := (forest_bounds f hf.2.2).1
      exact le_trans hf.2.1 hb
    · exact forest_edge_odd f hf.2.2 w hw

theorem forest_edge_odd : ∀ (f : PlanarForest α), AdmissibleForest f →
    ∀w∈forestEdges f, 3≤w.length ∧ w.length%2=1
  | .nil,_,w,hw => by simp [forestEdges] at hw
  | .cons t f,hf,w,hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact tree_edge_odd t hf.1 w hw
    · exact forest_edge_odd f hf.2 w hw

end

section LocalWeight

variable {A : Type*} [CommRing A]
    (V : List (List α)→A) (P : List α→A)

variable (Q : List α→A)

mutual

theorem tree_weight_congr : ∀ (t : PlanarTree α),
    (∀w∈treeEdges t,P w=Q w) → treeWeight V P t=treeWeight V Q t
  | .leaf _,_ => rfl
  | .node f,hP => by
    rw [treeWeight,treeWeight,hP _ (by simp [treeEdges]),
      forest_weight_congr f (fun w hw => hP w (by simp [treeEdges,hw]))]

theorem forest_weight_congr : ∀ (f : PlanarForest α),
    (∀w∈forestEdges f,P w=Q w) → forestWeight V P f=forestWeight V Q f
  | .nil,_ => rfl
  | .cons t f,hP => by
    rw [forestWeight,forestWeight,
      tree_weight_congr t (fun w hw => hP w (by simp [forestEdges,hw])),
      forest_weight_congr f (fun w hw => hP w (by simp [forestEdges,hw]))]

end

end LocalWeight

end

end YMEYM.UsedEdgeSupport20261016

