import YMEYM.PureL6TreeRotation20261019
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeWeights20261015
import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.PureL6VertexCyclic20261019

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-reroot-20261019/PureL6TreeWeights20261019.lean`.
Original SHA-256 `3b26eee89f4204ed9d8aa2473b54f5688c7ad32c56e24001b694e8aba5ff7988`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureL6Reroot20261019

open PlanarTreeCore20261015 PlanarTreeWeights20261015
open ActualPlanarBG20261015 ArcWordVertex20261015 ActualArcEulerOddSplits20261015
open PureCayleyKernelBridge20261018

noncomputable section

open scoped Classical BigOperators

variable {K α ι : Type*} [Field K] [Fintype ι]

variable (g : ι→ι→K) (ii half third : K) (k : ι→α→K)

local notation "VV" => actualVertex g ii half third k

local notation "PP" => actualProp (quadraticInverse g k)

theorem actual_prop_complement (u v : List α) (hc : blockMomentum k (u++v)=0) : PP u=PP v := by
  have hv : blockMomentum k v= -blockMomentum k u := by
    funext mu
    have he := congrFun hc mu
    simp only [blockMomentum,List.map_append,List.sum_append,Pi.zero_apply] at he
    simp only [blockMomentum,Pi.neg_apply]
    linear_combination he
  unfold actualProp quadraticInverse
  rw [hv]
  simp only [metricSquare,Pi.neg_apply,mul_neg,neg_mul,neg_neg]

theorem actual_vertex_transfer (t : PlanarTree α) (f : PlanarForest α) (c : PlanarTree α)
    (hc : blockMomentum k (leafWord t++forestWord f++leafWord c)=0) :
    VV (childWords (.cons t f))=VV (childWords (forestAppend f (.cons c .nil))) := by
  have ho : -blockMomentum k (leafWord t++forestWord f)=blockMomentum k (leafWord c) := by
    funext mu
    have he := congrFun hc mu
    simp only [blockMomentum,List.map_append,List.sum_append,Pi.zero_apply] at he
    simp only [blockMomentum,List.map_append,List.sum_append,Pi.neg_apply]
    linear_combination -he
  have hn : -blockMomentum k (forestWord f++leafWord c)=blockMomentum k (leafWord t) := by
    funext mu
    have he := congrFun hc mu
    simp only [blockMomentum,List.map_append,List.sum_append,Pi.zero_apply] at he
    simp only [blockMomentum,List.map_append,List.sum_append,Pi.neg_apply]
    linear_combination -he
  apply TrivSqZeroExt.ext
  · change V0 g ii half ((childWords (.cons t f)).map (blockMomentum k))
      (-blockMomentum k (childWords (.cons t f)).flatten)=
      V0 g ii half ((childWords (forestAppend f (.cons c .nil))).map (blockMomentum k))
        (-blockMomentum k (childWords (forestAppend f (.cons c .nil))).flatten)
    simp only [childWords,blocks_forestAppend,List.map_cons,List.map_append,List.map_nil,
      List.flatten_cons,List.flatten_append,List.flatten_nil,List.append_nil,forestWord_flatten]
    rw [ho,hn]
    exact V0_root_move g ii half _ _ _
  · change V2 g ii third ((childWords (.cons t f)).map (blockMomentum k))
      (-blockMomentum k (childWords (.cons t f)).flatten)=
      V2 g ii third ((childWords (forestAppend f (.cons c .nil))).map (blockMomentum k))
        (-blockMomentum k (childWords (forestAppend f (.cons c .nil))).flatten)
    simp only [childWords,blocks_forestAppend,List.map_cons,List.map_append,List.map_nil,
      List.flatten_cons,List.flatten_append,List.flatten_nil,List.append_nil,forestWord_flatten]
    rw [ho,hn]
    exact V2_root_move g ii third _ _ _

theorem actual_forestWeight_append : ∀f z : PlanarForest α,
    forestWeight VV PP (forestAppend f z)=forestWeight VV PP f*forestWeight VV PP z
  | .nil,z => by simp [forestAppend,forestWeight]
  | .cons t f,z => by simp only [forestAppend,forestWeight,actual_forestWeight_append f z,mul_assoc]

theorem actual_weight_move_node (d f : PlanarForest α) (c : PlanarTree α)
    (hc : blockMomentum k (forestWord d++forestWord f++leafWord c)=0) :
    rootWeight VV PP (.node (.cons (.node d) f))*treeWeight VV PP c=
      rootWeight VV PP (.node d)*treeWeight VV PP (.node (forestAppend f (.cons c .nil))) := by
  have hv := actual_vertex_transfer g ii half third k (.node d) f c hc
  have hp := actual_prop_complement g k (forestWord d) (forestWord f++leafWord c)
    (by simpa only [List.append_assoc] using hc)
  simp only [rootWeight,treeWeight,forestWeight,actual_forestWeight_append,mul_one,
    word_forestAppend,forestWord,List.append_nil]
  rw [←hv,hp]
  ring

theorem actual_weight_move_leaf (a : α) (f : PlanarForest α) (c : PlanarTree α)
    (hc : blockMomentum k ([a]++forestWord f++leafWord c)=0) :
    rootWeight VV PP (.node (.cons (.leaf a) f))*treeWeight VV PP c=
      rootWeight VV PP (.node (forestAppend f (.cons c .nil))) := by
  have hv := actual_vertex_transfer g ii half third k (.leaf a) f c hc
  simp only [rootWeight,treeWeight,forestWeight,actual_forestWeight_append,mul_one]
  rw [←hv]
  ring

theorem actual_rootWeight_reroot : ∀(f : PlanarForest α) (c : PlanarTree α),
    Admissible (.node f)→blockMomentum k (forestWord f++leafWord c)=0→
    rootWeight VV PP (.node f)*treeWeight VV PP c=rootWeight VV PP (leftTurn (.node f) c)
  | .nil,_,hf,_ => by have := hf.2.1; simp only [arity] at this; omega
  | .cons (.leaf a) f,c,_,hc => by
    rw [leftTurn,leftTurn]
    exact actual_weight_move_leaf g ii half third k a f c hc
  | .cons (.node d) f,c,hf,hc => by
    rw [leftTurn]
    exact (actual_weight_move_node g ii half third k d f c hc).trans
      (actual_rootWeight_reroot d (.node (forestAppend f (.cons c .nil))) hf.2.2.1
        (by simpa only [leafWord,word_forestAppend,forestWord,List.append_nil,List.append_assoc] using hc))

end

end YMEYM.PureL6Reroot20261019

