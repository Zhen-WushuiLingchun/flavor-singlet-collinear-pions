import YMEYM.PureL6TreeWeights20261019
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeEnumeration20261015
import YMEYM.PlanarTreeWeights20261015
import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.PureL6TreeRotation20261019

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-reroot-20261019/PureL6Reroot20261019.lean`.
Original SHA-256 `7d9c74488b11ec6b7c3832b6ae5da72ab1d66252ffaec4279f3e0e94a84dd53c`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureL6Reroot20261019

open PlanarTreeCore20261015 PlanarTreeWeights20261015 PlanarTreeEnumeration20261015
open ActualPlanarBG20261015 ArcWordVertex20261015 PureCayleyKernelBridge20261018

noncomputable section

open scoped Classical BigOperators

variable {α : Type*}

theorem rightTurn_admissible (t c : PlanarTree α) (ht : Admissible t) (hc : Admissible c) :
    Admissible (rightTurn t c) :=
  mirrorTree_admissible _ (leftTurn_admissible _ _ (mirrorTree_admissible t ht) (mirrorTree_admissible c hc))

theorem rightTurn_word (t c : PlanarTree α) (ht : Admissible t) (b : α) (u : List α)
    (hw : leafWord t=u++[b]) : leafWord (rightTurn t c)=leafWord c++u := by
  have hv : leafWord (mirrorTree t)=b::u.reverse := by
    rw [mirrorTree_word,hw,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append]
  unfold rightTurn
  rw [mirrorTree_word,leftTurn_word _ _ (mirrorTree_admissible t ht) b u.reverse hv]
  simp only [mirrorTree_word,List.reverse_append,List.reverse_reverse]

theorem rightTurn_inverse (t c : PlanarTree α) (ht : Admissible t) (b : α) (u : List α)
    (hw : leafWord t=u++[b]) : leftTurn (rightTurn t c) (.leaf b)=leftTurn c t := by
  have hv : leafWord (mirrorTree t)=b::u.reverse := by
    rw [mirrorTree_word,hw,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append]
  apply mirrorTree_injective
  simpa only [mirror_leftTurn,mirror_rightTurn,mirrorTree] using
    leftTurn_inverse (mirrorTree t) (mirrorTree c) (mirrorTree_admissible t ht) b u.reverse hv

abbrev RootTrees (w : List α) := {t : PlanarTree α // Admissible t ∧ leafWord t=w}

def rootTreeFinsetEquiv (w : List α) :
    RootTrees w ≃ {t : PlanarTree α // t∈(completeTrees w).toFinset} where
  toFun t := ⟨t.val,List.mem_toFinset.mpr ((completeTrees_mem _ _).mpr t.property)⟩
  invFun t := ⟨t.val,(completeTrees_mem _ _).mp (List.mem_toFinset.mp t.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance rootTreesFintype (w : List α) : Fintype (RootTrees w) :=
  Fintype.ofEquiv {t : PlanarTree α // t∈(completeTrees w).toFinset} (rootTreeFinsetEquiv w).symm

def actualTreeRootEquiv (a b : α) (u : List α) : RootTrees (b::u) ≃ RootTrees (u++[a]) where
  toFun t := ⟨leftTurn t.val (.leaf a),leftTurn_admissible _ _ t.property.1 trivial,
    leftTurn_word t.val (.leaf a) t.property.1 b u t.property.2⟩
  invFun t := ⟨rightTurn t.val (.leaf b),rightTurn_admissible _ _ t.property.1 trivial,
    rightTurn_word t.val (.leaf b) t.property.1 a u t.property.2⟩
  left_inv t := by
    apply Subtype.ext
    exact (leftTurn_inverse t.val (.leaf a) t.property.1 b u t.property.2).trans (rightTurn_leaf a t.val)
  right_inv t := by
    apply Subtype.ext
    have he := rightTurn_inverse t.val (.leaf b) t.property.1 a u t.property.2
    simpa only [leftTurn] using he

variable {A : Type*} [CommRing A]

theorem rootSum_as_rootTrees (V : List (List α)→A) (P : List α→A) (w : List α) :
    rootSum V P w=∑t : RootTrees w,rootWeight V P t.val := by
  symm
  calc
    _ = ∑t : {t : PlanarTree α // t∈(completeTrees w).toFinset},rootWeight V P t.val :=
      Equiv.sum_comp (rootTreeFinsetEquiv w) _
    _ = ∑t∈(completeTrees w).toFinset,rootWeight V P t := Finset.sum_coe_sort _ _
    _ = _ := List.sum_toFinset _ (completeTrees_nodup w)

variable {K ι : Type*} [Field K] [Fintype ι]

theorem actual_quadratic_adjacent_reroot (g : ι→ι→K) (ii half third : K) (k : ι→α→K)
    (a b : α) (u : List α) (hc : blockMomentum k (a::b::u)=0) :
    actualAmputatedTreeSum g ii half third k (quadraticInverse g k) (b::u)=
      actualAmputatedTreeSum g ii half third k (quadraticInverse g k) (u++[a]) := by
  unfold actualAmputatedTreeSum
  rw [rootSum_as_rootTrees,rootSum_as_rootTrees,←(actualTreeRootEquiv a b u).sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  change rootWeight (actualVertex g ii half third k) (actualProp (quadraticInverse g k)) t.val=
    rootWeight (actualVertex g ii half third k) (actualProp (quadraticInverse g k)) (leftTurn t.val (.leaf a))
  have hc' : blockMomentum k (leafWord t.val++[a])=0 := by
    rw [t.property.2]
    funext mu
    have he := congrFun hc mu
    simp only [blockMomentum,List.map_cons,List.sum_cons,Pi.zero_apply] at he
    simp only [blockMomentum,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Pi.zero_apply]
    linear_combination he
  cases he : t.val with
  | leaf z => simp only [rootWeight,leftTurn]
  | node f =>
    have hf : Admissible (.node f) := he ▸ t.property.1
    have hm : blockMomentum k (forestWord f++leafWord (.leaf a))=0 := by
      simpa only [he,leafWord] using hc'
    simpa only [treeWeight,mul_one] using actual_rootWeight_reroot g ii half third k f (.leaf a) hf hm

end

end YMEYM.PureL6Reroot20261019

