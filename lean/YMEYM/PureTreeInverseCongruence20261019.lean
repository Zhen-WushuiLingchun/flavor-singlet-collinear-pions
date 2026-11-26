import YMEYM.PureActionAmputatedAdler20261019
import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeEnumeration20261015
import YMEYM.PlanarTreeWeights20261015
import YMEYM.PositionalEdgeUniqueness20261016
import YMEYM.RegularDomainWitness20261015
import YMEYM.UsedEdgeSupport20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-tree-properties-20261019/PureTreeInverseCongruence20261019.lean`.
Original SHA-256 `09f0a19037066c05f3104675055324330bb84a30664f2fd167e1eb7612c18f3f`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureTreeInverseCongruence20261019

open PlanarTreeCore20261015 PlanarTreeEnumeration20261015 PlanarTreeWeights20261015
open PositionalEdgeUniqueness20261016 UsedEdgeSupport20261016
open CyclicColorEvaluation20261014 CycleArcCombinatorics20261014
open ArcWordVertex20261015 ActualArcProductCoefficient20261015
open ActualArcEulerOddSplits20261015 ActualPlanarBG20261015
open PureActionAmputatedAdler20261019 RegularDomainWitness20261015

noncomputable section

open scoped BigOperators Classical

variable {A α : Type*} [CommRing A]

theorem rootWeight_inverse_congr (V : List (List α) → A) (P Q : List α → A)
    (t : PlanarTree α)
    (he : ∀ f, t=PlanarTree.node f → ∀ w∈forestEdges f, P w=Q w) :
    rootWeight V P t=rootWeight V Q t := by
  cases t with
  | leaf a => rfl
  | node f =>
    simp only [rootWeight]
    congr 1
    apply forest_weight_congr
    exact he f rfl

variable {h : ℕ} [NeZero h]

theorem infix_full_path (s : Fin h) (w : List (Fin h)) (hw : w.IsInfix (pathWord id s h)) :
    ∃ i : Fin h, w=pathWord id i w.length := by
  obtain ⟨pre,suf,he⟩ := hw
  have hlen := congrArg List.length he
  simp only [List.length_append,pathWord_length] at hlen
  have hd := congrArg (List.drop pre.length) he
  rw [List.append_assoc,List.drop_left' rfl,pathWord_drop id s (by omega)] at hd
  refine ⟨advance s pre.length,?_⟩
  have ht := congrArg (List.take w.length) hd
  rw [List.take_left' rfl,pathWord_take id _ (by omega)] at ht
  exact ht

theorem rootSum_proper_odd_inverse_congr (V : List (List (Fin h)) → A) (P Q : List (Fin h) → A)
    (he : ∀ i m, 3 ≤ m → m<h → m%2=1 → P (pathWord id i m)=Q (pathWord id i m))
    (s : Fin h) : rootSum V P (pathWord id s h)=rootSum V Q (pathWord id s h) := by
  unfold rootSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨hadm,hword⟩ := (completeTrees_mem t _).mp ht
  apply rootWeight_inverse_congr
  intro f hf w hw
  subst t
  have hs := forest_edge_support f hadm.2.2 w hw
  have ho := forest_edge_odd f hadm.2.2 w hw
  have hword : forestWord f=pathWord id s h := hword
  have hlen : (forestWord f).length=h := by rw [hword,pathWord_length]
  obtain ⟨i,hi⟩ := infix_full_path s w (by simpa only [hword] using hs.2.2)
  rw [hi]
  exact he i w.length ho.1 (by have := hadm.2.1; omega) ho.2

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

theorem physicalInverse_eq_quadratic_tree (g : ι → ι → K) (ii half third : K)
    (hii : ii*ii= -1) (k : ι → Fin h → K)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0) (s : Fin h) :
    actualAmputatedTreeSum g ii half third k (physicalInverse g k hodd) (pathWord id s h)=
      actualAmputatedTreeSum g ii half third k (PureCayleyKernelBridge20261018.quadraticInverse g k)
        (pathWord id s h) := by
  unfold actualAmputatedTreeSum
  apply rootSum_proper_odd_inverse_congr
  intro i m hm hmh hmo
  simp only [actualProp]
  rw [physicalInverse_internal g ii hii k hodd i m hm hmh hmo]
  rfl

end

end YMEYM.PureTreeInverseCongruence20261019

