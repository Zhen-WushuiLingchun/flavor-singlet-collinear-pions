import YMEYM.PureActionLabelTransport20261019
import YMEYM.PureActionSoftTuple20261019
import YMEYM.PureTreeInverseCongruence20261019
import YMEYM.ActionArcList20261016
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.MinkowskiMomentCurve20261016
import YMEYM.PairVertexDictionary20261021
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.PureActionAmputatedAdler20261019
import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-mixed-generic-soft-20261021/MixedSoftWordWard20261021.lean`.
Original SHA-256 `b9a3e8545cf48734c506b8ac6dcc4a83ba600711d16a3297f900031443dac5ea`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option backward.isDefEq.respectTransparency false

namespace YMEYM.ActualMixedGenericSoft20261021

open OppositeQuartetPairRemoval20261021 (tokenVector)
open MinkowskiMomentCurve20261016 (V4 B)
open ActionArcList20261016 (metric)
open ArcWordVertex20261015 ActualArcEulerOddSplits20261015 ActualPlanarBG20261015
open CyclicColorEvaluation20261014 ActualArcProductCoefficient20261015
open PolynomialProperOrder20261014 RegularDomainWitness20261015
open PureCorrectionRegularFamily20261019 PureTreeInverseCongruence20261019
open PureCayleyKernelBridge20261018 PureActionAmputatedAdler20261019
open PureActionSoftShiftAssembly20261019 (fixedSpatialVector fixedSpatialVector_square)

noncomputable section

open scoped Classical BigOperators

variable {α : Type*}

def positionLabel (w : List α) (j : Fin w.length) : α := w[j.val]

theorem position_path_full (w : List α) [NeZero w.length] (s : Fin w.length) :
    pathWord (positionLabel w) s w.length=w.rotate s.val := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have h0 : j<w.length:=by simpa using hj
    simp only [pathWord,List.getElem_ofFn,List.getElem_rotate,positionLabel,advance,
      Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt h0,Nat.add_comm s.val j]

theorem position_path_window (w : List α) [NeZero w.length] (s : Fin w.length)
    (m : ℕ) (hm : m≤w.length) :
    (pathWord id s m).map (positionLabel w)=(w.rotate s.val).take m := by
  rw [←position_path_full w s,pathWord_take _ _ hm]
  simp [pathWord,List.map_ofFn,Function.comp_def]

theorem word_cyclic_root_Ward (q : Fin 4→α→ℂ) (w : List α)
    (hl : 3≤w.length) (hp : w.length%2=1)
    (hn : ∀x∈w,B (tokenVector q x) (tokenVector q x)=0)
    (hc : blockMomentum q w=0)
    (hr : ∀s m,3 ≤ m → m < w.length → m%2=1 →
      B (blockMomentum q ((w.rotate s).take m))
        (blockMomentum q ((w.rotate s).take m))≠0) :
    actualAmputatedTreeSum metric Complex.I (1/2) (1/3) q (quadraticInverse metric q) w=0 := by
  letI : NeZero w.length:=⟨by omega⟩
  let k : Fin 4→Fin w.length→ℂ:=fun μ j=>q μ (positionLabel w j)
  have hmap : (pathWord id (0 : Fin w.length) w.length).map (positionLabel w)=w := by
    rw [position_path_window w 0 _ (le_refl _)]
    simp
  have hodd : ∀d,InvertedArc d→metricSquare metric (fun μ=>∑j,(d j : ℂ)*k μ j)≠0 := by
    intro d hd
    obtain ⟨hpos,⟨s,h0,hlt,hdp⟩,ho⟩:=hd
    have h3 : 3≤degree d:=by have h2:=hpos.1;have hodd:=Nat.odd_iff.mp ho;omega
    have hmoment : (fun μ=>∑j,(d j : ℂ)*k μ j)=
        blockMomentum q ((w.rotate s.val).take (degree d)) := by
      conv_lhs=>rw [hdp]
      rw [←position_path_window w s _ (Nat.le_of_lt hlt)]
      rw [←blockMomentum_relabel]
      funext μ
      rw [ActionArcList20261016.pathDegree_weighted_sum]
      simp only [blockMomentum,pathWord,List.map_ofFn,List.sum_ofFn,k,id_eq,Function.comp_def]
    rw [hmoment,ActionArcList20261016.metricSquare_eq_B]
    exact hr s.val (degree d) h3 hlt (Nat.odd_iff.mp ho)
  have hleaf (j : Fin w.length) : metricSquare metric (fun μ=>k μ j)=0 := by
    rw [ActionArcList20261016.metricSquare_eq_B]
    exact hn (positionLabel w j) (List.getElem_mem j.isLt)
  have hcons (μ : Fin 4) : ∑j,k μ j=0 := by
    have H:=congrFun hc μ
    change (w.map (q μ)).sum=0 at H
    simpa only [k,positionLabel,←List.sum_ofFn,List.ofFn_getElem_eq_map] using H
  have hz:=amputated_root_soft_zero metric ActionArcList20261016.metric_symm
    fixedSpatialVector fixedSpatialVector_square Complex.I (1/2) (1/3)
    (by simp) (by norm_num) (w.length+1) (by omega) (by omega) hp k hleaf hcons hodd 0
  rw [physicalInverse_eq_quadratic_tree metric Complex.I (1/2) (1/3) (by simp) k hodd 0] at hz
  have hinv : (fun u=>quadraticInverse metric q (u.map (positionLabel w)))=
      quadraticInverse metric k := by
    funext u
    simp only [quadraticInverse,←blockMomentum_relabel]
    rfl
  rw [←hmap,actualAmputated_relabel,hinv]
  exact hz

end

end YMEYM.ActualMixedGenericSoft20261021

