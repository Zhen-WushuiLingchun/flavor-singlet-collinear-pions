import YMEYM.ActualPlanarBG20261015
import YMEYM.ConcreteOddArcBG20261015
import YMEYM.PureActionFullEuler20261019
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.ConcreteOddArcField20261015
import YMEYM.ConcreteOddArcRing20261015
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.CyclicSourceResponse20261014
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.HardAdlerSourceZero20261016
import YMEYM.PhysicalEulerJet20261015
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.PureActionRootWard20261019
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-action-adler-20261019/PureActionAmputatedAdler20261019.lean`.
Original SHA-256 `5dbd073c976263a75f0c11c54137f73652d5b556bdd52123a5f9c0816d3a0817`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureActionAmputatedAdler20261019

open MvPolynomial
open CyclicColorEvaluation20261014 PolynomialProperOrder20261014
open ProperEulerFourierModes20261014 CayleyFiniteEulerWard20261014
open CycleArcCombinatorics20261014 CyclicEulerUniqueness20261015
open ArcOddSplits20261015 ArcWordVertex20261015 ActualArcProductCoefficient20261015
open ActualArcEulerOddSplits20261015 ActualArcOrderedBG20261015
open ActualPlanarBG20261015 OrderedBGFuel20261015 CyclicSourceCounting20261014
open ConcreteOddArcRing20261015 ConcreteOddArcBG20261015 ConcreteOddArcField20261015
open PhysicalEulerJet20261015 RegularDomainWitness20261015 ActionHardAdler20261016
open PureActionFullEuler20261019 PureActionRootWard20261019

noncomputable section

open scoped BigOperators Classical

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

def physicalInverse (g : ι → ι → K) (k : ι → Fin h → K)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0) :
    List (Fin h) → K := fun w => evalOdd g k (fun _ => 0) hodd (inverseB g w)

theorem physicalInverse_internal (g : ι → ι → K) (ii : K) (hii : ii*ii= -1)
    (k : ι → Fin h → K)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0)
    (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m<h) (hmo : m%2=1) :
    physicalInverse g k hodd (pathWord id i m) =
      (metricSquare g (blockMomentum k (pathWord id i m)))⁻¹ :=
  evaluated_inverseB_path g k (fun _ => 0) hodd ii hii i m hm hmh hmo

theorem physical_endpoint_BG (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v≠0)
    (ii half third : K) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (cutoff : ℕ) (hcut : h ≤ cutoff) (k : ι → Fin h → K)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0)
    (i : Fin h) (m : ℕ) (hm : 0 < m) (hmh : m < h) :
    endpointCoefficient (physicalField g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd)
      (pathWord id i m) =
      dualValue (bgCurrent g ii half third k (physicalInverse g k hodd) h (pathWord id i m)).1
        (bgCurrent g ii half third k (physicalInverse g k hodd) h (pathWord id i m)).2 := by
  rw [endpointCoefficient_arc _ i hm,physicalField_coeff,
    evaluated_descended_endpoint_BG g k (fun _ => 0) hodd v hv ii half third hii hhalf cutoff hcut
      h i m hm hmh (by omega)]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inl,TrivSqZeroExt.fst_inr,
      dualValue_fst,add_zero]
    rfl
  · simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_inl,TrivSqZeroExt.snd_inr,
      dualValue_snd,zero_add]
    rfl

theorem physical_vertex (g : ι → ι → K) (ii half third : K) (k : ι → Fin h → K)
    (p : List (List (Fin h))) :
    let omega := fun mu j => (TrivSqZeroExt.inl (ii*k mu j) : TrivSqZeroExt K K)
    kineticVertex (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half)
        (p.map (blockMomentum omega)) (-blockMomentum omega p.flatten) +
      TrivSqZeroExt.inr 1*l6Vertex (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl third)
        (p.map (blockMomentum omega)) (-blockMomentum omega p.flatten) = actualVertex g ii half third k p := by
  let kR := fun mu j => (TrivSqZeroExt.inl (k mu j) : TrivSqZeroExt K K)
  have homega : (fun mu j => (TrivSqZeroExt.inl (ii*k mu j) : TrivSqZeroExt K K)) =
      fourierFrequency (TrivSqZeroExt.inl ii) kR := by
    funext mu j
    exact map_mul (TrivSqZeroExt.inlHom K K) ii (k mu j)
  dsimp only
  rw [homega]
  have hmap : p.map (blockMomentum (fourierFrequency (TrivSqZeroExt.inl ii) kR)) =
      (p.map (blockMomentum kR)).map (fourierMomentum (TrivSqZeroExt.inl ii)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_fourierFrequency _ _ u
  rw [hmap,blockMomentum_fourierFrequency,neg_fourierMomentum]
  change V0 _ _ _ (p.map (blockMomentum kR)) (-blockMomentum kR p.flatten) +
    TrivSqZeroExt.inr 1*V2 _ _ _ (p.map (blockMomentum kR)) (-blockMomentum kR p.flatten) = _
  have hmapR : p.map (blockMomentum kR) =
      (p.map (blockMomentum k)).map (fun Kv mu => (TrivSqZeroExt.inl (Kv mu) : TrivSqZeroExt K K)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_inl k u
  have hneg : -blockMomentum kR p.flatten =
      fun mu => (TrivSqZeroExt.inl ((-blockMomentum k p.flatten) mu) : TrivSqZeroExt K K) := by
    rw [blockMomentum_inl k p.flatten]
    funext mu
    simp [TrivSqZeroExt.inl_neg]
  rw [hmapR,hneg,V0_inl,V2_inl]
  apply TrivSqZeroExt.ext <;>
    simp [actualVertex,dualValue,smul_eq_mul,op_smul_eq_mul]

theorem action_top_eq_amputated (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu)
    (v : ι → K) (hv : metricSquare g v≠0) (ii half third : K)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (hh : 2 ≤ h) (hcut : h<cutoff)
    (hpar : h%2=1) (k : ι → Fin h → K)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0) (s : Fin h) :
    actualEulerCoefficient (TrivSqZeroExt.inl half)
      (finiteCayleyAction (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr 1) cutoff)
      (fun mu j => TrivSqZeroExt.inl (ii*k mu j))
      (physicalField g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd) (s,s) (allDegree h) =
      actualAmputatedTreeSum g ii half third k (physicalInverse g k hodd) (pathWord id s h) := by
  have hx := physicalField_admitted g v hv ii half third hii hhalf cutoff k (fun _ => 0) hodd hh
  rw [action_top_eq_interaction _ (fun mu nu => congrArg TrivSqZeroExt.inl (hg mu nu))
      _ _ _ _ (inl_half half hhalf) cutoff (by omega) _ _ hx s,
    interaction_Euler_top_oddSplits _ _ _ _ _ cutoff (inl_half half hhalf) hcut hpar _ _ hx s,
    actualAmputatedTreeSum_eq_bgSource g ii half third k (physicalInverse g k hodd) h _ (by rw [pathWord_length]),
    ←dualSource_eq]
  unfold dualSource
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hflat := (mem_oddSplits_iff_forward hp).1
  rw [←hflat,physical_vertex]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro b hb
  obtain ⟨hs,_,_,_⟩ := mem_oddSplits.mp hp
  have hlen := length_add_two_le_of_mem_oddSplits hp hb
  rw [pathWord_length] at hlen
  have hpos : 0<b.length := List.length_pos_iff.mpr ((flatten_of_mem_splits hs).2 b hb)
  obtain ⟨i,hi⟩ := arc_block_of_mem_splits hs hb
  rw [hi]
  exact physical_endpoint_BG g v hv ii half third hii hhalf cutoff (by omega) k hodd i b.length hpos (by omega)

theorem amputated_root_soft_zero (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu)
    (v : ι → K) (hv : metricSquare g v≠0) (ii half third : K)
    (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) (hh : 2 ≤ h) (hcut : h<cutoff)
    (hpar : h%2=1) (k : ι → Fin h → K) (hleaf : ∀ i, metricSquare g (fun mu => k mu i)=0)
    (hcons : ∀ mu, ∑ i, k mu i=0)
    (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)≠0) (s : Fin h) :
    actualAmputatedTreeSum g ii half third k (physicalInverse g k hodd) (pathWord id s h)=0 := by
  rw [←action_top_eq_amputated g hg v hv ii half third hii hhalf cutoff hh hcut hpar k hodd s]
  exact physical_root_euler_zero g hg v hv ii half third hii hhalf cutoff hh hcut k hleaf hcons hodd (s,s)

end

end YMEYM.PureActionAmputatedAdler20261019

