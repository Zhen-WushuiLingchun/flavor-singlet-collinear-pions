import YMEYM.PureActionFullProduct20261019
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualJetTraceWords20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.CurrentPositionDictionary20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.HardAdlerSourceZero20261016
import YMEYM.JetFourierEvaluation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-action-adler-20261019/PureActionFullEuler20261019.lean`.
Original SHA-256 `357bd0e83cefd5aa075471d77b91ed1086ed0e13a060a43ba4306031ada0b8c3`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureActionFullEuler20261019

open MvPolynomial
open TwoClosedSecondJetNoether20261014 CyclicColorEvaluation20261014
open CyclicPositionDerivation20261014 PolynomialProperOrder20261014
open ProperEulerFourierModes20261014 CayleyFiniteEulerWard20261014
open ActualKineticEuler20261014 ProperEulerCurrentStep20261014
open CycleArcCombinatorics20261014 CyclicEulerUniqueness20261015
open CycleChargePolynomial20261014 ActionHardAdler20261016
open JetFourierEvaluation20261014 TraceWordPDeriv20261014 TraceOpenEuler20261014
open CayleyWordMatrix20261014 CayleyTraceWordAdapter20261014 CayleyEulerCharge20261014
open ActualCurrentTraceBridge20261014 ArcOddSplits20261015 ArcWordVertex20261015
open ActualArcProductCoefficient20261015 ActualArcEulerOddSplits20261015
open PureActionFullProduct20261019

noncomputable section

open scoped BigOperators Classical

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem pathDegree_full (i : Fin h) : pathDegree i h=allDegree h := by
  have he := push_path i h
  rw [CyclicCurrentTraceAssembly20261014.pathDegree_full,←push_top] at he
  simpa only [pull_push] using congrArg pullDegree he

theorem evaluated_jet_slot (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (s : Slot ι) :
    evaluateMatrix omega x (jetMatrix (R:=R) (c:=Fin h) s)=fourierMatrix omega x (slotIndex s) := by
  apply Matrix.ext
  intro a b
  cases s <;> simp only [evaluateMatrix,jetMatrix,fourierMatrix,Matrix.of_apply,
    phi,v,w,modeEvaluation,eval₂Hom_X',actual_mode_value_agrees,slotIndex]

theorem evaluated_jet_word (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (ss : List (Slot ι)) :
    evaluateMatrix omega x (jetProduct (R:=R) (c:=Fin h) ss)=
      (ss.map (fun s => fourierMatrix omega x (slotIndex s))).prod := by
  induction ss with
  | nil =>
    apply Matrix.ext
    intro a b
    simp [evaluateMatrix,jetProduct,Matrix.one_apply,modeEvaluation]
  | cons s ss ih => rw [jetProduct,evaluateMatrix_mul,evaluated_jet_slot,ih]; rfl

theorem mode_openWord_top (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (ss : List (Slot ι)) (i : Fin h) :
    (modeEvaluation omega x (openWordValue ss i i)).coeff (allDegree h)=
      ((cyclicCuts [] ss).map fun cut => slotFreq cut.1 (-blockMomentum omega (pathWord id i h)) *
        (((cut.2.map fun s => fourierMatrix omega x (slotIndex s)).prod) i i).coeff (allDegree h)).sum := by
  unfold openWordValue
  rw [matrix_list_sum_apply,List.map_map,map_list_sum,coeff_list_sum,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro cut _
  have hneg : (fun mu => -positionWeight (omega mu) (allDegree h)) =
      -blockMomentum omega (pathWord id i h) := by
    funext mu
    simp only [Pi.neg_apply,blockMomentum_arc,pathDegree_full]
  simp only [Function.comp_apply]
  rw [mode_root_coefficient,hneg]
  congr 1
  exact congrArg (fun M => (M i i).coeff (allDegree h)) (evaluated_jet_word omega x cut.2)

theorem interaction_word_min (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (t : R×List (Slot ι)) (ht : t ∈ interactionTraceWords g ii half third coupling cutoff) :
    3 ≤ t.2.length := by
  unfold interactionTraceWords at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨d,hd,ht⟩ := List.mem_flatMap.mp ht
    have hd3 := (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).2
    rw [kineticTraceWords_length g ii half d t ht]
    exact hd3
  · unfold scaleWords at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨d,hd,hu⟩ := List.mem_flatMap.mp hu
    have hd4 := (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).2
    change 3 ≤ u.2.length
    rw [l6TraceWords_length g ii third d u hu]
    omega

theorem interaction_Euler_top_expansion (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (half2 : 2*half=1) (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (i : Fin h) :
    actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff) omega x
      (i,i) (allDegree h)=
      ((interactionTraceWords g ii half third coupling cutoff).map fun t =>
        t.1*(modeEvaluation omega x (openWordValue t.2 i i)).coeff (allDegree h)).sum := by
  unfold actualEulerCoefficient
  rw [actual_Cayley_interaction_trace_words,actual_finite_trace_Euler half half2,
    map_list_sum,coeff_list_sum,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,map_mul]
  have hc : modeEvaluation omega x (C t.1 : Jet (R:=R) (A:=Fin h×Fin h) (ι:=ι)) =
      (C t.1 : MvPolynomial (Fin h) R) := by simp [modeEvaluation]
  rw [hc,MvPolynomial.coeff_C_mul]
  exact congrArg (fun M : Matrix (Fin h) (Fin h) (Jet (R:=R) (A:=Fin h×Fin h) (ι:=ι)) =>
    t.1*(modeEvaluation omega x (M i i)).coeff (allDegree h))
    (openEuler_cyclic_cuts (R:=R) (c:=Fin h) [] t.2)

theorem interaction_Euler_top_splits (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (half2 : 2*half=1) (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x) (i : Fin h) :
    actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff) omega x
      (i,i) (allDegree h)=
      ((splits (pathWord id i h)).map fun p =>
        listVertex (interactionTraceWords g ii half third coupling cutoff) (p.map (blockMomentum omega))
          (-blockMomentum omega (pathWord id i h))*(p.map (endpointCoefficient x)).prod).sum := by
  rw [interaction_Euler_top_expansion g ii half third coupling cutoff half2 omega x i]
  simp only [mode_openWord_top]
  have hprod (t : R×List (Slot ι)) (ht : t ∈ interactionTraceWords g ii half third coupling cutoff)
      (cut : Slot ι×List (Slot ι)) (hc : cut ∈ cyclicCuts [] t.2) :
      (((cut.2.map fun s => fourierMatrix omega x (slotIndex s)).prod) i i).coeff (allDegree h)=
        ((splits (pathWord id i h)).map (blockProduct (blockMomentum omega) (endpointCoefficient x) cut.2)).sum := by
    apply fourier_product_top_splits omega x hx
    have hm := interaction_word_min g ii half third coupling cutoff t ht
    have hl := cyclicCuts_length [] t.2 cut hc
    simp only [List.length_nil,add_zero] at hl
    omega
  have hword : ((interactionTraceWords g ii half third coupling cutoff).map fun t =>
      t.1*((cyclicCuts [] t.2).map fun cut => slotFreq cut.1 (-blockMomentum omega (pathWord id i h)) *
        (((cut.2.map fun s => fourierMatrix omega x (slotIndex s)).prod) i i).coeff (allDegree h)).sum).sum =
      ((interactionTraceWords g ii half third coupling cutoff).map fun t =>
      t.1*((cyclicCuts [] t.2).map fun cut =>
        ((splits (pathWord id i h)).map fun p => cutVertex cut.1 cut.2 (p.map (blockMomentum omega))
          (-blockMomentum omega (pathWord id i h))*(p.map (endpointCoefficient x)).prod).sum).sum).sum := by
    congr 1
    apply List.map_congr_left
    intro t ht
    congr 2
    apply List.map_congr_left
    intro cut hc
    rw [hprod t ht cut hc,←List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    exact root_blockProduct _ _ cut.1 cut.2 p _
  rw [hword]
  exact swap_word_split_sums _ _ (fun p => p.map (blockMomentum omega))
    (fun p => (p.map (endpointCoefficient x)).prod) _

theorem endpoint_even_zero (x : Fin h×Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x)
    (u : List (Fin h)) (hu : u.length%2=0) : endpointCoefficient x u=0 := by
  cases u with
  | nil => rfl
  | cons s w =>
    simp only [List.length_cons] at hu
    simp only [endpointCoefficient]
    exact hx.odd _ _ (by rw [pathDegree_degree]; exact Nat.even_iff.mpr hu)

theorem interaction_Euler_top_oddSplits (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (half2 : 2*half=1) (hcut : h<cutoff) (hh : h%2=1) (omega : ι → Fin h → R)
    (x : Fin h×Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x) (i : Fin h) :
    actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff) omega x
      (i,i) (allDegree h)=
      ((oddSplits (pathWord id i h)).map fun p =>
        (kineticVertex g ii half (p.map (blockMomentum omega)) (-blockMomentum omega (pathWord id i h))+
          coupling*l6Vertex g ii third (p.map (blockMomentum omega)) (-blockMomentum omega (pathWord id i h))) *
        (p.map (endpointCoefficient x)).prod).sum := by
  rw [interaction_Euler_top_splits g ii half third coupling cutoff half2 omega x hx i,sum_splits_eq_oddSplits]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨hs,_,h3,_⟩ := mem_oddSplits.mp hp
    have hlen := splits_length_le hs
    rw [pathWord_length] at hlen
    rw [listVertex_interaction_proper _ _ _ _ _ _ _ _ (by rw [List.length_map]; exact h3)
      (by rw [List.length_map]; omega)]
  · intro p hp hnot
    show listVertex _ _ _ * _=0
    by_cases hall : ∀ b ∈ p, b.length%2=1
    · have hpar := splits_parity hp hall
      rw [pathWord_length] at hpar
      have hne := ne_nil_of_mem_splits (pathWord_ne_nil id i (by have := NeZero.ne h; omega)) hp
      have h3 : ¬3 ≤ p.length := fun h3 => hnot (mem_oddSplits.mpr ⟨hp,by omega,h3,hall⟩)
      rcases p with _ | ⟨u,_ | ⟨v,q⟩⟩
      · exact absurd rfl hne
      · simp only [List.map_cons,List.map_nil]
        rw [listVertex_interaction_single,zero_mul]
      · exfalso
        simp only [List.length_cons] at hpar h3
        omega
    · obtain ⟨b,hb,hbo⟩ : ∃ b ∈ p, b.length%2≠1 := by
        by_contra hc
        apply hall
        intro b hb
        by_contra hne
        exact hc ⟨b,hb,hne⟩
      have hz := endpoint_even_zero x hx b (by omega)
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨b,hb,hz⟩),mul_zero]

theorem action_top_eq_interaction (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu)
    (ii half third coupling : R) (half2 : 2*half=1) (cutoff : ℕ) (hcut : 2 ≤ cutoff)
    (omega : ι → Fin h → R) (x : Fin h×Fin h → MvPolynomial (Fin h) R)
    (hx : AdmittedCyclicJet x) (i : Fin h) :
    actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) omega x (i,i) (allDegree h)=
      actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff) omega x (i,i) (allDegree h) := by
  have hd := actual_paired_Euler_coefficient_decomposition half half2 g hg Prod.swap transpose_involutive
    (finiteCayleyInteraction (c:=Fin h) g ii half third coupling cutoff) omega x (i,i) (allDegree h)
  rw [←actual_finite_Cayley_decomposition g ii half third coupling cutoff hcut] at hd
  change actualEulerCoefficient half (finiteCayleyAction g ii half third coupling cutoff) omega x (i,i) (allDegree h)=
    kineticChannel g omega (allDegree h)*(x (i,i)).coeff (allDegree h)+
      actualEulerCoefficient half (finiteCayleyInteraction g ii half third coupling cutoff) omega x (i,i) (allDegree h) at hd
  simpa only [hx.bounded (i,i) (allDegree h) (by rw [degree_allDegree]),mul_zero,zero_add] using hd

end

end YMEYM.PureActionFullEuler20261019

