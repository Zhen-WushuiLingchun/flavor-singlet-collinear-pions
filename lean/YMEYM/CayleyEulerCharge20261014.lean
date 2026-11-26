import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyEulerCharge20261014.lean`.
Original SHA-256 `17416e086201e98e571326faabc6a57443cdb1a845697503dc2000e2aa881b7b`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyEulerCharge20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.CycleChargePolynomial20261014

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

local instance : DecidableEq (Fin h) := Classical.decEq _

local notation "Pos" => MvPolynomial (Fin h) R

local notation "J" => Jet (R := R) (A := Fin h×Fin h) (ι := ι)

local notation "JM" => Matrix (Fin h) (Fin h) J

local notation "CM" => Matrix (Fin h) (Fin h) Pos

def evaluateMatrix (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos) (M : JM) : CM :=
  Matrix.of fun a b => modeEvaluation omega x (M a b)

theorem evaluateMatrix_mul (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos) (M N : JM) :
    evaluateMatrix omega x (M*N)=evaluateMatrix omega x M*evaluateMatrix omega x N := by
  ext a b
  simp only [evaluateMatrix,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul]

theorem evaluateMatrix_one (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos) :
    evaluateMatrix omega x (1 : JM)=(1 : CM) := by
  ext a b
  simp [evaluateMatrix,Matrix.one_apply]

def FieldsCharged (x : (Fin h×Fin h) → Pos) : Prop := ∀ a b, Charged (endpoint a b) (x (a,b))

theorem evaluated_slot_charged (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos)
    (hx : FieldsCharged x) (s : Slot ι) : MatrixCharged (evaluateMatrix omega x (jetMatrix (R := R) (c := Fin h) s)) := by
  intro a b
  cases s <;>
    simp only [evaluateMatrix,jetMatrix,Matrix.of_apply,phi,v,w,modeEvaluation,eval₂Hom_X']
  all_goals exact charged_modeJetValue omega x _ _ _ (hx a b)

theorem evaluated_word_charged (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos)
    (hx : FieldsCharged x) (ss : List (Slot ι)) : MatrixCharged (evaluateMatrix omega x (jetProduct (R := R) (c := Fin h) ss)) := by
  induction ss with
  | nil =>
    change MatrixCharged (evaluateMatrix omega x (1 : JM))
    rw [evaluateMatrix_one (R := R) (h := h) omega x]
    exact matrix_charged_one
  | cons s ss ih =>
    rw [jetProduct,evaluateMatrix_mul]
    exact matrix_charged_mul (evaluated_slot_charged omega x hx s) ih

theorem evaluated_root_charged (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos)
    (M : JM) (hM : MatrixCharged (evaluateMatrix omega x M)) (s : Slot ι) :
    MatrixCharged (evaluateMatrix omega x (rootDerivative (R := R) (c := Fin h) s M)) := by
  intro a b
  cases s with
  | field => exact hM a b
  | first mu =>
    change Charged (endpoint a b) (modeEvaluation omega x (-total mu (M a b)))
    rw [map_neg,actual_mode_total]
    exact charged_neg (charged_positionDeriv _ (hM a b))
  | second mu nu =>
    change Charged (endpoint a b) (modeEvaluation omega x (total mu (total nu (M a b))))
    rw [actual_mode_total,actual_mode_total]
    exact charged_positionDeriv _ (charged_positionDeriv _ (hM a b))

theorem evaluated_cut_word_charged (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos)
    (hx : FieldsCharged x) (ss : List (Slot ι)) (a b : Fin h) :
    Charged (endpoint a b) (modeEvaluation omega x (openWordValue (R := R) (c := Fin h) ss a b)) := by
  have hl (cuts : List (Slot ι×List (Slot ι))) :
      Charged (endpoint a b) (modeEvaluation omega x
        (((cuts.map (fun cut => rootDerivative (R := R) (c := Fin h) cut.1 (jetProduct (R := R) (c := Fin h) cut.2))) : List JM).sum a b)) := by
    induction cuts with
    | nil => simpa using charged_zero (R := R) (endpoint a b)
    | cons cut cuts ih =>
      change Charged (endpoint a b) (modeEvaluation omega x
        ((rootDerivative (R := R) (c := Fin h) cut.1 (jetProduct (R := R) (c := Fin h) cut.2)) a b+
          (((cuts.map (fun c => rootDerivative (R := R) (c := Fin h) c.1 (jetProduct (R := R) (c := Fin h) c.2))) : List JM).sum a b)))
      rw [map_add]
      exact charged_add
        (evaluated_root_charged omega x _ (evaluated_word_charged omega x hx cut.2) cut.1 a b) ih
  exact hl (cyclicCuts [] ss)

theorem actual_finite_trace_Euler_charged (omega : ι → Fin h → R) (x : (Fin h×Fin h) → Pos)
    (hx : FieldsCharged x) (half : R) (hhalf : 2*half=1) (terms : Words R ι) (a b : Fin h) :
    Charged (endpoint b a) (modeEvaluation omega x (euler half (finiteTraceDensity terms) (a,b))) := by
  rw [actual_finite_trace_Euler half hhalf]
  rw [map_list_sum]
  rw [List.map_map]
  apply charged_list_sum
  intro f hf
  obtain ⟨term,_,rfl⟩ := List.mem_map.mp hf
  change Charged (endpoint b a) (modeEvaluation omega x ((C term.1 : J)*openEuler (R := R) (c := Fin h) (1 : JM) term.2 b a))
  rw [map_mul]
  have he : openEuler (R := R) (c := Fin h) (1 : JM) term.2=openWordValue (R := R) (c := Fin h) term.2 :=
    openEuler_cyclic_cuts [] term.2
  rw [he]
  have hc : modeEvaluation omega x (C term.1 : J)=(C term.1 : Pos) := by simp [modeEvaluation]
  rw [hc]
  exact charged_C_mul _ (evaluated_cut_word_charged omega x hx _ b a)

def interactionTraceWords (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) : Words R ι :=
  ((Finset.range (cutoff+1)).filter (fun d => 3≤d)).toList.flatMap (kineticTraceWords g ii half)++
    scaleWords coupling (((Finset.range (cutoff+1)).filter (fun d => 4≤d)).toList.flatMap (l6TraceWords g ii third))

theorem finiteTrace_finset_flatMap {β : Type*} (s : Finset β) (f : β → Words R ι) :
    finiteTraceDensity (c := Fin h) (s.toList.flatMap f)=∑ b∈s, finiteTraceDensity (f b) := by
  rw [finiteTrace_flatMap]
  exact Finset.sum_map_toList s _

theorem actual_Cayley_interaction_trace_words (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) :
    finiteCayleyInteraction (c := Fin h) g ii half third coupling cutoff=
      finiteTraceDensity (interactionTraceWords g ii half third coupling cutoff) := by
  simp only [interactionTraceWords,finiteTrace_append,finiteTrace_scale,finiteTrace_finset_flatMap]
  simp only [finiteCayleyInteraction,kineticTaylor,l6Taylor,actual_kinetic_trace_words,actual_l6_trace_words]

theorem actual_Cayley_Euler_transpose_charged (g : ι → ι → R) (ii half third coupling : R)
    (hhalf : 2*half=1) (cutoff : ℕ) (omega : ι → Fin h → R)
    (x : (Fin h×Fin h) → Pos) (hx : FieldsCharged x) (a b : Fin h) :
    Charged (endpoint a b)
      (modeEvaluation omega x (euler half (finiteCayleyInteraction g ii half third coupling cutoff) (b,a))) := by
  rw [actual_Cayley_interaction_trace_words]
  exact actual_finite_trace_Euler_charged omega x hx half hhalf _ b a

end

end YMEYM.CayleyEulerCharge20261014

