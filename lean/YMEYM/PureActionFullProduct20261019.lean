import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualFourierArcCoefficients20261014
import YMEYM.ActualJetTraceWords20261014
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.ArcTraceAssembly20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.CurrentPositionDictionary20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CycleChargePolynomial20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.JetFourierEvaluation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.SquarefreeTraceCongruence20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-action-adler-20261019/PureActionFullProduct20261019.lean`.
Original SHA-256 `c4d6c6ef1a298204d5625dd681eddf277d3af725c515c77eb96a391376558083`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureActionFullProduct20261019

open MvPolynomial
open CyclicColorEvaluation20261014 PolynomialProperOrder20261014
open ProperEulerFourierModes20261014 CayleyCurrentCharge20261014
open CycleChargePolynomial20261014 CycleArcCombinatorics20261014
open CyclicEulerUniqueness20261015 JetFourierEvaluation20261014
open ActualCurrentTraceBridge20261014 ActualArcProductCoefficient20261015
open ArcOddSplits20261015 ArcWordVertex20261015 TraceWordPDeriv20261014
open CyclicCurrentTraceAssembly20261014 (SlotCoeff Choices ProperLen choiceTotal
  choiceWeight slotProduct currentProduct arcSlot MatrixCoeffBelow topDegree
  currentProduct_top_congr matrixCoeffBelow_of_proper arcSlot_zero_constant)

noncomputable section

open scoped BigOperators Classical

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

def fourierMatrix (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (I : ι →₀ ℕ) :=
  Matrix.of fun i j => multiFourier omega I (x (i,j))

def slotCoeff (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (I : ι →₀ ℕ) : SlotCoeff R h :=
  fun s ell => let i := (cycleEquiv h).symm s
    JetFourierEvaluation20261014.jetMultiplier omega I (pathDegree i ell) *
      (x (i,advance i ell)).coeff (pathDegree i ell)

theorem fourier_zero_constant (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x) (I : ι →₀ ℕ) :
    CyclicCurrentTraceAssembly20261014.ZeroConstant (cycleMatrix (fourierMatrix omega x I)) := by
  intro s t
  rw [cycleMatrix,Matrix.of_apply,cycleRename_pull_coefficient,pullDegree_zero]
  simp only [fourierMatrix,Matrix.of_apply,coefficient_multiFourier,hx.zero,mul_zero]

theorem fourier_proper_coefficients (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x) (I : ι →₀ ℕ) :
    CyclicCurrentTraceAssembly20261014.ProperSquarefreeCoefficients
      (cycleMatrix (fourierMatrix omega x I)) (arcSlot (slotCoeff omega x I)) := by
  intro s t d hle hz ht
  obtain ⟨hpos,hbound,hsq⟩ := proper_pull d hle hz ht
  rw [cycleMatrix,Matrix.of_apply,cycleRename_pull_coefficient]
  simp only [fourierMatrix,Matrix.of_apply,coefficient_multiFourier]
  rw [arcSlot_coefficient _ s t d (by simpa [degree_pull] using hpos) (by simpa [degree_pull] using hbound)]
  rw [← degree_pull]
  let i := (cycleEquiv h).symm s
  let j := (cycleEquiv h).symm t
  let n := degree (pullDegree d)
  change JetFourierEvaluation20261014.jetMultiplier omega I (pullDegree d) * (x (i,j)).coeff (pullDegree d) =
    if d=CyclicCurrentTraceAssembly20261014.pathDegree s n ∧ t=s+(n : ZMod h)
      then slotCoeff omega x I s n else 0
  by_cases ha : d=CyclicCurrentTraceAssembly20261014.pathDegree s n ∧ t=s+(n : ZMod h)
  · have hp : pullDegree d=pathDegree i n := by
      have he : d=pushDegree (pathDegree i n) := by
        simpa only [push_path,i,Equiv.apply_symm_apply] using ha.1
      simpa only [pull_push] using congrArg pullDegree he
    have hj : j=advance i n := by
      apply (cycleEquiv h).injective
      simpa only [i,j,Equiv.apply_symm_apply,cycle_advance] using ha.2
    rw [if_pos ha]
    change JetFourierEvaluation20261014.jetMultiplier omega I (pullDegree d) * (x (i,j)).coeff (pullDegree d) =
      JetFourierEvaluation20261014.jetMultiplier omega I (pathDegree i n) * (x (i,advance i n)).coeff (pathDegree i n)
    rw [hp,hj]
  · have hzero : (x (i,j)).coeff (pullDegree d)=0 := by
      by_contra hn
      have hc : incidence (pullDegree d)=endpoint i j := by
        by_contra hc
        exact hn (hx.charged i j (pullDegree d) hc)
      obtain ⟨_,hp,hj⟩ := squarefree_proper_charge_is_arc (pullDegree d) i j hpos hbound hsq hc
      change pullDegree d=pathDegree i n at hp
      change j=advance i n at hj
      apply ha
      constructor
      · calc
          d=pushDegree (pullDegree d) := (push_pull d).symm
          _=pushDegree (pathDegree i n) := congrArg pushDegree hp
          _=CyclicCurrentTraceAssembly20261014.pathDegree s n := by
            simpa only [i,Equiv.apply_symm_apply] using push_path i n
      · have he := congrArg (cycleEquiv h) hj
        simpa only [i,j,Equiv.apply_symm_apply,cycle_advance] using he
    rw [if_neg ha,hzero,mul_zero]

theorem slotCoeff_arc (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R)
    (s : Slot ι) (i : Fin h) {ell : ℕ} (hell : 0<ell) :
    slotCoeff omega x (slotIndex s) (cycleEquiv h i) ell =
      slotFreq s (blockMomentum omega (pathWord id i ell)) * endpointCoefficient x (pathWord id i ell) := by
  rw [endpointCoefficient_arc _ i hell,blockMomentum_arc]
  simp only [slotCoeff,Equiv.symm_apply_apply,jetMultiplier_slotIndex]

theorem choiceSum_splits_proper (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (ss : List (Slot ι)) :
    ∀ (i : Fin h) (m : ℕ), m<h →
    choiceSum (fun a : Fin ss.length => slotCoeff omega x (slotIndex (ss.get a))) (cycleEquiv h i) m =
      ((splits (pathWord id i m)).map (blockProduct (blockMomentum omega) (endpointCoefficient x) ss)).sum := by
  induction ss with
  | nil => intro i m _; rw [choiceSum_zero,splitSum_nil]
  | cons s ss ih =>
    intro i m hm
    rw [choiceSum_succ_range _ _ hm,splitSum_cons]
    apply Finset.sum_congr rfl
    intro ell hell
    have hl := Finset.mem_range.mp hell
    rw [← cycle_advance]
    congr 1
    · exact slotCoeff_arc omega x s i (by omega)
    · exact ih (advance i (ell+1)) (m-(ell+1)) (by omega)

theorem choiceSum_full_succ {b : ℕ} (c : Fin (b+1) → SlotCoeff R h) (s : ZMod h) :
    choiceSum c s h = ∑ ell ∈ Finset.range (h-1), c 0 s (ell+1) *
      choiceSum (fun a => c a.succ) (s+((ell+1 : ℕ) : ZMod h)) (h-(ell+1)) := by
  rw [choiceSum_succ]
  have he : ∀ n : ProperLen h, n.val.val ≤ h := fun n => by omega
  simp only [ite_eq_left (he _)]
  have key := sum_properLen (R := R) (h:=h) (h-1) (by have := NeZero.ne h; omega)
    (fun k => c 0 s k * choiceSum (fun a => c a.succ) (s+(k : ZMod h)) (h-k))
  have hle (n : ProperLen h) : n.val.val ≤ h-1 := by omega
  simpa only [hle,if_true] using key

theorem choiceSum_splits_full (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (ss : List (Slot ι)) (hss : 2 ≤ ss.length)
    (i : Fin h) :
    choiceSum (fun a : Fin ss.length => slotCoeff omega x (slotIndex (ss.get a))) (cycleEquiv h i) h =
      ((splits (pathWord id i h)).map (blockProduct (blockMomentum omega) (endpointCoefficient x) ss)).sum := by
  cases ss with
  | nil => simp at hss
  | cons s ss =>
    have hne : ss≠[] := by intro he; simp [he] at hss
    rw [choiceSum_full_succ,splitSum_cons]
    have hh : h=(h-1)+1 := by have := NeZero.ne h; omega
    have hr : Finset.range h=Finset.range ((h-1)+1) := congrArg Finset.range hh
    rw [hr,Finset.sum_range_succ]
    have hz : ((splits (pathWord id (advance i (h-1+1)) (h-(h-1+1)))).map
      (blockProduct (blockMomentum omega) (endpointCoefficient x) ss)).sum=0 := by
      simp only [show h-(h-1+1)=0 by omega,pathWord_zero,splits_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      cases ss with
      | nil => exact False.elim (hne rfl)
      | cons t ts => exact blockProduct_cons_nil _ _ t ts
    rw [hz,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro ell hell
    have hl := Finset.mem_range.mp hell
    rw [← cycle_advance]
    congr 1
    · exact slotCoeff_arc omega x s i (Nat.zero_lt_succ ell)
    · exact choiceSum_splits_proper omega x ss _ _ (by omega)

theorem fourier_product_top_choiceSum (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x)
    (ss : List (Slot ι)) (hss : 2 ≤ ss.length) (i : Fin h) :
    (((ss.map fun s => fourierMatrix omega x (slotIndex s)).prod) i i).coeff (allDegree h) =
      choiceSum (fun a : Fin ss.length => slotCoeff omega x (slotIndex (ss.get a))) (cycleEquiv h i) h := by
  set F := fun s => fourierMatrix omega x (slotIndex s)
  set c := fun a : Fin ss.length => slotCoeff omega x (slotIndex (ss.get a))
  have hlist : ss.map F=List.ofFn (fun a => F (ss.get a)) := by
    calc ss.map F=(List.ofFn ss.get).map F := by rw [List.ofFn_get]
         _=_ := by rw [List.map_ofFn]; rfl
  have hcyc : cycleMatrix ((List.ofFn fun a => F (ss.get a)).prod) =
      currentProduct (fun a => cycleMatrix (F (ss.get a))) := by
    rw [CyclicCurrentTraceAssembly20261014.currentProduct,cycleMatrix_list_product,List.map_ofFn]
    rfl
  have he : ∀ a : Fin ss.length, MatrixCoeffBelow (cycleMatrix (F (ss.get a))) (arcSlot (c a)) :=
    fun a => matrixCoeffBelow_of_proper (fourier_proper_coefficients omega x hx _)
      (fourier_zero_constant omega x hx _) (arcSlot_zero_constant _)
  have key : (((List.ofFn fun a => F (ss.get a)).prod) i i).coeff (allDegree h) =
      ((cycleMatrix ((List.ofFn fun a => F (ss.get a)).prod)) (cycleEquiv h i)
        (cycleEquiv h i)).coeff (pushDegree (allDegree h)) := by
    rw [cycleMatrix,Matrix.of_apply,Equiv.symm_apply_apply,cycleRename_coefficient]
  rw [hlist,key,hcyc,push_top,currentProduct_top_congr hss _ _ he
    (fun a => fourier_zero_constant omega x hx _) (fun a => arcSlot_zero_constant _) _ _]
  exact CyclicCurrentTraceAssembly20261014.slotProduct_top_diagonal c (cycleEquiv h i)

theorem fourier_product_top_splits (omega : ι → Fin h → R)
    (x : Fin h × Fin h → MvPolynomial (Fin h) R) (hx : AdmittedCyclicJet x)
    (ss : List (Slot ι)) (hss : 2 ≤ ss.length) (i : Fin h) :
    (((ss.map fun s => fourierMatrix omega x (slotIndex s)).prod) i i).coeff (allDegree h) =
      ((splits (pathWord id i h)).map (blockProduct (blockMomentum omega) (endpointCoefficient x) ss)).sum :=
  (fourier_product_top_choiceSum omega x hx ss hss i).trans (choiceSum_splits_full omega x ss hss i)

end

end YMEYM.PureActionFullProduct20261019

