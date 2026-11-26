import YMEYM.LowPointIntegralDictionary20261008
import YMEYM.FivePointGermBound20261005
import Mathlib.MeasureTheory.Function.Jacobian

/-! A genuine full two-dimensional substitution for the finite Hamilton seed
(2,4,1,3), with the original positive chamber measure and directed PT. -/
namespace YMEYM.ActualFivePointGeometry20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open MeasureTheory Set Complex
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.CartesianPartition20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianMeasure20261005
open YMEYM.FivePointFiniteParameters20261005

abbrev FivePair := CommonPair 2
def p01 : FivePair := ⟨(0,1),by decide⟩
def p02 : FivePair := ⟨(0,2),by decide⟩
def p03 : FivePair := ⟨(0,3),by decide⟩
def p12 : FivePair := ⟨(1,2),by decide⟩
def p13 : FivePair := ⟨(1,3),by decide⟩
def p23 : FivePair := ⟨(2,3),by decide⟩

def fiveNaturalTable (q : CommonParameter 2) : ℕ → ℕ → ℂ
  | 1,2 => q p01
  | 1,3 => q p02
  | 1,4 => q p03
  | 2,3 => q p12
  | 2,4 => q p13
  | 3,4 => q p23
  | _,_ => 0

def fiveHamilton : Equiv.Perm (CommonPoint 2) :=
  Equiv.ofBijective (fun i : Fin 4 => ![1,3,0,2] i) (by decide)

theorem fiveHamilton_word : List.ofFn fiveHamilton = [1,3,0,2] := rfl

theorem five_pairs_univ : (Finset.univ : Finset FivePair) = {p01,p02,p03,p12,p13,p23} := by
  ext ab
  rcases ab with ⟨⟨i,j⟩,hij⟩
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [p01,p02,p03,p12,p13,p23]

theorem inserted_two (u : Fin 2 → ℝ) : insertedPoints u = ![0,u 0,u 1,1] := by
  ext i
  fin_cases i
  · exact insertedPoints_zero u
  · exact insertedPoints_interior u 0
  · exact insertedPoints_interior u 1
  · exact insertedPoints_last u

theorem two_orderedDomain : orderedInteriorDomain 2 = {u | 0<u 0 ∧ u 0<u 1 ∧ u 1<1} := by
  ext u
  change StrictMono (insertedPoints u) ↔ _
  rw [inserted_two]
  constructor
  · intro h
    exact ⟨h (by decide : (0:Fin 4)<1),h (by decide : (1:Fin 4)<2),h (by decide : (2:Fin 4)<3)⟩
  · rintro ⟨h0,h01,h1⟩ i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals simp_all
    all_goals linarith

def uvMap (t : Fin 2 → ℝ) : Fin 2 → ℝ := ![t 0*t 1,t 1]
def uvCube : Set (Fin 2 → ℝ) := {t | t 0∈Ioo (0:ℝ) 1 ∧ t 1∈Ioo (0:ℝ) 1}

def uvDerivative (t : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin 2 => if i=0 then
    t 0 • ContinuousLinearMap.proj 1 + t 1 • ContinuousLinearMap.proj 0
    else ContinuousLinearMap.proj 1)

theorem uvMap_hasFDerivAt (t : Fin 2 → ℝ) : HasFDerivAt uvMap (uvDerivative t) t := by
  unfold uvDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! (hasFDerivAt_apply (𝕜 := ℝ) 0 t).mul (hasFDerivAt_apply (𝕜 := ℝ) 1 t) using 1
  · simpa [uvMap] using hasFDerivAt_apply (𝕜 := ℝ) 1 t

theorem uvDerivative_det (t : Fin 2 → ℝ) : (uvDerivative t).det = t 1 := by
  rw [←(uvMap_hasFDerivAt t).fderiv, fderiv_det_eq_matrix_det, (uvMap_hasFDerivAt t).fderiv]
  have hm : matrixOfCLM (uvDerivative t) = ![![t 1,t 0],![0,1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixOfCLM,uvDerivative]
  rw [hm,Matrix.det_fin_two]
  simp

theorem uvCube_measurable : MeasurableSet uvCube := by
  exact ((isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)).inter
    (((isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt (continuous_apply 1) continuous_const))) |>.measurableSet

theorem uvMap_injOn : InjOn uvMap uvCube := by
  intro t ht u hu h
  have h1 : t 1=u 1 := congrFun h 1
  have hm : t 0*t 1=u 0*t 1 := by simpa [uvMap,←h1] using congrFun h 0
  ext i
  fin_cases i
  · exact mul_right_cancel₀ ht.2.1.ne' hm
  · exact h1

theorem uvMap_image : uvMap '' uvCube = orderedInteriorDomain 2 := by
  rw [two_orderedDomain]
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨mul_pos ht.1.1 ht.2.1,mul_lt_of_lt_one_left ht.2.1 ht.1.2,ht.2.2⟩
  · rintro ⟨h0,h01,h1⟩
    have hy : 0<u 1 := lt_trans h0 h01
    refine ⟨![u 0/u 1,u 1],⟨⟨div_pos h0 hy,(div_lt_one hy).mpr h01⟩,hy,h1⟩,?_⟩
    ext i
    fin_cases i <;> simp [uvMap,hy.ne']

theorem uv_integral_substitution (f : (Fin 2 → ℝ) → ℂ) :
    (∫ u in orderedInteriorDomain 2, f u) = ∫ t in uvCube, (t 1:ℂ)*f (uvMap t) := by
  rw [←uvMap_image]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume uvCube_measurable
    (fun t _ => (uvMap_hasFDerivAt t).hasFDerivWithinAt) uvMap_injOn]
  apply setIntegral_congr_fun uvCube_measurable
  intro t ht
  dsimp only
  rw [uvDerivative_det, abs_of_pos ht.2.1,Complex.real_smul]

theorem uv_seed_PT (t : Fin 2 → ℝ) (ht : t∈uvCube) :
    (t 1:ℂ)*arrayOpenPT fiveHamilton (insertedPoints (uvMap t)) =
      (1-(t 0:ℂ)*(t 1:ℂ))⁻¹ := by
  have hv : (t 1:ℂ)≠0 := ofReal_ne_zero.mpr ht.2.1.ne'
  have hd : 1-(t 0:ℂ)*(t 1:ℂ)≠0 := by
    have h : t 0*t 1<1 := (mul_lt_of_lt_one_right ht.1.1 ht.2.2).trans ht.1.2
    exact_mod_cast (sub_pos.mpr h).ne'
  norm_num [arrayOpenPT,Fin.prod_univ_succ,fiveHamilton,inserted_two,uvMap]
  rw [←mul_assoc,mul_inv_cancel₀ hv,one_mul,
    show (t 0:ℂ)*(t 1:ℂ)-1 = -(1-(t 0:ℂ)*(t 1:ℂ)) by ring, inv_neg,neg_neg]

theorem uv_arrayKN (q : CommonParameter 2) (a : ℂ) (t : Fin 2 → ℝ) :
    arrayKN (a • q) (insertedPoints (uvMap t)) = chartKN (fiveNaturalTable q) a (t 0) (t 1) := by
  rw [arrayKN,five_pairs_univ]
  norm_num [p01,p02,p03,p12,p13,p23,inserted_two,uvMap,chartKN,fiveNaturalTable,
    Pi.smul_apply,smul_eq_mul]
  rw [show (t 1:ℂ)-(t 0:ℂ)*(t 1:ℂ)=(t 1:ℂ)*(1-(t 0:ℂ)) by ring]
  ring

theorem uv_seed_density (q : CommonParameter 2) (a : ℂ) (t : Fin 2 → ℝ) (ht : t∈uvCube) :
    (t 1:ℂ)*originalIntegrand (a • q) fiveHamilton (uvMap t) =
      density (fiveNaturalTable q) a (t 0) (t 1) := by
  rw [originalIntegrand,←mul_assoc,uv_seed_PT t ht,uv_arrayKN]
  have he := chartKN_PT_eq_density (fiveNaturalTable q) a (t 0) (t 1) ht.1 ht.2
  rw [YMEYM.FivePointFinite20261005.chart_PT_Jacobian _ _ ht.2.1.ne'] at he
  simpa [YMEYM.FivePointFinite20261005.kernel] using he

theorem actual_five_seed_substitution (q : CommonParameter 2) (a : ℂ) :
    actualPeriod (a • q) fiveHamilton =
      ∫ t in uvCube, density (fiveNaturalTable q) a (t 0) (t 1) := by
  rw [actualPeriod,uv_integral_substitution]
  exact setIntegral_congr_fun uvCube_measurable (fun t ht => uv_seed_density q a t ht)

end
end YMEYM.ActualFivePointGeometry20261008