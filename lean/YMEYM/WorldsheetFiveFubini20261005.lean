import YMEYM.WorldsheetFivePTBound20261005
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual five-point finite KN/open-chain periods, on a real positive cone.
The double integrals and their common domination are derived, not hypotheses. -/
namespace YMEYM.WorldsheetFiveFubini20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators Topology
open YMEYM.WorldsheetKNCollision20261005 YMEYM.WorldsheetBCJKN20261005
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetGaugeChain20261005
open YMEYM.WorldsheetFivePTBound20261005

abbrev Kinematics := Fin 5 → ℝ
def Kinematics.s12 (q : Kinematics) : ℝ := q 0
def Kinematics.s13 (q : Kinematics) : ℝ := q 1
def Kinematics.s23 (q : Kinematics) : ℝ := q 2
def Kinematics.s24 (q : Kinematics) : ℝ := q 3
def Kinematics.s34 (q : Kinematics) : ℝ := q 4

def s123 (q : Kinematics) : ℝ := q.s12+q.s13+q.s23
def s14 (q : Kinematics) : ℝ := -(s123 q+q.s24+q.s34)
def OpenCone (q : Kinematics) : Prop :=
  0<q.s12 ∧ 0<q.s23 ∧ 0<q.s24 ∧ 0<q.s34 ∧ 0<s123 q

theorem finite_pair_total_zero (q : Kinematics) :
    q.s12+q.s13+s14 q+q.s23+q.s24+q.s34=0 := by
  unfold s14 s123
  ring

def hardMark (y : ℝ) : Fin 3 → ℝ := fun i => if i=0 then 0 else if i=1 then y else 1
def incident (q : Kinematics) : Fin 3 → ℂ :=
  fun i => if i=0 then (q.s12:ℂ) else if i=1 then (q.s23:ℂ) else (q.s24:ℂ)
def hardPair (q : Kinematics) : Fin 3 → Fin 3 → ℂ :=
  fun i j => if i=j then 0 else if i=0 ∨ j=0 then
    (if i=1 ∨ j=1 then (q.s13:ℂ) else (s14 q:ℂ)) else (q.s34:ℂ)

/-- Unchanged complete literal product: soft leg 2 and hard legs (1,3,4). -/
def finiteKN (q : Kinematics) (a x y : ℝ) : ℂ :=
  actualKN (hardMark y) (hardPair q) (incident q) (a:ℂ) x

theorem finiteKN_literal (q : Kinematics) (a x y : ℝ) :
    finiteKN q a x y = literalLabelKN 1 (fun _ : Fin 1 => x) (hardMark y)
      (sourcePair (hardPair q) (incident q)) (a:ℂ) :=
  actualKN_eq_literalLabelKN _ _ _ _ _

theorem finiteKN_six_pairs (q : Kinematics) (a x y : ℝ) :
    finiteKN q a x y =
      distancePower x ((a:ℂ)*(q.s12:ℂ))*
      distancePower (x-y) ((a:ℂ)*(q.s23:ℂ))*
      distancePower (x-1) ((a:ℂ)*(q.s24:ℂ))*
      distancePower y ((a:ℂ)*(q.s13:ℂ))*
      distancePower (y-1) ((a:ℂ)*(q.s34:ℂ)) := by
  unfold finiteKN actualKN softKN externalKN
  rw [upperPairs_prod (Fin 3) (fun i j =>
    distancePower (hardMark y i-hardMark y j) ((a:ℂ)*hardPair q i j))]
  norm_num [Fin.prod_univ_succ,hardMark,hardPair,incident,distancePower,
    abs_sub_comm]
  ring

def density (q : Kinematics) (a : ℝ) (W : List (Fin 4)) (x y : ℝ) : ℂ :=
  finiteKN q a x y * openPT (W.map (fun i => (chart x y i:ℂ)))

/-- The positive chart Jacobian v is part of the actual transformed density. -/
def transformed (q : Kinematics) (a : ℝ) (W : List (Fin 4)) (u v : ℝ) : ℂ :=
  (v:ℂ)*density q a W (u*v) v

def trianglePeriod (q : Kinematics) (a : ℝ) (W : List (Fin 4)) : ℂ :=
  ∫ v in (0:ℝ)..1, ∫ x in (0:ℝ)..v, density q a W x v

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

theorem integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x, f x ∂unitMeasure) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo]

theorem integrable_unit_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : Integrable f unitMeasure ↔ IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0:ℝ) ≤ 1 by norm_num)).symm

theorem ae_square : ∀ᵐ p : ℝ × ℝ ∂unitMeasure.prod unitMeasure,
    p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

def betaWeight (b c x : ℝ) : ℝ := x^(b-1)*(1-x)^(c-1)
def betaBound (q : Kinematics) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  betaWeight (a*q.s12) (a*q.s23) p.1 * betaWeight (a*s123 q) (a*q.s34) p.2

theorem betaWeight_integrable (b c : ℝ) (hb : 0<b) (hc : 0<c) :
    Integrable (betaWeight b c) unitMeasure := by
  have hB : IntervalIntegrable (fun x : ℝ =>
      (x:ℂ)^((b:ℂ)-1)*((1-x:ℝ):ℂ)^((c:ℂ)-1)) volume 0 1 := by
    simpa only [ofReal_sub,ofReal_one] using
      betaIntegral_convergent (u := (b:ℂ)) (v := (c:ℂ))
        (by simpa using hb) (by simpa using hc)
  apply (integrable_unit_iff _).mpr
  apply hB.norm.congr_uIoo
  rw [uIoo_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  intro x hx
  have hx1 : 0<1-x := by linarith [hx.2]
  simp only [betaWeight,norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_pos hx1,sub_re,ofReal_re,one_re]

theorem betaBound_integrable (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a) :
    Integrable (betaBound q a) (unitMeasure.prod unitMeasure) :=
  (betaWeight_integrable _ _ (mul_pos ha hq.1) (mul_pos ha hq.2.1)).mul_prod
    (betaWeight_integrable _ _ (mul_pos ha hq.2.2.2.2) (mul_pos ha hq.2.2.2.1))

theorem finiteKN_uv_norm (q : Kinematics) (a u v : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖finiteKN q a (u*v) v‖ =
      u^(a*q.s12)*v^(a*s123 q)*(1-u)^(a*q.s23)*
        (1-v)^(a*q.s34)*(1-u*v)^(a*q.s24) := by
  have hU : 0<1-u := by linarith [hu.2]
  have hV : 0<1-v := by linarith [hv.2]
  have hUV : 0<u*v := mul_pos hu.1 hv.1
  have hUV1 : u*v<1 := (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2
  have hUVv : u*v<v := mul_lt_of_lt_one_left hv.1 hu.2
  rw [finiteKN_six_pairs]
  simp only [norm_mul,distancePower,abs_of_pos hUV,abs_of_pos hv.1,
    abs_of_neg (sub_neg.mpr hUVv),abs_of_neg (sub_neg.mpr hUV1),
    abs_of_neg (sub_neg.mpr hv.2),neg_sub]
  have hD : v-u*v=v*(1-u) := by ring
  rw [hD]
  simp only [norm_cpow_eq_rpow_re_of_pos hUV,
    norm_cpow_eq_rpow_re_of_pos (mul_pos hv.1 hU),
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hUV1),
    norm_cpow_eq_rpow_re_of_pos hv.1,norm_cpow_eq_rpow_re_of_pos hV,
    mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [Real.mul_rpow hu.1.le hv.1.le,Real.mul_rpow hv.1.le hU.le]
  unfold s123
  rw [mul_add,mul_add,Real.rpow_add hv.1,Real.rpow_add hv.1]
  ring

theorem transformed_bound (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) (u v : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖transformed q a W u v‖ ≤ betaBound q a (u,v) := by
  have hU : 0<1-u := by linarith [hu.2]
  have hV : 0<1-v := by linarith [hv.2]
  have hUV : 0<u*v := mul_pos hu.1 hv.1
  have hUVv : u*v<v := mul_lt_of_lt_one_left hv.1 hu.2
  have hUV1 : u*v<1 := lt_trans hUVv hv.2
  have hb := all_words_PT_bound W hW (u*v) v hUV hUVv hv.2
  have hf : (1-u*v)^(a*q.s24) ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr hUV1).le (by nlinarith [hUV]) (mul_pos ha hq.2.2.1).le
  have he : v*‖finiteKN q a (u*v) v‖*((u*v)*(v-u*v)*(1-v))⁻¹ =
      betaBound q a (u,v)*(1-u*v)^(a*q.s24) := by
    rw [finiteKN_uv_norm q a u v hu hv]
    unfold betaBound betaWeight
    rw [Real.rpow_sub_one hu.1.ne',Real.rpow_sub_one hU.ne',
      Real.rpow_sub_one hv.1.ne',Real.rpow_sub_one hV.ne']
    have hvu : v-u*v ≠ 0 := (sub_pos.mpr hUVv).ne'
    field_simp
  calc
    ‖transformed q a W u v‖ = v*‖finiteKN q a (u*v) v‖*
        ‖openPT (W.map (fun i => (chart (u*v) v i:ℂ)))‖ := by
      simp [transformed,density,Complex.norm_real,Real.norm_of_nonneg hv.1.le,mul_assoc]
    _ ≤ v*‖finiteKN q a (u*v) v‖*((u*v)*(v-u*v)*(1-v))⁻¹ :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hv.1.le (norm_nonneg _))
    _ = betaBound q a (u,v)*(1-u*v)^(a*q.s24) := he
    _ ≤ betaBound q a (u,v) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (by
        dsimp [betaBound,betaWeight]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg hU.le _)) (mul_nonneg (Real.rpow_nonneg hv.1.le _)
          (Real.rpow_nonneg hV.le _)))

theorem openDen_chart_continuous (W : List (Fin 4)) :
    Continuous (fun p : ℝ × ℝ => openDen (W.map (fun i => (chart p.1 p.2 i:ℂ)))) := by
  have hz (i : Fin 4) : Continuous (fun p : ℝ × ℝ => (chart p.1 p.2 i:ℂ)) := by
    fin_cases i <;> norm_num [chart] <;> fun_prop
  have ht (f : Fin 4) (M : List (Fin 4)) :
      Continuous (fun p : ℝ × ℝ => chainTail (chart p.1 p.2 f:ℂ)
        (M.map (fun i => (chart p.1 p.2 i:ℂ)))) := by
    induction M generalizing f with
    | nil => simpa only [List.map_nil,chainTail] using continuous_const (y := (1:ℂ))
    | cons b bs ih =>
      simpa only [List.map_cons,chainTail,Pi.mul_apply,Pi.sub_apply] using! ((hz f).sub (hz b)).mul (ih b)
  cases W with
  | nil => simpa only [List.map_nil,openDen] using continuous_const (y := (1:ℂ))
  | cons f M => simpa only [List.map_cons,openDen] using ht f M

theorem openDen_chart_ne_zero (W : List (Fin 4)) (hW : W.Perm [0,1,2,3])
    (x y : ℝ) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    openDen (W.map (fun i => (chart x y i:ℂ))) ≠ 0 := by
  have hb := all_words_den_lower W hW x y hx hxy hy
  have hp : 0<x*(y-x)*(1-y) := by positivity
  have hr : (openDen (W.map (chart x y)):ℝ) ≠ 0 := by
    intro h
    rw [h,abs_zero] at hb
    linarith
  have hm : W.map (fun i => (chart x y i:ℂ)) = (W.map (chart x y)).map Complex.ofReal := by
    simp only [List.map_map,Function.comp_def]
  rw [hm,openDen_ofReal]
  exact ofReal_ne_zero.mpr hr

theorem transformed_space_continuousAt (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (p : ℝ × ℝ)
    (hp : p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => transformed q a W p.1 p.2) p := by
  have hUV : 0<p.1*p.2 := mul_pos hp.1.1 hp.2.1
  have hUVv : p.1*p.2<p.2 := mul_lt_of_lt_one_left hp.2.1 hp.1.2
  have hUV1 : p.1*p.2<1 := lt_trans hUVv hp.2.2
  have hd (d : ℝ × ℝ → ℝ) (hd : Continuous d) (h0 : d p ≠ 0) (b : ℂ) :
      ContinuousAt (fun p => distancePower (d p) b) p :=
    continuousAt_distancePower d (fun _ => b) p hd.continuousAt continuousAt_const h0
  have hk : ContinuousAt (fun p : ℝ × ℝ => finiteKN q a (p.1*p.2) p.2) p := by
    simp_rw [finiteKN_six_pairs]
    exact ((((hd (fun p => p.1*p.2) (by fun_prop) hUV.ne' _).mul
      (hd (fun p => p.1*p.2-p.2) (by fun_prop) (sub_ne_zero.mpr hUVv.ne) _)).mul
      (hd (fun p => p.1*p.2-1) (by fun_prop) (sub_ne_zero.mpr hUV1.ne) _)).mul
      (hd Prod.snd continuous_snd hp.2.1.ne' _)).mul
      (hd (fun p => p.2-1) (by fun_prop) (sub_ne_zero.mpr hp.2.2.ne) _)
  have hcoord : Continuous (fun p : ℝ × ℝ => (p.1*p.2,p.2)) := by fun_prop
  have hpt : ContinuousAt (fun p : ℝ × ℝ =>
      openPT (W.map (fun i => (chart (p.1*p.2) p.2 i:ℂ)))) p :=
    ((openDen_chart_continuous W).comp hcoord).continuousAt.inv₀
      (openDen_chart_ne_zero W hW _ _ hUV hUVv hp.2.2)
  exact (show ContinuousAt (fun p : ℝ × ℝ => (p.2:ℂ)) p by fun_prop).mul (hk.mul hpt)

theorem transformed_measurable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => transformed q a W p.1 p.2)
      (unitMeasure.prod unitMeasure) := by
  rw [Measure.prod_restrict]
  apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  exact (transformed_space_continuousAt q a W hW p hp).continuousWithinAt

theorem all_words_transformed_integrable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    Integrable (fun p : ℝ × ℝ => transformed q a W p.1 p.2)
      (unitMeasure.prod unitMeasure) := by
  apply (betaBound_integrable q a hq ha).mono' (transformed_measurable q a W hW)
  exact ae_square.mono (fun p hp => transformed_bound q a W hW hq ha p.1 p.2 hp.1 hp.2)

theorem transformed_inner_integrable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) (v : ℝ)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => transformed q a W u v) volume 0 1 := by
  have hm : AEStronglyMeasurable (fun u => transformed q a W u v) unitMeasure := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro u hu
    have hc : ContinuousAt (fun t : ℝ => transformed q a W t v) u := by
      exact ContinuousAt.comp (f := fun t : ℝ => (t,v))
        (transformed_space_continuousAt q a W hW (u,v) ⟨hu,hv⟩) (by fun_prop)
    exact hc.continuousWithinAt
  apply (integrable_unit_iff _).mp
  apply ((betaWeight_integrable _ _ (mul_pos ha hq.1) (mul_pos ha hq.2.1)).mul_const
    (betaWeight (a*s123 q) (a*q.s34) v)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact transformed_bound q a W hW hq ha u v hu hv

theorem triangle_inner_integrable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) (v : ℝ)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun x => density q a W x v) volume 0 v := by
  have hvc : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.1.ne'
  have hi : IntervalIntegrable (fun u => density q a W (u*v) v) volume 0 1 := by
    apply ((transformed_inner_integrable q a W hW hq ha v hv).const_mul (v:ℂ)⁻¹).congr
    intro u _
    simp only [transformed,← mul_assoc,inv_mul_cancel₀ hvc,one_mul]
  simpa only [div_inv_eq_mul,zero_mul,one_mul,mul_assoc,inv_mul_cancel₀ hv.1.ne',mul_one] using
    hi.comp_mul_right (c := v⁻¹)

theorem triangle_inner_norm_substitution (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (v : ℝ) (hv : 0<v) :
    (∫ x in (0:ℝ)..v, ‖density q a W x v‖) =
      ∫ u in (0:ℝ)..1, ‖transformed q a W u v‖ := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun x => ‖density q a W x v‖)
    (a := (0:ℝ)) (b := 1) v
  calc
    _ = v*∫ u in (0:ℝ)..1, ‖density q a W (u*v) v‖ := by
      simpa only [zero_mul,one_mul,smul_eq_mul] using h.symm
    _ = ∫ u in (0:ℝ)..1, v*‖density q a W (u*v) v‖ :=
      (intervalIntegral.integral_const_mul v _).symm
    _ = _ := by
      congr 1
      funext u
      simp only [transformed,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le]

theorem triangle_norm_outer_integrable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    IntervalIntegrable (fun v => ∫ x in (0:ℝ)..v, ‖density q a W x v‖) volume 0 1 := by
  have hi := (all_words_transformed_integrable q a W hW hq ha).integral_norm_prod_right
  apply (integrable_unit_iff _).mp
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [integral_unit,← triangle_inner_norm_substitution q a W v hv.1]

/-- This is Mathlib's real affine measure substitution, including its Jacobian. -/
theorem triangle_inner_substitution (q : Kinematics) (a : ℝ) (W : List (Fin 4)) (v : ℝ) :
    (∫ x in (0:ℝ)..v, density q a W x v) =
      ∫ u in (0:ℝ)..1, transformed q a W u v := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun x => density q a W x v)
    (a := (0:ℝ)) (b := 1) v
  simpa only [zero_mul,one_mul,← intervalIntegral.integral_smul,
    Complex.real_smul,transformed] using h.symm

theorem triangle_outer_integrable (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    IntervalIntegrable (fun v => ∫ x in (0:ℝ)..v, density q a W x v) volume 0 1 := by
  have hi := (all_words_transformed_integrable q a W hW hq ha).integral_prod_right
  apply (integrable_unit_iff _).mp
  convert hi using 1
  funext v
  rw [integral_unit,← triangle_inner_substitution]

theorem trianglePeriod_eq_square (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    trianglePeriod q a W =
      ∫ p : ℝ × ℝ, transformed q a W p.1 p.2 ∂unitMeasure.prod unitMeasure := by
  rw [integral_prod_symm _ (all_words_transformed_integrable q a W hW hq ha),integral_unit]
  unfold trianglePeriod
  congr 1
  funext v
  rw [integral_unit,← triangle_inner_substitution]

theorem all_words_Fubini (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    trianglePeriod q a W = ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, transformed q a W u v := by
  rw [trianglePeriod_eq_square q a W hW hq ha,
    integral_prod _ (all_words_transformed_integrable q a W hW hq ha),integral_unit]
  congr 1
  funext u
  exact integral_unit _

end
end YMEYM.WorldsheetFiveFubini20261005
