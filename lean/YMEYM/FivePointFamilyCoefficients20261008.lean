import YMEYM.FivePointFamilyIntegral20261008

/-! The actual original-period right coefficients discharge the accepted
five-point coefficient-existence premise on the same real GenericCone and
inherit every BCJ/U1 row. No q-independent contact shape is assumed. -/
namespace YMEYM.FivePointFamilyCoefficients20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter Complex
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007 YMEYM.ActualPeriodRightCoefficients20261007
open YMEYM.ActualFivePointGeometry20261008 YMEYM.ActualFivePointSeed20261008
open YMEYM.FivePointTableDomain20261008 YMEYM.FivePointFamilyIntegral20261008
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFivePTBound20261005
open YMEYM.WorldsheetFiveBCJ20261005 YMEYM.WorldsheetBGU120261005
open YMEYM.WorldsheetFiveKinematics20261005 YMEYM.WorldsheetFiveUniqueness20261005
open YMEYM.WorldsheetPeanoIdentities20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.CornerDirectionalCoefficients20261005 YMEYM.DiskPeriodBG

def actualFiveCoefficient (s : CommonParameter 2) (Q : Equiv.Perm (CommonPoint 2)) : Fin 3 → ℂ :=
  ![actualC0 s Q,actualC1 s Q,actualC2 s Q]

def actualFamilyCoefficient (q : Kinematics) (W : List (Fin 4)) : Fin 3 → ℂ :=
  actualFiveCoefficient (commonTable q) (wordHamilton W)

theorem actualFamilyCoefficient_original (q : Kinematics) (Q : Equiv.Perm (CommonPoint 2)) :
    actualFamilyCoefficient q (actualWord Q)=actualFiveCoefficient (commonTable q) Q := by
  rw [actualFamilyCoefficient,wordHamilton_actualWord]

theorem actualFamilyCoefficient_right_limits (q : Kinematics) (hq : OpenCone q)
    (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    HasRightCoefficients2 (fun a => positiveChartPeriod q a W)
      (actualFamilyCoefficient q W 0) (actualFamilyCoefficient q W 1) (actualFamilyCoefficient q W 2) := by
  have hf := actualPeriod_hasRightCoefficients2 (commonTable q) (wordHamilton W) (openCone_actual q hq)
  have he : (fun a : ℝ => (a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton W))
      =ᶠ[𝓝[>] (0:ℝ)] (fun a => positiveChartPeriod q a W) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact actual_positiveChart_dictionary q a W hW hq ha
  change HasRightCoefficients2 (fun a => positiveChartPeriod q a W)
    (actualC0 (commonTable q) (wordHamilton W)) (actualC1 (commonTable q) (wordHamilton W))
    (actualC2 (commonTable q) (wordHamilton W))
  exact rightCoefficients_congr hf he


/-- Exactly the hc premise of the frozen conditional uniqueness theorem,
now supplied by the actual original-period coefficient package. -/
theorem actual_five_uniqueness_coefficient_input :
    ∀ q : Kinematics, GenericCone q → ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W)
        (actualFamilyCoefficient q W 0) (actualFamilyCoefficient q W 1) (actualFamilyCoefficient q W 2) := by
  intro q hq W hW
  exact actualFamilyCoefficient_right_limits q hq.1 W hW

theorem actual_family_BCJ (q : Kinematics) (hq : OpenCone q) (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) :
    ∀ w : Fin 3, ((positionalCuts M).map (fun p => rowWeight q first p*
      actualFamilyCoefficient q (afterWord first p) w)).sum=0 :=
  five_positiveChart_BCJ_coefficients q hq first M hp (actualFamilyCoefficient q)
    (actualFamilyCoefficient_right_limits q hq)

theorem actual_family_U1 (q : Kinematics) (hq : OpenCone q) (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) :
    ∀ w : Fin 3, actualFamilyCoefficient q (beforeWord first M) w+
      ((positionalCuts M).map (fun p => actualFamilyCoefficient q (afterWord first p) w)).sum=0 :=
  five_positiveChart_U1_coefficients q hq first M hp (actualFamilyCoefficient q)
    (actualFamilyCoefficient_right_limits q hq)

/-- Literal same-point difference BCJ, for any common scalar convention.
This does not assert that the difference is independent of q. -/
theorem actual_weight2_difference_BCJ (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) (zeta phase : ℂ) :
    ((positionalCuts M).map (fun p => rowWeight q first p*
      (actualFamilyCoefficient q (afterWord first p) 2-phase*zeta*
        (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2))).sum=0 :=
  same_point_difference_BCJ q hq first M hp (actualFamilyCoefficient q)
    (actual_five_uniqueness_coefficient_input q hq) zeta phase

theorem actual_weight2_difference_U1 (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) (zeta phase : ℂ) :
    (actualFamilyCoefficient q (beforeWord first M) 2-phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((beforeWord first M).map sourceLabel)).2)+
    ((positionalCuts M).map (fun p => actualFamilyCoefficient q (afterWord first p) 2-phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=0 :=
  same_point_difference_U1 q hq first M hp (actualFamilyCoefficient q)
    (actual_five_uniqueness_coefficient_input q hq) zeta phase

theorem wordHamilton_finite_seed : wordHamilton [1,3,0,2]=fiveHamilton := by
  have h := List.ofFn_injective ((wordHamilton_word [1,3,0,2] (by decide)).trans fiveHamilton_word.symm)
  exact Equiv.ext (congrFun h)

/-- Calibration at the proved finite seed: raw original ζ2 equals minus the
literal old correction numerator. This remains a single-word equality. -/
theorem actual_finite_seed_negative_phase (q : Kinematics) (hq : OpenCone q) :
    actualFamilyCoefficient q [1,3,0,2] 2 =
      -(riemannZeta 2)*(numer (sourceTable q) [1,2,3,4] [2,4,1,3]).2 := by
  have hc := (actual_five_finite_seed (commonTable q) (openCone_actual q hq)).2.2
  rw [actualFamilyCoefficient,wordHamilton_finite_seed]
  change actualC2 (commonTable q) fiveHamilton = _
  rw [hc,YMEYM.FivePointFiniteBG20261005.numer_2413]
  ring

end
end YMEYM.FivePointFamilyCoefficients20261008
