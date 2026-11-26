import YMEYM.WorldsheetFiveConstant20261005
import YMEYM.WorldsheetPeanoIdentities20261005

/-! Same q on both actual sides. Coefficient existence and the q-independent
contact shape are explicit unproved inputs; their zero value is a conclusion. -/
namespace YMEYM.WorldsheetFiveUniqueness20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.DiskPeriodBG YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveBCJ20261005
open YMEYM.WorldsheetBGU120261005 YMEYM.WorldsheetPeanoIdentities20261005
open YMEYM.WorldsheetFiveKinematics20261005 YMEYM.WorldsheetFiveConstant20261005

theorem same_point_difference_BCJ (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (c : List (Fin 4) → Fin 3 → ℂ)
    (hc : ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c W 0) (c W 1) (c W 2))
    (zeta phase : ℂ) :
    ((positionalCuts M).map (fun p => rowWeight q first p*
      (c (afterWord first p) 2-phase*zeta*
        (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2))).sum=0 := by
  have hw := five_positiveChart_BCJ_coefficients q hq.1 first M hp c hc 2
  have hb := five_BG_correction_BCJ_phase q hq first M hp zeta phase
  simp only [mul_sub]
  rw [list_sum_difference]
  linear_combination hw-hb

theorem same_point_difference_U1 (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (c : List (Fin 4) → Fin 3 → ℂ)
    (hc : ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c W 0) (c W 1) (c W 2))
    (zeta phase : ℂ) :
    (c (beforeWord first M) 2-phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((beforeWord first M).map sourceLabel)).2)+
    ((positionalCuts M).map (fun p => c (afterWord first p) 2-phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=0 :=
  five_weight2_difference_U1 q hq.1 first M hp c hc (sourceTable q) zeta phase

/-- Conditional five-point equality on the shared generic chart. Neither
actual coefficient existence nor constant-contact shape is proved here. -/
theorem conditional_weight2_equality
    (c : Kinematics → List (Fin 4) → Fin 3 → ℂ) (zeta phase : ℂ)
    (hc : ∀ q : Kinematics, GenericCone q → ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c q W 0) (c q W 1) (c q W 2))
    (d : List (Fin 4) → ℂ)
    (hd : ∀ q : Kinematics, GenericCone q → ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      c q W 2-phase*zeta*(numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2=d W) :
    ∀ q : Kinematics, GenericCone q → ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      c q W 2=phase*zeta*(numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2 := by
  have hbD : ∀ q : Kinematics, PositiveCone q → ∀ first : Fin 3, ∀ M : List (Fin 3),
      (first::M).Perm [0,1,2] →
        ((positionalCuts M).map (fun p => rowWeight q first p*d (afterWord first p))).sum=0 := by
    intro q hq first M hp
    have hg := positiveCone_generic q hq
    have hw := same_point_difference_BCJ q hg first M hp (c q) (hc q hg) zeta phase
    have he : ((positionalCuts M).map (fun p => rowWeight q first p*
        (c q (afterWord first p) 2-phase*zeta*
          (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2))).sum=
        ((positionalCuts M).map (fun p => rowWeight q first p*d (afterWord first p))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hcut
      rw [hd q hg (afterWord first p) (afterWord_perm first M hp p hcut)]
    rw [he] at hw
    exact hw
  have huD : ∀ first : Fin 3, ∀ M : List (Fin 3), (first::M).Perm [0,1,2] →
      d (beforeWord first M)+((positionalCuts M).map (fun p => d (afterWord first p))).sum=0 := by
    intro first M hp
    have hg := positiveCone_generic basePoint basePoint_positive
    have hw := same_point_difference_U1 basePoint hg first M hp (c basePoint)
      (hc basePoint hg) zeta phase
    have he : ((positionalCuts M).map (fun p =>
        c basePoint (afterWord first p) 2-phase*zeta*
          (numer (sourceTable basePoint) [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=
        ((positionalCuts M).map (fun p => d (afterWord first p))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hcut
      exact hd basePoint hg (afterWord first p) (afterWord_perm first M hp p hcut)
    rw [hd basePoint hg (beforeWord first M) (beforeWord_perm first M hp),he] at hw
    exact hw
  have hz := constant_unique d hbD huD
  intro q hq W hW
  have he := hd q hq W hW
  rw [hz W hW] at he
  exact sub_eq_zero.mp he

end
end YMEYM.WorldsheetFiveUniqueness20261005
