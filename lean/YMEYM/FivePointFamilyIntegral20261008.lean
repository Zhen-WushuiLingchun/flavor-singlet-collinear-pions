import YMEYM.FivePointTableDomain20261008

/-! All24 genuine finite Hamilton words and the full original chamber measure
match the accepted five-point positiveChartPeriod. No phase or equality is
installed as an assumption. The directed-edge signs agree literally. -/
namespace YMEYM.FivePointFamilyIntegral20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory Complex
open YMEYM.CartesianPartition20261005
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualFivePointGeometry20261008 YMEYM.FivePointTableDomain20261008
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFivePTBound20261005
open YMEYM.WorldsheetFiveBCJ20261005 YMEYM.WorldsheetBGU120261005
open YMEYM.WorldsheetFiveKinematics20261005
open YMEYM.WorldsheetGaugeChain20261005 YMEYM.CartesianOpenChainBridge20261005

/-- Finite labels0,1,2,3 in exactly the original Hamilton order. -/
def actualWord (Q : Equiv.Perm (CommonPoint 2)) : List (Fin 4) := List.ofFn Q

theorem actualWord_perm (Q : Equiv.Perm (CommonPoint 2)) : (actualWord Q).Perm [0,1,2,3] := by
  change (List.ofFn Q).Perm (List.ofFn (fun i : Fin 4 => i))
  simpa only [Function.comp_def] using Q.ofFn_comp_perm (fun i : Fin 4 => i)

theorem word_nodup (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) : W.Nodup :=
  hW.nodup_iff.mpr (by decide)

theorem word_length (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) : W.length=4 := hW.length_eq

theorem word_covers (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) (i : Fin 4) : i∈W := by
  apply hW.mem_iff.mpr
  fin_cases i <;> simp

def certifiedHamilton (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) : Equiv.Perm (CommonPoint 2) :=
  (finCongr (word_length W hW).symm).trans
    (List.Nodup.getEquivOfForallMemList W (word_nodup W hW) (word_covers W hW))

theorem certifiedHamilton_apply (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) (i : Fin 4) :
    certifiedHamilton W hW i=W.get (Fin.cast (word_length W hW).symm i) := rfl

theorem certifiedHamilton_word (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    List.ofFn (certifiedHamilton W hW)=W := by
  apply List.ext_getElem
  · simpa using (word_length W hW).symm
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn,certifiedHamilton_apply,List.get_eq_getElem,Fin.val_cast]

/-- Total extension outside genuine words is unused; every theorem below
explicitly supplies its permutation proof or starts from a genuine Q. -/
def wordHamilton (W : List (Fin 4)) : Equiv.Perm (CommonPoint 2) :=
  if hW : W.Perm [0,1,2,3] then certifiedHamilton W hW else Equiv.refl _

theorem wordHamilton_word (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    actualWord (wordHamilton W)=W := by
  simp only [actualWord,wordHamilton,dite_eq_left hW,certifiedHamilton_word]

theorem wordHamilton_actualWord (Q : Equiv.Perm (CommonPoint 2)) : wordHamilton (actualWord Q)=Q := by
  have h := List.ofFn_injective (wordHamilton_word (actualWord Q) (actualWord_perm Q))
  exact Equiv.ext (congrFun h)

theorem actualWord_injective : Function.Injective actualWord := by
  intro Q R h
  rw [←wordHamilton_actualWord Q,←wordHamilton_actualWord R,h]

theorem finiteWords_actualWord (Q : Equiv.Perm (CommonPoint 2)) : actualWord Q∈finiteWords :=
  (mem_finiteWords _).mpr (actualWord_perm Q)

theorem finiteWords_length : finiteWords.length=24 := by decide

theorem dictionaryWords_length : dictionaryWords.length=24 := by
  exact dictionaryWords_perm.length_eq.symm.trans finiteWords_length

theorem actual_row_dictionary (Q : Equiv.Perm (CommonPoint 2)) :
    ∃ first : Fin 3, ∃ M : List (Fin 3), (first::M).Perm [0,1,2] ∧
      (actualWord Q=beforeWord first M ∨ ∃ p∈YMEYM.WorldsheetBCJPT20261005.positionalCuts M,
        actualWord Q=afterWord first p) := full_dictionary_extract _ (actualWord_perm Q)

theorem actual_natural_labels (Q : Equiv.Perm (CommonPoint 2)) :
    ((actualWord Q).map sourceLabel).Perm [1,2,3,4] := source_word_perm _ (actualWord_perm Q)

theorem insertedPoints_chart (u : Fin 2 → ℝ) : insertedPoints u=chart (u 0) (u 1) := by
  rw [inserted_two]
  ext i
  fin_cases i <;> norm_num [chart]

/-- A reversal of every edge contributes exactly (-1)^3=-1 at n5. -/
theorem actual_directed_edge_phase (Q : Equiv.Perm (CommonPoint 2)) (z : CommonPoint 2 → ℝ) :
    arrayOpenPT Q z = - ∏ e : Fin 3, ((z (Q e.succ)-z (Q e.castSucc):ℝ):ℂ)⁻¹ := by
  unfold arrayOpenPT
  calc
    _ = ∏ e : Fin 3, -((z (Q e.succ)-z (Q e.castSucc):ℝ):ℂ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro e _
      rw [show ((z (Q e.castSucc)-z (Q e.succ):ℝ):ℂ) =
        -((z (Q e.succ)-z (Q e.castSucc):ℝ):ℂ) by push_cast;ring,inv_neg]
    _ = _ := by rw [Finset.prod_neg];norm_num

theorem actual_arrayOpenPT_word (Q : Equiv.Perm (CommonPoint 2)) (u : Fin 2 → ℝ) :
    arrayOpenPT Q (insertedPoints u) = openPT ((actualWord Q).map (fun i => (chart (u 0) (u 1) i:ℂ))) := by
  rw [actualWord,List.map_ofFn,openPT,openDen_ofFn,←Finset.prod_inv_distrib]
  simp only [arrayOpenPT,insertedPoints_chart,Complex.ofReal_sub,Function.comp_def]

theorem actual_arrayKN_kinematics (q : Kinematics) (a : ℝ) (u : Fin 2 → ℝ)
    (hu : u∈YMEYM.CartesianPartition20261005.orderedInteriorDomain 2) :
    arrayKN ((a:ℂ) • commonTable q) (insertedPoints u) = finiteKN q a (u 0) (u 1) := by
  rw [two_orderedDomain] at hu
  have hu1 : 0<u 1 := hu.1.trans hu.2.1
  rw [finiteKN_six_pairs,arrayKN,five_pairs_univ,inserted_two]
  norm_num [commonTable,upperFinite,p01,p02,p03,p12,p13,p23,Pi.smul_apply,smul_eq_mul,
    YMEYM.WorldsheetKNCollision20261005.distancePower,abs_of_pos hu.1,
    abs_of_pos hu1,abs_of_neg (sub_neg.mpr hu.2.1),abs_of_neg (sub_neg.mpr hu.2.2),
    abs_of_neg (sub_neg.mpr (hu.2.1.trans hu.2.2)),abs_sub_comm]
  ring

theorem actual_original_density (q : Kinematics) (a : ℝ) (Q : Equiv.Perm (CommonPoint 2))
    (u : Fin 2 → ℝ) (hu : u∈YMEYM.CartesianPartition20261005.orderedInteriorDomain 2) :
    originalIntegrand ((a:ℂ) • commonTable q) Q u = density q a (actualWord Q) (u 0) (u 1) := by
  rw [originalIntegrand,actual_arrayOpenPT_word,actual_arrayKN_kinematics q a u hu,density]
  exact mul_comm _ _

theorem actual_family_uv_density (q : Kinematics) (a : ℝ) (Q : Equiv.Perm (CommonPoint 2))
    (t : Fin 2 → ℝ) (ht : t∈uvCube) :
    (t 1:ℂ)*originalIntegrand ((a:ℂ) • commonTable q) Q (uvMap t) =
      transformed q a (actualWord Q) (t 0) (t 1) := by
  have hch : uvMap t∈orderedInteriorDomain 2 := by
    rw [←uvMap_image];exact ⟨t,ht,rfl⟩
  rw [actual_original_density q a Q (uvMap t) hch]
  rfl

theorem actual_family_uv_substitution (q : Kinematics) (a : ℝ) (Q : Equiv.Perm (CommonPoint 2)) :
    actualPeriod ((a:ℂ) • commonTable q) Q =
      ∫ t in uvCube, transformed q a (actualWord Q) (t 0) (t 1) := by
  rw [actualPeriod,uv_integral_substitution]
  exact setIntegral_congr_fun uvCube_measurable (fun t ht => actual_family_uv_density q a Q t ht)

theorem uvCube_integrableOn_iff (f : ℝ → ℝ → ℂ) :
    IntegrableOn (fun t : Fin 2 → ℝ => f (t 0) (t 1)) uvCube ↔
      Integrable (fun p : ℝ × ℝ => f p.1 p.2) (unitMeasure.prod unitMeasure) := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hp := (volume_preserving_finTwoArrow ℝ).restrict_preimage
    (s := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)) (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [Measure.prod_restrict]
  simpa [IntegrableOn,e,uvCube,Set.preimage,MeasureSpace.volume,Measure.prod.measureSpace,Function.comp_def]
    using hp.integrable_comp_emb e.measurableEmbedding (g := fun p : ℝ × ℝ => f p.1 p.2)

/-- All original Hamilton densities are integrable for every positive real alpha
on the accepted old domain, not only on a germ of small alpha. -/
theorem actual_family_original_integrable (q : Kinematics) (a : ℝ)
    (Q : Equiv.Perm (CommonPoint 2)) (hq : OpenCone q) (ha : 0<a) :
    IntegrableOn (originalIntegrand ((a:ℂ) • commonTable q) Q) (orderedInteriorDomain 2) := by
  have hi := (uvCube_integrableOn_iff (transformed q a (actualWord Q))).mpr
    (all_words_transformed_integrable q a _ (actualWord_perm Q) hq ha)
  rw [←uvMap_image]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume uvCube_measurable
    (fun t _ => (uvMap_hasFDerivAt t).hasFDerivWithinAt) uvMap_injOn
    (originalIntegrand ((a:ℂ) • commonTable q) Q)).mpr
  apply hi.congr
  filter_upwards [ae_restrict_mem uvCube_measurable] with t ht
  rw [uvDerivative_det,abs_of_pos ht.2.1,Complex.real_smul,actual_family_uv_density q a Q t ht]

theorem actual_family_triangle_dictionary (q : Kinematics) (a : ℝ)
    (Q : Equiv.Perm (CommonPoint 2)) (hq : OpenCone q) (ha : 0<a) :
    actualPeriod ((a:ℂ) • commonTable q) Q = trianglePeriod q a (actualWord Q) := by
  rw [actual_family_uv_substitution,YMEYM.ActualFivePointSeed20261008.uv_integral_product]
  exact (trianglePeriod_eq_square q a _ (actualWord_perm Q) hq ha).symm

theorem actual_word_triangle_dictionary (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    actualPeriod ((a:ℂ) • commonTable q) (wordHamilton W) = trianglePeriod q a W := by
  simpa only [wordHamilton_word W hW] using actual_family_triangle_dictionary q a (wordHamilton W) hq ha

/-- Raw family comparison phase is exactly +1: the three directed edges,
finite points, six KN pairs, alpha^2 and positive measure all agree. -/
theorem actual_positiveChart_dictionary (q : Kinematics) (a : ℝ) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) (hq : OpenCone q) (ha : 0<a) :
    (a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton W) = positiveChartPeriod q a W := by
  rw [actual_word_triangle_dictionary q a W hW hq ha]
  rfl

/-- Actual original-period BCJ, on every positive real alpha, before taking
any coefficient. All rows retain the same literal finite q table. -/
theorem actual_original_family_BCJ (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p => rowWeight q first p*
      ((a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton (afterWord first p))))).sum=0 := by
  have he : ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p => rowWeight q first p*
      ((a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton (afterWord first p))))).sum =
      ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p =>
        rowWeight q first p*positiveChartPeriod q a (afterWord first p))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hcut
    rw [actual_positiveChart_dictionary q a _ (afterWord_perm first M hp p hcut) hq ha]
  rw [he]
  exact five_positiveChart_BCJ q a hq ha first M hp

/-- Actual full insertion U1 includes its soft-first slot. -/
theorem actual_original_family_U1 (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    (a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton (beforeWord first M))+
      ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p =>
        (a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton (afterWord first p)))).sum=0 := by
  rw [actual_positiveChart_dictionary q a _ (beforeWord_perm first M hp) hq ha]
  have he : ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p =>
      (a:ℂ)^2*actualPeriod ((a:ℂ) • commonTable q) (wordHamilton (afterWord first p)))).sum =
      ((YMEYM.WorldsheetBCJPT20261005.positionalCuts M).map (fun p => positiveChartPeriod q a (afterWord first p))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hcut
    exact actual_positiveChart_dictionary q a _ (afterWord_perm first M hp p hcut) hq ha
  rw [he]
  exact five_positiveChart_U1 q a hq ha first M hp

end
end YMEYM.FivePointFamilyIntegral20261008
