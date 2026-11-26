import YMEYM.ActualFivePointSeed20261008
import YMEYM.WorldsheetFiveUniqueness20261005
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

/-! Exact original finite-pair table and five chart Mellin domain. The old
real Kinematics chart is the sole total-pair-zero real slice, with all six
finite pairs retained and no extra physical or Gram equation. -/
namespace YMEYM.FivePointTableDomain20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory Complex
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualFivePointGeometry20261008
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianPartition20261005
open YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveKinematics20261005
open YMEYM.WorldsheetBGU120261005

/-- Same literal q coupling on finite natural labels1,2,3,4. -/
def commonTable (q : Kinematics) : CommonParameter 2 :=
  fun ab => (upperFinite q (ab.val.1.val+1) (ab.val.2.val+1) : ℂ)

theorem commonTable_values (q : Kinematics) :
    (commonTable q p01,commonTable q p02,commonTable q p03,
     commonTable q p12,commonTable q p13,commonTable q p23) =
    ((q.s12:ℂ),(q.s13:ℂ),(s14 q:ℂ),(q.s23:ℂ),(q.s24:ℂ),(q.s34:ℂ)) := rfl

theorem commonTable_total_zero (q : Kinematics) : ∑ ab, commonTable q ab = 0 := by
  rw [five_pairs_univ]
  norm_num [commonTable,p01,p02,p03,p12,p13,p23,upperFinite,s14,s123]
  ring

theorem commonTable_im_zero (q : Kinematics) (ab : CommonPair 2) : (commonTable q ab).im=0 := rfl

theorem commonTable_source_pair (q : Kinematics) (ab : CommonPair 2) :
    commonTable q ab = sourceTable q (sourceLabel ab.val.1) (sourceLabel ab.val.2) := by
  rcases ab with ⟨⟨i,j⟩,hij⟩
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num [commonTable,sourceTable,sourceLabel,finitePair,upperFinite]

def realKinematics (s : CommonParameter 2) : Kinematics :=
  ![(s p01).re,(s p02).re,(s p12).re,(s p13).re,(s p23).re]

theorem realKinematics_commonTable (q : Kinematics) : realKinematics (commonTable q)=q := by
  ext i
  fin_cases i <;> rfl

theorem commonTable_realKinematics (s : CommonParameter 2)
    (him : ∀ ab, (s ab).im=0) (htotal : ∑ ab, s ab=0) : commonTable (realKinematics s)=s := by
  have hsum := congrArg Complex.re htotal
  rw [five_pairs_univ] at hsum
  norm_num at hsum
  funext ab
  rcases ab with ⟨⟨i,j⟩,hij⟩
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals apply Complex.ext
  all_goals try simp [commonTable,realKinematics,upperFinite,Kinematics.s12,Kinematics.s13,
    Kinematics.s23,Kinematics.s24,Kinematics.s34,p01,p02,p12,p13,p23,s14,s123]
  all_goals try exact (him _).symm
  all_goals norm_num [commonTable,realKinematics,upperFinite,Kinematics.s12,Kinematics.s13,
    Kinematics.s23,Kinematics.s24,Kinematics.s34,p01,p02,p03,p12,p13,p23,s14,s123] at *
  all_goals linarith

theorem commonTable_characterization (s : CommonParameter 2) :
    (∃ q : Kinematics, commonTable q=s) ↔ (∀ ab, (s ab).im=0) ∧ (∑ ab, s ab=0) := by
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨commonTable_im_zero q,commonTable_total_zero q⟩
  · rintro ⟨hi,ht⟩; exact ⟨realKinematics s,commonTable_realKinematics s hi ht⟩

def atlas0 : AtlasShape 2 := ⟨.node (.node (.node .leaf .leaf) .leaf) .leaf,
  (mem_shapeFamily_iff _ _).mpr rfl⟩
def atlas1 : AtlasShape 2 := ⟨.node (.node .leaf (.node .leaf .leaf)) .leaf,
  (mem_shapeFamily_iff _ _).mpr rfl⟩
def atlas2 : AtlasShape 2 := ⟨.node (.node .leaf .leaf) (.node .leaf .leaf),
  (mem_shapeFamily_iff _ _).mpr rfl⟩
def atlas3 : AtlasShape 2 := ⟨.node .leaf (.node (.node .leaf .leaf) .leaf),
  (mem_shapeFamily_iff _ _).mpr rfl⟩
def atlas4 : AtlasShape 2 := ⟨.node .leaf (.node .leaf (.node .leaf .leaf)),
  (mem_shapeFamily_iff _ _).mpr rfl⟩

theorem five_atlas_cases (S : AtlasShape 2) :
    S=atlas0 ∨ S=atlas1 ∨ S=atlas2 ∨ S=atlas3 ∨ S=atlas4 := by
  rcases S with ⟨S,hS⟩
  have he : shapeFamily 2={atlas0.val,atlas1.val,atlas2.val,atlas3.val,atlas4.val} := by decide
  rw [he] at hS
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS
  rcases hS with rfl|rfl|rfl|rfl|rfl
  all_goals simp [atlas0,atlas1,atlas2,atlas3,atlas4]

theorem atlas0_channels (s : CommonParameter 2) :
    commonChannelSum atlas0 s = ![s p01,s p01+s p02+s p12] := by
  funext v; fin_cases v
  all_goals rw [commonChannelSum,five_pairs_univ]
  all_goals norm_num [commonChannelPoints_mem_iff,atlas0,channelPath,coordinatePath,
    nonrootPaths,nodePaths,subtreeStart,YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount,subtreeShape,GapShape.size,
    p01,p02,p03,p12,p13,p23]
  all_goals ring

theorem atlas1_channels (s : CommonParameter 2) :
    commonChannelSum atlas1 s = ![s p01+s p02+s p12,s p12] := by
  funext v; fin_cases v
  all_goals rw [commonChannelSum,five_pairs_univ]
  all_goals norm_num [commonChannelPoints_mem_iff,atlas1,channelPath,coordinatePath,
    nonrootPaths,nodePaths,subtreeStart,YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount,subtreeShape,GapShape.size,
    p01,p02,p03,p12,p13,p23]
  all_goals ring

theorem atlas2_channels (s : CommonParameter 2) : commonChannelSum atlas2 s = ![s p01,s p23] := by
  funext v; fin_cases v
  all_goals rw [commonChannelSum,five_pairs_univ]
  all_goals norm_num [commonChannelPoints_mem_iff,atlas2,channelPath,coordinatePath,
    nonrootPaths,nodePaths,subtreeStart,YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount,subtreeShape,GapShape.size,
    p01,p02,p03,p12,p13,p23]

theorem atlas3_channels (s : CommonParameter 2) :
    commonChannelSum atlas3 s = ![s p12,s p12+s p13+s p23] := by
  funext v; fin_cases v
  all_goals rw [commonChannelSum,five_pairs_univ]
  all_goals norm_num [commonChannelPoints_mem_iff,atlas3,channelPath,coordinatePath,
    nonrootPaths,nodePaths,subtreeStart,YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount,subtreeShape,GapShape.size,
    p01,p02,p03,p12,p13,p23]
  all_goals ring

theorem atlas4_channels (s : CommonParameter 2) :
    commonChannelSum atlas4 s = ![s p12+s p13+s p23,s p23] := by
  funext v; fin_cases v
  all_goals rw [commonChannelSum,five_pairs_univ]
  all_goals norm_num [commonChannelPoints_mem_iff,atlas4,channelPath,coordinatePath,
    nonrootPaths,nodePaths,subtreeStart,YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount,subtreeShape,GapShape.size,
    p01,p02,p03,p12,p13,p23]
  all_goals ring

theorem five_convergenceCone_iff (s : CommonParameter 2) : s∈convergenceCone 2 ↔
    0<(s p01).re ∧ 0<(s p12).re ∧ 0<(s p23).re ∧
    0<(s p01+s p02+s p12).re ∧ 0<(s p12+s p13+s p23).re := by
  constructor
  · intro h
    have h0 := h atlas0 ⟨0,by decide⟩
    have h1 := h atlas1 ⟨1,by decide⟩
    have h2 := h atlas2 ⟨1,by decide⟩
    have h3 := h atlas0 ⟨1,by decide⟩
    have h4 := h atlas3 ⟨1,by decide⟩
    rw [atlas0_channels] at h0 h3
    rw [atlas1_channels] at h1
    rw [atlas2_channels] at h2
    rw [atlas3_channels] at h4
    exact ⟨h0,h1,h2,h3,h4⟩
  · rintro ⟨h01,h12,h23,h012,h123⟩ S v
    rcases five_atlas_cases S with rfl|rfl|rfl|rfl|rfl
    all_goals fin_cases v
    all_goals simp only [atlas0_channels,atlas1_channels,atlas2_channels,atlas3_channels,atlas4_channels]
    all_goals assumption

theorem commonTable_convergenceCone_iff (q : Kinematics) : commonTable q∈convergenceCone 2 ↔
    0<q.s12 ∧ 0<q.s23 ∧ 0<q.s34 ∧ 0<s123 q ∧ 0<q.s23+q.s24+q.s34 := by
  rw [five_convergenceCone_iff]
  simp [commonTable,upperFinite,p01,p02,p12,p13,p23,s123]

theorem openCone_actual (q : Kinematics) (hq : OpenCone q) : commonTable q∈convergenceCone 2 := by
  apply (commonTable_convergenceCone_iff q).mpr
  exact ⟨hq.1,hq.2.1,hq.2.2.2.1,hq.2.2.2.2,add_pos (add_pos hq.2.1 hq.2.2.1) hq.2.2.2.1⟩

theorem genericCone_actual (q : Kinematics) (hq : GenericCone q) : commonTable q∈convergenceCone 2 :=
  openCone_actual q hq.1

/-- The old family domain is genuinely open in its five independent real coordinates. -/
theorem openCone_isOpen : IsOpen {q : Kinematics | OpenCone q} := by
  have h12 : Continuous (fun q : Kinematics => q.s12) := continuous_apply 0
  have h13 : Continuous (fun q : Kinematics => q.s13) := continuous_apply 1
  have h23 : Continuous (fun q : Kinematics => q.s23) := continuous_apply 2
  have h24 : Continuous (fun q : Kinematics => q.s24) := continuous_apply 3
  have h34 : Continuous (fun q : Kinematics => q.s34) := continuous_apply 4
  exact (isOpen_lt continuous_const h12).inter ((isOpen_lt continuous_const h23).inter
    ((isOpen_lt continuous_const h24).inter ((isOpen_lt continuous_const h34).inter
    (isOpen_lt continuous_const ((h12.add h13).add h23)))))

theorem genericCone_isOpen : IsOpen {q : Kinematics | GenericCone q} := by
  have h13 : Continuous (fun q : Kinematics => q.s13) := continuous_apply 1
  have h23 : Continuous (fun q : Kinematics => q.s23) := continuous_apply 2
  have h34 : Continuous (fun q : Kinematics => q.s34) := continuous_apply 4
  exact openCone_isOpen.inter (((isOpen_ne : IsOpen {x : ℝ | x≠0}).preimage h13).inter
    ((isOpen_ne : IsOpen {x : ℝ | x≠0}).preimage ((h13.add h23).add h34)))

theorem genericCone_nonempty : ({q : Kinematics | GenericCone q}).Nonempty :=
  ⟨YMEYM.WorldsheetFiveConstant20261005.basePoint,
    positiveCone_generic _ YMEYM.WorldsheetFiveConstant20261005.basePoint_positive⟩

end
end YMEYM.FivePointTableDomain20261008
