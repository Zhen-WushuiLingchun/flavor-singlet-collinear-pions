import YMEYM.ActualPeriodRightCoefficients20261007
import YMEYM.FourPointOrderedSeeds20261005
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact literal finite-point, directed Hamilton, and Lebesgue dictionaries.
No quotient orientation or physical amplitude normalization is inferred. -/
namespace YMEYM.LowPointIntegralDictionary20261008
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open MeasureTheory Set Complex
open scoped BigOperators Topology
open YMEYM.CartesianPartition20261005 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualPeriodAssembly20261007 YMEYM.FourPointOrderedSeeds20261005
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005

def threeOrientation (Q : Equiv.Perm (CommonPoint 0)) : ℂ := if Q 0 = 0 then -1 else 1

theorem inserted_zero (u : Fin 0 → ℝ) : insertedPoints u = ![0,1] := by
  ext i
  fin_cases i
  · exact insertedPoints_zero u
  · exact insertedPoints_last u

theorem zero_orderedDomain : orderedInteriorDomain 0 = univ := by
  ext u
  simp only [orderedInteriorDomain, mem_ofPred_eq, mem_univ, iff_true]
  rw [inserted_zero]
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num

theorem zero_convergenceCone (q : CommonParameter 0) : q ∈ convergenceCone 0 := by
  intro S v
  have h := atlasDimension S
  exact (Fin.elim0 (Fin.cast h v))

theorem zero_arrayKN (q : CommonParameter 0) (u : Fin 0 → ℝ) :
    arrayKN q (insertedPoints u) = 1 := by
  apply Finset.prod_eq_one
  intro ab _
  rcases ab with ⟨⟨i,j⟩,hij⟩
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num
  simp [inserted_zero]

theorem zero_arrayOpenPT (Q : Equiv.Perm (CommonPoint 0)) (u : Fin 0 → ℝ) :
    arrayOpenPT Q (insertedPoints u) = threeOrientation Q := by
  have hne : Q 0 ≠ Q 1 := Q.injective.ne (by decide)
  generalize he0 : Q 0 = i at *
  generalize he1 : Q 1 = j at *
  fin_cases i <;> fin_cases j <;>
    simp_all [arrayOpenPT, inserted_zero, threeOrientation]

theorem actualPeriod_zero (q : CommonParameter 0) (Q : Equiv.Perm (CommonPoint 0)) :
    actualPeriod q Q = threeOrientation Q := by
  have hi : originalIntegrand q Q = fun _ => threeOrientation Q := by
    funext u
    simp only [originalIntegrand, zero_arrayKN, zero_arrayOpenPT, mul_one]
  rw [actualPeriod, zero_orderedDomain, Measure.restrict_univ, hi, integral_unique]
  simp [Measure.pi_empty_univ, measureReal_def, MeasureSpace.volume]

def pair01 : CommonPair 1 := ⟨(0,1),by decide⟩
def pair02 : CommonPair 1 := ⟨(0,2),by decide⟩
def pair12 : CommonPair 1 := ⟨(1,2),by decide⟩

theorem one_pairs_univ : (Finset.univ : Finset (CommonPair 1)) = {pair01,pair02,pair12} := by
  ext ab
  rcases ab with ⟨⟨i,j⟩,hij⟩
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num
  all_goals simp [pair01,pair02,pair12]

def fourWord (Q : Equiv.Perm (CommonPoint 1)) : List ℕ :=
  List.ofFn (fun i : Fin 3 => (Q i).val+1)

theorem fourWord_perm (Q : Equiv.Perm (CommonPoint 1)) : (fourWord Q).Perm [1,2,3] := by
  exact Q.ofFn_comp_perm (fun i => i.val+1)

theorem fourWord_cases (Q : Equiv.Perm (CommonPoint 1)) :
    fourWord Q = [1,2,3] ∨ fourWord Q = [1,3,2] ∨ fourWord Q = [2,1,3] ∨
      fourWord Q = [2,3,1] ∨ fourWord Q = [3,1,2] ∨ fourWord Q = [3,2,1] :=
  prefix_cases (fourWord Q) (fourWord_perm Q)

theorem inserted_one (u : Fin 1 → ℝ) : insertedPoints u = ![0,u 0,1] := by
  ext i
  fin_cases i
  · exact insertedPoints_zero u
  · exact insertedPoints_interior u 0
  · exact insertedPoints_last u

theorem one_orderedDomain : orderedInteriorDomain 1 = {u | u 0 ∈ Ioo (0:ℝ) 1} := by
  ext u
  change StrictMono (insertedPoints u) ↔ _
  rw [inserted_one]
  constructor
  · intro h
    exact ⟨h (by decide : (0:Fin 3)<1), h (by decide : (1:Fin 3)<2)⟩
  · rintro ⟨hu0,hu1⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem one_point_puncture (u : Fin 1 → ℝ) (i : Fin 3) :
    (insertedPoints u i : ℂ) = puncture (u 0) (i.val+1) := by
  fin_cases i <;> simp [inserted_one, puncture]

theorem one_arrayOpenPT (Q : Equiv.Perm (CommonPoint 1)) (u : Fin 1 → ℝ) :
    arrayOpenPT Q (insertedPoints u) = openChainPT (u 0) (fourWord Q) := by
  simp only [arrayOpenPT, Fin.prod_univ_succ, 
    ofReal_sub, one_point_puncture]
  change _ = 1 / ((puncture (u 0) ((Q 0).val+1)-puncture (u 0) ((Q 1).val+1))*
    (puncture (u 0) ((Q 1).val+1)-puncture (u 0) ((Q 2).val+1)))
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

theorem one_arrayKN (q : CommonParameter 1) (u : Fin 1 → ℝ) :
    arrayKN q (insertedPoints u) = (u 0:ℂ)^q pair01 * (1-(u 0:ℂ))^q pair12 := by
  rw [arrayKN, one_pairs_univ]
  norm_num [pair01,pair02,pair12,inserted_one]

theorem one_integrand_dictionary (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (a : ℂ) (u : Fin 1 → ℝ) :
    originalIntegrand (a • q) Q u = orderedIntegrand (fourWord Q) a (q pair01) (q pair12) (u 0) := by
  rw [originalIntegrand, one_arrayKN, one_arrayOpenPT]
  simp [orderedIntegrand, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem one_integral_coordinate (f : ℝ → ℂ) :
    (∫ u : Fin 1 → ℝ in orderedInteriorDomain 1, f (u 0)) = ∫ x in (0:ℝ)..1, f x := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp := (volume_preserving_funUnique (Fin 1) ℝ).restrict_preimage (s := Ioo (0:ℝ) 1) measurableSet_Ioo
  change MeasurePreserving e _ _ at hp
  rw [one_orderedDomain]
  change (∫ u, f (e u) ∂volume.restrict (e ⁻¹' Ioo (0:ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_Ioc_eq_integral_Ioo]
  simpa [e, MeasureSpace.volume, MeasureSpace.pi, (Subsingleton.elim (Unique.fintype : Fintype (Fin 1)) (Fin.fintype 1))] using hp.integral_comp' f

theorem actualPeriod_one_orderedDisk (q : CommonParameter 1)
    (Q : Equiv.Perm (CommonPoint 1)) (a : ℂ) :
    a * actualPeriod (a • q) Q = orderedDisk (fourWord Q) a (q pair01) (q pair12) := by
  simp only [actualPeriod, orderedDisk]
  congr 1
  simp_rw [one_integrand_dictionary]
  exact one_integral_coordinate _


/-! The two genuine four-point atlas charts have the two endpoint Mellin masses. -/
def leftAtlas : AtlasShape 1 :=
  ⟨.node (.node .leaf .leaf) .leaf, (mem_shapeFamily_iff _ _).mpr rfl⟩
def rightAtlas : AtlasShape 1 :=
  ⟨.node .leaf (.node .leaf .leaf), (mem_shapeFamily_iff _ _).mpr rfl⟩

theorem leftAtlas_channel (q : CommonParameter 1) : commonChannelSum leftAtlas q ⟨0,by decide⟩ = q pair01 := by
  rw [commonChannelSum, one_pairs_univ]
  norm_num [commonChannelPoints_mem_iff, leftAtlas, channelPath, coordinatePath,
    nonrootPaths, nodePaths, YMEYM.CartesianSubtreeIncidence20261005.subtreeStart,
    YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount, subtreeShape,
    GapShape.size, pair01,pair02,pair12]

theorem rightAtlas_channel (q : CommonParameter 1) : commonChannelSum rightAtlas q ⟨0,by decide⟩ = q pair12 := by
  rw [commonChannelSum, one_pairs_univ]
  norm_num [commonChannelPoints_mem_iff, rightAtlas, channelPath, coordinatePath,
    nonrootPaths, nodePaths, YMEYM.CartesianSubtreeIncidence20261005.subtreeStart,
    YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount, subtreeShape,
    GapShape.size, pair01,pair02,pair12]

theorem one_cone_endpoint_positive (q : CommonParameter 1) (hq : q ∈ convergenceCone 1) :
    0 < (q pair01).re ∧ 0 < (q pair12).re := by
  exact ⟨by simpa only [leftAtlas_channel] using hq leftAtlas ⟨0,by decide⟩,
    by simpa only [rightAtlas_channel] using hq rightAtlas ⟨0,by decide⟩⟩

theorem one_cone_bothConvergent (q : CommonParameter 1) (hq : q ∈ convergenceCone 1)
    (a : ℝ) (ha : 0 < a) : BothConvergent (a:ℂ) (q pair01) (q pair12) := by
  obtain ⟨h0,h1⟩ := one_cone_endpoint_positive q hq
  exact ⟨by simpa using mul_pos ha h0, by simpa using mul_pos ha h1⟩

def fourBeta (w : List ℕ) (a s t : ℂ) : ℂ :=
  if w=[1,2,3] ∨ w=[3,2,1] then betaIntegral (a*s) (a*t)
  else if w=[3,1,2] ∨ w=[2,1,3] then -betaIntegral (a*s) (1+a*t)
  else if w=[1,3,2] ∨ w=[2,3,1] then -betaIntegral (1+a*s) (a*t) else 0

theorem ordered_same_beta (a s t : ℂ) :
    orderedDisk [1,2,3] a s t=a*betaIntegral (a*s) (a*t) := by
  unfold orderedDisk betaIntegral
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1)
  intro x hx
  have hx0 : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.1.ne'
  have hx1 : 1-(x:ℂ)≠0 := by exact_mod_cast (sub_pos.mpr hx.2).ne'
  simp only [orderedIntegrand,pt_same,cpow_sub _ _ hx0,cpow_sub _ _ hx1,cpow_one,one_div,mul_inv_rev]
  ring

theorem ordered_s_beta (a s t : ℂ) :
    orderedDisk [3,1,2] a s t=a*(-betaIntegral (a*s) (1+a*t)) := by
  rw [ordered_s_eq_previous, YMEYM.FourPointBeta20261005.orientedDisk,
    YMEYM.FourPointBeta20261005.disk_integral_eq_beta]
  ring

theorem ordered_t_beta (a s t : ℂ) :
    orderedDisk [1,3,2] a s t=a*(-betaIntegral (1+a*s) (a*t)) := by
  rw [ordered_t_eq_previous, YMEYM.FourPointBeta20261005.orientedDisk,
    YMEYM.FourPointBeta20261005.disk_integral_eq_beta,betaIntegral_symm]
  ring

theorem ordered_all_beta (w : List ℕ) (hw : w.Perm [1,2,3]) (a s t : ℂ) :
    orderedDisk w a s t=a*fourBeta w a s t := by
  rcases prefix_cases w hw with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [fourBeta] using ordered_same_beta a s t
  · simpa [fourBeta] using ordered_t_beta a s t
  · rw [orderedDisk_reverse]
    simpa [fourBeta] using ordered_s_beta a s t
  · rw [orderedDisk_reverse]
    simpa [fourBeta] using ordered_t_beta a s t
  · simpa [fourBeta] using ordered_s_beta a s t
  · rw [orderedDisk_reverse]
    simpa [fourBeta] using ordered_same_beta a s t

theorem actual_four_beta_dictionary (q : CommonParameter 1) (Q : Equiv.Perm (CommonPoint 1)) (a : ℂ) :
    a*actualPeriod (a • q) Q = a*fourBeta (fourWord Q) a (q pair01) (q pair12) := by
  rw [actualPeriod_one_orderedDisk]
  exact ordered_all_beta _ (fourWord_perm Q) a (q pair01) (q pair12)

/-- Explicit total-zero four-point coordinates; no fixed-D Gram condition. -/
def fourTable (s t : ℂ) : CommonParameter 1 :=
  fun ab => if ab=pair01 then s else if ab=pair12 then t else -(s+t)

theorem fourTable_pair01 (s t : ℂ) : fourTable s t pair01=s := by simp [fourTable]
theorem fourTable_pair12 (s t : ℂ) : fourTable s t pair12=t := by simp [fourTable,pair01,pair12]
theorem fourTable_pair02 (s t : ℂ) : fourTable s t pair02=-(s+t) := by simp [fourTable,pair01,pair02,pair12]

theorem fourTable_total_zero (s t : ℂ) : ∑ ab : CommonPair 1, fourTable s t ab=0 := by
  rw [one_pairs_univ]
  norm_num [fourTable,pair01,pair02,pair12]

theorem one_atlas_cases (S : AtlasShape 1) : S=leftAtlas ∨ S=rightAtlas := by
  rcases S with ⟨S,hS⟩
  have hc : S=.node (.node .leaf .leaf) .leaf ∨ S=.node .leaf (.node .leaf .leaf) := by
    simpa [shapeFamily,shapesOfGapCount,candidateShapes,GapShape.size,or_comm] using hS
  rcases hc with rfl|rfl
  · left; rfl
  · right; rfl

theorem one_convergenceCone_iff (q : CommonParameter 1) :
    q∈convergenceCone 1 ↔ 0<(q pair01).re ∧ 0<(q pair12).re := by
  constructor
  · exact one_cone_endpoint_positive q
  · rintro ⟨h0,h1⟩ S v
    rcases one_atlas_cases S with rfl|rfl
    · have hv : v=⟨0,by decide⟩ := by
        apply Fin.ext
        change v.val=0
        have hi:=v.isLt
        change v.val<1 at hi
        omega
      subst v
      simpa only [leftAtlas_channel] using h0
    · have hv : v=⟨0,by decide⟩ := by
        apply Fin.ext
        change v.val=0
        have hi:=v.isLt
        change v.val<1 at hi
        omega
      subst v
      simpa only [rightAtlas_channel] using h1

theorem fourTable_convergenceCone_iff (s t : ℂ) :
    fourTable s t∈convergenceCone 1 ↔ 0<s.re ∧ 0<t.re := by
  rw [one_convergenceCone_iff,fourTable_pair01,fourTable_pair12]
end
end YMEYM.LowPointIntegralDictionary20261008