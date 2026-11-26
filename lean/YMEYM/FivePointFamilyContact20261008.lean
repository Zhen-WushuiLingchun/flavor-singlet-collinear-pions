import YMEYM.ActualFivePointLowWeight20261008
import YMEYM.FivePointFamilyCoefficients20261008

/-! The old five-point `hd` contact premise is derived from the actual critical
homogeneous quotient, retaining only the explicit per-channel first-difference
remainder input. The literal finite table, all Hamilton orders and raw phase
are identified before using the accepted family BCJ/U1 uniqueness theorem. -/
noncomputable section
namespace YMEYM.FivePointFamilyContact20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.CartesianPartition20261005
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008
open YMEYM.FinitePairQuotient20261008 YMEYM.FinitePairChannelDivisors20261008
open YMEYM.FinitePairActualCoefficients20261008 YMEYM.ActualBGContactUniqueness20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGRawPhase20261008
open YMEYM.BGRecursiveLowerDictionary20261008 YMEYM.DiskPeriodBG
open YMEYM.ActualFivePointLowWeight20261008 YMEYM.FivePointTableDomain20261008
open YMEYM.FivePointFamilyIntegral20261008 YMEYM.FivePointFamilyCoefficients20261008
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveKinematics20261005
open YMEYM.WorldsheetBGU120261005 YMEYM.WorldsheetFiveUniqueness20261005

/-- This is the sole remaining local input at this intermediate stage. It is
a concrete finite remainder statement, not `hd` or coefficient equality. -/
def fiveWeightTwoChannelMatches : Prop :=
  ∀ (Q : Equiv.Perm (CommonPoint 2)) (I : ProperCluster 2),
    freeClusterRemainder I (actualBGDifference (2 : Fin 3) Q) = 0

theorem five_cluster_atlas_realization (I : ProperCluster 2) :
    ∃ (S : AtlasShape 2) (v : Fin (S.val.size-1)), I = atlasCluster S v := by
  rcases five_cluster_cases I with rfl | rfl | rfl | rfl | rfl
  · exact ⟨atlas0, ⟨0, by decide⟩, by decide⟩
  · exact ⟨atlas1, ⟨1, by decide⟩, by decide⟩
  · exact ⟨atlas2, ⟨1, by decide⟩, by decide⟩
  · exact ⟨atlas0, ⟨1, by decide⟩, by decide⟩
  · exact ⟨atlas3, ⟨1, by decide⟩, by decide⟩

theorem five_actual_cone_regular (s : CommonParameter 2) (hs : s ∈ convergenceCone 2) :
    eval s (commonDenominator 2) ≠ 0 := by
  rw [commonDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _ hz
  obtain ⟨S, v, rfl⟩ := five_cluster_atlas_realization I
  rw [atlasCluster_sigma_eval] at hz
  have hp := hs S v
  rw [hz, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem genericCone_commonDenominator_regular (q : Kinematics) (hq : GenericCone q) :
    eval (commonTable q) (commonDenominator 2) ≠ 0 :=
  five_actual_cone_regular _ (genericCone_actual q hq)

/-- The two BG tables agree on every finite label used by the true first
word. The old conserved leg 5 is unused by the root-amputated reference. -/
theorem bg_commonTable_source_agree (q : Kinematics) :
    YMEYM.BGRightCut140.AgreeOn (bgTable (commonTable q)) (sourceTable q) [1,2,3,4] := by
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl | rfl
  all_goals rcases hj with rfl | rfl | rfl | rfl
  all_goals norm_num [sp, bgTable, positionTable, commonCoupling, commonTable,
    sourceTable, finitePair, upperFinite]

theorem integrandWord_wordHamilton (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    integrandWord (wordHamilton W) = W.map sourceLabel := by
  calc
    _ = (actualWord (wordHamilton W)).map sourceLabel := by
      rw [actualWord, List.map_ofFn]
      rfl
    _ = W.map sourceLabel := congrArg (List.map sourceLabel) (wordHamilton_word W hW)

theorem raw_BG_family_dictionary (q : Kinematics) (W : List (Fin 4))
    (hW : W.Perm [0,1,2,3]) :
    rawBGCoefficient (commonTable q) (wordHamilton W) 2 =
      (-1 : ℂ) * riemannZeta 2 * (numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2 := by
  have hd : domainWord 2 = [1,2,3,4] := by decide
  change riemannZeta 2 * (rawPhase 2 *
    (numer (bgTable (commonTable q)) (domainWord 2) (integrandWord (wordHamilton W))).2) = _
  rw [hd, integrandWord_wordHamilton W hW]
  rw [numer_congr_on _ _ _ _ (bg_commonTable_source_agree q)]
  norm_num [rawPhase]

/-- A single parameter-independent contact value for every Hamilton word is
constructed from the degree-zero quotient; it is not an interface premise. -/
theorem actual_family_uniform_contact (hc : fiveWeightTwoChannelMatches) :
    ∃ d : List (Fin 4) → ℂ, ∀ q : Kinematics, GenericCone q →
      ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
        actualFamilyCoefficient q W 2 - (-1 : ℂ) * riemannZeta 2 *
          (numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2 = d W := by
  have hcontact := fun W : List (Fin 4) => actual_BG_contact_original_tables
    (2 : Fin 3) (wordHamilton W) rfl (hc (wordHamilton W))
  choose d hd using hcontact
  refine ⟨d, fun q hq W hW => ?_⟩
  have he := hd W (commonTable q) (commonTable_total_zero q)
    (genericCone_commonDenominator_regular q hq)
  rw [raw_BG_family_dictionary q W hW] at he
  exact he

/-- The literal finite 2413 anchor already has zero contact with the fixed
negative phase. It is derived from the accepted actual finite integral seed. -/
theorem actual_family_uniform_contact_with_finite_anchor (hc : fiveWeightTwoChannelMatches) :
    ∃ d : List (Fin 4) → ℂ,
      (∀ q : Kinematics, GenericCone q → ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
        actualFamilyCoefficient q W 2 - (-1 : ℂ) * riemannZeta 2 *
          (numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2 = d W) ∧
      d [1,3,0,2] = 0 := by
  obtain ⟨d, hd⟩ := actual_family_uniform_contact hc
  let q := YMEYM.WorldsheetFiveConstant20261005.basePoint
  have hq : GenericCone q := positiveCone_generic q
    YMEYM.WorldsheetFiveConstant20261005.basePoint_positive
  have hW : ([1,3,0,2] : List (Fin 4)).Perm [0,1,2,3] := by decide
  have he := hd q hq [1,3,0,2] hW
  have hw : ([1,3,0,2] : List (Fin 4)).map sourceLabel = [2,4,1,3] := by decide
  rw [hw, actual_finite_seed_negative_phase q hq.1] at he
  refine ⟨d, hd, ?_⟩
  rw [← he]
  ring

/-- Actual coefficient existence and `hd` are both derived. The accepted
family BCJ/U1 theorem then kills every one of the 24 constant contacts. -/
theorem actual_five_family_weight_two_BG (hc : fiveWeightTwoChannelMatches)
    (q : Kinematics) (hq : GenericCone q) (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    actualFamilyCoefficient q W 2 =
      (-1 : ℂ) * riemannZeta 2 * (numer (sourceTable q) [1,2,3,4] (W.map sourceLabel)).2 := by
  obtain ⟨d, hd, _anchor⟩ := actual_family_uniform_contact_with_finite_anchor hc
  exact conditional_weight2_equality actualFamilyCoefficient (riemannZeta 2) (-1)
    actual_five_uniqueness_coefficient_input d hd q hq W hW

theorem actual_five_family_regular_BG (hc : fiveWeightTwoChannelMatches)
    (q : Kinematics) (hq : GenericCone q) (Q : Equiv.Perm (CommonPoint 2)) :
    actualC2 (commonTable q) Q = rawBGCoefficient (commonTable q) Q 2 := by
  have he := actual_five_family_weight_two_BG hc q hq (actualWord Q) (actualWord_perm Q)
  rw [← raw_BG_family_dictionary q (actualWord Q) (actualWord_perm Q),
    actualFamilyCoefficient_original, wordHamilton_actualWord] at he
  exact he

end YMEYM.FivePointFamilyContact20261008
end
