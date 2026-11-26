import YMEYM.SubsetCliqueLinear20261008
import YMEYM.CutPositiveDomain20261008

/-! All other proper finite-subset clique masses can be simultaneously avoided
in every nonempty relative-open cut domain. No explicit positive witness is
assumed to avoid these additional masses; the finite polynomial product and
complex open identity theorem prove open dense regularity. -/
noncomputable section
namespace YMEYM.CutSubsetRegularity20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Set
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.ActualClusterDivisors20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.FinitePairChannelDivisors20261008 YMEYM.LinearDivisorCriterion255
open YMEYM.ChannelOpenRemainder20261008 YMEYM.CutPositiveDomain20261008
open YMEYM.SubsetCliqueLinear20261008

abbrev OtherProperSubset {m : ℕ} (I : ProperCluster m) :=
  {T : Finset (CommonPoint m) // 2 ≤ T.card ∧ T ≠ Finset.univ ∧ T ≠ clusterPoints I}

noncomputable instance otherProperSubsetFintype {m : ℕ} (I : ProperCluster m) :
    Fintype (OtherProperSubset I) := Fintype.ofFinite _

/-- A finite product over every proper subset, rather than interval channels. -/
def subsetRegularityProduct {m : ℕ} (I : ProperCluster m) : FreePolynomial m :=
  ∏ T : OtherProperSubset I, freeSubsetSigma T.val

theorem subsetRegularityProduct_not_dvd {m : ℕ} (I : ProperCluster m) :
    ¬ freeClusterSigma I ∣ subsetRegularityProduct I := by
  apply (freeClusterSigma_prime I).not_dvd_finsetProd
  intro T _
  exact freeClusterSigma_not_dvd_subset I T.val T.property.1 T.property.2.1 T.property.2.2

theorem subsetRegularityProduct_ne_zero {m : ℕ} (I : ProperCluster m) :
    subsetRegularityProduct I ≠ 0 := by
  intro hz
  exact subsetRegularityProduct_not_dvd I (by rw [hz]; exact dvd_zero _)

theorem subsetRegularityProduct_eval_iff {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    eval q (subsetRegularityProduct I) ≠ 0 ↔
      ∀ T : Finset (CommonPoint m), 2 ≤ T.card → T ≠ Finset.univ → T ≠ clusterPoints I →
        subsetPairMass T (totalZeroTableMap m q) ≠ 0 := by
  rw [subsetRegularityProduct,map_prod,Finset.prod_ne_zero_iff]
  constructor
  · intro h T hT2 hT hTI
    simpa only [freeSubsetSigma_eval] using h ⟨T,hT2,hT,hTI⟩ (Finset.mem_univ _)
  · intro h T _
    rw [freeSubsetSigma_eval]
    exact h T.val T.property.1 T.property.2.1 T.property.2.2

def subsetRegularCutDomain {m : ℕ} (I : ProperCluster m) : Set (CutParameter I) :=
  {q | eval q.val (subsetRegularityProduct I) ≠ 0}

theorem subsetRegularCutDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (subsetRegularCutDomain I) :=
  isOpen_ne_fun ((polynomial_evaluation_continuous _).comp continuous_subtype_val) continuous_const

/-- Nonempty relative openness, not an unproved generic or physical-domain
claim, is sufficient for the simultaneous avoidance of every other subset. -/
theorem cutOpen_inter_subset_regular_nonempty {m : ℕ} (I : ProperCluster m)
    (U : Set (CutParameter I)) (hU : IsOpen U) (hne : U.Nonempty) :
    (U ∩ subsetRegularCutDomain I).Nonempty := by
  by_contra hnot
  have hz : ∀ q ∈ U, eval q.val (subsetRegularityProduct I) = 0 := by
    intro q hq
    by_contra hn
    exact hnot ⟨q,hq,hn⟩
  apply subsetRegularityProduct_not_dvd I
  apply (freeClusterSigma_dvd_iff_remainder_zero I _).mpr
  exact remainder_zero_of_relative_open _ (freeClusterAnchor I)
    (by rw [freeClusterIndicator_anchor]; exact one_ne_zero) _ U hU hne hz

theorem subsetRegularCutDomain_dense {m : ℕ} (I : ProperCluster m) :
    Dense (subsetRegularCutDomain I) :=
  dense_iff_inter_open.mpr (cutOpen_inter_subset_regular_nonempty I)

theorem cutOpen_inter_subset_regular_open_nonempty {m : ℕ} (I : ProperCluster m)
    (U : Set (CutParameter I)) (hU : IsOpen U) (hne : U.Nonempty) :
    IsOpen (U ∩ subsetRegularCutDomain I) ∧ (U ∩ subsetRegularCutDomain I).Nonempty :=
  ⟨hU.inter (subsetRegularCutDomain_isOpen I),cutOpen_inter_subset_regular_nonempty I U hU hne⟩

/-- The existing nonempty relative-open positive interval-channel domain keeps
all its positivity while also avoiding every proper noninterval subset mass. -/
theorem positiveCut_inter_subset_regular_open_nonempty {m : ℕ} (I : ProperCluster m) :
    IsOpen (regularCompatiblePositiveDomain I ∩ subsetRegularCutDomain I) ∧
      (regularCompatiblePositiveDomain I ∩ subsetRegularCutDomain I).Nonempty :=
  cutOpen_inter_subset_regular_open_nonempty I _
    (regularCompatiblePositiveDomain_open_nonempty I).1
    (regularCompatiblePositiveDomain_open_nonempty I).2

def originalFreeParameter {m : ℕ} {I : ProperCluster m} (q : ActualCutParameter I) :
    FreeParameter m := fun ab => q.val ab.val

theorem originalFreeParameter_totalMap {m : ℕ} {I : ProperCluster m} (q : ActualCutParameter I) :
    totalZeroTableMap m (originalFreeParameter q) = q.val :=
  totalZeroTableMap_exhausts q.val q.property.1

theorem originalFreeParameter_cut {m : ℕ} {I : ProperCluster m} (q : ActualCutParameter I) :
    eval (originalFreeParameter q) (freeClusterSigma I) = 0 := by
  rw [←totalSubstitution_clusterSigma,totalSubstitution_eval,originalFreeParameter_totalMap]
  exact q.property.2

/-- The two simultaneous-cut spaces use their actual induced topologies.
Only the sole total-pair relation is eliminated. -/
def actualFreeCutHomeomorph {m : ℕ} (I : ProperCluster m) :
    CutParameter I ≃ₜ ActualCutParameter I where
  toFun q := ⟨totalZeroTableMap m q.val,totalZeroTableMap_sum _,by
    rw [←totalSubstitution_eval,totalSubstitution_clusterSigma]
    exact q.property⟩
  invFun q := ⟨originalFreeParameter q,originalFreeParameter_cut q⟩
  left_inv q := by
    apply Subtype.ext
    funext ab
    exact totalZeroTableMap_free _ ab
  right_inv q := Subtype.ext (originalFreeParameter_totalMap q)
  continuous_toFun := ((totalZeroTableMap m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi (fun ab =>
    (continuous_apply ab.val).comp continuous_subtype_val)).subtype_mk _

def originalSubsetRegularCutDomain {m : ℕ} (I : ProperCluster m) : Set (ActualCutParameter I) :=
  {q | ∀ T : Finset (CommonPoint m), 2 ≤ T.card → T ≠ Finset.univ → T ≠ clusterPoints I →
    subsetPairMass T q.val ≠ 0}

theorem actualFreeCutHomeomorph_regular_iff {m : ℕ} (I : ProperCluster m) (q : CutParameter I) :
    actualFreeCutHomeomorph I q ∈ originalSubsetRegularCutDomain I ↔
      q ∈ subsetRegularCutDomain I :=
  (subsetRegularityProduct_eval_iff I q.val).symm

theorem originalSubsetRegularCutDomain_isOpen {m : ℕ} (I : ProperCluster m) :
    IsOpen (originalSubsetRegularCutDomain I) := by
  rw [originalSubsetRegularCutDomain,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro T
  by_cases hT2 : 2 ≤ T.card
  · by_cases hT : T ≠ Finset.univ
    · by_cases hTI : T ≠ clusterPoints I
      · have hc : Continuous (fun q : ActualCutParameter I => subsetPairMass T q.val) := by
          simpa only [Function.comp_def,subsetSigma_eval] using
            (polynomial_evaluation_continuous (subsetSigma T)).comp
              (continuous_subtype_val : Continuous (fun q : ActualCutParameter I => q.val))
        have ho : IsOpen {q : ActualCutParameter I | subsetPairMass T q.val ≠ 0} :=
          isOpen_ne_fun hc continuous_const
        simpa [hT2,hT,hTI] using ho
      · simp [hTI]
    · simp [hT]
  · simp [hT2]

theorem originalCutOpen_inter_subset_regular_nonempty {m : ℕ} (I : ProperCluster m)
    (U : Set (ActualCutParameter I)) (hU : IsOpen U) (hne : U.Nonempty) :
    (U ∩ originalSubsetRegularCutDomain I).Nonempty := by
  let H := actualFreeCutHomeomorph I
  have ho : IsOpen (H ⁻¹' U) := hU.preimage H.continuous
  have hn : (H ⁻¹' U).Nonempty := by
    obtain ⟨q,hq⟩ := hne
    exact ⟨H.symm q,by simpa using hq⟩
  obtain ⟨q,hq,hreg⟩ := cutOpen_inter_subset_regular_nonempty I (H ⁻¹' U) ho hn
  exact ⟨H q,hq,(actualFreeCutHomeomorph_regular_iff I q).mpr hreg⟩

theorem originalSubsetRegularCutDomain_dense {m : ℕ} (I : ProperCluster m) :
    Dense (originalSubsetRegularCutDomain I) :=
  dense_iff_inter_open.mpr (originalCutOpen_inter_subset_regular_nonempty I)

theorem originalPositive_inter_subset_regular_open_nonempty {m : ℕ} (I : ProperCluster m) :
    IsOpen (originalRegularPositiveDomain I ∩ originalSubsetRegularCutDomain I) ∧
      (originalRegularPositiveDomain I ∩ originalSubsetRegularCutDomain I).Nonempty :=
  ⟨(originalRegularPositiveDomain_open_nonempty I).1.inter (originalSubsetRegularCutDomain_isOpen I),
    originalCutOpen_inter_subset_regular_nonempty I _ (originalRegularPositiveDomain_open_nonempty I).1
      (originalRegularPositiveDomain_open_nonempty I).2⟩

end YMEYM.CutSubsetRegularity20261008
end
