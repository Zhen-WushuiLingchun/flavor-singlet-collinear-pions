import YMEYM.BGFieldTransport20261008
import YMEYM.SubsetCliqueLinear20261008

/-! A literal polynomial entry dictionary and the explicit same-endpoint
total-zero transverse power-series path. Only the free anchor moves by X. -/
noncomputable section
namespace YMEYM.BGAffineTransverse20261008
set_option autoImplicit false
set_option maxHeartbeats 8000000
open scoped BigOperators
open MvPolynomial DiskPeriodBG BGFieldTransport20261008
open ActualPeriodTransport20261007 ActualSubtreeClusters20261008 ActualClusterDivisors20261008
open FinitePairQuotient20261008 FinitePairChannelDivisors20261008 SubsetCliqueLinear20261008
open BGCommonPairDictionary20261008 BGActualPolynomialNumerator20261008
open BGProperIntervalProduct20261008 ChiralSoftRegular BGRightCut140
open LinearDivisorCriterion255

/-- Exactly the old natural-label zero extension, including its i-1 convention. -/
def ambientEntry (m : ℕ) (i j : ℕ) : PairPolynomial m :=
  if hi : i-1 < m+2 then if hj : j-1 < m+2 then
    if h : (⟨i-1,hi⟩ : CommonPoint m) < ⟨j-1,hj⟩ then X ⟨(⟨i-1,hi⟩,⟨j-1,hj⟩),h⟩
    else if h : (⟨j-1,hj⟩ : CommonPoint m) < ⟨i-1,hi⟩ then X ⟨(⟨j-1,hj⟩,⟨i-1,hi⟩),h⟩ else 0
    else 0 else 0

theorem ambientEntry_eval (m : ℕ) (q : CommonParameter m) (i j : ℕ) :
    eval q (ambientEntry m i j) = bgTable q i j := by
  unfold ambientEntry bgTable positionTable commonCoupling
  split_ifs <;> simp

def freeEntry (m : ℕ) (i j : ℕ) : FreePolynomial m :=
  totalSubstitution m (ambientEntry m i j)

theorem freeEntry_eval (m : ℕ) (q : FreeParameter m) (i j : ℕ) :
    eval q (freeEntry m i j) = bgTable (totalZeroTableMap m q) i j := by
  rw [freeEntry,totalSubstitution_eval,ambientEntry_eval]

theorem freeEntry_symm (m : ℕ) (i j : ℕ) : freeEntry m i j = freeEntry m j i := by
  apply MvPolynomial.funext
  intro q
  rw [freeEntry_eval,freeEntry_eval,bgTable_symm]

def polynomialTable {m : ℕ} {K : Type*} [Field K] (f : FreePolynomial m →+* K) :
    ℕ → ℕ → K := fun i j => f (freeEntry m i j)

theorem polynomialTable_sp {m : ℕ} {K : Type*} [Field K]
    (f : FreePolynomial m →+* K) (i j : ℕ) :
    sp (polynomialTable f) i j = f (freeEntry m i j) := by
  unfold sp polynomialTable
  split
  · rfl
  · rw [freeEntry_symm]

def wordMass (m : ℕ) : List ℕ → FreePolynomial m
  | [] => 0
  | a::A => (A.map (fun b => freeEntry m a b)).sum + wordMass m A

theorem wordMass_eval {m : ℕ} {K : Type*} [Field K]
    (f : FreePolynomial m →+* K) (A : List ℕ) :
    f (wordMass m A) = sA (polynomialTable f) A := by
  induction A with
  | nil => simp [wordMass,sA]
  | cons a A ih => simp only [wordMass,sA,map_add,map_list_sum,List.map_map,
      Function.comp_def,polynomialTable_sp,ih]

def wordDenominator (m : ℕ) (A : List ℕ) : FreePolynomial m :=
  ∏ p ∈ pivs A.length, wordMass m (seg A p)

theorem wordDenominator_eval {m : ℕ} {K : Type*} [Field K]
    (f : FreePolynomial m →+* K) (A : List ℕ) :
    f (wordDenominator m A) = pden (sA (polynomialTable f)) A := by
  simp only [wordDenominator,pden,map_prod,wordMass_eval]

theorem wordDenominator_domain (m : ℕ) :
    wordDenominator m (domainWord m) = freeDenominator m := by
  apply MvPolynomial.funext
  intro q
  rw [wordDenominator_eval]
  have he : polynomialTable (eval q) = bgTable (totalZeroTableMap m q) := by
    funext i j; exact freeEntry_eval m q i j
  rw [he,proper_interval_product_commonDenominator,
    ← totalSubstitution_eval,totalSubstitution_commonDenominator]

theorem polynomialTable_denominator {m : ℕ} {K : Type*} [Field K]
    (f : FreePolynomial m →+* K) :
    pden (sA (polynomialTable f)) (domainWord m) = f (freeDenominator m) := by
  rw [← wordDenominator_eval,wordDenominator_domain]

theorem segment_wordMass_cluster (m : ℕ) (p : ℕ × ℕ) (hp : p ∈ pivs (m+2)) :
    wordMass m (seg (domainWord m) p) = freeClusterSigma (positionCluster m p hp) := by
  apply MvPolynomial.funext
  intro q
  rw [wordMass_eval]
  have he : polynomialTable (eval q) = bgTable (totalZeroTableMap m q) := by
    funext i j; exact freeEntry_eval m q i j
  rw [he,segment_mass_clusterSigma,
    ← totalSubstitution_eval,totalSubstitution_clusterSigma]

def transverseParameter {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (ab : FreePair m) : PowerSeries ℂ :=
  PowerSeries.C (q ab) + if ab=freeClusterAnchor I then PowerSeries.X else 0

def transverseEvaluation {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    FreePolynomial m →+* PowerSeries ℂ := eval₂Hom PowerSeries.C (transverseParameter I q)

def transverseLaurentEvaluation {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    FreePolynomial m →+* LaurentSeries ℂ := inclusion.comp (transverseEvaluation I q)

theorem transverseParameter_constant {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (ab : FreePair m) :
    PowerSeries.constantCoeff (transverseParameter I q ab) = q ab := by
  by_cases h : ab=freeClusterAnchor I <;> simp [transverseParameter,h]

theorem transverseEvaluation_constant {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (P : FreePolynomial m) :
    PowerSeries.constantCoeff (transverseEvaluation I q P) = eval q P := by
  have he : PowerSeries.constantCoeff.comp (transverseEvaluation I q) = eval q := by
    ext <;> simp [transverseEvaluation,transverseParameter_constant]
  exact DFunLike.congr_fun he P

theorem transverseEvaluation_linForm {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (c : FreePair m → ℂ) :
    transverseEvaluation I q (linForm c) = PowerSeries.C (eval q (linForm c)) +
      PowerSeries.C (c (freeClusterAnchor I)) * PowerSeries.X := by
  simp only [linForm,map_sum,map_mul,transverseEvaluation,eval₂Hom_C,eval₂Hom_X',
    transverseParameter,mul_add,Finset.sum_add_distrib]
  simp [mul_ite]

theorem transverseEvaluation_cut {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (hq : eval q (freeClusterSigma I)=0) :
    transverseEvaluation I q (freeClusterSigma I) = PowerSeries.X := by
  rw [freeClusterSigma,transverseEvaluation_linForm]
  rw [← freeClusterSigma,hq,freeClusterIndicator_anchor]
  simp

def otherSubsetRegular {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) : Prop :=
  ∀ T : Finset (CommonPoint m), 2 ≤ T.card → T ≠ Finset.univ → T ≠ clusterPoints I →
    eval q (freeSubsetSigma T) ≠ 0

theorem transverseEvaluation_other_subset_unit {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hr : otherSubsetRegular I q)
    (T : Finset (CommonPoint m)) (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ)
    (hTI : T ≠ clusterPoints I) : IsUnit (transverseEvaluation I q (freeSubsetSigma T)) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  rw [transverseEvaluation_constant]
  exact hr T hT2 hT hTI

theorem otherSubsetRegular_other_channel {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hr : otherSubsetRegular I q) (J : ProperCluster m) (hne : J ≠ I) :
    eval q (freeClusterSigma J) ≠ 0 := by
  have hpoints : clusterPoints J ≠ clusterPoints I := by
    intro he
    apply hne
    have hs : clusterSigma J = clusterSigma I := by
      rw [← subsetSigma_clusterPoints J,← subsetSigma_clusterPoints I,he]
    exact ((clusterSigma_proportional_iff J I 1).mp (by simpa using hs)).1
  have hh := hr (clusterPoints J) (clusterPoints_card_two_le J) (clusterPoints_ne_univ J) hpoints
  simpa only [freeSubsetSigma,subsetSigma_clusterPoints,totalSubstitution_clusterSigma] using hh

def transverseTable {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    ℕ → ℕ → PowerSeries ℂ := fun i j => transverseEvaluation I q (freeEntry m i j)

theorem transverseTable_endpoint {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    endpointTable (transverseTable I q) = bgTable (totalZeroTableMap m q) := by
  funext i j
  rw [endpointTable,transverseTable,transverseEvaluation_constant,freeEntry_eval]

theorem transverseTable_laurent {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    laurentTable (transverseTable I q) = polynomialTable (transverseLaurentEvaluation I q) := rfl

def transverseOriginalEntry {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (ab : CommonPair m) : PowerSeries ℂ :=
  transverseEvaluation I q (totalSubstitution m (X ab))

theorem transverseOriginalEntry_total_zero {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    ∑ ab : CommonPair m, transverseOriginalEntry I q ab = 0 := by
  have hz : totalSubstitution m (totalSigma m)=0 :=
    (totalSubstitution_eq_zero_iff _).mpr dvd_rfl
  have he := congrArg (transverseEvaluation I q) hz
  simpa only [totalSigma,linForm,C_1,one_mul,map_sum,map_zero,transverseOriginalEntry] using he

end YMEYM.BGAffineTransverse20261008
