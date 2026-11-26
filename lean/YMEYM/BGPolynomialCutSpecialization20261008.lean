import YMEYM.BGJointPolynomialEvaluation20261008
import YMEYM.ActualBGChannelComparison20261008
import YMEYM.SubsetWordRegularity20261008

/-! Same-endpoint affine transverse path, all-proper-subset regularity, and
the literal polynomial channel fraction of the genuine cut-scaled BG pair.
The SpecPair adapter consumes an independently proved recursive specialization;
the channel fraction identification is derived here, not assumed. -/
noncomputable section
namespace YMEYM.BGPolynomialCutSpecialization20261008
set_option autoImplicit false
set_option maxHeartbeats 8000000
open scoped BigOperators
open MvPolynomial DiskPeriodBG ChiralSoftRegular CayleySoftRegular BGRightCut140
open ActualPeriodTransport20261007 ActualSubtreeClusters20261008 ActualClusterDivisors20261008
open FinitePairQuotient20261008 FinitePairChannelDivisors20261008 SubsetCliqueLinear20261008
open BGCommonPairDictionary20261008 BGFiniteWordMass20261008 BGActualReference20261008
open BGRawPhase20261008
open BGCommonDenominator20261008 ChannelOpenRemainder20261008 ActualBGChannelComparison20261008
open BGFieldTransport20261008 BGAffineTransverse20261008 BGJointPolynomialEvaluation20261008
open SubsetWordRegularity20261008 CutSubsetRegularity20261008 CutPositiveDomain20261008

theorem transverseOriginalEntry_free {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (ab : FreePair m) :
    transverseOriginalEntry I q ab.val = transverseParameter I q ab := by
  rw [transverseOriginalEntry,totalSubstitution_X_free]
  simp only [transverseEvaluation,eval₂Hom_X']

theorem transverseOriginalEntry_extreme {m : ℕ} (I : ProperCluster m) (q : FreeParameter m) :
    transverseOriginalEntry I q (wholeFinitePair m) = -∑ ab : FreePair m, transverseParameter I q ab := by
  rw [transverseOriginalEntry,totalSubstitution_X_extreme]
  simp only [map_neg,map_sum,transverseEvaluation,eval₂Hom_X']

theorem transverseOriginalEntry_endpoint {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (ab : CommonPair m) :
    PowerSeries.constantCoeff (transverseOriginalEntry I q ab) = totalZeroTableMap m q ab := by
  rw [transverseOriginalEntry,transverseEvaluation_constant,totalSubstitution_eval,eval_X]

theorem transverseLaurentEvaluation_eq_eval₂ {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) :
    transverseLaurentEvaluation I q = eval₂Hom constantLaurent
      (fun ab => inclusion (transverseParameter I q ab)) := by
  change inclusion.comp (eval₂Hom PowerSeries.C (transverseParameter I q)) = _
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply,eval₂Hom_C]
    rfl
  · intro ab
    simp only [RingHom.comp_apply,eval₂Hom_X']

theorem transverse_polynomial_specializes {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (P : FreePolynomial m) :
    Specializes (transverseLaurentEvaluation I q P) (eval q P) :=
  ⟨transverseEvaluation I q P,rfl,transverseEvaluation_constant I q P⟩

theorem constantLaurent_specializes (z : ℂ) : Specializes (constantLaurent z) z :=
  ⟨PowerSeries.C z,rfl,by simp⟩

theorem transverse_polynomial_ne_zero {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (P : FreePolynomial m) (hP : eval q P ≠ 0) : transverseLaurentEvaluation I q P ≠ 0 := by
  intro hz
  have hs := transverse_polynomial_specializes I q P
  rw [hz] at hs
  exact hP (specializes_unique hs specializes_zero)

theorem inclusion_X_ne_zero : inclusion (PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
  intro hz
  have h : (PowerSeries.X : PowerSeries ℂ) = 0 :=
    HahnSeries.ofPowerSeries_injective (hz.trans (map_zero inclusion).symm)
  exact PowerSeries.X_ne_zero h

theorem transverse_complement_ne_zero {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hr : otherSubsetRegular I q) :
    eval q (freeChannelComplement I) ≠ 0 :=
  (complement_regular_iff_all_other I q).mpr (otherSubsetRegular_other_channel I q hr)

theorem transverse_denominator_ne_zero {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hq : eval q (freeClusterSigma I)=0)
    (hr : otherSubsetRegular I q) :
    transverseLaurentEvaluation I q (freeDenominator m) ≠ 0 := by
  rw [freeDenominator_channel_factorization,map_mul]
  have hcut : transverseLaurentEvaluation I q (freeClusterSigma I) = inclusion PowerSeries.X := by
    change inclusion (transverseEvaluation I q (freeClusterSigma I)) = _
    rw [transverseEvaluation_cut I q hq]
  rw [hcut]
  exact mul_ne_zero inclusion_X_ne_zero
    (transverse_polynomial_ne_zero I q _ (transverse_complement_ne_zero I q hr))

theorem wordMass_finite_word {m : ℕ} (L : List (CommonPoint m)) (hL : L.Nodup) :
    wordMass m (L.map finiteLabel) = freeSubsetSigma L.toFinset := by
  apply MvPolynomial.funext
  intro q
  rw [wordMass_eval]
  have he : polynomialTable (eval q) = bgTable (totalZeroTableMap m q) := by
    funext i j; exact freeEntry_eval m q i j
  rw [he,sA_finite_word_mass _ L hL,freeSubsetSigma_eval]
  rfl

theorem transverse_finite_cut_mass {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (hq : eval q (freeClusterSigma I)=0) (L : List (CommonPoint m))
    (hL : L.Nodup) (hLI : L.toFinset=clusterPoints I) :
    sA (laurentTable (transverseTable I q)) (L.map finiteLabel) = inclusion PowerSeries.X := by
  rw [transverseTable_laurent,← wordMass_eval,wordMass_finite_word L hL,hLI,
    freeSubsetSigma,subsetSigma_clusterPoints,totalSubstitution_clusterSigma]
  change inclusion (transverseEvaluation I q (freeClusterSigma I)) = _
  rw [transverseEvaluation_cut I q hq]

theorem transverse_finite_other_mass_unit {m : ℕ} (I : ProperCluster m) (q : FreeParameter m)
    (hr : otherSubsetRegular I q) (L : List (CommonPoint m)) (hL : L.Nodup)
    (hL2 : 2 ≤ L.toFinset.card) (hproper : L.toFinset ≠ Finset.univ)
    (hLI : L.toFinset ≠ clusterPoints I) :
    IsUnit (transverseEvaluation I q (wordMass m (L.map finiteLabel))) := by
  rw [wordMass_finite_word L hL]
  exact transverseEvaluation_other_subset_unit I q hr _ hL2 hproper hLI

/-- The genuine old all-proper-Sublist hother is DERIVED from clique regularity.
Both natural-label endpoint and finite-label exclusion are literal. -/
theorem transverse_endpoint_all_sublist_regular {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hr : otherSubsetRegular I q)
    (W : List (CommonPoint m)) (hW : W.Nodup) (hWI : W.toFinset=clusterPoints I) :
    ∀ T : List ℕ, T.Sublist (domainWord m) → 2 ≤ T.length →
      T.length < (domainWord m).length → ¬ T.Perm (W.map finiteLabel) →
      sA (endpointTable (transverseTable I q)) T ≠ 0 := by
  intro T hT hT2 hproper hne
  obtain ⟨L,hL,heq,hn⟩ := finite_sublist_lift T hT
  have hpoints : (List.finRange (m+2)).toFinset = Finset.univ := by ext x; simp
  have hp := sublist_other_proper_subset I (List.finRange (m+2)) W L
    (List.nodup_finRange _) hW hpoints hWI hL
    (by simpa only [heq,List.length_map] using hT2)
    (by simpa only [heq,List.length_map,domainWord,List.length_range',List.length_finRange] using hproper)
    (fun h => hne (by rw [heq]; exact h.map _))
  rw [transverseTable_endpoint,heq,sA_finite_word_mass _ L hn]
  have hh := hr L.toFinset hp.1 hp.2.1 hp.2.2
  rw [freeSubsetSigma_eval] at hh
  exact hh

/-- Exact clearing and removal of just the one cut factor, on the ACTUAL
Laurent recursion. No residue or complex-to-Laurent identity is assumed. -/
theorem actual_cut_scaled_coefficient_eq_fraction {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hq : eval q (freeClusterSigma I)=0)
    (hr : otherSubsetRegular I q) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    inclusion PowerSeries.X * laurentRawCoefficient (laurentTable (transverseTable I q)) Q w =
      transverseLaurentEvaluation I q (freeBGNumerator Q w) /
        transverseLaurentEvaluation I q (freeChannelComplement I) := by
  have hD := transverse_denominator_ne_zero I q hq hr
  have hn := actual_BG_laurent_polynomial_representation
    (fun ab => inclusion (transverseParameter I q ab))
    (by rw [← transverseLaurentEvaluation_eq_eval₂]; exact hD) Q w
  rw [← transverseLaurentEvaluation_eq_eval₂,← transverseTable_laurent,
    freeDenominator_channel_factorization,map_mul] at hn
  have hc : transverseLaurentEvaluation I q (freeClusterSigma I) = inclusion PowerSeries.X := by
    change inclusion (transverseEvaluation I q (freeClusterSigma I)) = _
    rw [transverseEvaluation_cut I q hq]
  rw [hc] at hn
  apply (eq_div_iff (transverse_polynomial_ne_zero I q _ (transverse_complement_ne_zero I q hr))).mpr
  rw [hn]
  ring

/-- Specialization at the SAME endpoint is exactly the literal algebraic
channel fraction, for all three raw weights including the first-order zero. -/
theorem actual_cut_scaled_coefficient_specializes {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hq : eval q (freeClusterSigma I)=0)
    (hr : otherSubsetRegular I q) (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    Specializes
      (inclusion PowerSeries.X * laurentRawCoefficient (laurentTable (transverseTable I q)) Q w)
      (bgChannelFraction w Q I q) := by
  rw [actual_cut_scaled_coefficient_eq_fraction I q hq hr Q w,bgChannelFraction,div_eq_mul_inv,
    div_eq_mul_inv]
  exact specializes_mul (transverse_polynomial_specializes I q _)
    (specializes_inv (transverse_polynomial_specializes I q _) (transverse_complement_ne_zero I q hr))

theorem scaled_pair_referenceJet_specializes {m : ℕ} (d : LaurentSeries ℂ)
    (s : ℕ → ℕ → LaurentSeries ℂ) (Q : Equiv.Perm (CommonPoint m)) (a : ℂ × ℂ)
    (ha : SpecPair (scaledPair d (numer s (domainWord m) (integrandWord Q))) a)
    (w : Fin 3) : Specializes (d * laurentRawCoefficient s Q w) (referenceJet m a w) := by
  fin_cases w
  · simpa only [laurentRawCoefficient,referenceJet,ite_true,scaledPair,mul_left_comm,mul_assoc]
      using specializes_mul (constantLaurent_specializes (rawPhase m)) ha.1
  · simpa only [laurentRawCoefficient,referenceJet,show (1:ℕ)≠0 by omega,ite_false,ite_true,mul_zero]
      using (specializes_zero : Specializes (0:LaurentSeries ℂ) (0:ℂ))
  · simpa only [laurentRawCoefficient,referenceJet,show (2:ℕ)≠0 by omega,
      show (2:ℕ)≠1 by omega,ite_false,scaledPair,mul_left_comm,mul_assoc]
      using specializes_mul (constantLaurent_specializes (riemannZeta 2 * rawPhase m)) ha.2

/-- An independently proved genuine recursive SpecPair now identifies the
polynomial channel fraction, with raw orientation and zeta normalization. -/
theorem actual_SpecPair_channel_fraction {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hq : eval q (freeClusterSigma I)=0)
    (hr : otherSubsetRegular I q) (Q : Equiv.Perm (CommonPoint m)) (a : ℂ × ℂ)
    (ha : SpecPair (scaledPair (inclusion PowerSeries.X)
      (numer (laurentTable (transverseTable I q)) (domainWord m) (integrandWord Q))) a)
    (w : Fin 3) : referenceJet m a w = bgChannelFraction w Q I q :=
  specializes_unique (scaled_pair_referenceJet_specializes _ _ Q a ha w)
    (actual_cut_scaled_coefficient_specializes I q hq hr Q w)

theorem actual_finite_cut_SpecPair_channel_fraction {m : ℕ} (I : ProperCluster m)
    (q : FreeParameter m) (hq : eval q (freeClusterSigma I)=0)
    (hr : otherSubsetRegular I q) (Q : Equiv.Perm (CommonPoint m))
    (W : List (CommonPoint m)) (hW : W.Nodup) (hWI : W.toFinset=clusterPoints I) (a : ℂ × ℂ)
    (ha : SpecPair (scaledPair (sA (laurentTable (transverseTable I q)) (W.map finiteLabel))
      (numer (laurentTable (transverseTable I q)) (domainWord m) (integrandWord Q))) a)
    (w : Fin 3) : referenceJet m a w = bgChannelFraction w Q I q := by
  rw [transverse_finite_cut_mass I q hq W hW hWI] at ha
  exact actual_SpecPair_channel_fraction I q hq hr Q a ha w

/-- Original total-zero cut tables are not replaced by a new endpoint. -/
theorem original_cut_transverse_dictionary {m : ℕ} (I : ProperCluster m)
    (q : ActualCutParameter I) (hr : q ∈ originalSubsetRegularCutDomain I) :
    endpointTable (transverseTable I (originalFreeParameter q)) = bgTable q.val ∧
      eval (originalFreeParameter q) (freeClusterSigma I)=0 ∧
      otherSubsetRegular I (originalFreeParameter q) := by
  refine ⟨?_,originalFreeParameter_cut q,?_⟩
  · rw [transverseTable_endpoint,originalFreeParameter_totalMap]
  · intro T hT2 hT hTI
    rw [freeSubsetSigma_eval,originalFreeParameter_totalMap]
    exact hr T hT2 hT hTI

end YMEYM.BGPolynomialCutSpecialization20261008
