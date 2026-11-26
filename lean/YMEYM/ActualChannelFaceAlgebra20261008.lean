import YMEYM.LowerPairDomains20261008
import YMEYM.ActualPeriodPoleRemoval20261008
import YMEYM.FiniteCornerFace20261005

/-! Literal channel clearing and the exact finite atlas/face index dictionary.
All statements are polynomial or finite-sum identities; no residue is assumed. -/
noncomputable section
namespace YMEYM.ActualChannelFaceAlgebra20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.ActualPeriodCommonDenominator20261008 YMEYM.ActualPeriodPoleRemoval20261008
open YMEYM.CartesianPartition20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.FiniteCornerFace20261005
open YMEYM.LowerAtlasFamily20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008 YMEYM.LowerFacetMellin20261008

def pairBlock {m : ℕ} (w : Fin 3) (S : AtlasShape m)
    (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  match w.val with
  | 0 => pairP0 S Q
  | 1 => pairP1 S Q
  | _ => pairP2 S Q

theorem clearedCoefficient_sum {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m)) :
    clearedCoefficient w Q = ∑ S : AtlasShape m, pairBlock w S Q * chartComplement S := by
  fin_cases w <;> rfl

def channelComplement {m : ℕ} (I : ProperCluster m) : PairPolynomial m :=
  ∏ J ∈ (Finset.univ : Finset (ProperCluster m)).erase I, clusterSigma J

theorem commonDenominator_channel_factor {m : ℕ} (I : ProperCluster m) :
    commonDenominator m = clusterSigma I * channelComplement I :=
  (Finset.mul_prod_erase Finset.univ clusterSigma (Finset.mem_univ I)).symm

def chartFacePolynomial {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1)) : PairPolynomial m :=
  ∏ i : FaceIndex v, clusterSigma (atlasCluster S i)

theorem pairD_face_factor {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1)) :
    pairD S = clusterSigma (atlasCluster S v) * chartFacePolynomial S v := by
  rw [pairD_actual_channels]
  simpa [chartFacePolynomial, Fintype.prod_option, mul_comm] using
    ((Equiv.optionSubtypeNe v).prod_comp (fun i => clusterSigma (atlasCluster S i))).symm

theorem channelComplement_chart_face {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1)) :
    channelComplement (atlasCluster S v) = chartFacePolynomial S v * chartComplement S := by
  apply mul_left_cancel₀ (clusterSigma_ne_zero (atlasCluster S v))
  rw [← commonDenominator_channel_factor, commonDenominator_chart_factorization, pairD_face_factor]
  ring

theorem channelComplement_eval_ne_zero {m : ℕ} (I : ProperCluster m) (s : CommonParameter m)
    (hreg : ∀ J : ProperCluster m, J ≠ I → eval s (clusterSigma J) ≠ 0) :
    eval s (channelComplement I) ≠ 0 := by
  rw [channelComplement, map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun J hJ => hreg J (Finset.mem_erase.mp hJ).1)

theorem chartFacePolynomial_eval {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1))
    (s : CommonParameter m) :
    eval s (chartFacePolynomial S v) = ∏ i : FaceIndex v, commonChannelSum S s i := by
  rw [chartFacePolynomial, map_prod]
  exact Finset.prod_congr rfl (fun i _ => atlasCluster_sigma_eval S i s)

theorem chartFacePolynomial_eval_ne_zero {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size-1))
    (s : CommonParameter m)
    (hreg : ∀ J : ProperCluster m, J ≠ atlasCluster S v → eval s (clusterSigma J) ≠ 0) :
    eval s (chartFacePolynomial S v) ≠ 0 := by
  rw [chartFacePolynomial, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact hreg _ (fun he => i.property (atlasCluster_injective S he))

/-- Charts lacking I have an actual sigma_I factor in their clearing complement. -/
theorem chartComplement_absent_zero {m : ℕ} (S : AtlasShape m) (I : ProperCluster m)
    (s : CommonParameter m) (hcut : eval s (clusterSigma I) = 0)
    (hI : I ∉ chartClusters S) : eval s (chartComplement S) = 0 := by
  rw [chartComplement, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ I,hI⟩) hcut

/-- Each chart contains a given proper channel at most once, by its actual tree. -/
theorem chart_cleared_quotient {m : ℕ} (P : AtlasShape m → PairPolynomial m)
    (S : AtlasShape m) (I : ProperCluster m) (s : CommonParameter m)
    (hcut : eval s (clusterSigma I) = 0)
    (hreg : ∀ J : ProperCluster m, J ≠ I → eval s (clusterSigma J) ≠ 0) :
    eval s (P S * chartComplement S) / eval s (channelComplement I) =
      ∑ v : Fin (S.val.size-1), if atlasCluster S v = I then
        eval s (P S) / eval s (chartFacePolynomial S v) else 0 := by
  classical
  by_cases hI : I ∈ chartClusters S
  · obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hI
    subst I
    rw [Finset.sum_eq_single v]
    · rw [ite_eq_left rfl, map_mul, channelComplement_chart_face, map_mul]
      have hf := chartFacePolynomial_eval_ne_zero S v s hreg
      have hc : eval s (chartComplement S) ≠ 0 := by
        have hd := channelComplement_eval_ne_zero (atlasCluster S v) s hreg
        rw [channelComplement_chart_face, map_mul] at hd
        exact right_ne_zero_of_mul hd
      field_simp
    · intro j _ hj
      exact ite_eq_right (fun he => hj (atlasCluster_injective S he))
    · simp
  · rw [map_mul, chartComplement_absent_zero S I s hcut hI, mul_zero, zero_div]
    apply (Finset.sum_eq_zero _).symm
    intro v _
    exact ite_eq_right (fun hv => hI (Finset.mem_image.mpr ⟨v,Finset.mem_univ v,hv⟩))

abbrev ChannelFacetFamily {m : ℕ} (I : ProperCluster m) :=
  {d : (S : AtlasShape m) × Fin (S.val.size-1) // atlasCluster d.1 d.2 = I}

theorem sum_channel_facets {m : ℕ} (I : ProperCluster m)
    (f : (S : AtlasShape m) → Fin (S.val.size-1) → ℂ) :
    (∑ d : ChannelFacetFamily I, f d.val.1 d.val.2) =
      ∑ S : AtlasShape m, ∑ v : Fin (S.val.size-1), if atlasCluster S v = I then f S v else 0 := by
  classical
  have hs := Finset.sum_subtype (F := inferInstance) (p := fun d : (S : AtlasShape m) × Fin (S.val.size-1) =>
    atlasCluster d.1 d.2 = I) (Finset.univ.filter (fun d => atlasCluster d.1 d.2 = I))
    (by simp) (fun d => f d.1 d.2)
  rw [← hs, Finset.sum_filter, Fintype.sum_sigma]

/-- Ambient independent-pair channel fraction, with exactly one factor removed. -/
def ambientChannelFraction {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) (s : CommonParameter m) : ℂ :=
  eval s (clearedCoefficient w Q) / eval s (channelComplement I)

theorem ambientChannelFraction_facets {m : ℕ} (w : Fin 3) (Q : Equiv.Perm (CommonPoint m))
    (I : ProperCluster m) (s : CommonParameter m) (hcut : eval s (clusterSigma I) = 0)
    (hreg : ∀ J : ProperCluster m, J ≠ I → eval s (clusterSigma J) ≠ 0) :
    ambientChannelFraction w Q I s = ∑ d : ChannelFacetFamily I,
      eval s (pairBlock w d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i := by
  rw [ambientChannelFraction, clearedCoefficient_sum, map_sum, Finset.sum_div,
    sum_channel_facets I (fun S v => eval s (pairBlock w S Q) /
      ∏ i : FaceIndex v, commonChannelSum S s i)]
  apply Finset.sum_congr rfl
  intro S _
  rw [chart_cleared_quotient (fun S => pairBlock w S Q) S I s hcut hreg]
  apply Finset.sum_congr rfl
  intro v _
  rw [chartFacePolynomial_eval]

/-- Literal endpoint/size predicate equals the original geometric facet predicate. -/
theorem atlasCluster_fixed_iff {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (S : AtlasShape (e+h-1)) (v : Fin (S.val.size-1)) :
    atlasCluster S v = fixedProperCluster he hh k ↔
      (subtreeShape S.val (coordinatePath S.val v)).size = h ∧
        subtreeStart S.val (coordinatePath S.val v) = k.val := by
  constructor
  · intro hi
    have hl := congrArg (fun J : ProperCluster (e+h-1) => J.val.val.1.val) hi
    have hr := congrArg (fun J : ProperCluster (e+h-1) => J.val.val.2.val) hi
    change subtreeStart S.val (coordinatePath S.val v) = k.val at hl
    change subtreeStart S.val (coordinatePath S.val v) +
      (subtreeShape S.val (coordinatePath S.val v)).size = k.val+h at hr
    exact ⟨by omega, hl⟩
  · rintro ⟨hc,hs⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · exact hs
    · change subtreeStart S.val (coordinatePath S.val v) +
        (subtreeShape S.val (coordinatePath S.val v)).size = k.val+h
      rw [hs,hc]

def fixedChannelFacetEquiv {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    AtlasFacetFamily e h k ≃ ChannelFacetFamily (fixedProperCluster he hh k) where
  toFun d := ⟨d.val, (atlasCluster_fixed_iff he hh k d.val.1 d.val.2).mpr d.property⟩
  invFun d := ⟨d.val, (atlasCluster_fixed_iff he hh k d.val.1 d.val.2).mp d.property⟩
  left_inv _d := Subtype.ext rfl
  right_inv _d := Subtype.ext rfl

theorem fixedSigma_clusterSigma {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (s : CommonParameter (e+h-1)) :
    eval s (clusterSigma (fixedProperCluster he hh k)) = fixedSigma he hh k s := by
  rw [clusterSigma_eval, fixedProperCluster_points]
  rfl

theorem ambientChannelFraction_fixed_facets {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (w : Fin 3) (Q : Equiv.Perm (CommonPoint (e+h-1))) (s : CommonParameter (e+h-1))
    (hcut : fixedSigma he hh k s = 0)
    (hreg : ∀ J : ProperCluster (e+h-1), J ≠ fixedProperCluster he hh k → eval s (clusterSigma J) ≠ 0) :
    ambientChannelFraction w Q (fixedProperCluster he hh k) s = ∑ d : AtlasFacetFamily e h k,
      eval s (pairBlock w d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i := by
  rw [ambientChannelFraction_facets w Q _ s (by rw [fixedSigma_clusterSigma]; exact hcut) hreg]
  exact ((fixedChannelFacetEquiv he hh k).sum_comp (fun d =>
    eval s (pairBlock w d.val.1 Q) / ∏ i : FaceIndex d.val.2, commonChannelSum d.val.1 s i)).symm

end YMEYM.ActualChannelFaceAlgebra20261008
end