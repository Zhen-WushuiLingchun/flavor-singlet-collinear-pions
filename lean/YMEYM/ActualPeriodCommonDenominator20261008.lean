import YMEYM.ActualClusterDivisors20261008

/-! The accepted actual coefficient blocks are renamed to the original pair
variables. Every actual chart denominator is proved to be a product of distinct
proper subtree channels. The finite atlas sum is cleared by the full squarefree
proper-cluster product, with no integrability or residue input added. -/
noncomputable section
namespace YMEYM.ActualPeriodCommonDenominator20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualPeriodCoefficientPolynomials20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.ActualClusterDivisors20261008
open YMEYM.CartesianPartition20261005

/-- Renaming by the proved original-pair enumeration, with no parameter specialization. -/
def pairRename (m : ℕ) : MvPolynomial (CommonCoordinate m) ℂ →ₐ[ℂ] PairPolynomial m :=
  rename (commonEnumeration m)

theorem pairRename_eval {m : ℕ} (P : MvPolynomial (CommonCoordinate m) ℂ)
    (s : CommonParameter m) : eval s (pairRename m P) = eval (commonCoordinates m s) P := by
  rw [pairRename, eval_rename]
  rfl

def pairD {m : ℕ} (S : AtlasShape m) : PairPolynomial m := pairRename m (atlasD S)

def pairP0 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  pairRename m (atlasP0 S Q)

def pairP1 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  pairRename m (atlasP1 S Q)

def pairP2 {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  pairRename m (atlasP2 S Q)

theorem pairP0_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (pairP0 S Q).IsHomogeneous 0 := by
  simpa only [pairP0, pairRename] using
    (atlasP0_homogeneous S Q).rename_isHomogeneous (f := commonEnumeration m)

theorem pairP1_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (pairP1 S Q).IsHomogeneous 1 := by
  simpa only [pairP1, pairRename] using
    (atlasP1_homogeneous S Q).rename_isHomogeneous (f := commonEnumeration m)

theorem pairP2_homogeneous {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m)) :
    (pairP2 S Q).IsHomogeneous 2 := by
  simpa only [pairP2, pairRename] using
    (atlasP2_homogeneous S Q).rename_isHomogeneous (f := commonEnumeration m)

theorem clusterSigma_eval {m : ℕ} (I : ProperCluster m) (s : CommonParameter m) :
    eval s (clusterSigma I) =
      ∑ ab : CommonPair m, if ab.val.1 ∈ clusterPoints I ∧ ab.val.2 ∈ clusterPoints I
        then s ab else 0 := by
  rw [clusterSigma, YMEYM.LinearDivisorCriterion255.eval_linForm]
  apply Finset.sum_congr rfl
  intro ab _
  have hab : ab.val.1.val < ab.val.2.val := ab.property
  have hi : (I.val.val.1.val ≤ ab.val.1.val ∧ ab.val.2.val ≤ I.val.val.2.val) ↔
      (ab.val.1 ∈ clusterPoints I ∧ ab.val.2 ∈ clusterPoints I) := by
    rw [clusterPoints_mem, clusterPoints_mem]
    omega
  simp only [clusterIndicator, hi]
  split_ifs <;> simp

theorem atlasCluster_sigma_eval {m : ℕ} (S : AtlasShape m)
    (v : Fin (S.val.size - 1)) (s : CommonParameter m) :
    eval s (clusterSigma (atlasCluster S v)) = commonChannelSum S s v := by
  rw [clusterSigma_eval, atlasCluster_points]
  rfl

theorem pairD_actual_channels {m : ℕ} (S : AtlasShape m) :
    pairD S = ∏ v : Fin (S.val.size - 1), clusterSigma (atlasCluster S v) := by
  apply MvPolynomial.funext
  intro s
  rw [pairD, pairRename_eval, atlasD_eval, map_prod]
  apply Finset.prod_congr rfl
  intro v _
  exact (atlasCluster_sigma_eval S v s).symm

def chartClusters {m : ℕ} (S : AtlasShape m) : Finset (ProperCluster m) :=
  Finset.univ.image (atlasCluster S)

theorem chartClusters_card {m : ℕ} (S : AtlasShape m) : (chartClusters S).card = m := by
  rw [chartClusters, Finset.card_image_of_injective _ (atlasCluster_injective S),
    Finset.card_univ, Fintype.card_fin, atlasDimension]

theorem dimension_le_cluster_card {m : ℕ} (S : AtlasShape m) :
    m ≤ Fintype.card (ProperCluster m) := by
  calc
    m = (chartClusters S).card := (chartClusters_card S).symm
    _ ≤ Fintype.card (ProperCluster m) := Finset.card_le_univ _

theorem pairD_zero_dimension (S : AtlasShape 0) : pairD S = 1 := by
  rw [pairD_actual_channels]
  apply Finset.prod_eq_one
  intro v _
  have hi := v.isLt
  have hdim := atlasDimension S
  omega

theorem pairD_clusterSet {m : ℕ} (S : AtlasShape m) :
    pairD S = ∏ I ∈ chartClusters S, clusterSigma I := by
  rw [pairD_actual_channels, chartClusters, Finset.prod_image]
  intro v _ w _ hvw
  exact atlasCluster_injective S hvw

/-- Product of the channels absent from this chart. The unit case is literal empty product. -/
def chartComplement {m : ℕ} (S : AtlasShape m) : PairPolynomial m :=
  ∏ I ∈ Finset.univ \ chartClusters S, clusterSigma I

theorem commonDenominator_chart_factorization {m : ℕ} (S : AtlasShape m) :
    commonDenominator m = pairD S * chartComplement S := by
  rw [pairD_clusterSet, chartComplement, commonDenominator]
  rw [mul_comm]
  exact (Finset.prod_sdiff (Finset.subset_univ (chartClusters S))).symm

theorem pairD_dvd_commonDenominator {m : ℕ} (S : AtlasShape m) :
    pairD S ∣ commonDenominator m := ⟨chartComplement S, commonDenominator_chart_factorization S⟩

theorem pairD_squarefree {m : ℕ} (S : AtlasShape m) : Squarefree (pairD S) :=
  (commonDenominator_squarefree m).squarefree_of_dvd (pairD_dvd_commonDenominator S)

theorem pairD_ne_zero {m : ℕ} (S : AtlasShape m) : pairD S ≠ 0 := by
  have h := commonDenominator_ne_zero m
  rw [commonDenominator_chart_factorization S] at h
  exact left_ne_zero_of_mul h

theorem pairD_eval_ne_zero {m : ℕ} (S : AtlasShape m) (s : CommonParameter m)
    (hs : eval s (commonDenominator m) ≠ 0) : eval s (pairD S) ≠ 0 := by
  rw [commonDenominator_chart_factorization S, map_mul] at hs
  exact left_ne_zero_of_mul hs

theorem chartComplement_homogeneous {m : ℕ} (S : AtlasShape m) :
    (chartComplement S).IsHomogeneous (Fintype.card (ProperCluster m) - m) := by
  have h := IsHomogeneous.prod (Finset.univ \ chartClusters S) clusterSigma (fun _ => 1)
    (fun I _ => clusterSigma_homogeneous I)
  simpa only [chartComplement, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, chartClusters_card] using h

/-- Clearing is a finite sum of literal polynomials, using the actual atlas blocks. -/
def clearedNumerator {m : ℕ} (P : AtlasShape m → PairPolynomial m) : PairPolynomial m :=
  ∑ S : AtlasShape m, P S * chartComplement S

def clearedC0 {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  clearedNumerator (fun S => pairP0 S Q)

def clearedC1 {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  clearedNumerator (fun S => pairP1 S Q)

def clearedC2 {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : PairPolynomial m :=
  clearedNumerator (fun S => pairP2 S Q)

theorem clearedNumerator_homogeneous {m w : ℕ} (P : AtlasShape m → PairPolynomial m)
    (hP : ∀ S, (P S).IsHomogeneous w) :
    (clearedNumerator P).IsHomogeneous (w + (Fintype.card (ProperCluster m) - m)) := by
  exact IsHomogeneous.sum Finset.univ _ _ (fun S _ => (hP S).mul (chartComplement_homogeneous S))

theorem clearedC0_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (clearedC0 Q).IsHomogeneous (Fintype.card (ProperCluster m) - m) := by
  simpa only [clearedC0, zero_add] using clearedNumerator_homogeneous (fun S => pairP0 S Q)
    (fun S => pairP0_homogeneous S Q)

theorem clearedC1_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (clearedC1 Q).IsHomogeneous (1 + (Fintype.card (ProperCluster m) - m)) :=
  clearedNumerator_homogeneous _ (fun S => pairP1_homogeneous S Q)

theorem clearedC2_homogeneous {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (clearedC2 Q).IsHomogeneous (2 + (Fintype.card (ProperCluster m) - m)) :=
  clearedNumerator_homogeneous _ (fun S => pairP2_homogeneous S Q)

theorem clearedNumerator_quotient {m : ℕ} (P : AtlasShape m → PairPolynomial m)
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    eval s (clearedNumerator P) / eval s (commonDenominator m) =
      ∑ S : AtlasShape m, eval s (P S) / eval s (pairD S) := by
  rw [clearedNumerator, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  have hd := pairD_eval_ne_zero S s hs
  rw [map_mul, commonDenominator_chart_factorization S, map_mul]
  have hc : eval s (chartComplement S) ≠ 0 := by
    rw [commonDenominator_chart_factorization S, map_mul] at hs
    exact right_ne_zero_of_mul hs
  field_simp

theorem actualC0_commonDenominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    actualC0 s Q = eval s (clearedC0 Q) / eval s (commonDenominator m) := by
  rw [clearedC0, clearedNumerator_quotient _ s hs]
  simp only [actualC0, chartC0, pairP0, pairD, pairRename_eval]

theorem actualC1_commonDenominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    actualC1 s Q = eval s (clearedC1 Q) / eval s (commonDenominator m) := by
  rw [clearedC1, clearedNumerator_quotient _ s hs]
  simp only [actualC1, chartC1, pairP1, pairD, pairRename_eval]

theorem actualC2_commonDenominator {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (s : CommonParameter m) (hs : eval s (commonDenominator m) ≠ 0) :
    actualC2 s Q = eval s (clearedC2 Q) / eval s (commonDenominator m) := by
  rw [clearedC2, clearedNumerator_quotient _ s hs]
  simp only [actualC2, chartC2, pairP2, pairD, pairRename_eval]

theorem clusterSigma_ones_positive {m : ℕ} (I : ProperCluster m) :
    0 < (eval (onesParameter m) (clusterSigma I)).re := by
  rw [clusterSigma, YMEYM.LinearDivisorCriterion255.eval_linForm, Complex.re_sum]
  apply Finset.sum_pos'
  · intro ab _
    unfold clusterIndicator
    split_ifs <;> simp [onesParameter]
  · refine ⟨I.val, Finset.mem_univ _, ?_⟩
    simpa only [clusterIndicator_anchor, onesParameter, one_mul, Complex.one_re] using
      (zero_lt_one : (0 : ℝ) < 1)

theorem commonDenominator_ones_ne_zero (m : ℕ) :
    eval (onesParameter m) (commonDenominator m) ≠ 0 := by
  rw [commonDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _ hz
  have h := clusterSigma_ones_positive I
  rw [hz, Complex.zero_re] at h
  exact lt_irrefl 0 h

theorem convergenceCone_regular_nonempty (m : ℕ) :
    ∃ s : CommonParameter m, s ∈ convergenceCone m ∧ eval s (commonDenominator m) ≠ 0 :=
  ⟨onesParameter m, onesParameter_in_convergenceCone m, commonDenominator_ones_ne_zero m⟩

end YMEYM.ActualPeriodCommonDenominator20261008
