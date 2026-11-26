import YMEYM.FinitePairChannelDivisors20261008

/-! Literal clique masses for arbitrary finite subsets. Eliminating only total
pair sum subtracts the extreme-pair indicator from every free coefficient.
Proper cliques cannot become proportional except for the identical vertex set. -/
noncomputable section
namespace YMEYM.SubsetCliqueLinear20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.ActualClusterDivisors20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.FinitePairChannelDivisors20261008 YMEYM.LinearDivisorCriterion255

/-- Each unordered distinct pair is counted once, in increasing endpoint order. -/
def subsetIndicator {m : ℕ} (T : Finset (CommonPoint m)) (ab : CommonPair m) : ℂ :=
  if ab.val.1 ∈ T ∧ ab.val.2 ∈ T then 1 else 0

def subsetSigma {m : ℕ} (T : Finset (CommonPoint m)) : PairPolynomial m :=
  linForm (subsetIndicator T)

def subsetPairMass {m : ℕ} (T : Finset (CommonPoint m)) (q : CommonParameter m) : ℂ :=
  ∑ ab : CommonPair m, if ab.val.1 ∈ T ∧ ab.val.2 ∈ T then q ab else 0

theorem subsetSigma_eval {m : ℕ} (T : Finset (CommonPoint m)) (q : CommonParameter m) :
    eval q (subsetSigma T) = subsetPairMass T q := by
  simp only [subsetSigma, eval_linForm, subsetPairMass, subsetIndicator]
  apply Finset.sum_congr rfl
  intro ab _
  split_ifs <;> simp

def orderedPair {m : ℕ} (x y : CommonPoint m) (hne : x ≠ y) : CommonPair m :=
  if h : x < y then ⟨(x,y), h⟩ else ⟨(y,x), (lt_or_gt_of_ne hne).resolve_left h⟩

theorem subsetIndicator_orderedPair {m : ℕ} (T : Finset (CommonPoint m))
    (x y : CommonPoint m) (hne : x ≠ y) :
    subsetIndicator T (orderedPair x y hne) = if x ∈ T ∧ y ∈ T then 1 else 0 := by
  by_cases h : x < y <;> simp [orderedPair, h, subsetIndicator, and_comm]

/-- A pair outside both proper cliques always exists, even when their chosen
outside vertices coincide. This is the coefficient that forces b=0. -/
theorem exists_pair_outside_both {m : ℕ} (A B : Finset (CommonPoint m))
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) :
    ∃ ab : CommonPair m, subsetIndicator A ab = 0 ∧ subsetIndicator B ab = 0 := by
  have ha : ∃ i : CommonPoint m, i ∉ A := by
    by_contra h
    push Not at h
    exact hA (Finset.eq_univ_iff_forall.mpr h)
  have hb : ∃ i : CommonPoint m, i ∉ B := by
    by_contra h
    push Not at h
    exact hB (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  by_cases hij : i = j
  · subst j
    obtain ⟨z,hzi⟩ := exists_ne i
    refine ⟨orderedPair i z hzi.symm, ?_, ?_⟩ <;>
      simp [subsetIndicator_orderedPair, hi, hj]
  · refine ⟨orderedPair i j hij, ?_, ?_⟩ <;>
      simp [subsetIndicator_orderedPair, hi, hj]

/-- The complete coefficient dictionary determines the vertex set for every
clique with at least two vertices; it is not restricted to intervals. -/
theorem clique_indicator_affine_rigid {m : ℕ} (A B : Finset (CommonPoint m))
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) (a b : ℂ)
    (hrel : ∀ ab : CommonPair m, subsetIndicator A ab = a * subsetIndicator B ab + b) :
    b = 0 ∧ A = B ∧ a = 1 := by
  obtain ⟨ab,habA,habB⟩ := exists_pair_outside_both A B hA hB
  have hb : b = 0 := by
    have hh := hrel ab
    rw [habA,habB,mul_zero,zero_add] at hh
    exact hh.symm
  have hr : ∀ ab : CommonPair m, subsetIndicator A ab = a * subsetIndicator B ab := by
    intro ab
    simpa only [hb,add_zero] using hrel ab
  have ha : a ≠ 0 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) x
    have hh := hr (orderedPair x y hyx.symm)
    rw [subsetIndicator_orderedPair] at hh
    simp only [hx,hy,and_self,ite_true] at hh
    intro hz
    simp only [hz,zero_mul] at hh
    exact one_ne_zero hh
  have hAB : A ⊆ B := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) x
    have hh := hr (orderedPair x y hyx.symm)
    rw [subsetIndicator_orderedPair,subsetIndicator_orderedPair] at hh
    by_contra hn
    simp [hx,hy,hn] at hh
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) x
    have hh := hr (orderedPair x y hyx.symm)
    rw [subsetIndicator_orderedPair,subsetIndicator_orderedPair] at hh
    by_contra hn
    have hz : a = 0 := by simpa [hx,hy,hn] using hh.symm
    exact ha hz
  have he : A = B := Finset.Subset.antisymm hAB hBA
  have ha1 : a = 1 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) x
    have hh := hr (orderedPair x y hyx.symm)
    rw [he,subsetIndicator_orderedPair] at hh
    simpa [hx,hy] using hh.symm
  exact ⟨hb,he,ha1⟩

theorem clusterPoints_card_two_le {m : ℕ} (I : ProperCluster m) :
    2 ≤ (clusterPoints I).card := by
  have hne : I.val.val.1 ≠ I.val.val.2 := ne_of_lt I.val.property
  have hm : {I.val.val.1,I.val.val.2} ⊆ clusterPoints I := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [clusterPoints,I.val.property.le]
  simpa [hne] using Finset.card_le_card hm

theorem clusterPoints_ne_univ {m : ℕ} (I : ProperCluster m) :
    clusterPoints I ≠ Finset.univ := by
  intro h
  have hlo : (0 : CommonPoint m) ∈ clusterPoints I := by rw [h]; simp
  have hhi : Fin.last (m+1) ∈ clusterPoints I := by rw [h]; simp
  rw [clusterPoints_mem] at hlo hhi
  simp only [Fin.val_zero,Fin.val_last] at hlo hhi
  have hi := I.val.val.2.isLt
  rcases I.property with hp | hp <;> omega

theorem subsetIndicator_clusterPoints {m : ℕ} (I : ProperCluster m) (ab : CommonPair m) :
    subsetIndicator (clusterPoints I) ab = clusterIndicator I ab := by
  simp only [subsetIndicator,clusterIndicator,clusterPoints_mem]
  have hab := ab.property
  simp only [Fin.lt_def] at hab
  congr 1
  apply propext
  constructor <;> omega

theorem subsetSigma_clusterPoints {m : ℕ} (I : ProperCluster m) :
    subsetSigma (clusterPoints I) = clusterSigma I := by
  rw [subsetSigma,clusterSigma]
  congr 1
  funext ab
  exact subsetIndicator_clusterPoints I ab

/-- The actual one-relation elimination, including subsets containing both
global endpoints. The extreme coefficient is not silently set to zero. -/
def freeSubsetIndicator {m : ℕ} (T : Finset (CommonPoint m)) (ab : FreePair m) : ℂ :=
  subsetIndicator T ab.val - subsetIndicator T (wholeFinitePair m)

def freeSubsetSigma {m : ℕ} (T : Finset (CommonPoint m)) : FreePolynomial m :=
  totalSubstitution m (subsetSigma T)

theorem totalSubstitution_linForm {m : ℕ} (c : CommonPair m → ℂ) :
    totalSubstitution m (linForm c) =
      linForm (fun ab : FreePair m => c ab.val - c (wholeFinitePair m)) := by
  have hC (z : ℂ) : totalSubstitution m (C z) = C z := by simp [totalSubstitution]
  rw [linForm,sum_pairs_split,map_add,map_sum,map_mul,hC,totalSubstitution_X_extreme]
  simp only [map_mul,hC,totalSubstitution_X_free,linForm,map_sub,sub_mul,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_neg]
  ring

theorem freeSubsetSigma_linForm {m : ℕ} (T : Finset (CommonPoint m)) :
    freeSubsetSigma T = linForm (freeSubsetIndicator T) :=
  totalSubstitution_linForm _

theorem freeSubsetSigma_eval {m : ℕ} (T : Finset (CommonPoint m)) (q : FreeParameter m) :
    eval q (freeSubsetSigma T) = subsetPairMass T (totalZeroTableMap m q) := by
  rw [freeSubsetSigma,totalSubstitution_eval,subsetSigma_eval]

theorem freeSubsetSigma_coeff {m : ℕ} (T : Finset (CommonPoint m)) (ab : FreePair m) :
    (freeSubsetSigma T).coeff (Finsupp.single ab 1) = freeSubsetIndicator T ab := by
  rw [freeSubsetSigma_linForm,coeff_linForm]

/-- Linear-form proportionality after elimination forces the original proper
vertex sets to be equal, with normalization one. -/
theorem freeSubsetSigma_proportional_rigid {m : ℕ} (I : ProperCluster m)
    (T : Finset (CommonPoint m)) (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ) (a : ℂ)
    (he : freeSubsetSigma T = a • freeClusterSigma I) :
    T = clusterPoints I ∧ a = 1 := by
  have hfree (ab : FreePair m) :
      subsetIndicator T ab.val - subsetIndicator T (wholeFinitePair m) = a * clusterIndicator I ab.val := by
    have hc := congrArg (fun P : FreePolynomial m => P.coeff (Finsupp.single ab 1)) he
    simpa only [freeSubsetSigma_coeff,freeSubsetIndicator,freeClusterSigma,
      coeff_smul,coeff_linForm,freeClusterIndicator,smul_eq_mul] using hc
  have hall (ab : CommonPair m) :
      subsetIndicator T ab = a * subsetIndicator (clusterPoints I) ab + subsetIndicator T (wholeFinitePair m) := by
    rw [subsetIndicator_clusterPoints]
    by_cases hab : ab = wholeFinitePair m
    · subst ab
      rw [properCluster_extreme_coefficient_zero,mul_zero,zero_add]
    · exact sub_eq_iff_eq_add.mp (hfree ⟨ab,hab⟩)
  have hr := clique_indicator_affine_rigid T (clusterPoints I) hT2 (clusterPoints_card_two_le I)
    hT (clusterPoints_ne_univ I) a (subsetIndicator T (wholeFinitePair m)) hall
  exact hr.2

theorem freeClusterSigma_not_dvd_subset {m : ℕ} (I : ProperCluster m)
    (T : Finset (CommonPoint m)) (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ)
    (hTI : T ≠ clusterPoints I) : ¬ freeClusterSigma I ∣ freeSubsetSigma T := by
  intro hd
  rw [freeSubsetSigma_linForm] at hd
  obtain ⟨a,ha⟩ := (linForm_dvd_linForm_iff (freeClusterIndicator I) (freeSubsetIndicator T)
    (freeClusterAnchor I) (by rw [freeClusterIndicator_anchor]; exact one_ne_zero)).mp hd
  rw [←freeSubsetSigma_linForm] at ha
  exact hTI (freeSubsetSigma_proportional_rigid I T hT2 hT a ha).1

theorem freeSubsetSigma_ne_zero {m : ℕ} (I : ProperCluster m)
    (T : Finset (CommonPoint m)) (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ)
    (hTI : T ≠ clusterPoints I) : freeSubsetSigma T ≠ 0 := by
  intro hz
  exact freeClusterSigma_not_dvd_subset I T hT2 hT hTI (by rw [hz]; exact dvd_zero _)

end YMEYM.SubsetCliqueLinear20261008
end
