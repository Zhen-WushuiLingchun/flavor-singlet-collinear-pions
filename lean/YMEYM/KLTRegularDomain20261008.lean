import YMEYM.KLTFiniteWords20261008
import YMEYM.SubsetWordRegularity20261008
import YMEYM.BGFiniteWordMass20261008

/-! A nonempty open regular domain in the sole finite-total-zero coordinate
space. Every proper subset mass is nonzero there, so this domain works for
every legal basis row after its actual finite permutation. -/
noncomputable section
namespace YMEYM.KLTRegularDomain20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Set
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.ActualClusterDivisors20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.FinitePairChannelDivisors20261008 YMEYM.ChannelOpenRemainder20261008
open YMEYM.SubsetCliqueLinear20261008 YMEYM.SubsetWordRegularity20261008
open YMEYM.BGFiniteWordMass20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGActualReference20261008
open YMEYM.KLTFiniteWords20261008 YMEYM.DiskPeriodBG YMEYM.DiskKernelRows

abbrev ProperSubset (m : ℕ) :=
  {T : Finset (CommonPoint m) // 2 ≤ T.card ∧ T ≠ Finset.univ}

noncomputable instance properSubsetFintype (m : ℕ) : Fintype (ProperSubset m) :=
  Fintype.ofFinite _

def seedCluster {m : ℕ} (hm : 0 < m) : ProperCluster m :=
  ⟨⟨(⟨0,by omega⟩, ⟨1, by omega⟩), by change (0:ℕ) < 1; omega⟩,
    Or.inr (by change (1:ℕ) ≠ m+1; omega)⟩

theorem properSubset_polynomial_ne_zero {m : ℕ} (hm : 0 < m) (T : ProperSubset m) :
    freeSubsetSigma T.val ≠ 0 := by
  by_cases he : T.val = clusterPoints (seedCluster hm)
  · rw [he, freeSubsetSigma, subsetSigma_clusterPoints, totalSubstitution_clusterSigma]
    exact freeClusterSigma_ne_zero _
  · exact freeSubsetSigma_ne_zero (seedCluster hm) T.val T.property.1 T.property.2 he

def regularProduct (m : ℕ) : FreePolynomial m :=
  ∏ T : ProperSubset m, freeSubsetSigma T.val

theorem regularProduct_ne_zero {m : ℕ} (hm : 0 < m) : regularProduct m ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun T _ => properSubset_polynomial_ne_zero hm T)

def regularDomain (m : ℕ) : Set (FreeParameter m) :=
  {q | eval q (regularProduct m) ≠ 0}

theorem regularDomain_isOpen (m : ℕ) : IsOpen (regularDomain m) :=
  isOpen_ne_fun (polynomial_evaluation_continuous _) continuous_const

theorem regularDomain_nonempty {m : ℕ} (hm : 0 < m) : (regularDomain m).Nonempty := by
  by_contra hn
  apply regularProduct_ne_zero hm
  apply polynomial_zero_of_nonempty_open _ Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩
  intro q _
  by_contra hq
  exact hn ⟨q,hq⟩

theorem regularDomain_subset_masses {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (T : Finset (CommonPoint m))
    (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ) :
    pairSetSum (totalZeroTableMap m q) T ≠ 0 := by
  have hp : ∀ T : ProperSubset m, eval q (freeSubsetSigma T.val) ≠ 0 := by
    simpa only [regularDomain, Set.mem_ofPred_eq, regularProduct, map_prod,
      Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] using hq
  simpa only [freeSubsetSigma_eval, subsetPairMass_eq_pairSetSum] using hp ⟨T,hT2,hT⟩

theorem pairSetSum_relabel {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (q : CommonParameter m) (T : Finset (CommonPoint m)) :
    pairSetSum (relabelTable ρ q) T = pairSetSum q (T.image ρ) := by
  classical
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [pairSetSum_twice, pairSetSum_twice]
  rw [Finset.sum_image (fun a _ b _ h => ρ.injective h)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_image (fun b _ c _ h => ρ.injective h)]
  apply Finset.sum_congr rfl
  intro b _
  exact relabelTable_coupling ρ q a b

theorem image_ne_univ {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (T : Finset (CommonPoint m)) (hT : T ≠ Finset.univ) : T.image ρ ≠ Finset.univ := by
  classical
  intro he
  apply hT
  apply Finset.eq_univ_of_forall
  intro a
  have hh : ρ a ∈ T.image ρ := by rw [he]; exact Finset.mem_univ _
  obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp hh
  exact ρ.injective heq ▸ hb

theorem regularDomain_relabel_masses {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (ρ : Equiv.Perm (CommonPoint m))
    (T : Finset (CommonPoint m)) (hT2 : 2 ≤ T.card) (hT : T ≠ Finset.univ) :
    pairSetSum (relabelTable ρ (totalZeroTableMap m q)) T ≠ 0 := by
  rw [pairSetSum_relabel]
  apply regularDomain_subset_masses q hq
  · simpa only [Finset.card_image_of_injective _ ρ.injective] using hT2
  · exact image_ne_univ ρ T hT

theorem regularDomain_relabel_denominator {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (ρ : Equiv.Perm (CommonPoint m)) :
    eval (relabelTable ρ (totalZeroTableMap m q)) (commonDenominator m) ≠ 0 := by
  rw [commonDenominator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _
  rw [← subsetSigma_clusterPoints, subsetSigma_eval, subsetPairMass_eq_pairSetSum]
  exact regularDomain_relabel_masses q hq ρ _ (clusterPoints_card_two_le I)
    (clusterPoints_ne_univ I)

theorem relabelTable_total {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (q : CommonParameter m) : (∑ ab, relabelTable ρ q ab) = ∑ ab, q ab := by
  rw [← bgTable_total_mass, ← bgTable_total_mass]
  rw [YMEYM.BGRightCut140.sA_congr_on _ _ _ (relabelTable_BG_agree ρ q),
    YMEYM.BGLabelTransport144.sA_pullback, natRelabel_domain]
  exact YMEYM.DiskLeadingDuality.sA_perm _ (integrandWord_perm ρ)

theorem regularDomain_relabel_total_zero {m : ℕ} (q : FreeParameter m)
    (ρ : Equiv.Perm (CommonPoint m)) :
    (∑ ab, relabelTable ρ (totalZeroTableMap m q) ab) = 0 := by
  rw [relabelTable_total, totalZeroTableMap_sum]

/-- Any sublist of any finite first word has a literal Fin-array lift. The
bound is strict, so the unrestricted amputated whole root is excluded. -/
theorem proper_sublist_mass_regular {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (A : List ℕ) (hA : A.Perm (domainWord m))
    (T : List ℕ) (hT : T.Sublist A) (hT2 : 2 ≤ T.length) (hTlt : T.length < m+2) :
    sA (bgTable (totalZeroTableMap m q)) T ≠ 0 := by
  classical
  obtain ⟨L,hperm,hL⟩ := hT.subperm.trans hA.subperm
  obtain ⟨C,hC,heq,hn⟩ := finite_sublist_lift L hL
  rw [← YMEYM.DiskLeadingDuality.sA_perm _ hperm, heq, sA_finite_word_mass _ _ hn]
  apply regularDomain_subset_masses q hq
  · rw [List.toFinset_card_of_nodup hn]
    have hl := hperm.length_eq
    rw [heq,List.length_map] at hl
    omega
  · intro he
    have hc : C.length = m+2 := by
      rw [← List.toFinset_card_of_nodup hn,he,Finset.card_univ,Fintype.card_fin]
    have hl := hperm.length_eq
    rw [heq,List.length_map] at hl
    omega

theorem regularDomain_BG_basis_regular {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β : List ℕ) (hβ : β ∈ columns (m+3)) :
    YMEYM.DiskLeadingInsertion.Regular (bgTable (totalZeroTableMap m q)) (1 :: β) := by
  intro T hT hT2
  have hA := basis_domain_perm β hβ
  apply proper_sublist_mass_regular q hq _ hA T
    (hT.trans (List.sublist_append_left _ _)) hT2
  have hl := (List.mem_permutations'.mp hβ).length_eq
  simp only [hardLabels,List.length_range',show m+3-3=m by omega] at hl
  have ht := hT.length_le
  simp only [List.length_cons] at ht
  omega

end YMEYM.KLTRegularDomain20261008
