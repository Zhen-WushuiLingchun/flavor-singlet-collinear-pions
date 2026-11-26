import YMEYM.CutSubsetRegularity20261008
import YMEYM.LowerPairTables20261008

/-! Literal list-to-subset obligations for the full-cut regularity input.
Non-repetition, strict proper length and exclusion of the cut permutations
produce exactly the other-proper-subset dictionary. The actual BG natural-label
mass transport is a separate dictionary, not an assumed identity here. -/
noncomputable section
namespace YMEYM.SubsetWordRegularity20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.LowerPairTables20261008 YMEYM.FinitePairQuotient20261008
open YMEYM.CutPositiveDomain20261008 YMEYM.SubsetCliqueLinear20261008
open YMEYM.CutSubsetRegularity20261008

/-- This is the existing literal lower-pair mass, with no change of convention. -/
theorem subsetPairMass_eq_pairSetSum {m : ℕ} (T : Finset (CommonPoint m))
    (q : CommonParameter m) : subsetPairMass T q = pairSetSum q T := rfl

def hamiltonPointWord {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) : List (CommonPoint m) :=
  List.ofFn Q

theorem hamiltonPointWord_nodup {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (hamiltonPointWord Q).Nodup := List.nodup_ofFn_ofInjective Q.injective

theorem hamiltonPointWord_toFinset {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (hamiltonPointWord Q).toFinset = Finset.univ := by
  ext x
  simp only [hamiltonPointWord,List.mem_toFinset,List.mem_ofFn,Finset.mem_univ,iff_true]
  exact Q.surjective x

/-- A proper nodup Sublist is a proper finite subset; excluding every cut
permutation excludes exactly the cut vertex set, not only its literal order. -/
theorem sublist_other_proper_subset {m : ℕ} (I : ProperCluster m)
    (L W T : List (CommonPoint m)) (hL : L.Nodup) (hW : W.Nodup)
    (hLpoints : L.toFinset = Finset.univ) (hWpoints : W.toFinset = clusterPoints I)
    (hsub : T.Sublist L) (hT2 : 2 ≤ T.length) (hproper : T.length < L.length)
    (hne : ¬ T.Perm W) :
    2 ≤ T.toFinset.card ∧ T.toFinset ≠ Finset.univ ∧ T.toFinset ≠ clusterPoints I := by
  have hT : T.Nodup := hL.sublist hsub
  refine ⟨by simpa only [List.toFinset_card_of_nodup hT] using hT2, ?_, ?_⟩
  · intro he
    have hc : T.toFinset.card = L.toFinset.card := by rw [he,hLpoints]
    rw [List.toFinset_card_of_nodup hT,List.toFinset_card_of_nodup hL] at hc
    omega
  · intro he
    exact hne (List.perm_of_nodup_nodup_toFinset_eq hT hW (he.trans hWpoints.symm))

/-- The genuine pairSetSum denominator condition holds for every proper
Sublist other than a permutation of the cut, in arbitrary Hamilton order. -/
theorem originalSubsetRegular_sublist_masses {m : ℕ} (I : ProperCluster m)
    (q : ActualCutParameter I) (hq : q ∈ originalSubsetRegularCutDomain I)
    (L W : List (CommonPoint m)) (hL : L.Nodup) (hW : W.Nodup)
    (hLpoints : L.toFinset = Finset.univ) (hWpoints : W.toFinset = clusterPoints I) :
    ∀ T : List (CommonPoint m), T.Sublist L → 2 ≤ T.length → T.length < L.length →
      ¬ T.Perm W → pairSetSum q.val T.toFinset ≠ 0 := by
  intro T hsub hT2 hproper hne
  have hp := sublist_other_proper_subset I L W T hL hW hLpoints hWpoints hsub hT2 hproper hne
  exact hq T.toFinset hp.1 hp.2.1 hp.2.2

/-- The first-word/suffix shape of BGFullCut167's hother, before the independent
natural-label sA transport. No hother is postulated as an input. -/
theorem originalSubsetRegular_suffix_hother {m : ℕ} (I : ProperCluster m)
    (q : ActualCutParameter I) (hq : q ∈ originalSubsetRegularCutDomain I)
    (X W : List (CommonPoint m)) (hL : (X ++ W).Nodup)
    (hLpoints : (X ++ W).toFinset = Finset.univ) (hWpoints : W.toFinset = clusterPoints I) :
    ∀ T : List (CommonPoint m), T.Sublist (X ++ W) → 2 ≤ T.length →
      T.length < (X ++ W).length → ¬ T.Perm W → pairSetSum q.val T.toFinset ≠ 0 :=
  originalSubsetRegular_sublist_masses I q hq (X ++ W) W hL
    ((List.nodup_append.mp hL).2.1) hLpoints hWpoints

theorem originalSubsetRegular_hamilton_hother {m : ℕ} (I : ProperCluster m)
    (q : ActualCutParameter I) (hq : q ∈ originalSubsetRegularCutDomain I)
    (Q : Equiv.Perm (CommonPoint m)) (W : List (CommonPoint m)) (hW : W.Nodup)
    (hWpoints : W.toFinset = clusterPoints I) :
    ∀ T : List (CommonPoint m), T.Sublist (hamiltonPointWord Q) → 2 ≤ T.length →
      T.length < (hamiltonPointWord Q).length → ¬ T.Perm W → pairSetSum q.val T.toFinset ≠ 0 :=
  originalSubsetRegular_sublist_masses I q hq _ W (hamiltonPointWord_nodup Q) hW
    (hamiltonPointWord_toFinset Q) hWpoints

/-- Existing interval-channel positivity and all-subset regularity coexist on
an actual table with proved total sum zero and proved cut mass zero. -/
theorem originalPositive_all_subset_regular_table {m : ℕ} (I : ProperCluster m) :
    ∃ q : CommonParameter m,
      (∑ ab : CommonPair m, q ab) = 0 ∧ MvPolynomial.eval q (YMEYM.ActualClusterDivisors20261008.clusterSigma I) = 0 ∧
      (∃ x : ActualCutParameter I, x.val = q ∧ x ∈ originalRegularPositiveDomain I) ∧
      (∀ T : Finset (CommonPoint m), 2 ≤ T.card → T ≠ Finset.univ → T ≠ clusterPoints I →
        pairSetSum q T ≠ 0) := by
  obtain ⟨x,hpositive,hregular⟩ := (originalPositive_inter_subset_regular_open_nonempty I).2
  exact ⟨x.val,x.property.1,x.property.2,⟨x,rfl,hpositive⟩,hregular⟩

end YMEYM.SubsetWordRegularity20261008
end
