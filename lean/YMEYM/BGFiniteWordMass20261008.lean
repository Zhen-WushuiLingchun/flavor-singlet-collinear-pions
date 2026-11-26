import YMEYM.BGActualReference20261008

/-! The literal BG mass of any finite-label word is the original clique-pair
mass of its set, provided the word is nodup. This supplies the dictionary
needed for the stronger all-sublist regularity of the accepted BG cut. -/
noncomputable section
namespace YMEYM.BGFiniteWordMass20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.LowerPairTables20261008 YMEYM.DiskPeriodBG
open YMEYM.BGActualReference20261008

/-- Twice the actual recursive mass is the double sum over the word.
No nodup assumption is needed for this identity. -/
theorem sA_twice_word {m : ℕ} (q : CommonParameter m) (L : List (CommonPoint m)) :
    2 * sA (bgTable q) (L.map finiteLabel) =
      (L.map (fun a => (L.map (fun b => commonCoupling q a b)).sum)).sum := by
  induction L with
  | nil => simp [sA]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,sA,
      bgTable_sp_points,commonCoupling_self,zero_add]
    rw [List.sum_map_add]
    have hs : (L.map (fun b => commonCoupling q b a)).sum =
        (L.map (fun b => commonCoupling q a b)).sum := by
      simp only [commonCoupling_symm q]
    rw [hs, ← ih]
    ring

/-- Reindex the original CommonPair sum by the ordered pairs of the SAME
set. Neither momentum conservation nor a cut equation is needed. -/
theorem pairSetSum_triangular {m : ℕ} (q : CommonParameter m) (A : Finset (CommonPoint m)) :
    pairSetSum q A = ∑ a ∈ A, ∑ b ∈ A, if a < b then commonCoupling q a b else 0 := by
  classical
  unfold pairSetSum
  rw [← Finset.sum_filter]
  have ht : (∑ a ∈ A, ∑ b ∈ A, if a < b then commonCoupling q a b else 0) =
      ∑ az ∈ (A.product A).filter (fun az => az.1 < az.2), commonCoupling q az.1 az.2 := by
    rw [Finset.sum_filter]
    exact (Finset.sum_product A A (fun az : CommonPoint m × CommonPoint m =>
      if az.1 < az.2 then commonCoupling q az.1 az.2 else 0)).symm
  rw [ht]
  apply Finset.sum_bij (fun ab _ => ab.val)
  · intro ab hab
    have ha := (Finset.mem_filter.mp hab).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ha,ab.property⟩
  · intro ab _ cd _ hac
    exact Subtype.ext hac
  · intro az haz
    have ha := Finset.mem_filter.mp haz
    exact ⟨⟨az,ha.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_product.mp ha.1⟩,rfl⟩
  · intro ab _
    exact (commonCoupling_sorted q ab).symm

theorem pairSetSum_twice {m : ℕ} (q : CommonParameter m) (A : Finset (CommonPoint m)) :
    2 * pairSetSum q A = ∑ a ∈ A, ∑ b ∈ A, commonCoupling q a b := by
  classical
  rw [pairSetSum_triangular]
  have hs : ∀ a b : CommonPoint m, commonCoupling q a b =
      (if a < b then commonCoupling q a b else 0) +
        (if b < a then commonCoupling q a b else 0) := by
    intro a b
    by_cases hab : a < b
    · simp [hab,not_lt_of_ge (le_of_lt hab)]
    · by_cases hba : b < a
      · simp [hab,hba]
      · have heq : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
        subst b
        simp [commonCoupling_self]
  have hr : (∑ a ∈ A, ∑ b ∈ A, if b < a then commonCoupling q a b else 0) =
      ∑ a ∈ A, ∑ b ∈ A, if a < b then commonCoupling q a b else 0 := by
    rw [Finset.sum_comm]
    simp only [commonCoupling_symm q]
  have hd : (∑ a ∈ A, ∑ b ∈ A, commonCoupling q a b) =
      (∑ a ∈ A, ∑ b ∈ A, if a < b then commonCoupling q a b else 0) +
        (∑ a ∈ A, ∑ b ∈ A, if b < a then commonCoupling q a b else 0) := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ A,
          ((if a < b then commonCoupling q a b else 0) +
            (if b < a then commonCoupling q a b else 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact hs a b
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hd,hr]
  ring

/-- The actual BG mass equals the literal original finite-pair subset
mass. Distinctness is explicit, so duplicates cannot be silently discarded. -/
theorem sA_finite_word_mass {m : ℕ} (q : CommonParameter m) (L : List (CommonPoint m))
    (hL : L.Nodup) :
    sA (bgTable q) (L.map finiteLabel) = pairSetSum q L.toFinset := by
  classical
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [sA_twice_word,pairSetSum_twice]
  rw [← List.sum_toFinset _ hL]
  apply Finset.sum_congr rfl
  intro a _
  exact (List.sum_toFinset _ hL).symm

/-- Any actual BG sublist of the complete finite inorder lifts to the SAME
Fin-array labels, with nodup inherited from that array. -/
theorem finite_sublist_lift {m : ℕ} (T : List ℕ) (hT : T.Sublist (domainWord m)) :
    ∃ L : List (CommonPoint m), L.Sublist (List.finRange (m+2)) ∧
      T = L.map finiteLabel ∧ L.Nodup := by
  rw [← domainWord_finite_map] at hT
  obtain ⟨L,hL,heq⟩ := List.sublist_map_iff.mp hT
  exact ⟨L,hL,heq,(List.nodup_finRange (m+2)).sublist hL⟩

/-- Literal sA-to-clique dictionary for every actual finite BG sublist,
including noncontiguous ones occurring in the old 167 regularity hypothesis. -/
theorem bg_sublist_mass_set {m : ℕ} (q : CommonParameter m) (T : List ℕ)
    (hT : T.Sublist (domainWord m)) :
    ∃ L : List (CommonPoint m), L.Sublist (List.finRange (m+2)) ∧
      T = L.map finiteLabel ∧ L.Nodup ∧ sA (bgTable q) T = pairSetSum q L.toFinset := by
  obtain ⟨L,hL,heq,hn⟩ := finite_sublist_lift T hT
  exact ⟨L,hL,heq,hn,by rw [heq]; exact sA_finite_word_mass q L hn⟩

end YMEYM.BGFiniteWordMass20261008
