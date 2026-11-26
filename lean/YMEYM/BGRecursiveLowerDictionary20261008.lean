import YMEYM.BGLowerCollapsedDictionary20261008
import Mathlib.Data.List.FinRange

/-! Reuse the actual recursive BG congruence and injective label transport.
The two lower numerators use the original restricted/fiber pair tables.
No cyclic/root-amputation identity or integrated cut equality is assumed. -/
noncomputable section
namespace YMEYM.BGRecursiveLowerDictionary20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.BGLowerCollapsedDictionary20261008
open YMEYM.LowerPairTables20261008 YMEYM.LowerAtlasOrders20261008
open YMEYM.LowerCompatibleChannels20261008
open YMEYM.DiskPeriodBG YMEYM.BGRightCut140 YMEYM.BGLabelTransport144

/-- The actual recursive numerator depends only on entries among its first
word. This follows from the accepted recursive congruence theorem. -/
theorem numer_congr_on (s t : ℕ → ℕ → ℂ) (A B : List ℕ) (h : AgreeOn s t A) :
    numer s A B = numer t A B := by
  exact numerAux_congr_on s t (phi s) (phi t) A B h
    (fun U V hU => phi_congr_on s t U V (agreeOn_sublist s t A U h hU))

theorem finiteLabel_internal {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (h-1)) :
    finiteLabel (commonInternalPoint he hh k a) = k.val + finiteLabel a := by
  simp only [finiteLabel, commonInternalPoint]
  omega

/-- Every lower internal recursive word is evaluated with the original
parent table and exactly its shifted finite labels. -/
theorem internal_numer_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (A : List (CommonPoint (h-1))) (B : List ℕ) :
    numer (bgTable (internalTableMap he hh k q)) (A.map finiteLabel) B =
      numer (bgTable q) (A.map (fun a => finiteLabel (commonInternalPoint he hh k a)))
        (B.map (fun i => k.val+i)) := by
  have hi : Function.Injective (fun i : ℕ => k.val+i) := by intro i j hij; exact Nat.add_left_cancel hij
  have hc : AgreeOn (bgTable (internalTableMap he hh k q))
      (pullback (fun i => k.val+i) (bgTable q)) (A.map finiteLabel) := by
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    rw [sp_pullback, ← finiteLabel_internal he hh k a, ← finiteLabel_internal he hh k b,
      bgTable_sp_points, bgTable_sp_points]
    exact internal_commonCoupling he hh k q a b
  rw [numer_congr_on _ _ _ _ hc, numer_pullback _ hi, List.map_map]
  simp only [Function.comp_def, finiteLabel_internal]

/-- A total injective extension of the actual exterior finite-label map.
The collapsed node is the fresh largest parent label; unused labels are
mapped above it. This is an algebraic relabeling, not a root rotation. -/
def exteriorNatLabel {e h : ℕ} (k : Fin (e+1)) (i : ℕ) : ℕ :=
  if i = k.val+1 then freshNodeLabel e h else
    if i < k.val+1 then i else if i < e+2 then i+h else i+h+1

theorem exteriorNatLabel_injective {e h : ℕ} (_he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) :
    Function.Injective (exteriorNatLabel (h:=h) k) := by
  intro i j hij
  have hk := k.isLt
  unfold exteriorNatLabel freshNodeLabel at hij
  split_ifs at hij <;> omega

theorem exteriorNatLabel_finite {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (a : CommonPoint (e-1)) :
    exteriorNatLabel (h:=h) k (finiteLabel a) = exteriorBGLabel he hh k a := by
  have ha := a.isLt
  have hk := k.isLt
  have hn : a = commonNode he hh k ↔ a.val = k.val := Fin.ext_iff
  unfold exteriorNatLabel exteriorBGLabel finiteLabel exteriorRepresentative
  simp only [hn]
  split_ifs <;> omega

theorem external_BG_collapsed_points {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (a b : CommonPoint (e-1)) :
    sp (bgTable (externalTableMap he hh k q)) (finiteLabel a) (finiteLabel b) =
      sp (collapsedTable (bgTable q) (clusterBGWord he hh k) (freshNodeLabel e h))
        (exteriorBGLabel he hh k a) (exteriorBGLabel he hh k b) := by
  by_cases hab : a < b
  · exact external_BG_collapsed_pair he hh k q ⟨(a,b),hab⟩
  · by_cases hba : b < a
    · rw [sp_comm _ (finiteLabel a), sp_comm _ (exteriorBGLabel he hh k a)]
      exact external_BG_collapsed_pair he hh k q ⟨(b,a),hba⟩
    · have heq : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      rw [bgTable_sp_points, commonCoupling_self]
      by_cases hn : a=commonNode he hh k
      · simp [exteriorBGLabel, hn, sp, collapsedTable]
      · rw [exteriorBGLabel, ite_eq_right hn,
          sp_collapsed_external _ _ _ _ _ (exterior_finite_ne_fresh he hh k a)
            (exterior_finite_ne_fresh he hh k a), bgTable_sp_points, commonCoupling_self]

/-- Every lower external recursive numerator is literally the existing BG
collapsed-table numerator with the exact contraction-fiber finite labels. -/
theorem external_numer_word {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (A : List (CommonPoint (e-1))) (B : List ℕ) :
    numer (bgTable (externalTableMap he hh k q)) (A.map finiteLabel) B =
      numer (collapsedTable (bgTable q) (clusterBGWord he hh k) (freshNodeLabel e h))
        (A.map (exteriorBGLabel he hh k)) (B.map (exteriorNatLabel (h:=h) k)) := by
  have hc : AgreeOn (bgTable (externalTableMap he hh k q))
      (pullback (exteriorNatLabel (h:=h) k)
        (collapsedTable (bgTable q) (clusterBGWord he hh k) (freshNodeLabel e h)))
      (A.map finiteLabel) := by
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    rw [sp_pullback, exteriorNatLabel_finite he hh k a, exteriorNatLabel_finite he hh k b]
    exact external_BG_collapsed_points he hh k q a b
  rw [numer_congr_on _ _ _ _ hc, numer_pullback _ (exteriorNatLabel_injective he hh k), List.map_map]
  simp only [Function.comp_def, exteriorNatLabel_finite he hh k]

end YMEYM.BGRecursiveLowerDictionary20261008
