import YMEYM.CutLowerConvergenceBridge20261008
import YMEYM.BGLabelTransport144
import YMEYM.GenericZeroRootKinematics141

/-! Literal finite original pair entries and the existing BG table. The table
extension outside the finite labels is only a chosen algebraic extension; no
momentum realization or fixed-D Gram condition is imposed. -/
noncomputable section
namespace YMEYM.BGCommonPairDictionary20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.LowerPairTables20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerCompatibleChannels20261008
open YMEYM.DiskPeriodBG

/-- Symmetric zero-diagonal entry of the ORIGINAL strictly sorted pair table. -/
def commonCoupling {m : ℕ} (q : CommonParameter m) (a b : CommonPoint m) : ℂ :=
  if h : a < b then q ⟨(a,b),h⟩ else if h : b < a then q ⟨(b,a),h⟩ else 0

theorem commonCoupling_sorted {m : ℕ} (q : CommonParameter m) (ab : CommonPair m) :
    commonCoupling q ab.val.1 ab.val.2 = q ab := by simp [commonCoupling, ab.property]

theorem commonCoupling_symm {m : ℕ} (q : CommonParameter m) (a b : CommonPoint m) :
    commonCoupling q a b = commonCoupling q b a := by
  by_cases h : a < b
  · simp [commonCoupling, h, not_lt.mpr (le_of_lt h)]
  · by_cases h' : b < a
    · simp [commonCoupling, h, h']
    · simp [commonCoupling, h, h']

theorem commonCoupling_self {m : ℕ} (q : CommonParameter m) (a : CommonPoint m) :
    commonCoupling q a a = 0 := by simp [commonCoupling]

theorem commonCoupling_smul {m : ℕ} (c : ℂ) (q : CommonParameter m) (a b : CommonPoint m) :
    commonCoupling (c • q) a b = c * commonCoupling q a b := by
  unfold commonCoupling
  split_ifs <;> simp

/-- An algebraic zero extension in positions 0,...,m+1. -/
def positionTable {m : ℕ} (q : CommonParameter m) (i j : ℕ) : ℂ :=
  if hi : i < m+2 then if hj : j < m+2 then commonCoupling q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def finiteLabel {m : ℕ} (a : CommonPoint m) : ℕ := a.val+1

/-- BG finite labels 1,...,m+2 are the original positions plus one. Label 0
is unused by these words; outside values do not impose physical identities. -/
def bgTable {m : ℕ} (q : CommonParameter m) (i j : ℕ) : ℂ :=
  positionTable q (i-1) (j-1)

theorem finiteLabel_injective {m : ℕ} : Function.Injective (@finiteLabel m) := by
  intro a b h
  apply Fin.ext
  unfold finiteLabel at h
  omega

theorem positionTable_points {m : ℕ} (q : CommonParameter m) (a b : CommonPoint m) :
    positionTable q a.val b.val = commonCoupling q a b := by simp [positionTable, a.isLt, b.isLt]

theorem positionTable_symm {m : ℕ} (q : CommonParameter m) (i j : ℕ) :
    positionTable q i j = positionTable q j i := by
  unfold positionTable
  split_ifs <;> first | apply commonCoupling_symm | rfl

theorem bgTable_symm {m : ℕ} (q : CommonParameter m) (i j : ℕ) :
    bgTable q i j = bgTable q j i := positionTable_symm q _ _

theorem bgTable_sp {m : ℕ} (q : CommonParameter m) (i j : ℕ) :
    sp (bgTable q) i j = bgTable q i j := by
  unfold sp
  split
  · rfl
  · exact bgTable_symm q j i

theorem bgTable_points {m : ℕ} (q : CommonParameter m) (a b : CommonPoint m) :
    bgTable q (finiteLabel a) (finiteLabel b) = commonCoupling q a b := by
  simp only [bgTable, finiteLabel, Nat.add_sub_cancel]
  exact positionTable_points q a b

theorem bgTable_sp_points {m : ℕ} (q : CommonParameter m) (a b : CommonPoint m) :
    sp (bgTable q) (finiteLabel a) (finiteLabel b) = commonCoupling q a b := by
  rw [bgTable_sp, bgTable_points]

theorem bgTable_pair {m : ℕ} (q : CommonParameter m) (ab : CommonPair m) :
    sp (bgTable q) (finiteLabel ab.val.1) (finiteLabel ab.val.2) = q ab := by
  rw [bgTable_sp_points, commonCoupling_sorted]

theorem positionTable_smul {m : ℕ} (c : ℂ) (q : CommonParameter m) :
    positionTable (c • q) = YMEYM.DiskPeriodHomogeneity.scaleTable c (positionTable q) := by
  funext i j
  change positionTable (c • q) i j = c * positionTable q i j
  simp only [positionTable, commonCoupling_smul]
  split_ifs <;> simp

theorem bgTable_smul {m : ℕ} (c : ℂ) (q : CommonParameter m) :
    bgTable (c • q) = YMEYM.DiskPeriodHomogeneity.scaleTable c (bgTable q) := by
  funext i j
  change positionTable (c • q) (i-1) (j-1) = c * positionTable q (i-1) (j-1)
  rw [positionTable_smul]
  rfl

/-- The ordinary full Mandelstam convention S=2B is an exact scale of q=B. -/
def fullMandelstamTable {m : ℕ} (q : CommonParameter m) : ℕ → ℕ → ℂ := bgTable ((2:ℂ) • q)

theorem fullMandelstam_pair {m : ℕ} (q : CommonParameter m) (ab : CommonPair m) :
    sp (fullMandelstamTable q) (finiteLabel ab.val.1) (finiteLabel ab.val.2) = 2 * q ab := by
  simp [fullMandelstamTable, bgTable_pair]

/-- The literal original internal array keeps precisely the parent entries. -/
theorem internal_bg_pair {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (ab : CommonPair (h-1)) :
    sp (bgTable (internalTableMap he hh k q)) (finiteLabel ab.val.1) (finiteLabel ab.val.2) =
      sp (bgTable q) (finiteLabel (commonInternalPoint he hh k ab.val.1))
        (finiteLabel (commonInternalPoint he hh k ab.val.2)) := by
  rw [bgTable_pair, internalTableMap_apply, bgTable_sp_points]
  exact (commonCoupling_sorted q (commonInternalPair he hh k ab)).symm

/-- General pointwise internal dictionary, including swapped entries and diagonal. -/
theorem internal_commonCoupling {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) (a b : CommonPoint (h-1)) :
    commonCoupling (internalTableMap he hh k q) a b =
      commonCoupling q (commonInternalPoint he hh k a) (commonInternalPoint he hh k b) := by
  have hmono := commonInternalPoint_strictMono he hh k
  unfold commonCoupling
  by_cases hab : a < b
  · rw [dite_eq_left hab, dite_eq_left (hmono hab)]
    rfl
  · have hnot : ¬ commonInternalPoint he hh k a < commonInternalPoint he hh k b :=
      fun h => hab ((hmono.lt_iff_lt).mp h)
    rw [dite_eq_right hab, dite_eq_right hnot]
    by_cases hba : b < a
    · rw [dite_eq_left hba, dite_eq_left (hmono hba)]
      rfl
    · rw [dite_eq_right hba, dite_eq_right (fun h => hba ((hmono.lt_iff_lt).mp h))]

/-- The full finite BG region word uses the same ordered finite labels. -/
def domainWord (m : ℕ) : List ℕ := List.range' 1 (m+2)

theorem bgTable_shift_pullback {m : ℕ} (q : CommonParameter m) :
    YMEYM.BGLabelTransport144.pullback (fun i : ℕ => i+1) (bgTable q) = positionTable q := by
  funext i j
  change sp (bgTable q) (i+1) (j+1) = _
  rw [bgTable_sp]
  simp [bgTable]

/-- Reuse the existing complete-graph mass lemma; each original sorted pair
appears exactly once, without a kinematic or BG identity hypothesis. -/
theorem positionTable_total_mass {m : ℕ} (q : CommonParameter m) :
    sA (positionTable q) (List.range (m+2)) = ∑ ab : CommonPair m, q ab := by
  classical
  have hpairs : (∑ ab : CommonPair m, q ab) =
      ∑ ab ∈ (Finset.univ : Finset (CommonPoint m × CommonPoint m)).filter (fun ab => ab.1 < ab.2),
        commonCoupling q ab.1 ab.2 := by
    apply Finset.sum_bij (fun ab _ => ab.val)
    · intro ab _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ab.property
    · intro a _ b _ h
      exact Subtype.ext h
    · intro ab hab
      exact ⟨⟨ab,(Finset.mem_filter.mp hab).2⟩, Finset.mem_univ _,rfl⟩
    · intro ab _
      exact (commonCoupling_sorted q ab).symm
  have hconvert : (∑ a : CommonPoint m, ∑ b : CommonPoint m,
      if a < b then commonCoupling q a b else 0) =
      ∑ i ∈ Finset.range (m+2), ∑ j ∈ Finset.range (m+2),
        if i < j then positionTable q i j else 0 := by
    simp_rw [← positionTable_points q]
    calc
      _ = ∑ i ∈ Finset.range (m+2), ∑ b : CommonPoint m,
          if i < b.val then positionTable q i b.val else 0 := by
        simpa only [Fin.lt_def] using Fin.sum_univ_eq_sum_range
          (fun i => ∑ b : CommonPoint m, if i < b.val then positionTable q i b.val else 0) (m+2)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact Fin.sum_univ_eq_sum_range
          (fun j => if i < j then positionTable q i j else 0) (m+2)
  rw [Finset.sum_filter, Fintype.sum_prod_type] at hpairs
  rw [hpairs, hconvert]
  exact (YMEYM.GenericZeroRootKinematics141.strict_sum_eq_mass _ (positionTable_symm q) (m+2)).symm

theorem domainWord_shift (m : ℕ) : domainWord m = (List.range (m+2)).map (fun i => i+1) := by
  simp only [domainWord, List.range_eq_range']
  rw [show (fun i : ℕ => i+1) = (fun i => 1+i) by funext i; omega, List.map_add_range']

/-- Original finite total-pair-zero is literally the complete BG root zero. -/
theorem bgTable_total_mass {m : ℕ} (q : CommonParameter m) :
    sA (bgTable q) (domainWord m) = ∑ ab : CommonPair m, q ab := by
  rw [domainWord_shift, ← YMEYM.BGLabelTransport144.sA_pullback,
    bgTable_shift_pullback, positionTable_total_mass]

/-- All original internal tables give the exact original cut as their full BG root. -/
theorem internal_BG_root_mass {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) :
    sA (bgTable (internalTableMap he hh k q)) (domainWord (h-1)) = fixedSigma he hh k q := by
  rw [bgTable_total_mass, internalTable_sum]

/-- The original exterior BG root is parent total minus the cut, not an
independently asserted lower on-shell relation. -/
theorem external_BG_root_mass {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e+1))
    (q : CommonParameter (e+h-1)) :
    sA (bgTable (externalTableMap he hh k q)) (domainWord (e-1)) =
      (∑ ab : CommonPair (e+h-1), q ab) - fixedSigma he hh k q := by
  rw [bgTable_total_mass, externalTable_total]

end YMEYM.BGCommonPairDictionary20261008
