import YMEYM.ActualFivePointBGEquality20261008

/-! Every genuine proper finite interval has the actual restriction/contraction
cut parameters, including both endpoint clusters. Its two lower dimensions are
strictly smaller. No physical momentum, Gram or state assumption is added. -/
noncomputable section
namespace YMEYM.ProperClusterInduction20261008
set_option autoImplicit false
set_option maxHeartbeats 0
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualSubtreeClusters20261008
open YMEYM.LowerCompatibleChannels20261008

theorem properCluster_cast_left {m l : ℕ} (hm : l = m) (I : ProperCluster l) :
    (Eq.mp (congrArg ProperCluster hm) I).val.val.1.val = I.val.val.1.val := by
  cases hm
  rfl

theorem properCluster_cast_right {m l : ℕ} (hm : l = m) (I : ProperCluster l) :
    (Eq.mp (congrArg ProperCluster hm) I).val.val.2.val = I.val.val.2.val := by
  cases hm
  rfl

/-- Literal `h = right-left`, `e = m+1-h`, `k = left`; `k=0` and `k=e`
are retained. The whole finite interval is excluded by the actual properness. -/
theorem proper_cluster_fixed_cut_parameters {m : ℕ} (I : ProperCluster m) :
    ∃ (e h : ℕ) (he : 0 < e) (hh : 0 < h) (k : Fin (e+1)) (hm : e+h-1 = m),
      Eq.mp (congrArg ProperCluster hm) (fixedProperCluster he hh k) = I ∧
        e-1 < m ∧ h-1 < m := by
  let a := I.val.val.1.val
  let b := I.val.val.2.val
  have hab : a < b := I.val.property
  have hb : b < m+2 := I.val.val.2.isLt
  have hproper : a ≠ 0 ∨ b ≠ m+1 := I.property
  let h := b-a
  have hh : 0 < h := by dsimp [h]; omega
  have hhm : h ≤ m := by dsimp [h]; omega
  let e := m+1-h
  have he : 0 < e := by dsimp [e]; omega
  have ha : a < e+1 := by dsimp [e,h]; omega
  let k : Fin (e+1) := ⟨a,ha⟩
  have hm : e+h-1=m := by dsimp [e]; omega
  refine ⟨e,h,he,hh,k,hm,?_,by omega,by omega⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · rw [properCluster_cast_left hm]
    rfl
  · rw [properCluster_cast_right hm]
    change a+h=b
    dsimp [h]
    omega

theorem fixed_cut_lower_dimensions {e h : ℕ} (he : 0 < e) (hh : 0 < h) :
    e-1 < e+h-1 ∧ h-1 < e+h-1 := by omega

theorem higher_dimension_weights_negative {m : ℕ} (hm : 3 ≤ m) (w : Fin 3) :
    w.val < m := by have hw := w.isLt; omega

end YMEYM.ProperClusterInduction20261008
end
