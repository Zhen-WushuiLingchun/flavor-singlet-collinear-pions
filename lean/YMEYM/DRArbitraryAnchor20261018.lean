import YMEYM.DRPureV10Amplitude20261018

/-! Remove the first-position restriction on the retained anchor. The
actual BG induction already permits any position; complete-word Ward
shifts act exactly once on every other body label. No rerooting equality
or candidate-current equality is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureDRTransport20261018
noncomputable section
open Matrix TensorGenerators275 DRFrame
open PureYMDR20261018 PureYMDR20261018.WordSeries
open PureYMDR20261018.CayleyCoefficients PureYMDR20261018.Isotropic
open PureYMDR20261018.ActualRecursion PureYMDR20261018.WardShifts
open PureYMDR20261018.PureAmplitude
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

theorem shifted_any_body (k : ℕ → σ → K) (a l : ℕ) (w : Word)
    (hnd : w.Nodup) (hl : l∉w) (i : ℕ) (hi : i∈w) :
    along (p k) (Function.update (copyPol k a) l anchor) (w.erase a) i=e k a i := by
  have hil : i≠l := fun hh => hl (hh ▸ hi)
  rw [along_apply,Function.update_of_ne hil]
  by_cases hia : i=a
  · subst i
    rw [List.count_eq_zero.mpr hnd.not_mem_erase,Nat.cast_zero,zero_smul,add_zero]
    simp [copyPol,e]
  · rw [List.count_erase_of_ne hia,List.count_eq_one_of_mem hnd hi,Nat.cast_one,one_smul]
    simp only [copyPol,e,hia,↓reduceIte,p,z]
    exact add_comm _ _

theorem actual_copy_any_raw (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (w : Word)
    (hnd : w.Nodup) (ha : a∈w) (hl : l∉w) (ho : w.length%2=1)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hkl : B g (k l) (k l)=0)
    (hcons : mom k (w++[l])=0) (hC : ProperOddReg (B g) (w.map k))
    (hr : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      CayleyTrees.prop (B g) (v.map k)≠0) :
    actualCopy g k a l w= -PureYMDR20261018.CayleySeries.phase w*CayleyTrees.numer (B g) (w.map k) := by
  let ep := Function.update (copyPol k a) l anchor
  have hnull : ∀ i∈w,dot (drMetric (diagonal g)) (p k i) (p k i)=0 := by
    intro i hi; rw [p,dot_phys_phys]; exact hn i hi
  have hlast : dot (drMetric (diagonal g)) (p k l) (p k l)=0 := by
    rw [p,dot_phys_phys]; exact hkl
  have he : dot (drMetric (diagonal g)) (p k l) (ep l)=0 := by
    rw [show ep l=anchor from Function.update_self _ _ _,p,dot_phys_anchor]
  have hc : mom (p k) (w++[l])=0 := by
    rw [phys_mom,hcons]; ext i; cases i <;> simp [phys]
  have hreg : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      dot (drMetric (diagonal g)) (mom (p k) v) (mom (p k) v)≠0 := by
    intro v hv h2 hlt; rw [actual_mass]; exact hr v hv h2 hlt
  have hL : ∀ j∈w.erase a,j∈w ∧ j≠l := by
    intro j hj
    have hjw : j∈w := List.mem_of_mem_erase hj
    exact ⟨hjw,fun hh => hl (hh ▸ hjw)⟩
  have hgauge := ymAmp_along (metric_symmetric g) (p k) ep w l (w.erase a) hnd hL hnull hlast he hc hreg
  have hpol : TensorGenerators275.numer (drMetric (diagonal g)) (p k) (along (p k) ep (w.erase a)) w=
      TensorGenerators275.numer (drMetric (diagonal g)) (p k) (e k a) w := by
    apply TensorWardYM282.numer_congr_pol
    exact shifted_any_body k a l w hnd hl
  have hroot : CayleyTrees.prop (B g) (w.map k)=0 := by
    have hb : mom k w= -k l := by
      rw [mom_append,mom_singleton] at hcons
      exact eq_neg_of_add_eq_zero_left hcons
    change B g (mom k w) (mom k w)=0
    rw [hb]
    simpa only [map_neg,LinearMap.neg_apply,neg_neg] using hkl
  change ymAmp (drMetric (diagonal g)) (p k) ep (w++[l])=_
  rw [←hgauge,ymAmp_append_singleton,hpol,along_last (p k) ep (w.erase a) l (fun j hj => (hL j hj).2)]
  rw [show ep l=anchor from Function.update_self _ _ _]
  exact actual_anchor_null_root g k a w ho (List.count_eq_one_of_mem hnd ha) hn hC hr hroot

/-- An arbitrary retained anchor, with the other anchor amputated last. -/
theorem actual_copy_any_anchor (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (w : Word)
    (_hmin : 3≤w.length) (hnd : w.Nodup) (ha : a∈w) (hl : l∉w) (ho : w.length%2=1)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hkl : B g (k l) (k l)=0)
    (hcons : mom k (w++[l])=0) (hC : ProperOddReg (B g) (w.map k))
    (hr : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      CayleyTrees.prop (B g) (v.map k)≠0) :
    fn (K:=K) (w.length+1)*actualCopy g k a l w=CayleyTrees.numer (B g) (w.map k) := by
  rw [actual_copy_any_raw g k a l w hnd ha hl ho hn hkl hcons hC hr]
  have hf : fn (K:=K) (w.length+1)= -PureYMDR20261018.CayleySeries.phase w := by
    unfold fn PureYMDR20261018.CayleySeries.phase
    rw [show (w.length+1)/2=w.length/2+1 by omega,pow_succ]
    ring
  have hs : PureYMDR20261018.CayleySeries.phase (K:=K) w*PureYMDR20261018.CayleySeries.phase w=1 := by
    unfold PureYMDR20261018.CayleySeries.phase; rw [←mul_pow]; simp
  rw [hf]
  calc
    _ = (PureYMDR20261018.CayleySeries.phase (K:=K) w*PureYMDR20261018.CayleySeries.phase w)*
        CayleyTrees.numer (B g) (w.map k) := by ring
    _ = _ := by rw [hs,one_mul]

end
end YMEYM.PureDRTransport20261018
