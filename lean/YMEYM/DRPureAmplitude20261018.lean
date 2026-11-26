import YMEYM.DRActualRecursion20261018
import YMEYM.DRWardShifts20261018

/-! The actual rooted two-anchor/copy YM amplitude, with its f_n phase.
Every proper YM denominator and the pure Cayley denominator domain is
explicit. The full external list is null and conserved. No amplitude
equality, target EOM or same-level induction conclusion is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.PureAmplitude
noncomputable section
open Matrix TensorGenerators275 TensorWardYM282 DRFrame
open WordSeries CayleyTrees CayleyRowIdentity CayleyShuffleReverse
open CayleyCoefficients Coupled Isotropic ActualRecursion WardShifts
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def copyPol (k : ℕ → σ → K) (a : ℕ) : ℕ → DRIndex σ → K :=
  fun i => if i=a then anchor else copy (k i)
def actualCopy (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (w : Word) : K :=
  ymAmp (drMetric (diagonal g)) (p k) (Function.update (copyPol k a) l anchor) (w++[l])
def fn (n : ℕ) : K := (-1 : K)^(n/2)

theorem metric_symmetric (g : σ → K) : (drMetric (diagonal g)).IsSymm := by
  ext i j
  cases i with
  | inl i => cases j with
    | inl j =>
      by_cases hij : i=j
      · subst j; simp [drMetric,Matrix.transpose_apply,diagonal]
      · simp [drMetric,Matrix.transpose_apply,diagonal,hij,Ne.symm hij]
    | inr j => cases j <;> simp [drMetric,Matrix.transpose_apply]
  | inr i => cases i with
    | inl i => cases j with
      | inl j => simp [drMetric,Matrix.transpose_apply]
      | inr j => cases j with
        | inl j =>
          by_cases hij : i=j
          · subst j; simp [drMetric,Matrix.transpose_apply,diagonal]
          · simp [drMetric,Matrix.transpose_apply,diagonal,hij,Ne.symm hij]
        | inr j => simp [drMetric,Matrix.transpose_apply]
    | inr i => cases j with
      | inl j => simp [drMetric,Matrix.transpose_apply]
      | inr j => cases j <;> simp [drMetric,Matrix.transpose_apply]

theorem shifted_body (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (tail : Word)
    (hnd : (a::tail).Nodup) (hl : l∉a::tail) (i : ℕ) (hi : i∈a::tail) :
    along (p k) (Function.update (copyPol k a) l anchor) tail i=e k a i := by
  have hil : i≠l := fun hh => hl (hh ▸ hi)
  rw [along_apply,Function.update_of_ne hil]
  have ha : a∉tail := (List.nodup_cons.mp hnd).1
  have ht : tail.Nodup := (List.nodup_cons.mp hnd).2
  by_cases hia : i=a
  · subst i
    rw [List.count_eq_zero.mpr ha,Nat.cast_zero,zero_smul,add_zero]
    simp [copyPol,e]
  · have hit : i∈tail := (List.mem_cons.mp hi).resolve_left hia
    rw [List.count_eq_one_of_mem ht hit,Nat.cast_one,one_smul]
    simp only [copyPol,e,hia,↓reduceIte,p,z]
    exact add_comm _ _

/-- Raw actual YM DR, after actual complete-word Ward shifts and actual BG
induction. The null root contributes its numerator; it is never inverted. -/
theorem actual_copy_raw (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (tail : Word)
    (hnd : (a::tail).Nodup) (hl : l∉a::tail) (ho : (a::tail).length%2=1)
    (hn : ∀ i∈a::tail,B g (k i) (k i)=0) (hkl : B g (k l) (k l)=0)
    (hcons : mom k ((a::tail)++[l])=0)
    (hC : ProperOddReg (B g) ((a::tail).map k))
    (hr : ∀ v : Word,v <:+: a::tail → 2≤v.length → v.length<(a::tail).length →
      CayleyTrees.prop (B g) (v.map k)≠0) :
    actualCopy g k a l (a::tail)=
      -CayleySeries.phase (a::tail)*CayleyTrees.numer (B g) ((a::tail).map k) := by
  let w := a::tail
  let ep := Function.update (copyPol k a) l anchor
  have hnull : ∀ i∈w,dot (drMetric (diagonal g)) (p k i) (p k i)=0 := by
    intro i hi
    rw [p,dot_phys_phys]
    exact hn i hi
  have hlast : dot (drMetric (diagonal g)) (p k l) (p k l)=0 := by
    rw [p,dot_phys_phys]
    exact hkl
  have he : dot (drMetric (diagonal g)) (p k l) (ep l)=0 := by
    rw [show ep l=anchor from Function.update_self _ _ _,p,dot_phys_anchor]
  have hc : mom (p k) (w++[l])=0 := by
    rw [phys_mom,hcons]
    ext i; cases i <;> simp [phys]
  have hreg : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      dot (drMetric (diagonal g)) (mom (p k) v) (mom (p k) v)≠0 := by
    intro v hv h2 hlt
    rw [actual_mass]
    exact hr v hv h2 hlt
  have hL : ∀ j∈tail,j∈w ∧ j≠l := by
    intro j hj
    have hjw : j∈w := List.mem_cons_of_mem _ hj
    exact ⟨hjw,fun hh => hl (hh ▸ hjw)⟩
  have hgauge := ymAmp_along (metric_symmetric g) (p k) ep w l tail hnd hL hnull hlast he hc hreg
  have hpol : TensorGenerators275.numer (drMetric (diagonal g)) (p k) (along (p k) ep tail) w=
      TensorGenerators275.numer (drMetric (diagonal g)) (p k) (e k a) w := by
    apply numer_congr_pol
    exact shifted_body g k a l tail hnd hl
  have hroot : CayleyTrees.prop (B g) (w.map k)=0 := by
    have hb : mom k w= -k l := by
      rw [mom_append,mom_singleton] at hcons
      exact eq_neg_of_add_eq_zero_left hcons
    change B g (mom k w) (mom k w)=0
    rw [hb]
    simpa only [map_neg,LinearMap.neg_apply,neg_neg] using hkl
  change ymAmp (drMetric (diagonal g)) (p k) ep (w++[l])=_
  rw [←hgauge,ymAmp_append_singleton,hpol,along_last (p k) ep tail l (fun j hj => (hL j hj).2)]
  rw [show ep l=anchor from Function.update_self _ _ _]
  exact actual_anchor_null_root g k a w ho (List.count_eq_one_of_mem hnd (by simp [w])) hn hC hr hroot

/-- The normalized actual two-anchor/copy DR amplitude equals the literal
Cayley generator, for every even external multiplicity n>=4 in this domain. -/
theorem actual_copy_eq_cayley (g : σ → K) (k : ℕ → σ → K) (a l : ℕ) (tail : Word)
    (_hmin : 3≤(a::tail).length) (hnd : (a::tail).Nodup) (hl : l∉a::tail)
    (ho : (a::tail).length%2=1)
    (hn : ∀ i∈a::tail,B g (k i) (k i)=0) (hkl : B g (k l) (k l)=0)
    (hcons : mom k ((a::tail)++[l])=0)
    (hC : ProperOddReg (B g) ((a::tail).map k))
    (hr : ∀ v : Word,v <:+: a::tail → 2≤v.length → v.length<(a::tail).length →
      CayleyTrees.prop (B g) (v.map k)≠0) :
    fn (K:=K) ((a::tail).length+1)*actualCopy g k a l (a::tail)=
      CayleyTrees.numer (B g) ((a::tail).map k) := by
  rw [actual_copy_raw g k a l tail hnd hl ho hn hkl hcons hC hr]
  have hf : fn (K:=K) ((a::tail).length+1)= -CayleySeries.phase (a::tail) := by
    unfold fn CayleySeries.phase
    rw [show ((a::tail).length+1)/2=(a::tail).length/2+1 by omega,pow_succ]
    ring
  have hs : CayleySeries.phase (K:=K) (a::tail)*CayleySeries.phase (a::tail)=1 := by
    unfold CayleySeries.phase
    rw [←mul_pow]
    simp
  rw [hf]
  calc
    _ = (CayleySeries.phase (K:=K) (a::tail)*CayleySeries.phase (a::tail))*
        CayleyTrees.numer (B g) ((a::tail).map k) := by ring
    _ = _ := by rw [hs,one_mul]

end
end YMEYM.PureYMDR20261018.PureAmplitude
