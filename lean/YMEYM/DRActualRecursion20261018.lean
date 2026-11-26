import YMEYM.DRCoupledEquations20261018
import YMEYM.DRIsotropicVertices20261018

/-! Comparison to the literal275 recursion. The structural child equalities
below are induction hypotheses only; the final current theorem discharges
them for every shorter actual word. One anchor is counted by position. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.ActualRecursion
noncomputable section
open Matrix TensorGenerators275 TensorWardYM282 DRFrame
open WordSeries CayleyTrees CayleyRowIdentity CayleyShuffleReverse
open CayleyCoefficients Coupled Isotropic
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def p (k : ℕ → σ → K) : ℕ → DRIndex σ → K := fun i => phys (k i)
def e (k : ℕ → σ → K) (a : ℕ) : ℕ → DRIndex σ → K :=
  fun i => if i=a then anchor else z (k i)
def model (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) : DRIndex σ → K :=
  if a∈w then Y g k a w • anchor else z (X g k w)

theorem phys_mom (k : ℕ → σ → K) (w : Word) : mom (p k) w=phys (mom k w) := by
  induction w with
  | nil => ext i; cases i <;> simp [mom,phys]
  | cons i w ih =>
    change p k i+mom (p k) w=phys (k i+mom k w)
    rw [ih]
    ext j
    cases j with
    | inl j => simp [p,phys]
    | inr j => cases j <;> simp [p,phys]

theorem dot_phys_phys (g : σ → K) (a b : σ → K) :
    dot (drMetric (Matrix.diagonal g)) (phys a) (phys b)=B g a b := by
  rw [dot_dr]
  simp only [phys,zero_mul,add_zero,TensorGenerators275.dot]
  rw [B,Matrix.toBilin'_apply']
  change a ⬝ᵥ diagonal g *ᵥ b-(fun _ => (0 : K)) ⬝ᵥ diagonal g *ᵥ (fun _ => (0 : K))=
    a ⬝ᵥ diagonal g *ᵥ b
  have hz : ((fun _ : σ => (0 : K)) ⬝ᵥ diagonal g *ᵥ (fun _ => (0 : K)))=0 := by
    change dot (diagonal g) 0 0=0
    exact dot_zero_left _ _
  rw [hz,sub_zero]

theorem dot_diag (g : σ → K) (a b : σ → K) : dot (diagonal g) a b=B g a b := by
  rw [B,Matrix.toBilin'_apply']
  rfl

theorem actual_mass (g : σ → K) (k : ℕ → σ → K) (w : Word) :
    dot (drMetric (diagonal g)) (mom (p k) w) (mom (p k) w)=CayleyTrees.prop (B g) (w.map k) := by
  rw [phys_mom,dot_phys_phys]
  rfl

def zMap : (σ → K) →ₗ[K] (DRIndex σ → K) where
  toFun := z
  map_add' := z_add
  map_smul' := z_smul

theorem z_sum2 (w : Word) (f : Word → Word → σ → K) :
    sum2 w (fun u v => z (f u v))=z (sum2 w f) := by
  exact (sum2_map_hom (zMap (K:=K) (σ:=σ)).toAddMonoidHom w f).symm

theorem anchor_sum2 (w : Word) (f : Word → Word → K) :
    sum2 w (fun u v => f u v • (anchor : DRIndex σ → K))=sum2 w f • anchor := by
  exact (sum2_map_hom (LinearMap.toSpanSingleton K (DRIndex σ → K) anchor).toAddMonoidHom w f).symm

theorem model_numer (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (hc : w.count a≤1) :
    numerWith (drMetric (diagonal g)) (p k) (model g k a) w=
      if a∈w then scalarNumer g k a w • anchor else z (vectorNumer g k w) := by
  rw [numerWith_eq_sums]
  have ht : sum3 w (fun u v r => tri (drMetric (diagonal g))
      (model g k a u) (model g k a v) (model g k a r))=0 := by
    rw [sum3_congr (g:=fun _ _ _ => (0 : DRIndex σ → K)),sum3_zero]
    intro u v r huv hu hv hr
    have hcnt : u.count a+v.count a+r.count a≤1 := by
      rw [←List.count_append,←List.count_append,huv]
      exact hc
    by_cases hau : a∈u
    · by_cases hav : a∈v
      · have h1 := List.count_pos_iff.mpr hau
        have h2 := List.count_pos_iff.mpr hav
        omega
      · by_cases har : a∈r
        · have h1 := List.count_pos_iff.mpr hau
          have h2 := List.count_pos_iff.mpr har
          omega
        · simp only [model,hau,hav,har,↓reduceIte]
          exact ternary_anchor_left (diagonal g) (Y g k a u) (X g k v) (X g k r)
    · by_cases hav : a∈v
      · by_cases har : a∈r
        · have h1 := List.count_pos_iff.mpr hav
          have h2 := List.count_pos_iff.mpr har
          omega
        · simp only [model,hau,hav,har,↓reduceIte]
          exact ternary_anchor_middle (diagonal g) (Y g k a v) (X g k u) (X g k r)
      · by_cases har : a∈r
        · simp only [model,hau,hav,har,↓reduceIte]
          exact ternary_anchor_right (diagonal g) (Y g k a r) (X g k u) (X g k v)
        · simp only [model,hau,hav,har,↓reduceIte]
          exact ternary_z (diagonal g) (X g k u) (X g k v) (X g k r)
  rw [ht,add_zero]
  by_cases ha : a∈w
  · rw [if_pos ha]
    unfold scalarNumer
    rw [←anchor_sum2]
    apply sum2_congr
    intro u v huv hu hv
    have hcnt : u.count a+v.count a≤1 := by rw [←List.count_append,huv]; exact hc
    rw [phys_mom,phys_mom]
    by_cases hau : a∈u
    · have hav : a∉v := by
        intro hh
        have h1 := List.count_pos_iff.mpr hau
        have h2 := List.count_pos_iff.mpr hh
        omega
      simp only [model,hau,hav,↓reduceIte,binary_anchor_z,Y_zero_of_not_mem g k a v hav,
        mul_zero,zero_sub,dot_diag]
      congr 1
      ring
    · have hav : a∈v := by
        rw [←huv,List.mem_append] at ha
        exact ha.resolve_left hau
      simp only [model,hau,hav,↓reduceIte,binary_z_anchor,Y_zero_of_not_mem g k a u hau,
        zero_mul,sub_zero,dot_diag]
      congr 1
      ring
  · rw [if_neg ha]
    unfold vectorNumer
    rw [←z_sum2]
    apply sum2_congr
    intro u v huv hu hv
    have hau : a∉u := fun hh => ha (huv ▸ List.mem_append_left _ hh)
    have hav : a∉v := fun hh => ha (huv ▸ List.mem_append_right _ hh)
    simp only [model,hau,hav,↓reduceIte,phys_mom,binary_z_z,dot_diag]
    congr 1
    simp only [smul_sub,smul_smul]

theorem numer_congr_children (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (hj : ∀ v,v <:+: w → v≠[] → v.length<w.length →
      current (drMetric (diagonal g)) (p k) (e k a) v=model g k a v) :
    TensorGenerators275.numer (drMetric (diagonal g)) (p k) (e k a) w=
      numerWith (drMetric (diagonal g)) (p k) (model g k a) w := by
  rw [TensorGenerators275.numer,numerWith_eq_sums,numerWith_eq_sums]
  congr 1
  · apply sum2_congr
    intro u v huv hu hv
    obtain ⟨⟨huw,hul⟩,⟨hvw,hvl⟩⟩ := split2_facts huv hu hv
    rw [hj u huw hu hul,hj v hvw hv hvl]
  · apply sum3_congr
    intro u v r huv hu hv hr
    obtain ⟨⟨huw,hul⟩,⟨hvw,hvl⟩,⟨hrw,hrl⟩⟩ := split3_facts huv hu hv hr
    rw [hj u huw hu hul,hj v hvw hv hvl,hj r hrw hr hrl]

theorem map_infix (k : ℕ → σ → K) {v w : Word} (hv : v <:+: w) :
    v.map k <:+: w.map k := by
  obtain ⟨l,r,hlr⟩ := hv
  exact ⟨l.map k,r.map k,by simpa [List.map_append] using congrArg (List.map k) hlr⟩

theorem X_nil (g : σ → K) (k : ℕ → σ → K) : X g k []=0 := by
  ext mu
  simp [X,A,Coefficients.Avec]

theorem z_zero : z (0 : σ → K)=0 := by
  ext i
  cases i with
  | inl i => simp [z,phys,copy]
  | inr i => cases i <;> simp [z,phys,copy]

/-- Joint dictionary, proved from actual275 by strong word induction.
Every inverted actual word mass is nonzero; no root-null current is used. -/
theorem current_model (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (hc : w.count a≤1) (hn : ∀ i∈w,B g (k i) (k i)=0)
    (hC : OddReg (B g) (w.map k))
    (hr : ∀ v : Word,v <:+: w → 2≤v.length → CayleyTrees.prop (B g) (v.map k)≠0) :
    current (drMetric (diagonal g)) (p k) (e k a) w=model g k a w := by
  have allwords : ∀ n (w : Word),w.length=n → w.count a≤1 →
      (∀ i∈w,B g (k i) (k i)=0) → OddReg (B g) (w.map k) →
      (∀ v : Word,v <:+: w → 2≤v.length → CayleyTrees.prop (B g) (v.map k)≠0) →
      current (drMetric (diagonal g)) (p k) (e k a) w=model g k a w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hcount hnull hcreg hreg
      rcases Nat.lt_or_ge w.length 2 with hsmall|hbig
      · rcases w with _|⟨i,_|⟨j,tail⟩⟩
        · rw [current_nil,model,if_neg (by simp),X_nil,z_zero]
        · rw [current_singleton]
          by_cases hi : i=a
          · simp [model,e,hi,Y_singleton]
          · simp [model,e,hi,Ne.symm hi,X_singleton]
        · simp at hsmall
      · have hj : ∀ v,v <:+: w → v≠[] → v.length<w.length →
            current (drMetric (diagonal g)) (p k) (e k a) v=model g k a v := by
          intro v hv _ hlt
          apply ih v.length (by omega) v rfl
          · exact le_trans (List.Sublist.count_le a hv.sublist) hcount
          · exact fun i hi => hnull i (hv.subset hi)
          · exact OddReg.mono (B g) hcreg (map_infix k hv)
          · exact fun u hu h2 => hreg u (hu.trans hv) h2
        have hs := hreg w (List.infix_refl w) hbig
        rw [current_of_two_le _ _ _ hbig,actual_mass,numer_congr_children g k a w hj,
          model_numer g k a w hcount]
        by_cases ha : a∈w
        · rw [if_pos ha,model,if_pos ha,←scalar_regular g k a w hnull hcreg,smul_smul]
          congr 1
          field_simp
        · rw [if_neg ha,model,if_neg ha,←vector_regular g k w hnull hcreg,←z_smul,smul_smul,
            inv_mul_cancel₀ hs,one_smul]
  exact allwords w.length w rfl hc hn hC hr

/-- The actual literal275 single-anchor source equals the phased Cayley
numerator at a null root. All recursive hypotheses above are discharged. -/
theorem actual_anchor_null_root (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (ho : w.length%2=1) (hc : w.count a=1)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hC : ProperOddReg (B g) (w.map k))
    (hr : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      CayleyTrees.prop (B g) (v.map k)≠0)
    (hroot : CayleyTrees.prop (B g) (w.map k)=0) :
    dot (drMetric (diagonal g))
      (TensorGenerators275.numer (drMetric (diagonal g)) (p k) (e k a) w) anchor=
      -CayleySeries.phase w*CayleyTrees.numer (B g) (w.map k) := by
  have hj : ∀ v,v <:+: w → v≠[] → v.length<w.length →
      current (drMetric (diagonal g)) (p k) (e k a) v=model g k a v := by
    intro v hv _ hlt
    apply current_model g k a v
    · exact le_trans (List.Sublist.count_le a hv.sublist) (by omega)
    · exact fun i hi => hn i (hv.subset hi)
    · exact hC.infix (B g) (map_infix k hv) (by simpa using hlt)
    · intro u hu h2
      exact hr u (hu.trans hv) h2 (lt_of_le_of_lt hu.length_le hlt)
  have ha : a∈w := List.count_pos_iff.mp (by omega)
  rw [numer_congr_children g k a w hj,model_numer g k a w (by omega),if_pos ha,
    dot_smul_left,dot_anchor_anchor,mul_one,scalar_null_root g k a w ho hc hn hC hroot]

end
end YMEYM.PureYMDR20261018.ActualRecursion
