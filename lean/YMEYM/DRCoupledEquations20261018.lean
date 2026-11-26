import YMEYM.DRCayleyCoefficients20261018
import YMEYM.TensorWardYM282Gauge

/-! The concrete Cayley-derived zero/one-anchor currents solve the same
quadratic equations as literal275 on every regular word. At a null root
the scalar source is evaluated without solving a divided root equation. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.Coupled
noncomputable section
open Matrix TensorGenerators275 TensorWardYM282 WordSeries Maurer
open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse
open Coefficients CayleyCoefficients
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def scalarNumer (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) : K :=
  sum2 w fun u v => 2*(B g (X g k u) (mom k v)*Y g k a v-
    Y g k a u*B g (X g k v) (mom k u))
def vectorNumer (g : σ → K) (k : ℕ → σ → K) (w : Word) : σ → K :=
  sum2 w fun u v => (2 : K) • (B g (X g k u) (mom k v) • X g k v-
    B g (X g k v) (mom k u) • X g k u)
def scalarRaw (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) : K :=
  sum2 w fun u v => B g (A g k u) (mom k v)*O g k a v-
    O g k a u*B g (A g k v) (mom k u)
def vectorRaw (g : σ → K) (k : ℕ → σ → K) (w : Word) : σ → K :=
  sum2 w fun u v => B g (A g k u) (mom k v) • A g k v-
    B g (A g k v) (mom k u) • A g k u

theorem scalar_twice (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) :
    2*scalarNumer g k a w=scalarRaw g k a w := by
  unfold scalarNumer scalarRaw
  change (AddMonoidHom.mulLeft (2 : K)) (sum2 w _) = _
  rw [sum2_map_hom]
  apply sum2_congr
  intro u v _ _ _
  change 2*(2*(B g (X g k u) (mom k v)*Y g k a v-
    Y g k a u*B g (X g k v) (mom k u)))=_
  simp only [X,Y,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

theorem vector_twice (g : σ → K) (k : ℕ → σ → K) (w : Word) :
    (2 : K) • vectorNumer g k w=vectorRaw g k w := by
  unfold vectorNumer vectorRaw
  change (DistribSMul.toAddMonoidHom (σ → K) (2 : K)) (sum2 w _)=_
  rw [sum2_map_hom (DistribSMul.toAddMonoidHom (σ → K) (2 : K))]
  apply sum2_congr
  intro u v _ _ _
  change (2 : K) • ((2 : K) •
    (B g (X g k u) (mom k v) • X g k v-B g (X g k v) (mom k u) • X g k u))=_
  ext mu
  simp only [X,map_smul,LinearMap.smul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp

def evalHom (rho : σ) : (σ → K) →+ K where
  toFun f := f rho
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum2_apply (w : Word) (f : Word → Word → σ → K) (rho : σ) :
    sum2 w f rho=sum2 w (fun u v => f u v rho) := by
  unfold sum2
  generalize splits2 w=L
  induction L with
  | nil => rfl
  | cons uv L ih => simpa only [List.map_cons,List.sum_cons,Pi.add_apply] using congrArg (fun x => f uv.1 uv.2 rho+x) ih

theorem scalar_raw_components (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) :
    scalarRaw g k a w=sum2 w (fun u v => ∑ mu,g mu*(
      A g k u mu*(weight (fun i => k i mu) v*O g k a v)-
        (weight (fun i => k i mu) u*O g k a u)*A g k v mu)) := by
  unfold scalarRaw
  apply sum2_congr
  intro u v _ _ _
  simp only [B_apply,weight_mom,Finset.sum_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro mu _ <;> ring

theorem vector_raw_components (g : σ → K) (k : ℕ → σ → K) (w : Word) (rho : σ) :
    vectorRaw g k w rho=sum2 w (fun u v => ∑ mu,g mu*(
      A g k u mu*(weight (fun i => k i mu) v*A g k v rho)-
        (weight (fun i => k i mu) u*A g k u rho)*A g k v mu)) := by
  unfold vectorRaw
  rw [sum2_apply]
  apply sum2_congr
  intro u v _ _ _
  simp only [evalHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,B_apply,
    weight_mom,Finset.sum_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro mu _ <;> ring

theorem scalar_master_concrete (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) :
    prop (B g) (w.map k)*O g k a w-scalarRaw g k a w=
      (w.count a : K)*E g k w+
      sum2 w (fun u v => E g k u*O g k a v-O g k a u*E g k v) := by
  have h := scalar_full (CayleySeries.U (B g) k) (CayleySeries.Uinv (B g) k)
    (CayleySeries.inverse_right (B g) k) (CayleySeries.inverse_left (B g) k) g k (mark a) w
  rw [scalar_raw_components]
  simpa only [mass_eq_prop,A,O,←E_eq_divergence,mark_weight] using h

theorem vector_master_concrete (g : σ → K) (k : ℕ → σ → K) (w : Word) (rho : σ) :
    prop (B g) (w.map k)*A g k w rho-mom k w rho*E g k w=
      sum2 w (fun u v => E g k u*A g k v rho-A g k u rho*E g k v)+vectorRaw g k w rho := by
  have h := vector_full (CayleySeries.U (B g) k) (CayleySeries.Uinv (B g) k)
    (CayleySeries.inverse_right (B g) k) (CayleySeries.inverse_left (B g) k) g k w rho
  rw [vector_raw_components]
  simpa only [mass_eq_prop,A,←E_eq_divergence,weight_mom] using h

theorem scalar_proper_residual_zero (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : ProperOddReg (B g) (w.map k)) :
    sum2 w (fun u v => E g k u*O g k a v-O g k a u*E g k v)=0 := by
  rw [sum2_congr (g:=fun _ _ => (0 : K)),sum2_zero]
  intro u v huv hu hv
  obtain ⟨⟨huw,hul⟩,⟨hvw,hvl⟩⟩ := split2_facts huv hu hv
  rw [E_proper_zero g k w hn hr u huw hul,E_proper_zero g k w hn hr v hvw hvl]
  ring

/-- Actual scalar quadratic source at a null amputated root. The root
current itself is not divided, cancelled or assumed to satisfy the EOM. -/
theorem scalar_null_root (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (ho : w.length%2=1) (hc : w.count a=1)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : ProperOddReg (B g) (w.map k))
    (hroot : prop (B g) (w.map k)=0) :
    scalarNumer g k a w= -CayleySeries.phase w*CayleyTrees.numer (B g) (w.map k) := by
  have h := scalar_master_concrete g k a w
  rw [hroot,zero_mul,hc,Nat.cast_one,one_mul,
    scalar_proper_residual_zero g k a w hn hr,add_zero,E_root g k w ho hn hr hroot] at h
  have ht := scalar_twice g k a w
  linear_combination (ht-h)/2

theorem scalar_regular (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : OddReg (B g) (w.map k)) :
    prop (B g) (w.map k)*Y g k a w=scalarNumer g k a w := by
  have hp : ProperOddReg (B g) (w.map k) := fun c hc _ ho h3 => hr c hc ho h3
  have h := scalar_master_concrete g k a w
  rw [E_zero g k w hn hr,scalar_proper_residual_zero g k a w hn hp,mul_zero,
    zero_add,sub_eq_zero] at h
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  rw [scalar_twice,←h]
  unfold Y
  field_simp

theorem vector_regular (g : σ → K) (k : ℕ → σ → K) (w : Word)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : OddReg (B g) (w.map k)) :
    prop (B g) (w.map k) • X g k w=vectorNumer g k w := by
  have hp : ProperOddReg (B g) (w.map k) := fun c hc _ ho h3 => hr c hc ho h3
  ext rho
  have h := vector_master_concrete g k w rho
  have hz : sum2 w (fun u v => E g k u*A g k v rho-A g k u rho*E g k v)=0 := by
    rw [sum2_congr (g:=fun _ _ => (0 : K)),sum2_zero]
    intro u v huv hu hv
    obtain ⟨⟨huw,hul⟩,⟨hvw,hvl⟩⟩ := split2_facts huv hu hv
    rw [E_proper_zero g k w hn hp u huw hul,E_proper_zero g k w hn hp v hvw hvl]
    ring
  rw [E_zero g k w hn hr,mul_zero,sub_zero,hz,zero_add] at h
  have ht := congrFun (vector_twice g k w) rho
  change 2*vectorNumer g k w rho=vectorRaw g k w rho at ht
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  change 2*(prop (B g) (w.map k)*((2 : K)⁻¹*A g k w rho))=
    2*vectorNumer g k w rho
  rw [ht,←h]
  field_simp

theorem X_singleton (g : σ → K) (k : ℕ → σ → K) (i : ℕ) : X g k [i]=k i := by
  ext mu
  simp only [X,A_eq,List.map_singleton,List.reverse_singleton,lvec_eq,
    phiVec_singleton,phi_singleton,CayleySeries.phase,List.length_singleton,
    show (1 : ℕ)/2=0 by omega,pow_zero,one_smul,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,total,
    List.sum_cons,List.sum_nil,add_zero]
  field_simp
  ring

theorem Y_singleton (g : σ → K) (k : ℕ → σ → K) (a i : ℕ) :
    Y g k a [i]=if i=a then 1 else 0 := by
  change (2 : K)⁻¹*WordSeries.conv
    (diff (mark a) (CayleySeries.U (B g) k)).coeff (CayleySeries.Uinv (B g) k).coeff [i]=_
  simp [WordSeries.conv,diff,weight,CayleySeries.U,CayleySeries.Uinv,
    CayleySeries.phase,u,ubar,phi_singleton,mark]

theorem Y_zero_of_not_mem (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word)
    (ha : a∉w) : Y g k a w=0 := by
  unfold Y O Om Maurer.omega
  rw [coeff_mul,conv_eq_cuts]
  have hz : ((cuts w).map fun ab =>
      (diff (mark a) (CayleySeries.U (B g) k)).coeff ab.1*
        (CayleySeries.Uinv (B g) k).coeff ab.2).sum=0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hx
    have hp : a∉ab.1 := by
      intro hm
      exact ha ((mem_cuts.mp hab) ▸ List.mem_append_left _ hm)
    rw [coeff_diff,mark_weight,List.count_eq_zero.mpr hp,Nat.cast_zero,zero_mul,zero_mul]
  rw [hz,mul_zero]

end
end YMEYM.PureYMDR20261018.Coupled
