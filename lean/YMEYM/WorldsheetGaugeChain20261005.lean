import YMEYM.WorldsheetBCJKN20261005
import YMEYM.WorldsheetBCJSlice20261005

/-! Literal finite open chains with the infinity leg fixed last. The missing
infinity reciprocal is zero; finite row conservation is not a hypothesis. -/

namespace YMEYM.WorldsheetGaugeChain20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetBCJKN20261005
open scoped Topology BigOperators

section Ring
variable {K : Type*} [CommRing K]

def openDen : List K → K
  | [] => 1
  | first::M => chainTail first M

theorem chainTail_split (first : K) (L R : List K) :
    chainTail first (L++R) = chainTail first L*chainTail (lastAt first L) R := by
  induction L generalizing first with
  | nil => simp [chainTail,lastAt]
  | cons b bs ih => simp only [List.cons_append,chainTail,lastAt,ih]; ring

theorem cyclicDen_append_node (first node : K) (M : List K) :
    cyclicDen (first::(M++[node])) =
      chainTail first M*(lastAt first M-node)*(node-first) := by
  rw [cyclicDen,closedTail_prefix]
  simp only [closedTail]
  ring

end Ring

section Field
variable {K : Type*} [Field K]

def openPT (W : List K) : K := (openDen W)⁻¹

theorem chainTail_ne_zero_of_nodup (first : K) (M : List K) (hnd : (first::M).Nodup) :
    chainTail first M ≠ 0 := by
  induction M generalizing first with
  | nil => simp [chainTail]
  | cons b bs ih =>
    rw [chainTail]
    apply mul_ne_zero
    · apply sub_ne_zero.mpr
      intro h
      subst b
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
    · exact ih b (List.nodup_cons.mp hnd).2

theorem chainTail_perm_ofFn_ne_zero {m : ℕ} (z : Fin m → K) (hz : Function.Injective z)
    (first : Fin m) (M : List (Fin m))
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i))) :
    chainTail (z first) (M.map z) ≠ 0 := by
  have hd := List.nodup_ofFn_ofInjective hz
  have hWord : ((first::M).map z).Nodup := (hperm.map z).nodup_iff.mpr (by
    simpa only [List.map_ofFn,Function.comp_def] using hd)
  exact chainTail_ne_zero_of_nodup (z first) (M.map z) (by simpa only [List.map_cons] using hWord)

theorem openPT_insert_prefix (first x y : K) (L R : List K)
    (hbase : chainTail first (L++y::R) ≠ 0)
    (hxp : x-lastAt first L ≠ 0) (hxy : x-y ≠ 0) :
    openPT (first::(L++x::y::R)) =
      openPT (first::(L++y::R))*((x-y)⁻¹-(x-lastAt first L)⁻¹) := by
  have he : lastAt first L-y ≠ 0 := by
    rw [chainTail_split,chainTail] at hbase
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hbase).2).1
  simp only [openPT,openDen,chainTail_split,chainTail,mul_inv_rev]
  have h := congrArg (fun v => (chainTail y R)⁻¹*(chainTail first L)⁻¹*v)
    (reciprocal_edge_insertion _ _ _ hxp hxy he)
  convert h using 1 <;> ring

theorem openPT_insert_end (first x : K) (M : List K) :
    openPT (first::(M++[x])) = -openPT (first::M)*(x-lastAt first M)⁻¹ := by
  simp only [openPT,openDen,chainTail_split,chainTail,mul_one,mul_inv_rev]
  rw [show lastAt first M-x = -(x-lastAt first M) by ring,inv_neg]
  ring

theorem openPT_insert_start (first x : K) (M : List K) :
    openPT (x::first::M) = openPT (first::M)*(x-first)⁻¹ := by
  simp only [openPT,openDen,chainTail,mul_inv_rev]

def gaugeInsertionSum {ι : Type*} (z w : ι → K) (x : K) (first : ι) (M : List ι) : K :=
  ((positionalCuts M).map (fun p => (w first+(p.1.map w).sum)*
    openPT (z first::(p.1.map z++x::p.2.map z)))).sum

theorem positionalCuts_map {ι κ : Type*} (f : ι → κ) (M : List ι) :
    positionalCuts (M.map f) = (positionalCuts M).map (fun p => (p.1.map f,p.2.map f)) := by
  induction M with
  | nil => rfl
  | cons b bs ih => simp [positionalCuts,ih,List.map_map,Function.comp_def]

theorem positionalCuts_length {ι : Type*} (M : List ι) :
    (positionalCuts M).length = M.length+1 := by
  induction M with
  | nil => rfl
  | cons b bs ih => simp [positionalCuts,ih]

theorem positionalCuts_complete {ι : Type*} (L R : List ι) :
    (L,R) ∈ positionalCuts (L++R) := by
  induction L with
  | nil => cases R <;> simp [positionalCuts]
  | cons b L ih =>
    simp only [List.cons_append,positionalCuts,List.mem_cons,List.mem_map]
    exact Or.inr ⟨(L,R),ih,rfl⟩

theorem positionalCuts_mem_iff {ι : Type*} (M L R : List ι) :
    (L,R) ∈ positionalCuts M ↔ L++R=M := by
  constructor
  · exact positionalCuts_spec M (L,R)
  · intro h
    rw [← h]
    exact positionalCuts_complete L R

def infinityValue {ι : Type*} (g : ι → K) : Option ι → K
  | none => 0
  | some i => g i

theorem openPT_insert_cut {ι : Type*} (z : ι → K) (x : K) (first : ι) (M : List ι)
    (p : List ι × List ι) (hp : p ∈ positionalCuts M)
    (hbase : chainTail (z first) (M.map z) ≠ 0)
    (hx : ∀ i ∈ first::M, x-z i ≠ 0) :
    openPT (z first::(p.1.map z++x::p.2.map z)) =
      openPT ((first::M).map z)*
        (infinityValue (fun i => (x-z i)⁻¹) (nextAt none (p.2.map some))-
          (x-z (lastAt first p.1))⁻¹) := by
  have hs := positionalCuts_spec M p hp
  have hprev : lastAt first p.1 ∈ first::M := by
    have h := lastAt_mem first p.1
    rw [← hs]
    simp only [List.mem_cons,List.mem_append] at ⊢
    simp only [List.mem_cons] at h
    tauto
  have hb : chainTail (z first) (p.1.map z++p.2.map z) ≠ 0 := by
    simpa only [← hs,List.map_append] using hbase
  have hw : (first::M).map z = z first::(p.1.map z++p.2.map z) := by
    simp only [← hs,List.map_cons,List.map_append]
  rw [hw]
  cases hR : p.2 with
  | nil =>
    simpa only [hR,List.map_nil,List.append_nil,List.nil_append,nextAt,infinityValue,
      zero_sub,lastAt_map,neg_mul,mul_neg] using openPT_insert_end (z first) x (p.1.map z)
  | cons b bs =>
    have hnext : b ∈ first::M := by simp [← hs,hR]
    simpa only [hR,List.map_cons,List.cons_append,nextAt,infinityValue,lastAt_map] using
      openPT_insert_prefix (z first) x (z b) (p.1.map z) (bs.map z)
        (by simpa only [hR,List.map_cons] using hb)
        (by simpa only [lastAt_map] using hx _ hprev) (hx _ hnext)

theorem infinity_edgeWeightedSum {ι : Type*} (w g : ι → K) (c : K) (first : ι) (M : List ι) :
    ((positionalCuts M).map (fun p => (c+(p.1.map w).sum)*
      (infinityValue g (nextAt none (p.2.map some))-g (lastAt first p.1)))).sum =
      -c*g first-(M.map (fun i => w i*g i)).sum := by
  have h := edgeWeightedSum_telescope (infinityValue w) (infinityValue g) c (some first) none (M.map some)
  simpa only [edgeWeightedSum,positionalCuts_map,List.map_map,Function.comp_def,
    lastAt_map,infinityValue,mul_zero,zero_sub,neg_mul] using! h

theorem gaugeInsertionSum_eq {ι : Type*} (z w : ι → K) (x : K) (first : ι) (M : List ι)
    (hbase : chainTail (z first) (M.map z) ≠ 0)
    (hx : ∀ i ∈ first::M, x-z i ≠ 0) :
    gaugeInsertionSum z w x first M =
      -openPT ((first::M).map z)*((first::M).map (fun i => w i/(x-z i))).sum := by
  have hf : gaugeInsertionSum z w x first M = openPT ((first::M).map z)*
      ((positionalCuts M).map (fun p => (w first+(p.1.map w).sum)*
        (infinityValue (fun i => (x-z i)⁻¹) (nextAt none (p.2.map some))-
          (x-z (lastAt first p.1))⁻¹))).sum := by
    unfold gaugeInsertionSum
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [openPT_insert_cut z x first M p hp hbase hx]
    ring
  rw [hf,infinity_edgeWeightedSum]
  simp only [List.map_cons,List.sum_cons,div_eq_mul_inv]
  ring

def fullInsertionSum {ι : Type*} (z : ι → K) (x : K) (first : ι) (M : List ι) : K :=
  openPT (x::((first::M).map z))+
    ((positionalCuts M).map (fun p => openPT (z first::(p.1.map z++x::p.2.map z)))).sum

/-- Includes the soft-first zero-weight slot, needed for the remaining U(1) class. -/
theorem fullInsertionSum_zero {ι : Type*} (z : ι → K) (x : K) (first : ι) (M : List ι)
    (hbase : chainTail (z first) (M.map z) ≠ 0)
    (hx : ∀ i ∈ first::M, x-z i ≠ 0) : fullInsertionSum z x first M = 0 := by
  have hf : ((positionalCuts M).map (fun p =>
      openPT (z first::(p.1.map z++x::p.2.map z)))).sum =
      -openPT ((first::M).map z)*(x-z first)⁻¹ := by
    have h := infinity_edgeWeightedSum (fun _ : ι => (0:K)) (fun i => (x-z i)⁻¹) 1 first M
    have hs : ((positionalCuts M).map (fun p => openPT (z first::(p.1.map z++x::p.2.map z)))).sum =
        openPT ((first::M).map z)*((positionalCuts M).map (fun p =>
          infinityValue (fun i => (x-z i)⁻¹) (nextAt none (p.2.map some))-
            (x-z (lastAt first p.1))⁻¹)).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      exact openPT_insert_cut z x first M p hp hbase hx
    rw [hs]
    simp at h
    rw [h]
    ring
  unfold fullInsertionSum
  rw [hf,List.map_cons,openPT_insert_start]
  ring

/-- Actual R71 FP at (0,1,u⁻¹), before taking its infinity-gauge limit. -/
theorem fp_literalPT_regular_node (u : K) (hu : u ≠ 0) (first : K) (M : List K) :
    u⁻¹*(1-u⁻¹)*literalPT (first::(M++[u⁻¹])) =
      (u-1)*(chainTail first M*(lastAt first M*u-1)*(1-first*u))⁻¹ := by
  have hden : cyclicDen (first::(M++[u⁻¹])) =
      (u⁻¹)^2*(chainTail first M*(lastAt first M*u-1)*(1-first*u)) := by
    rw [cyclicDen_append_node]
    field_simp
  have hFP : u⁻¹*(1-u⁻¹) = (u⁻¹)^2*(u-1) := by field_simp
  rw [literalPT,hden,hFP,mul_inv_rev]
  have hn : (u⁻¹)^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  calc
    _ = ((u⁻¹)^2*((u⁻¹)^2)⁻¹)*
        ((u-1)*(chainTail first M*(lastAt first M*u-1)*(1-first*u))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]

end Field

open Filter Set Complex

theorem literal_hardFP_zero_one_node (r : ℝ) :
    YMEYM.WorldsheetBCJSlice20261005.hardFP
      (fun i : Fin 3 => if i=0 then 0 else if i=1 then 1 else r) 0 1 2 =
        (r:ℂ)*(1-(r:ℂ)) := by
  norm_num [YMEYM.WorldsheetBCJSlice20261005.hardFP]

/-- Real inverse coordinate tending to zero: the actual FP/cyclic PT tends to
the literal finite-chain inverse, for every finite Q word and no sign choice. -/
theorem infinity_gauge_PT_limit (first : ℂ) (M : List ℂ)
    (hbase : chainTail first M ≠ 0) :
    Tendsto (fun u : ℝ => (u:ℂ)⁻¹*(1-(u:ℂ)⁻¹)*
      literalPT (first::(M++[(u:ℂ)⁻¹]))) (𝓝[≠] (0:ℝ)) (𝓝 (openPT (first::M))) := by
  let D := fun u : ℝ => chainTail first M*(lastAt first M*(u:ℂ)-1)*(1-first*(u:ℂ))
  have hd : ContinuousAt D 0 := by dsimp [D]; fun_prop
  have hD0 : D 0 ≠ 0 := by simpa [D] using neg_ne_zero.mpr hbase
  have hc : ContinuousAt (fun u : ℝ => ((u:ℂ)-1)*(D u)⁻¹) 0 :=
    (Complex.continuous_ofReal.continuousAt.sub_const 1).mul (hd.inv₀ hD0)
  have ht : Tendsto (fun u : ℝ => ((u:ℂ)-1)*(D u)⁻¹)
      (𝓝[≠] (0:ℝ)) (𝓝 (openPT (first::M))) := by
    simpa [D,openPT,openDen] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (fp_literalPT_regular_node (u:ℂ) (ofReal_ne_zero.mpr hu) first M).symm

end
end YMEYM.WorldsheetGaugeChain20261005
