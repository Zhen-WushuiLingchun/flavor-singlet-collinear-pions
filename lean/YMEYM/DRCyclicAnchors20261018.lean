import YMEYM.DRArbitraryAnchor20261018
import YMEYM.DRCayleyCyclic20261018

/-! Arbitrary two-anchor positions in a complete actual YM word. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureDRTransport20261018
noncomputable section
open Matrix TensorGenerators275 DRFrame
open PureYMDR20261018 PureYMDR20261018.WordSeries
open PureYMDR20261018.CayleyCoefficients PureYMDR20261018.Isotropic
open PureYMDR20261018.ActualRecursion PureYMDR20261018.PureAmplitude
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

/-- The common cyclic proper-YM domain: only lengths 2 through N-2.
The amputated N-1 block and whole conserved word are never inverted. -/
def CyclicYMReg (g : σ → K) (k : ℕ → σ → K) (W : Word) : Prop :=
  ∀ (n : ℕ) (v : Word),v <:+: W.rotate n → 2≤v.length → v.length+2≤W.length →
    CayleyTrees.prop (B g) (v.map k)≠0

/-- The literal actual275 amplitude with two independently placed anchors. -/
def twoAnchorYM (g : σ → K) (k : ℕ → σ → K) (a b : ℕ) (W : Word) : K :=
  ymAmp (drMetric (diagonal g)) (p k) (Function.update (copyPol k a) b anchor) W

theorem twoAnchor_transverse (g : σ → K) (k : ℕ → σ → K) (a b i : ℕ) :
    dot (drMetric (diagonal g)) (p k i) (Function.update (copyPol k a) b anchor i)=0 := by
  by_cases hib : i=b
  · subst i; rw [Function.update_self,p,dot_phys_anchor]
  · rw [Function.update_of_ne hib]
    by_cases hia : i=a
    · simp only [copyPol,hia,↓reduceIte,p,dot_phys_anchor]
    · simp only [copyPol,hia,↓reduceIte,p]
      simp [drMetric,phys,copy,TensorGenerators275.dot,Matrix.mulVec,dotProduct]

theorem exists_anchor_last (W : Word) (b : ℕ) (hb : b∈W) :
    ∃ (r : ℕ) (w : Word), W.rotate r=w++[b] := by
  obtain ⟨s,t,hs⟩ := List.mem_iff_append.mp hb
  refine ⟨(s++[b]).length,t++s,?_⟩
  rw [hs,show s++b::t=(s++[b])++t by simp only [List.append_assoc,List.singleton_append]]
  simpa only [List.append_assoc] using List.rotate_append_length_eq (s++[b]) t

/-- Every pair of distinct anchor labels, every external root and every
even multiplicity. Actual YM and actual Cayley rerooting discharge both
rotation equalities; neither is a premise of the result. -/
theorem actual_two_anchors_eq_cayley (g : σ → K) (k : ℕ → σ → K)
    (a b : ℕ) (W : Word) (hmin : 4≤W.length) (hnd : W.Nodup)
    (ha : a∈W) (hb : b∈W) (hab : a≠b) (heven : W.length%2=0)
    (hn : ∀ i∈W,B g (k i) (k i)=0) (hcons : mom k W=0)
    (hr : CyclicYMReg g k W) :
    fn (K:=K) W.length*twoAnchorYM g k a b W=cayleyAmp (B g) k W := by
  obtain ⟨r,w,hrot⟩ := exists_anchor_last W b hb
  have hlen : W.length=w.length+1 := by
    have h := congrArg List.length hrot
    simpa only [List.length_rotate,List.length_append,List.length_singleton] using h
  have hndr : (w++[b]).Nodup := by rw [←hrot]; exact List.nodup_rotate.mpr hnd
  have hndw := (List.nodup_append.mp hndr).1
  have hbw : b∉w := fun h => (List.nodup_append.mp hndr).2.2 b h b (by simp) rfl
  have haw : a∈w := by
    have h : a∈w++[b] := by rw [←hrot]; exact List.mem_rotate.mpr ha
    simpa only [List.mem_append,List.mem_singleton,hab,false_or,or_false] using h
  have hnR : ∀ i∈w++[b],B g (k i) (k i)=0 := by
    intro i hi
    apply hn i
    rw [←hrot] at hi
    exact List.mem_rotate.mp hi
  have hcR : mom k (w++[b])=0 := by
    rw [←hrot,ActualVectorCyclic283.mom_rotate,hcons]
  have hrw : ∀ v : Word,v <:+: w → 2≤v.length → v.length<w.length →
      CayleyTrees.prop (B g) (v.map k)≠0 := by
    intro v hv h2 hlt
    apply hr r v
    · rw [hrot]; exact hv.trans ⟨[],[b],rfl⟩
    · exact h2
    · omega
  have hC : ProperOddReg (B g) (w.map k) := by
    intro c hc hlt _ho h3
    obtain ⟨v,hv,rfl⟩ := List.infix_map_iff.mp hc
    exact hrw v hv (by simpa only [List.length_map] using (show 2≤(v.map k).length by omega))
      (by simpa only [List.length_map] using hlt)
  have hYMr := ActualVectorCyclic283.ymAmp_rotate (metric_symmetric g) (p k)
    (Function.update (copyPol k a) b anchor) W
    (fun i hi => by rw [p,dot_phys_phys]; exact hn i hi)
    (fun i _ => twoAnchor_transverse g k a b i)
    (by rw [phys_mom,hcons]; ext i; cases i <;> simp [phys])
    (fun n v hv h2 hlt => by rw [actual_mass]; exact hr n v hv h2 hlt) r
  rw [hrot] at hYMr
  have hN := actual_copy_any_anchor g k a b w (by omega) hndw haw hbw (by omega)
    (fun i hi => hnR i (List.mem_append_left _ hi)) (hnR b (by simp)) hcR hC hrw
  have htarget : cayleyAmp (B g) k W=CayleyTrees.numer (B g) (w.map k) := by
    rw [←cayleyAmp_rotate (B g) k W heven hcons r,hrot]
    simp only [cayleyAmp,List.dropLast_concat]
  calc
    _ = fn (K:=K) (w.length+1)*actualCopy g k a b w := by
      rw [hlen]
      exact congrArg (fun x => fn (K:=K) (w.length+1)*x) hYMr.symm
    _ = _ := hN
    _ = _ := htarget.symm

/-- The same literal arbitrary-anchor amplitude in frozen S's ten-dimensional frame. -/
def twoAnchorV10 (k : ℕ → MinkowskiMomentCurve20261016.V4) (a b : ℕ) (W : Word) : ℂ :=
  ymAmp ActualDiskSoftGerm20261016.eta10 (fun i => ActualDiskSoftGerm20261016.embed (k i))
    (Function.update (fun i => if i=a then ActualDiskSoftGerm20261016.anchor
      else ActualDiskSoftGerm20261016.copy (k i)) b ActualDiskSoftGerm20261016.anchor) W

theorem twoAnchorV10_eq (k : ℕ → MinkowskiMomentCurve20261016.V4) (a b : ℕ) (W : Word) :
    twoAnchorV10 k a b W=twoAnchorYM PureYMDR20261018.V10Amplitude.g4 k a b W := by
  have hm := TensorNaturality275.ymAmp_map PureYMDR20261018.V10Amplitude.M_isometry (p k)
    (Function.update (copyPol k a) b anchor) W
  have hp : (fun i => PureYMDR20261018.V10Amplitude.M *ᵥ p k i)=
      (fun i => ActualDiskSoftGerm20261016.embed (k i)) := by
    funext i; exact PureYMDR20261018.V10Amplitude.M_phys _
  have he : (fun i => PureYMDR20261018.V10Amplitude.M *ᵥ Function.update (copyPol k a) b anchor i)=
      Function.update (fun i => if i=a then ActualDiskSoftGerm20261016.anchor
        else ActualDiskSoftGerm20261016.copy (k i)) b ActualDiskSoftGerm20261016.anchor := by
    funext i
    by_cases hib : i=b
    · subst i; simp only [Function.update_self,PureYMDR20261018.V10Amplitude.M_anchor]
    · rw [Function.update_of_ne hib,Function.update_of_ne hib]
      by_cases hia : i=a
      · simp [copyPol,hia,PureYMDR20261018.V10Amplitude.M_anchor]
      · simp [copyPol,hia,PureYMDR20261018.V10Amplitude.M_copy]
  rw [hp,he] at hm
  exact hm

theorem actual_V10_two_anchors_eq_cayley (k : ℕ → MinkowskiMomentCurve20261016.V4)
    (a b : ℕ) (W : Word) (hmin : 4≤W.length) (hnd : W.Nodup)
    (ha : a∈W) (hb : b∈W) (hab : a≠b) (heven : W.length%2=0)
    (hn : ∀ i∈W,MinkowskiMomentCurve20261016.B (k i) (k i)=0) (hcons : mom k W=0)
    (hr : CyclicYMReg PureYMDR20261018.V10Amplitude.g4 k W) :
    fn (K:=ℂ) W.length*twoAnchorV10 k a b W=cayleyAmp MinkowskiMomentCurve20261016.B k W := by
  have hB : B PureYMDR20261018.V10Amplitude.g4=MinkowskiMomentCurve20261016.B := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact PureYMDR20261018.V10Amplitude.B4_eq x y
  rw [twoAnchorV10_eq]
  simpa only [hB] using actual_two_anchors_eq_cayley PureYMDR20261018.V10Amplitude.g4 k
    a b W hmin hnd ha hb hab heven (by simpa only [hB] using hn) hcons hr

end
end YMEYM.PureDRTransport20261018
