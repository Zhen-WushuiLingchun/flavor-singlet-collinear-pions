import YMEYM.DRPureAmplitude20261018
import YMEYM.DRFrameV10
import YMEYM.TensorNaturality275

/-! The all-word DR identity in the literal ten-dimensional copy frame.
The fixed rectangular 9-to-10 isometry has no kinematic, rank or amplitude
hypothesis. All mass and denominator hypotheses remain those of the
actual rooted amplitude; the null root is amputated before evaluation. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.V10Amplitude
noncomputable section
open Matrix TensorGenerators275 TensorNaturality275 DRFrame
open WordSeries PureAmplitude

def g4 : Fin 4 → ℂ := ![-1,1,1,1]

theorem B4_eq (x y : YMEYM.MinkowskiMomentCurve20261016.V4) : CayleyCoefficients.B g4 x y=YMEYM.MinkowskiMomentCurve20261016.B x y := by
  rw [CayleyCoefficients.B_apply,YMEYM.MinkowskiMomentCurve20261016.B_apply]
  simp [g4,Fin.sum_univ_succ]
  ring

def frame : DRIndex (Fin 4) → YMEYM.ActualDiskSoftGerm20261016.V10
  | .inl i => YMEYM.ActualDiskSoftGerm20261016.embed (Pi.single i 1)
  | .inr (.inl i) => YMEYM.ActualDiskSoftGerm20261016.copy (Pi.single i 1)
  | .inr (.inr _) => YMEYM.ActualDiskSoftGerm20261016.anchor

def M : Matrix (Fin 10) (DRIndex (Fin 4)) ℂ := slotMatrix frame

theorem B4_basis (i j : Fin 4) :
    YMEYM.MinkowskiMomentCurve20261016.B (Pi.single i 1) (Pi.single j 1)=diagonal g4 i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [YMEYM.MinkowskiMomentCurve20261016.B_apply,g4,Pi.single_apply,Matrix.diagonal_apply]

theorem frame_gram : TensorNaturality275.gram YMEYM.ActualDiskSoftGerm20261016.eta10 frame=drMetric (diagonal g4) := by
  ext i j
  cases i with
  | inl i => cases j with
    | inl j => simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,YMEYM.ActualDiskSoftGerm20261016.B10_embed,B4_basis,drMetric]
    | inr j => cases j <;> simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,
        YMEYM.ActualDiskSoftGerm20261016.B10_embed_copy,YMEYM.ActualDiskSoftGerm20261016.B10_embed_anchor,drMetric]
  | inr i => cases i with
    | inl i => cases j with
      | inl j => simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,YMEYM.ActualDiskSoftGerm20261016.B10_copy_embed,drMetric]
      | inr j => cases j <;> simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,
          YMEYM.ActualDiskSoftGerm20261016.B10_copy,YMEYM.ActualDiskSoftGerm20261016.B10_copy_anchor,B4_basis,drMetric]
    | inr i => cases j with
      | inl j => simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,YMEYM.ActualDiskSoftGerm20261016.B10_anchor_embed,drMetric]
      | inr j => cases j <;> simp [TensorNaturality275.gram,frame,H2DiskV10Frame20261018.dot_eta10,
          YMEYM.ActualDiskSoftGerm20261016.B10_anchor_copy,YMEYM.ActualDiskSoftGerm20261016.B10_anchor_anchor,drMetric]

theorem M_isometry : Mᵀ*YMEYM.ActualDiskSoftGerm20261016.eta10*M=drMetric (diagonal g4) := by
  rw [M,slotMatrix_isometry,frame_gram]

theorem M_apply (v : DRIndex (Fin 4) → ℂ) :
    M *ᵥ v=YMEYM.ActualDiskSoftGerm20261016.embed (fun i => v (.inl i))+YMEYM.ActualDiskSoftGerm20261016.copy (fun i => v (.inr (.inl i)))+
      v (.inr (.inr ())) • YMEYM.ActualDiskSoftGerm20261016.anchor := by
  ext μ
  fin_cases μ <;> simp [M,slotMatrix,frame,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,Fin.sum_univ_succ,Pi.single_apply,YMEYM.ActualDiskSoftGerm20261016.embed,YMEYM.ActualDiskSoftGerm20261016.copy,YMEYM.ActualDiskSoftGerm20261016.anchor]
  all_goals ring

theorem M_phys (x : YMEYM.MinkowskiMomentCurve20261016.V4) : M *ᵥ phys x=YMEYM.ActualDiskSoftGerm20261016.embed x := by
  rw [M_apply]
  change YMEYM.ActualDiskSoftGerm20261016.embed x+YMEYM.ActualDiskSoftGerm20261016.copy (0 : YMEYM.MinkowskiMomentCurve20261016.V4)+(0 : ℂ) • YMEYM.ActualDiskSoftGerm20261016.anchor=_
  simp only [map_zero,zero_smul,add_zero]

theorem M_copy (x : YMEYM.MinkowskiMomentCurve20261016.V4) : M *ᵥ copy x=YMEYM.ActualDiskSoftGerm20261016.copy x := by
  rw [M_apply]
  change YMEYM.ActualDiskSoftGerm20261016.embed (0 : YMEYM.MinkowskiMomentCurve20261016.V4)+YMEYM.ActualDiskSoftGerm20261016.copy x+(0 : ℂ) • YMEYM.ActualDiskSoftGerm20261016.anchor=_
  simp only [map_zero,zero_smul,zero_add,add_zero]

theorem M_anchor : M *ᵥ (anchor : DRIndex (Fin 4) → ℂ)=YMEYM.ActualDiskSoftGerm20261016.anchor := by
  rw [M_apply]
  change YMEYM.ActualDiskSoftGerm20261016.embed (0 : YMEYM.MinkowskiMomentCurve20261016.V4)+YMEYM.ActualDiskSoftGerm20261016.copy (0 : YMEYM.MinkowskiMomentCurve20261016.V4)+(1 : ℂ) • YMEYM.ActualDiskSoftGerm20261016.anchor=_
  simp only [map_zero,one_smul,zero_add]

/-- Literal frozen-S frame: embed momenta, first and last anchors, every
other polarization the momentum-dependent copy map. -/
def actualV10 (k : ℕ → YMEYM.MinkowskiMomentCurve20261016.V4) (a l : ℕ) (w : Word) : ℂ :=
  ymAmp YMEYM.ActualDiskSoftGerm20261016.eta10 (fun i => YMEYM.ActualDiskSoftGerm20261016.embed (k i))
    (Function.update (fun i => if i=a then YMEYM.ActualDiskSoftGerm20261016.anchor else YMEYM.ActualDiskSoftGerm20261016.copy (k i)) l YMEYM.ActualDiskSoftGerm20261016.anchor)
    (w++[l])

theorem actualV10_eq (k : ℕ → YMEYM.MinkowskiMomentCurve20261016.V4) (a l : ℕ) (w : Word) :
    actualV10 k a l w=actualCopy g4 k a l w := by
  have hm := ymAmp_map M_isometry (ActualRecursion.p k)
    (Function.update (copyPol k a) l anchor) (w++[l])
  have hp : (fun i => M *ᵥ ActualRecursion.p k i)=(fun i => YMEYM.ActualDiskSoftGerm20261016.embed (k i)) := by
    funext i
    exact M_phys _
  have he : (fun i => M *ᵥ Function.update (copyPol k a) l anchor i)=
      Function.update (fun i => if i=a then YMEYM.ActualDiskSoftGerm20261016.anchor else YMEYM.ActualDiskSoftGerm20261016.copy (k i)) l YMEYM.ActualDiskSoftGerm20261016.anchor := by
    funext i
    by_cases hil : i=l
    · subst i; simp only [Function.update_self,M_anchor]
    · rw [Function.update_of_ne hil,Function.update_of_ne hil]
      by_cases hia : i=a
      · simp [copyPol,hia,M_anchor]
      · simp [copyPol,hia,M_copy]
  rw [hp,he] at hm
  exact hm

/-- For every even n>=4, the normalized literal V10 copy amplitude is
the original Cayley numerator on their common regular domain. -/
theorem actual_V10_copy_eq_cayley (k : ℕ → YMEYM.MinkowskiMomentCurve20261016.V4) (a l : ℕ) (tail : Word)
    (hmin : 3≤(a::tail).length) (hnd : (a::tail).Nodup) (hl : l∉a::tail)
    (ho : (a::tail).length%2=1)
    (hn : ∀ i∈a::tail,YMEYM.MinkowskiMomentCurve20261016.B (k i) (k i)=0) (hkl : YMEYM.MinkowskiMomentCurve20261016.B (k l) (k l)=0)
    (hcons : mom k ((a::tail)++[l])=0)
    (hC : ProperOddReg YMEYM.MinkowskiMomentCurve20261016.B ((a::tail).map k))
    (hr : ∀ v : Word,v <:+: a::tail → 2≤v.length → v.length<(a::tail).length →
      CayleyTrees.prop YMEYM.MinkowskiMomentCurve20261016.B (v.map k)≠0) :
    fn (K:=ℂ) ((a::tail).length+1)*actualV10 k a l (a::tail)=
      CayleyTrees.numer YMEYM.MinkowskiMomentCurve20261016.B ((a::tail).map k) := by
  have hB : CayleyCoefficients.B g4=YMEYM.MinkowskiMomentCurve20261016.B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact B4_eq x y
  rw [actualV10_eq]
  simpa only [hB] using actual_copy_eq_cayley g4 k a l tail hmin hnd hl ho
    (by simpa only [hB] using hn) (by simpa only [hB] using hkl) hcons
    (by simpa only [hB] using hC) (by simpa only [hB] using hr)

end
end YMEYM.PureYMDR20261018.V10Amplitude
