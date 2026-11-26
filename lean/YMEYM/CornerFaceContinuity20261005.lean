import YMEYM.FiniteCornerParameters20261005
import YMEYM.FiniteCornerFace20261005

/-! Continuity of the actual finite-corner renormalization at a legal
codimension-one face point. It follows from genuine remainder DCT. -/
noncomputable section
namespace YMEYM.CornerFaceContinuity20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter
open scoped BigOperators Topology
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerParameters20261005 YMEYM.FiniteCornerFace20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem renormalized_continuousAt_nonnegative
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0)
    (h0 : ∀ i : ι, 0 ≤ (σ q0 i).re) :
    ContinuousAt (fun q => finiteCornerRenormalized (f q) (σ q)) q0 := by
  have hlow : ∀ᶠ q in 𝓝 q0, ∀ i : ι, -(1 / 2 : ℝ) < (σ q i).re := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun q => (σ q i).re) :=
      Complex.continuous_re.comp ((continuous_apply i).comp σ.continuous)
    exact hc.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith [h0 i]))
  let V : Set (ParameterSpace m) := U ∩ {q | ∀ i : ι, -(1 / 2 : ℝ) < (σ q i).re}
  have hV : V ∈ 𝓝 q0 := inter_mem hU hlow
  have hvcontrols : ParameterCornerControls V f D C :=
    parameterCornerControls_mono hcorner inter_subset_left
  have hR (S : Finset ι) : ContinuousAt (subsetFamilyRemainder S f σ) q0 := by
    exact (subsetFamilyRemainder_continuousOn hvcontrols σ.continuous.continuousOn S
      (by norm_num : -1 < -(1 / 2 : ℝ)) (fun q hq i => (hq.2 i).le)).continuousAt hV
  change ContinuousAt (fun q => ∑ S ∈ (Finset.univ : Finset ι).powerset,
    (∏ i ∈ S, σ q i) * subsetFamilyRemainder S f σ q) q0
  apply tendsto_finsetSum
  intro S _
  have hp : ContinuousAt (fun q => ∏ i ∈ S, σ q i) q0 := by
    exact (continuous_finsetProd S (fun i _ => (continuous_apply i).comp σ.continuous)).continuousAt
  exact hp.mul (hR S)

theorem renormalized_continuousAt_face
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (v : ι) (hv : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) :
    ContinuousAt (fun q => finiteCornerRenormalized (f q) (σ q)) q0 := by
  apply renormalized_continuousAt_nonnegative σ hcorner q0 hU
  intro i
  by_cases hi : i = v
  · simp [hi,hv]
  · exact (hface ⟨i,hi⟩).le

end YMEYM.CornerFaceContinuity20261005
