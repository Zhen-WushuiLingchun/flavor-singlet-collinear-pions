import YMEYM.CornerFaceContinuity20261005

/-! Actual transverse pole limits of E / product(sigma). This quotient
agrees with the genuine Mellin integral only on its positive convergence
domain. The numerator continuity is derived from actual remainder DCT. -/
noncomputable section
namespace YMEYM.CornerTransverseResidue20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter
open scoped BigOperators Topology
open YMEYM.FiniteCornerMellin20261005 YMEYM.FiniteCornerPoles20261005
open YMEYM.FiniteCornerParameters20261005 YMEYM.FiniteCornerFace20261005
open YMEYM.CornerFaceContinuity20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {β : Type*}

def cornerExtension (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (q : ParameterSpace m) : ℂ :=
  finiteCornerRenormalized (f q) (σ q) / ∏ i : ι, σ q i

def faceDenominator (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (v : ι) (q : ParameterSpace m) : ℂ := ∏ i : FaceIndex v, σ q i

def faceValue (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (v : ι) (q : ParameterSpace m) : ℂ :=
  finiteCornerRenormalized (faceNumerator v (f q)) (faceExponent v (σ q))

def faceIntegral (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (v : ι) (q : ParameterSpace m) : ℂ :=
  finiteCornerIntegral (faceNumerator v (f q)) (faceExponent v (σ q))

theorem exponentProduct_factor (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (v : ι) (q : ParameterSpace m) :
    (∏ i : ι, σ q i) = σ q v * faceDenominator σ v q := by
  have hp := Finset.mul_prod_erase (Finset.univ : Finset ι) (σ q) (Finset.mem_univ v)
  rw [← faceSet_univ v,coordinateProduct_faceSet] at hp
  exact hp.symm

theorem faceDenominator_continuous (σ : ParameterSpace m →L[ℂ] (ι → ℂ)) (v : ι) :
    Continuous (faceDenominator σ v) := by
  apply continuous_finsetProd
  intro i _
  exact (continuous_apply i.val).comp σ.continuous

theorem faceDenominator_ne_zero (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (v : ι) (q0 : ParameterSpace m)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) :
    faceDenominator σ v q0 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  simpa [hi] using hface i

theorem cornerExtension_eq_integral (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (q : ParameterSpace m) (hq : q ∈ U) (hσ : ∀ i : ι, 0 < (σ q i).re) :
    cornerExtension σ f q = finiteCornerIntegral (f q) (σ q) := by
  have hn : (∏ i : ι, σ q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ hi => by
    simpa [hi] using hσ i)
  unfold cornerExtension
  apply (div_eq_iff hn).mpr
  simpa only [mul_comm] using (finiteCornerRenormalized_eq_integral (hcorner.2 q hq) hσ).symm

theorem faceValue_eq_normalized_integral (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) :
    faceValue σ f v q0 = faceDenominator σ v q0 * faceIntegral σ f v q0 := by
  exact (finiteCornerRenormalized_eq_integral
    (finiteCornerControls_face (hcorner.2 q0 (mem_of_mem_nhds hU)) v) hface).symm

theorem faceValue_div_eq_integral (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) :
    faceValue σ f v q0 / faceDenominator σ v q0 = faceIntegral σ f v q0 := by
  rw [faceValue_eq_normalized_integral σ hcorner v q0 hU hface]
  exact mul_div_cancel_left₀ _ (faceDenominator_ne_zero σ v q0 hface)

theorem extension_cancel_face (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (v : ι) (q : ParameterSpace m)
    (hv : σ q v ≠ 0) (hD : faceDenominator σ v q ≠ 0) :
    σ q v * cornerExtension σ f q = finiteCornerRenormalized (f q) (σ q) / faceDenominator σ v q := by
  rw [cornerExtension,exponentProduct_factor]
  field_simp [hv,hD]

theorem canonical_residue_filter (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re)
    (ℓ : Filter β) (q : β → ParameterSpace m) (hq : Tendsto q ℓ (𝓝 q0))
    (hvn : ∀ᶠ b in ℓ, σ (q b) v ≠ 0) :
    Tendsto (fun b => σ (q b) v * cornerExtension σ f (q b)) ℓ
      (𝓝 (faceValue σ f v q0 / faceDenominator σ v q0)) := by
  have he : Tendsto (fun b => finiteCornerRenormalized (f (q b)) (σ (q b))) ℓ
      (𝓝 (faceValue σ f v q0)) := by
    simpa only [finiteCornerRenormalized_face v (f q0) hv0,faceValue,Function.comp_def] using
      (renormalized_continuousAt_face σ hcorner q0 hU v hv0 hface).tendsto.comp hq
  have hd := (faceDenominator_continuous σ v).continuousAt.tendsto.comp hq
  have hn := faceDenominator_ne_zero σ v q0 hface
  apply (he.div hd hn).congr'
  filter_upwards [hvn,hd.eventually_ne hn] with b hv hb
  exact (extension_cancel_face σ f v (q b) hv hb).symm

theorem transverse_residue_filter (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re)
    (ℓ : Filter β) (q : β → ParameterSpace m) (hq : Tendsto q ℓ (𝓝 q0))
    (τ u : β → ℂ) (u0 : ℂ) (hu : Tendsto u ℓ (𝓝 u0)) (hu0 : u0 ≠ 0)
    (hτ : ∀ᶠ b in ℓ, τ b ≠ 0)
    (hfactor : ∀ᶠ b in ℓ, σ (q b) v = τ b * u b) :
    Tendsto (fun b => τ b * cornerExtension σ f (q b)) ℓ
      (𝓝 (faceValue σ f v q0 / (u0 * faceDenominator σ v q0))) := by
  have he : Tendsto (fun b => finiteCornerRenormalized (f (q b)) (σ (q b))) ℓ
      (𝓝 (faceValue σ f v q0)) := by
    simpa only [finiteCornerRenormalized_face v (f q0) hv0,faceValue,Function.comp_def] using
      (renormalized_continuousAt_face σ hcorner q0 hU v hv0 hface).tendsto.comp hq
  have hd := (faceDenominator_continuous σ v).continuousAt.tendsto.comp hq
  have hn := faceDenominator_ne_zero σ v q0 hface
  apply (he.div (hu.mul hd) (mul_ne_zero hu0 hn)).congr'
  filter_upwards [hτ,hfactor,hu.eventually_ne hu0,hd.eventually_ne hn] with b htb hfb hub hdb
  change finiteCornerRenormalized (f (q b)) (σ (q b)) / (u b * faceDenominator σ v (q b)) =
    τ b * cornerExtension σ f (q b)
  change faceDenominator σ v (q b) ≠ 0 at hdb
  rw [cornerExtension,exponentProduct_factor,hfb]
  field_simp [htb,hub,hdb]

theorem complex_transverse_residue (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re)
    (q : ℂ → ParameterSpace m) (hq : Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 q0))
    (u : ℂ → ℂ) (hu : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (u 0))) (hu0 : u 0 ≠ 0)
    (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℂ), σ (q t) v = t * u t) :
    Tendsto (fun t => t * cornerExtension σ f (q t)) (𝓝[≠] (0 : ℂ))
      (𝓝 (faceValue σ f v q0 / (u 0 * faceDenominator σ v q0))) := by
  apply transverse_residue_filter σ hcorner v q0 hU hv0 hface _ q hq id u (u 0) hu hu0 _ hfactor
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,id_eq] using ht

theorem rawIntegral_canonical_residue (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re)
    (ℓ : Filter β) (q : β → ParameterSpace m) (hq : Tendsto q ℓ (𝓝 q0))
    (hpos : ∀ᶠ b in ℓ, ∀ i : ι, 0 < (σ (q b) i).re) :
    Tendsto (fun b => σ (q b) v * finiteCornerIntegral (f (q b)) (σ (q b))) ℓ
      (𝓝 (faceIntegral σ f v q0)) := by
  have hneq : ∀ᶠ b in ℓ, σ (q b) v ≠ 0 := by
    filter_upwards [hpos] with b hb hz
    simpa [hz] using hb v
  have hh := canonical_residue_filter σ hcorner v q0 hU hv0 hface ℓ q hq hneq
  rw [faceValue_div_eq_integral σ hcorner v q0 hU hface] at hh
  apply hh.congr'
  filter_upwards [hpos,hq.eventually hU] with b hb hUb
  rw [cornerExtension_eq_integral σ hcorner (q b) hUb hb]

theorem transverseValue_eq_faceIntegral (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) (u0 : ℂ) (hu0 : u0 ≠ 0) :
    faceValue σ f v q0 / (u0 * faceDenominator σ v q0) = faceIntegral σ f v q0 / u0 := by
  rw [faceValue_eq_normalized_integral σ hcorner v q0 hU hface]
  field_simp [hu0,faceDenominator_ne_zero σ v q0 hface]

theorem rawIntegral_transverse_residue_filter (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re)
    (ℓ : Filter β) (q : β → ParameterSpace m) (hq : Tendsto q ℓ (𝓝 q0))
    (τ u : β → ℂ) (u0 : ℂ) (hu : Tendsto u ℓ (𝓝 u0)) (hu0 : u0 ≠ 0)
    (hτ : ∀ᶠ b in ℓ, τ b ≠ 0)
    (hfactor : ∀ᶠ b in ℓ, σ (q b) v = τ b * u b)
    (hpos : ∀ᶠ b in ℓ, ∀ i : ι, 0 < (σ (q b) i).re) :
    Tendsto (fun b => τ b * finiteCornerIntegral (f (q b)) (σ (q b))) ℓ
      (𝓝 (faceIntegral σ f v q0 / u0)) := by
  have hh := transverse_residue_filter σ hcorner v q0 hU hv0 hface ℓ q hq τ u u0 hu hu0 hτ hfactor
  rw [transverseValue_eq_faceIntegral σ hcorner v q0 hU hface u0 hu0] at hh
  apply hh.congr'
  filter_upwards [hpos,hq.eventually hU] with b hb hUb
  rw [cornerExtension_eq_integral σ hcorner (q b) hUb hb]

theorem realAffine_tendsto (q0 h : ParameterSpace m) :
    Tendsto (fun a : ℝ => q0 + (a : ℂ) • h) (𝓝[>] (0 : ℝ)) (𝓝 q0) := by
  have hc : Continuous (fun a : ℝ => q0 + (a : ℂ) • h) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hc0 : ContinuousAt (fun a : ℝ => q0 + (a : ℂ) • h) (0 : ℝ) := hc.continuousAt
  simpa using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

omit [Fintype ι] [DecidableEq ι] in
theorem affine_exponent_factor (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (v : ι) (q0 h : ParameterSpace m) (hv0 : σ q0 v = 0) (t : ℂ) :
    σ (q0 + t • h) v = t * σ h v := by
  simp [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv0]

theorem realAffine_eventually_positive (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (v : ι) (q0 h : ParameterSpace m) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) (hh : 0 < (σ h v).re) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : ι, 0 < (σ (q0 + (a : ℂ) • h) i).re := by
  have hfaces : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : FaceIndex v,
      0 < (σ (q0 + (a : ℂ) • h) i).re := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun q => (σ q i.val).re) :=
      Complex.continuous_re.comp ((continuous_apply i.val).comp σ.continuous)
    exact (hc.continuousAt.tendsto.comp (realAffine_tendsto q0 h)).eventually (Ioi_mem_nhds (hface i))
  filter_upwards [hfaces,self_mem_nhdsWithin] with a hfa ha i
  by_cases hi : i = v
  · subst i
    rw [affine_exponent_factor σ v q0 h hv0]
    simpa using mul_pos ha hh
  · exact hfa ⟨i,hi⟩

theorem realAffine_raw_transverse_residue (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 h : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) (hh : 0 < (σ h v).re) :
    Tendsto (fun a : ℝ => (a : ℂ) *
      finiteCornerIntegral (f (q0 + (a : ℂ) • h)) (σ (q0 + (a : ℂ) • h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (faceIntegral σ f v q0 / σ h v)) := by
  have hn : σ h v ≠ 0 := fun hz => by simp [hz] at hh
  apply rawIntegral_transverse_residue_filter σ hcorner v q0 hU hv0 hface
    (𝓝[>] (0 : ℝ)) (fun a => q0 + (a : ℂ) • h) (realAffine_tendsto q0 h)
    (fun a => (a : ℂ)) (fun _ => σ h v) (σ h v) tendsto_const_nhds hn
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  · exact Eventually.of_forall (fun a => affine_exponent_factor σ v q0 h hv0 (a : ℂ))
  · exact realAffine_eventually_positive σ v q0 h hv0 hface hh

theorem realAffine_raw_canonical_residue (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 h : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re) (hh : 0 < (σ h v).re) :
    Tendsto (fun a : ℝ => σ (q0 + (a : ℂ) • h) v *
      finiteCornerIntegral (f (q0 + (a : ℂ) • h)) (σ (q0 + (a : ℂ) • h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (faceIntegral σ f v q0)) :=
  rawIntegral_canonical_residue σ hcorner v q0 hU hv0 hface
    (𝓝[>] (0 : ℝ)) (fun a => q0 + (a : ℂ) • h) (realAffine_tendsto q0 h)
    (realAffine_eventually_positive σ v q0 h hv0 hface hh)

theorem extension_empty [IsEmpty ι] (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (q : ParameterSpace m) :
    cornerExtension σ f q = f q (fun _ => 0) := by
  have hz : σ q = (fun _ : ι => (0 : ℂ)) := by
    funext i
    exact isEmptyElim i
  simp [cornerExtension,hz,finiteCornerRenormalized_at_zero]

theorem face_singleton [Subsingleton ι] (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    (f : ParameterSpace m → (ι → ℝ) → ℂ) (v : ι) (q : ParameterSpace m) :
    faceValue σ f v q = f q (fun _ => 0) ∧ faceDenominator σ v q = 1 := by
  have : IsEmpty (FaceIndex v) := ⟨fun i => i.property (Subsingleton.elim _ _)⟩
  have hz : faceExponent v (σ q) = (fun _ : FaceIndex v => (0 : ℂ)) := by
    funext i
    exact isEmptyElim i
  have hi : insertZero v (fun _ : FaceIndex v => (0 : ℝ)) = (fun _ : ι => (0 : ℝ)) := by
    funext i
    simp [insertZero,Subsingleton.elim i v]
  simp [faceValue,faceDenominator,hz,finiteCornerRenormalized_at_zero,faceNumerator,hi]

theorem singleton_transverse_residue [Subsingleton ι]
    (σ : ParameterSpace m →L[ℂ] (ι → ℂ))
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {D : ParameterSpace m → Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    {U : Set (ParameterSpace m)} (hcorner : ParameterCornerControls U f D C)
    (v : ι) (q0 : ParameterSpace m) (hU : U ∈ 𝓝 q0) (hv0 : σ q0 v = 0)
    (ℓ : Filter β) (q : β → ParameterSpace m) (hq : Tendsto q ℓ (𝓝 q0))
    (τ u : β → ℂ) (u0 : ℂ) (hu : Tendsto u ℓ (𝓝 u0)) (hu0 : u0 ≠ 0)
    (hτ : ∀ᶠ b in ℓ, τ b ≠ 0)
    (hfactor : ∀ᶠ b in ℓ, σ (q b) v = τ b * u b) :
    Tendsto (fun b => τ b * cornerExtension σ f (q b)) ℓ
      (𝓝 (f q0 (fun _ => 0) / u0)) := by
  have hface : ∀ i : FaceIndex v, 0 < (σ q0 i).re := by
    intro i
    exact (i.property (Subsingleton.elim _ _)).elim
  have hc := transverse_residue_filter σ hcorner v q0 hU hv0 hface ℓ q hq τ u u0 hu hu0 hτ hfactor
  obtain ⟨he,hd⟩ := face_singleton σ f v q0
  simpa only [he,hd,mul_one] using hc

end YMEYM.CornerTransverseResidue20261005
