import YMEYM.SmoothCornerControls20261005

/-! Axis controls from actual joint real smoothness and separately given
actual complex numerator Frechet derivatives. The companion KN instance
proves that complex derivative from its explicit log-functional formula. -/

noncomputable section
open Set
open scoped Topology ContDiff
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily)
open YMEYM.SingletonCornerFrechet20261005 (axisPoint axisFamily)
open YMEYM.SmoothCornerControls20261005

namespace YMEYM.SmoothAxisControls20261005

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def jointSpatialDerivative (g : ParameterSpace m → (ι → ℝ) → G)
    (i : ι) (q : ParameterSpace m) (t : ι → ℝ) : G :=
  fderiv ℝ (Function.uncurry g) (q, t) (spatialDirection i)

def axisSpatialDerivative (g : ParameterSpace m → (ι → ℝ) → G)
    (i : ι) (q : ParameterSpace m) (x : ℝ) : G :=
  jointSpatialDerivative g i q (axisPoint i x)

theorem jointSpatialDerivative_contDiffAt
    {g : ParameterSpace m → (ι → ℝ) → G} {z : ParameterSpace m × (ι → ℝ)}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) z) (i : ι) :
    ContDiffAt ℝ ∞ (fun p : ParameterSpace m × (ι → ℝ) => jointSpatialDerivative g i p.1 p.2) z :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem jointSpatialDerivative_uniform_bound
    {g : ParameterSpace m → (ι → ℝ) → G} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hcube : closedCube ⊆ U)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ U)) (i : ι) :
    ∃ C : ℝ, ∀ q ∈ Metric.closedBall (0 : ParameterSpace m) (1 / 2 : ℝ),
      ∀ t ∈ closedCube, ‖jointSpatialDerivative g i q t‖ ≤ C := by
  have hK := (isCompact_closedBall (0 : ParameterSpace m) (1 / 2 : ℝ)).prod
    (closedCube_isCompact (ι := ι))
  have hV : IsOpen ((univ : Set (ParameterSpace m)) ×ˢ U) := isOpen_univ.prod hU
  have hcont : ContinuousOn (fun p : ParameterSpace m × (ι → ℝ) => jointSpatialDerivative g i p.1 p.2)
      (Metric.closedBall (0 : ParameterSpace m) (1 / 2 : ℝ) ×ˢ closedCube) := by
    intro z hz
    exact (jointSpatialDerivative_contDiffAt
      ((hg z ⟨mem_univ _, hcube hz.2⟩).contDiffAt (hV.mem_nhds ⟨mem_univ _, hcube hz.2⟩)) i).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun q hq t ht => hC (q, t) ⟨hq, ht⟩⟩

theorem jointSpatialDerivative_coordinate_hasDerivAt
    {g : ParameterSpace m → (ι → ℝ) → G} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ U))
    (i : ι) (q : ParameterSpace m) {t : ι → ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x : ℝ => g q (Function.update t i x))
      (jointSpatialDerivative g i q t) (t i) := by
  have hV : IsOpen ((univ : Set (ParameterSpace m)) ×ˢ U) := isOpen_univ.prod hU
  have hd := ((hg (q, t) ⟨mem_univ q, ht⟩).contDiffAt
    (hV.mem_nhds ⟨mem_univ q, ht⟩)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq
    (t i) (coordinatePath_hasDerivAt q t i (t i)) (by simp)
  simpa only [jointSpatialDerivative, Function.comp_def, Function.uncurry] using! hc

omit [Fintype ι] in
theorem axisPoint_mem_closedCube (i : ι) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    axisPoint i x ∈ (closedCube : Set (ι → ℝ)) := by
  apply mem_closedCube.mpr
  intro j
  by_cases hji : j = i
  · subst j
    simpa [axisPoint] using hx
  · simp [axisPoint, Function.update_of_ne hji]

theorem axisSpatialDerivative_hasDerivAt
    {g : ParameterSpace m → (ι → ℝ) → G} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hcube : closedCube ⊆ U)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ U))
    (i : ι) (q : ParameterSpace m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => g q (axisPoint i y)) (axisSpatialDerivative g i q x) x := by
  have hd := jointSpatialDerivative_coordinate_hasDerivAt hU hg i q
    (hcube (axisPoint_mem_closedCube i hx))
  simpa only [axisPoint, Function.update_idem, Function.update_self, axisSpatialDerivative] using! hd

/-- Real smoothness supplies only real spatial/mixed derivatives and
compact bounds. The complex parameter derivative is a distinct genuine
numerator derivative input, proved explicitly for the KN instance. -/
theorem exists_axisControlledFamilies_of_smooth
    {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {Fq : ParameterSpace m → (ι → ℝ) → ParameterSpace m →L[ℂ] ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hcube : closedCube ⊆ U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U))
    (hFq : ContDiffOn ℝ ∞ (Function.uncurry Fq) (univ ×ˢ U))
    (hparam : ∀ q : ParameterSpace m, ∀ t ∈ U, HasFDerivAt (fun p => f p t) (Fq q t) q) :
    ∃ K : ι → ℝ, ∀ i : ι,
      ControlledVectorEndpointFamily (axisFamily i f) (axisSpatialDerivative f i)
        (fun q x => Fq q (axisPoint i x)) (axisSpatialDerivative Fq i) (1 / 2 : ℝ) (K i) := by
  choose Cf hCf using (fun i => jointSpatialDerivative_uniform_bound hU hcube hf i)
  choose Cq hCq using (fun i => jointSpatialDerivative_uniform_bound hU hcube hFq i)
  refine ⟨fun i => max (Cf i) (Cq i), fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q _hq x hx
    exact hparam q _ (hcube (axisPoint_mem_closedCube i hx))
  · intro q _hq x hx
    exact axisSpatialDerivative_hasDerivAt hU hcube hf i q hx
  · intro q _hq x hx
    exact axisSpatialDerivative_hasDerivAt hU hcube hFq i q hx
  · intro q hq x hx
    exact (hCf i q (Metric.ball_subset_closedBall hq) _ (axisPoint_mem_closedCube i hx)).trans
      (le_max_left _ _)
  · intro q hq x hx
    exact (hCq i q (Metric.ball_subset_closedBall hq) _ (axisPoint_mem_closedCube i hx)).trans
      (le_max_right _ _)

end YMEYM.SmoothAxisControls20261005
