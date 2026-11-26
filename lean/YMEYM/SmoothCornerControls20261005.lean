import YMEYM.FiniteCornerParameters20261005
import YMEYM.SingletonCornerFrechet20261005
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Actual square-free mixed derivatives are constructed by iterated real
coordinate differentiation. Schwarz and list permutations prove their
compatibility. Uniform bounds come from a true compact product set. -/

noncomputable section
open Set Filter
open scoped BigOperators Topology ContDiff
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerParameters20261005
open YMEYM.ControlledVectorEndpoint20261005 (ControlledVectorEndpointFamily)
open YMEYM.SingletonCornerFrechet20261005 (axisPoint axisFamily axisPoint_zero)

namespace YMEYM.SmoothCornerControls20261005

section Directional
variable {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def directionalIterate (v : ι → E) (f : E → G) : List ι → E → G
  | [], x => f x
  | i :: l, x => fderiv ℝ (directionalIterate v f l) x (v i)

theorem directionalIterate_contDiffAt (v : ι → E) {f : E → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (l : List ι) :
    ContDiffAt ℝ ∞ (directionalIterate v f l) x := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- This uses the actual second Frechet derivative symmetry theorem;
commutation of mixed derivatives is not supplied as a hypothesis. -/
theorem directionalIterate_swap (v : ι → E) {f : E → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (i j : ι) (l : List ι) :
    directionalIterate v f (i :: j :: l) x = directionalIterate v f (j :: i :: l) x := by
  let g := directionalIterate v f l
  have hg : ContDiffAt ℝ ∞ g x := directionalIterate_contDiffAt v hf l
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ g y (v j)) x (v i) =
    fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v j)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (v i) (v j)

theorem directionalIterate_perm (v : ι → E) {f : E → G} {V : Set E}
    (hV : IsOpen V) (hf : ∀ x ∈ V, ContDiffAt ℝ ∞ f x)
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) :
    EqOn (directionalIterate v f l₁) (directionalIterate v f l₂) V := by
  induction hp with
  | nil => intro x _hx; rfl
  | cons i hp ih =>
    intro x hx
    have he : directionalIterate v f _ =ᶠ[𝓝 x] directionalIterate v f _ :=
      Filter.Eventually.mono (hV.mem_nhds hx) (fun y hy => ih hy)
    change fderiv ℝ (directionalIterate v f _) x (v i) =
      fderiv ℝ (directionalIterate v f _) x (v i)
    rw [he.fderiv_eq]
  | swap i j l => intro x hx; exact directionalIterate_swap v (hf x hx) j i l
  | trans hp₁ hp₂ ih₁ ih₂ => exact fun x hx => (ih₁ hx).trans (ih₂ hx)

end Directional

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def spatialDirection (i : ι) : ParameterSpace m × (ι → ℝ) := (0, Pi.single i 1)

def squareFreeDerivative (f : ParameterSpace m → (ι → ℝ) → ℂ)
    (S : Finset ι) (q : ParameterSpace m) (t : ι → ℝ) : ℂ :=
  directionalIterate spatialDirection (Function.uncurry f) S.toList (q, t)

theorem squareFreeDerivative_empty (f : ParameterSpace m → (ι → ℝ) → ℂ) (q : ParameterSpace m) :
    squareFreeDerivative f ∅ q = f q := by
  funext t
  simp [squareFreeDerivative, directionalIterate, Function.uncurry]

theorem squareFreeDerivative_contDiffAt {f : ParameterSpace m → (ι → ℝ) → ℂ}
    {z : ParameterSpace m × (ι → ℝ)} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) (S : Finset ι) :
    ContDiffAt ℝ ∞ (fun p : ParameterSpace m × (ι → ℝ) => squareFreeDerivative f S p.1 p.2) z :=
  directionalIterate_contDiffAt spatialDirection hf S.toList

theorem squareFreeDerivative_insert {f : ParameterSpace m → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U))
    (S : Finset ι) {i : ι} (hi : i ∉ S) (q : ParameterSpace m) {t : ι → ℝ} (ht : t ∈ U) :
    squareFreeDerivative f (insert i S) q t =
      fderiv ℝ (fun p : ParameterSpace m × (ι → ℝ) => squareFreeDerivative f S p.1 p.2)
        (q, t) (spatialDirection i) := by
  have hV : IsOpen ((univ : Set (ParameterSpace m)) ×ˢ U) := isOpen_univ.prod hU
  exact directionalIterate_perm spatialDirection hV
    (fun z hz => (hf z hz).contDiffAt (hV.mem_nhds hz)) (Finset.toList_insert hi) ⟨mem_univ q, ht⟩

theorem coordinatePath_hasDerivAt (q : ParameterSpace m) (t : ι → ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (fun u : ℝ => (q, Function.update t i u)) (spatialDirection i) x := by
  apply (hasDerivAt_const x q).prodMk
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Pi.single_apply] using! (hasDerivAt_id x)
  · simpa [Function.update_of_ne hji, Pi.single_apply, hji] using (hasDerivAt_const x (t j))

theorem squareFreeDerivative_coordinate_hasDerivAt
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U))
    (S : Finset ι) {i : ι} (hi : i ∉ S) (q : ParameterSpace m) {t : ι → ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x : ℝ => squareFreeDerivative f S q (Function.update t i x))
      (squareFreeDerivative f (insert i S) q t) (t i) := by
  have hV : IsOpen ((univ : Set (ParameterSpace m)) ×ˢ U) := isOpen_univ.prod hU
  have hAt := (hf (q, t) ⟨mem_univ q, ht⟩).contDiffAt (hV.mem_nhds ⟨mem_univ q, ht⟩)
  have hd := (squareFreeDerivative_contDiffAt hAt S).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq
    (t i) (coordinatePath_hasDerivAt q t i (t i)) (by simp)
  rw [← squareFreeDerivative_insert hU hf S hi q ht] at hc
  simpa only [Function.comp_def] using! hc

omit [Fintype ι] [DecidableEq ι] in
theorem closedCube_isCompact : IsCompact (closedCube : Set (ι → ℝ)) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

/-- True uniform bounds for all actual mixed derivatives on a compact
parameter ball times the closed cube. No bound is an input. -/
theorem squareFreeDerivative_uniform_bound
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hcube : closedCube ⊆ U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U)) (S : Finset ι) :
    ∃ C : ℝ, ∀ q ∈ Metric.closedBall (0 : ParameterSpace m) (1 / 2 : ℝ),
      ∀ t ∈ closedCube, ‖squareFreeDerivative f S q t‖ ≤ C := by
  have hK := (isCompact_closedBall (0 : ParameterSpace m) (1 / 2 : ℝ)).prod
    (closedCube_isCompact (ι := ι))
  have hV : IsOpen ((univ : Set (ParameterSpace m)) ×ˢ U) := isOpen_univ.prod hU
  have hcont : ContinuousOn (fun p : ParameterSpace m × (ι → ℝ) => squareFreeDerivative f S p.1 p.2)
      (Metric.closedBall (0 : ParameterSpace m) (1 / 2 : ℝ) ×ˢ closedCube) := by
    intro z hz
    exact (squareFreeDerivative_contDiffAt
      ((hf z ⟨mem_univ _, hcube hz.2⟩).contDiffAt (hV.mem_nhds ⟨mem_univ _, hcube hz.2⟩)) S).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun q hq t ht => hC (q, t) ⟨hq, ht⟩⟩

/-- A smooth neighborhood produces the actual all-finite-order compatible
corner derivative family and its uniform constants. -/
theorem exists_parameterCornerControls_of_smooth
    {f : ParameterSpace m → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hcube : closedCube ⊆ U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ U)) :
    ∃ C : Finset ι → ℝ,
      ParameterCornerControls (Metric.ball (0 : ParameterSpace m) (1 / 2 : ℝ)) f
        (fun q S => squareFreeDerivative f S q) C := by
  choose C hC using (fun S => squareFreeDerivative_uniform_bound hU hcube hf S)
  refine ⟨C, ⟨?_, ?_⟩⟩
  · exact hf.continuousOn.mono (fun _ hz => ⟨mem_univ _, hcube hz.2⟩)
  · intro q hq
    refine ⟨squareFreeDerivative_empty f q, ?_, ?_, ?_⟩
    · exact (hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨mem_univ q, hcube ht⟩))
    · intro S i hi t ht
      exact squareFreeDerivative_coordinate_hasDerivAt hU hf S hi q (hcube ht)
    · intro S t ht
      exact hC S q (Metric.ball_subset_closedBall hq) t ht

end YMEYM.SmoothCornerControls20261005
