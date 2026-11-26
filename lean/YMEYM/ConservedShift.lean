/-
# Existence of a conserved shift with nonzero, pairwise distinct coefficients

Formalisation of the finite-hyperplane argument of paper v1.14, Appendix B.2
(the paragraph preceding `eq:soft-shift`).

Setting: `K` an infinite field, `V` a `K`-vector space, `I` a finite index type
and momenta `p : I → V` with `∑ i, p i = 0`.  The *generic kinematics* input is
`ComplementsSpan K p`: for every pair of distinct indices `i ≠ j`, the remaining
vectors `p k` (`k ≠ i, k ≠ j`) span `V`.  (In the paper `V = ℂ⁴`, `|I| = N ≥ 7`,
so deleting two columns leaves at least five generic momenta, which span.)

Conclusion (`exists_conserved_shift`): there is `a : I → K` with
`∑ i, a i • p i = 0`, `a i ≠ 0` for all `i`, and `a` injective.

Proof structure, following the paper:
* the conservation kernel `W = {a | ∑ a i • p i = 0}` contains the all-ones
  vector, so no coordinate functional `a ↦ a i` vanishes identically on `W`;
* for `i ≠ j`, spanning of the complement lets us write `p i` as a combination
  of the `p k`, `k ≠ i, j`; moving everything to one side gives a kernel vector
  with `a i = 1`, `a j = 0`, so `a ↦ a i - a j` does not vanish on `W` either;
* a vector space over an infinite field is not a finite union of proper
  subspaces (`Subspace.exists_eq_top_of_iUnion_eq_univ` in Mathlib), hence some
  `a ∈ W` avoids all the kernels of these finitely many nonzero functionals.

No size assumption on `I` is needed for the algebra: the hypotheses already
force everything (for tiny `I` the spanning hypothesis is vacuous or forces
`V = 0`, and the conclusion is then trivially satisfiable).

Nothing here proves that generic on-shell momenta satisfy `ComplementsSpan`, nor
anything about channel-root simplicity: those are separate obligations.
-/
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Pi

namespace YMEYM.ConservedShift

/-! ### Abstract finite-hyperplane lemma -/

/-- Over an infinite field, finitely many nonzero linear functionals on a vector space
have a common non-root.  This is the "finite union of proper hyperplanes cannot cover
the space" step; the properness of each hyperplane is exactly the hypothesis `φ i ≠ 0`. -/
theorem exists_forall_ne_zero_of_ne_zero {K : Type*} [Field K] [Infinite K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {ι : Type*} [Finite ι] (φ : ι → W →ₗ[K] K) (hφ : ∀ i, φ i ≠ 0) :
    ∃ w : W, ∀ i, φ i w ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hcov : ⋃ i, ((LinearMap.ker (φ i) : Submodule K W) : Set W) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_univ, iff_true]
    exact hcon w
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  exact hφ i (LinearMap.ker_eq_top.mp hi)

/-! ### The conservation kernel -/

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {I : Type*} [Fintype I]

/-- The kernel of the momentum matrix: coefficient vectors `a` with `∑ i, a i • p i = 0`. -/
def conservationKernel (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {I : Type*} [Fintype I] (p : I → V) : Submodule K (I → K) :=
  LinearMap.ker (Fintype.linearCombination K p)

theorem mem_conservationKernel {p : I → V} {a : I → K} :
    a ∈ conservationKernel K p ↔ ∑ i, a i • p i = 0 := by
  simp [conservationKernel, Fintype.linearCombination_apply]

/-- Momentum conservation says the all-ones vector lies in the kernel. -/
theorem one_mem_conservationKernel {p : I → V} (hsum : ∑ i, p i = 0) :
    (1 : I → K) ∈ conservationKernel K p := by
  rw [mem_conservationKernel]
  simpa using hsum

/-- Generic-kinematics hypothesis: deleting any two momenta leaves a spanning family. -/
def ComplementsSpan (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {I : Type*} (p : I → V) : Prop :=
  ∀ i j : I, i ≠ j → Submodule.span K (p '' {k | k ≠ i ∧ k ≠ j}) = ⊤

/-- **Separating kernel vector.**  If the momenta other than `p i, p j` span `V`, then the
conservation kernel contains a vector with coordinate `1` at `i` and `0` at `j`.
(Write `p i = ∑_{k ≠ i,j} c k • p k` and take `a = e_i - c`.) -/
theorem exists_mem_conservationKernel_separating [DecidableEq I] {p : I → V}
    (hspan : ComplementsSpan K p) {i j : I} (hij : i ≠ j) :
    ∃ a ∈ conservationKernel K p, a i = 1 ∧ a j = 0 := by
  have hpi : p i ∈ Submodule.span K (p '' {k | k ≠ i ∧ k ≠ j}) := by
    rw [hspan i j hij]; exact Submodule.mem_top
  obtain ⟨l, hl, hlp⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hpi
  rw [Finsupp.mem_supported'] at hl
  have hli : l i = 0 := hl i (by simp)
  have hlj : l j = 0 := hl j (by simp [hij.symm])
  have hlin : Fintype.linearCombination K p (⇑l) = p i := by
    rw [← hlp, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Finsupp.linearEquivFunOnFinite_symm_coe]
  refine ⟨Pi.single i 1 - ⇑l, ?_, ?_, ?_⟩
  · show Pi.single i 1 - ⇑l ∈ LinearMap.ker (Fintype.linearCombination K p)
    rw [LinearMap.mem_ker, map_sub, hlin, Fintype.linearCombination_apply_single, one_smul,
      sub_self]
  · simp [hli]
  · simp [hij.symm, hlj]

/-! ### Main existence theorem -/

/-- Conservation is preserved by the rescaling `p i ↦ (1 - z * a i) • p i` for every `z`,
as soon as both `∑ p i = 0` and `∑ a i • p i = 0`. -/
theorem sum_shifted_smul_eq_zero {p : I → V} {a : I → K} (hsum : ∑ i, p i = 0)
    (ha : ∑ i, a i • p i = 0) (z : K) : ∑ i, (1 - z * a i) • p i = 0 := by
  simp only [sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, ha,
    smul_zero, sub_self]

/-- **Conserved shift with nonzero, pairwise distinct coefficients.**
Over an infinite field, if `∑ i, p i = 0` and every two-element deletion of the family
`p` still spans, then there is `a : I → K` with `∑ i, a i • p i = 0`, `a i ≠ 0` for all
`i`, and `a` injective.  Consequently the shifted momenta `(1 - z * a i) • p i` are
conserved for every `z : K`. -/
theorem exists_conserved_shift [Infinite K] [DecidableEq I] (p : I → V)
    (hsum : ∑ i, p i = 0) (hspan : ComplementsSpan K p) :
    ∃ a : I → K, ∑ i, a i • p i = 0 ∧ (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
      ∀ z : K, ∑ i, (1 - z * a i) • p i = 0 := by
  classical
  set W : Submodule K (I → K) := conservationKernel K p with hW
  -- the finitely many functionals whose kernels are the "bad" hyperplanes:
  -- `a ↦ a i` (one per index) and `a ↦ a i - a j` (one per ordered pair `i ≠ j`)
  let π : I → (I → K) →ₗ[K] K := fun i => LinearMap.proj i
  let φ : I ⊕ {q : I × I // q.1 ≠ q.2} → W →ₗ[K] K := fun x =>
    match x with
    | Sum.inl i => (π i).comp W.subtype
    | Sum.inr ⟨(i, j), _⟩ => (π i - π j).comp W.subtype
  have hφ : ∀ x, φ x ≠ 0 := by
    rintro (i | ⟨⟨i, j⟩, hij⟩) h
    · -- the all-ones kernel vector has `i`-coordinate `1 ≠ 0`
      have h1 := LinearMap.congr_fun h ⟨1, one_mem_conservationKernel hsum⟩
      simp [φ, π] at h1
    · -- the separating kernel vector has `a i - a j = 1 ≠ 0`
      obtain ⟨a, ha, hai, haj⟩ := exists_mem_conservationKernel_separating hspan hij
      have h1 := LinearMap.congr_fun h ⟨a, ha⟩
      simp [φ, π, hai, haj] at h1
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_ne_zero φ hφ
  have hwker : ∑ i, (w : I → K) i • p i = 0 := mem_conservationKernel.mp w.2
  refine ⟨(w : I → K), hwker, fun i => ?_, fun i j hij => ?_,
    fun z => sum_shifted_smul_eq_zero hsum hwker z⟩
  · simpa [φ, π] using hw (Sum.inl i)
  · by_contra hne
    have h1 := hw (Sum.inr ⟨(i, j), hne⟩)
    simp [φ, π, hij] at h1

/-! ### Roots of the shift factors -/

omit [Fintype I] in
/-- For a shift `a` with nonzero, pairwise distinct coefficients, the roots
`r i = (a i)⁻¹` of the factors `1 - z * a i` are nonzero and pairwise distinct; `r i` is
a root of the `i`-th factor and of no other factor. -/
theorem shift_roots {a : I → K} (hne : ∀ i, a i ≠ 0) (hinj : Function.Injective a) :
    (∀ i, (a i)⁻¹ ≠ 0) ∧ Function.Injective (fun i => (a i)⁻¹) ∧
      (∀ i, 1 - (a i)⁻¹ * a i = 0) ∧ ∀ i j, i ≠ j → 1 - (a i)⁻¹ * a j ≠ 0 := by
  refine ⟨fun i => inv_ne_zero (hne i), inv_injective.comp hinj, fun i => ?_, fun i j hij h => ?_⟩
  · rw [inv_mul_cancel₀ (hne i), sub_self]
  · exact hij (hinj ((inv_mul_eq_one₀ (hne i)).mp (sub_eq_zero.mp h).symm))

/-- Existence form: a conserved shift `a` together with its root data
`r i = (a i)⁻¹` (nonzero, injective, `∑ i, (r i)⁻¹ • p i = 0`, and `r i` is a root of
the `i`-th factor `1 - z * a i` only). -/
theorem exists_conserved_shift_roots [Infinite K] [DecidableEq I] (p : I → V)
    (hsum : ∑ i, p i = 0) (hspan : ComplementsSpan K p) :
    ∃ a r : I → K, ∑ i, a i • p i = 0 ∧ (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
      (∀ i, r i = (a i)⁻¹) ∧ (∀ i, r i ≠ 0) ∧ Function.Injective r ∧
      ∑ i, (r i)⁻¹ • p i = 0 ∧ (∀ i, 1 - r i * a i = 0) ∧
      ∀ i j, i ≠ j → 1 - r i * a j ≠ 0 := by
  obtain ⟨a, ha, hne, hinj, -⟩ := exists_conserved_shift p hsum hspan
  obtain ⟨hr0, hrinj, hroot, hother⟩ := shift_roots hne hinj
  exact ⟨a, fun i => (a i)⁻¹, ha, hne, hinj, fun _ => rfl, hr0, hrinj, by simpa using ha,
    hroot, hother⟩

end YMEYM.ConservedShift
