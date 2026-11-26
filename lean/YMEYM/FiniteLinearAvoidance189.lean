import Mathlib.Algebra.Module.Submodule.Union
import YMEYM.DiskPeriodBG

/-! Simultaneous avoidance of finitely many nonzero linear functionals over an
infinite field, including witnesses constrained to a fixed submodule. -/
set_option autoImplicit false
namespace YMEYM.FiniteLinearAvoidance189
noncomputable section
open DiskPeriodBG

/-- A finite family of linear functionals that are individually nonzero at
some vector is simultaneously nonzero at one vector. -/
theorem finite_linear_avoidance {K V ι : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (S : Finset ι) (f : ι → V →ₗ[K] K)
    (h : ∀ i ∈ S, ∃ v : V, f i v ≠ 0) :
    ∃ v : V, ∀ i ∈ S, f i v ≠ 0 := by
  let g : S → Module.Dual K V := fun i => f i
  have hg : ∀ i : S, ∃ v : V, g i v ≠ 0 := fun i => h i i.property
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists g hg
  exact ⟨v, fun i hi => hv ⟨i, hi⟩⟩

/-- List-indexed form, retaining the literal membership API used by finite
channel-word enumerations. Duplicate indices do not affect the conclusion. -/
theorem list_linear_avoidance {K V ι : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (L : List ι) (f : ι → V →ₗ[K] K)
    (h : ∀ i ∈ L, ∃ v : V, f i v ≠ 0) :
    ∃ v : V, ∀ i ∈ L, f i v ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := finite_linear_avoidance L.toFinset f
    (fun i hi => h i (List.mem_toFinset.mp hi))
  exact ⟨v, fun i hi => hv i (List.mem_toFinset.mpr hi)⟩

/-- The same finite avoidance with all witnesses and the final vector in one
fixed submodule, useful for linear conservation and root constraints. -/
theorem finite_linear_avoidance_in_submodule {K V ι : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (S : Finset ι) (f : ι → V →ₗ[K] K)
    (h : ∀ i ∈ S, ∃ v : V, v ∈ W ∧ f i v ≠ 0) :
    ∃ v : V, v ∈ W ∧ ∀ i ∈ S, f i v ≠ 0 := by
  let g : S → Module.Dual K V := fun i => f i
  have hg : ∀ i : S, ∃ v : V, v ∈ W ∧ g i v ≠ 0 :=
    fun i => h i i.property
  obtain ⟨v, hvW, hv⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W g hg
  exact ⟨v, hvW, fun i hi => hv ⟨i, hi⟩⟩

private theorem sp_add {K : Type*} [Field K]
    (s t : ℕ → ℕ → K) (i j : ℕ) :
    sp (s + t) i j = sp s i j + sp t i j := by
  unfold sp
  split <;> simp [Pi.add_apply]

private theorem sp_smul {K : Type*} [Field K]
    (c : K) (s : ℕ → ℕ → K) (i j : ℕ) :
    sp (c • s) i j = c * sp s i j := by
  unfold sp
  split <;> simp [Pi.smul_apply, smul_eq_mul]

private theorem mass_add {K : Type*} [Field K]
    (s t : ℕ → ℕ → K) (A : List ℕ) :
    sA (s + t) A = sA s A + sA t A := by
  induction A with
  | nil => simp [sA]
  | cons a A ih =>
    simp only [sA, sp_add, ih, List.sum_map_add]
    abel

private theorem mass_smul {K : Type*} [Field K]
    (c : K) (s : ℕ → ℕ → K) (A : List ℕ) :
    sA (c • s) A = c * sA s A := by
  induction A with
  | nil => simp [sA]
  | cons a A ih =>
    simp only [sA, sp_smul, ih, List.sum_map_mul_left]
    ring

/-- The actual region mass `DiskPeriodBG.sA` as a linear functional on the
free Mandelstam table. -/
def massLinear {K : Type*} [Field K] (A : List ℕ) :
    (ℕ → ℕ → K) →ₗ[K] K where
  toFun := fun s => sA s A
  map_add' := fun s t => mass_add s t A
  map_smul' := fun c s => by
    simpa [smul_eq_mul] using mass_smul c s A

@[simp] theorem massLinear_apply {K : Type*} [Field K]
    (A : List ℕ) (s : ℕ → ℕ → K) : massLinear A s = sA s A := rfl

/-- The simultaneous zero-root submodule for two actual region masses. -/
def twoMassKernel {K : Type*} [Field K] (A C : List ℕ) :
    Submodule K (ℕ → ℕ → K) := (massLinear A).ker ⊓ (massLinear C).ker

@[simp] theorem mem_twoMassKernel {K : Type*} [Field K]
    (A C : List ℕ) (t : ℕ → ℕ → K) :
    t ∈ twoMassKernel A C ↔ sA t A = 0 ∧ sA t C = 0 := by
  simp [twoMassKernel]

/-- Pointwise nonzero witnesses inside the two actual zero-root hyperplanes
combine into one table direction avoiding every channel in the literal list. -/
theorem two_mass_kernel_list_avoidance {K : Type*}
    [Field K] [Infinite K] (A C : List ℕ) (L : List (List ℕ))
    (h : ∀ T ∈ L, ∃ t : ℕ → ℕ → K,
      sA t A = 0 ∧ sA t C = 0 ∧ sA t T ≠ 0) :
    ∃ t : ℕ → ℕ → K,
      sA t A = 0 ∧ sA t C = 0 ∧ ∀ T ∈ L, sA t T ≠ 0 := by
  classical
  let W := twoMassKernel (K := K) A C
  have hw : ∀ T ∈ L.toFinset,
      ∃ t : ℕ → ℕ → K, t ∈ W ∧ massLinear T t ≠ 0 := by
    intro T hT
    obtain ⟨t, hA, hC, hne⟩ := h T (List.mem_toFinset.mp hT)
    exact ⟨t, (mem_twoMassKernel A C t).mpr ⟨hA, hC⟩, hne⟩
  obtain ⟨t, htW, ht⟩ :=
    finite_linear_avoidance_in_submodule W L.toFinset massLinear hw
  have hroots := (mem_twoMassKernel A C t).mp htW
  exact ⟨t, hroots.1, hroots.2,
    fun T hT => ht T (List.mem_toFinset.mpr hT)⟩

end
end YMEYM.FiniteLinearAvoidance189
