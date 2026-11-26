import Mathlib

/-! A finite collection of coefficient vectors outside span(c,b) has one common
nonzero evaluation on the common kernel of c and b over an infinite field. -/

set_option autoImplicit false

namespace YMEYM.FiniteCommonKernel20261003

noncomputable section

open scoped BigOperators

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

def coefficientPair (f x : ι → K) : K := ∑ i, f i * x i

def dualPoint (φ : Module.Dual K (ι → K)) : ι → K := by
  classical
  exact fun i => φ (Pi.single i 1)

theorem coefficientPair_dualPoint (f : ι → K) (φ : Module.Dual K (ι → K)) :
    coefficientPair f (dualPoint φ) = φ f := by
  classical
  have he : (∑ i, (f i) • Pi.single i (1 : K)) = f := (pi_eq_sum_univ' f).symm
  calc
    coefficientPair f (dualPoint φ) = φ (∑ i, (f i) • Pi.single i (1 : K)) := by
      rw [map_sum]
      simp only [coefficientPair, dualPoint, map_smul, smul_eq_mul]
    _ = φ f := congrArg φ he

/-- This is a common point, not separate witnesses for individual factors. -/
theorem exists_common_kernel_avoiding [Infinite K] {η : Type*} [Finite η]
    (c b : ι → K) (f : η → ι → K)
    (hf : ∀ j, f j ∉ Submodule.span K ({c, b} : Set (ι → K))) :
    ∃ x : ι → K, coefficientPair c x = 0 ∧ coefficientPair b x = 0 ∧
      ∀ j, coefficientPair (f j) x ≠ 0 := by
  let W : Submodule K (ι → K) := Submodule.span K ({c, b} : Set (ι → K))
  let F (j : η) : Module.Dual K (Module.Dual K (ι → K)) :=
    Module.Dual.eval K (ι → K) (f j)
  have hw : ∀ j, ∃ φ ∈ W.dualAnnihilator, F j φ ≠ 0 := by
    intro j
    by_contra! hall
    apply hf j
    exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (f j)).mp hall
  obtain ⟨φ, hφ, hne⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W.dualAnnihilator F hw
  have hann := (Submodule.mem_dualAnnihilator φ).mp hφ
  refine ⟨dualPoint φ, ?_, ?_, ?_⟩
  · rw [coefficientPair_dualPoint]
    exact hann c (Submodule.subset_span (by simp))
  · rw [coefficientPair_dualPoint]
    exact hann b (Submodule.subset_span (by simp))
  · intro j
    rw [coefficientPair_dualPoint]
    exact hne j

end

end YMEYM.FiniteCommonKernel20261003
