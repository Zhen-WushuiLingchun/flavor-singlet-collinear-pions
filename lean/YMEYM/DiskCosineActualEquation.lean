import YMEYM.DiskCosineClosedEquation

/-! The actual insertion cosine current in the same all-cut forced equation. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineActualEquation
open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskDomainQuadratic DiskDomainMass
open DiskCosineOperators DiskCosineLinear DiskCosineQuartic DiskCosineForcing
open DiskCosineClosedEquation DiskCosineEndpointCuts DiskLeadingInsertion DiskLeadingCollapse
open DiskInsertionMoments DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskContactCuts DiskContactMulticuts
open CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

theorem cosine_short (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (B A : List ℕ)
    (hB : B.length ≤ 1) : cosineCurrent s wt x B A = 0 := by
  cases A with
  | nil =>
    simp [cosineCurrent,DiskWeightedInsertion.insert,moment2,correctionCurrent,DiskPeriodBG.phi,phiFuel]
    split <;> rfl
  | cons a A =>
    have hz (p : List ℕ × List ℕ) (hp : p ∈ cuts (a::A)) :
        phi s (p.1++x::p.2) B = (0,0) := by
      apply phi_zero_length
      have he := congrArg List.length (mem_cuts.mp hp)
      simp only [List.length_append,List.length_cons] at he ⊢
      omega
    unfold cosineCurrent
    rw [DiskLeadingInsertion.insert_cuts,moment2_cuts]
    have hi : ((cuts (a::A)).map fun p => correctionCurrent s B (p.1++x::p.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      simp only [correctionCurrent,hz p hp]
    have hm : ((cuts (a::A)).map fun p =>
        (p.1.map wt).sum^2*domainCurrent s B (p.1++x::p.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      simp only [domainCurrent,hz p hp,mul_zero]
    rw [hi,hm]
    ring

theorem cosine_empty (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (A : List ℕ) :
    cosineCurrent s wt x [] A = 0 := cosine_short s wt x [] A (by simp)

theorem quadraticCross_decomp (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    quadraticCross s x B A = ((decomp2 B).map fun p =>
      convolution (gradientCurrent s x p.1) (edge (domainCurrent s) x p.2) A -
      convolution (gradientCurrent s x p.2) (edge (domainCurrent s) x p.1) A).sum := by
  unfold quadraticCross
  have he : edge (domainCurrent s) x [] = fun _ => (0:K) := funext (fun _ => endpoint_nil _ _)
  have hg : gradientCurrent s x [] = fun _ => (0:K) := by
    funext v
    rw [gradientCurrent_fun]
    simp
  apply cutSum_decomp
  all_goals intro U
  all_goals simp [he,hg,convolution_zero_left,convolution_zero_right]

theorem endpoint_gradient2_decomp (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B =
      ((decomp2 B).map fun p => gradient2 (sp s x) (domainCurrent s p.1) A*domainCurrent s p.2 [x] -
        gradient2 (sp s x) (domainCurrent s p.2) A*domainCurrent s p.1 [x]).sum := by
  rw [endpoint_as_decomp x _ (by simp [gradient2,domain_empty])]
  simp only [domainCurrent,actual_singleton]

theorem actual_mass_equation (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B*cosineCurrent s (sp s x) x B A =
      bracketSum (domainCurrent s) (cosineCurrent s (sp s x) x) B A +
      bracketSum (cosineCurrent s (sp s x) x) (domainCurrent s) B A -
      6*quadraticCross s x B A -
      3*endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B +
      ((decomp3 B).map fun p => cubicDomainBoundary s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p => quarticDomainBoundary s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  rw [cosine_current_recursion s (sp s x) x A B (hr B (List.Sublist.refl B)),
    bracketSum_decomp _ _ (domain_empty s) (cosine_empty s (sp s x) x),
    bracketSum_decomp _ _ (cosine_empty s (sp s x) x) (domain_empty s),
    quadraticCross_decomp,endpoint_gradient2_decomp]
  congr 2
  simp only [← sum_map_add,← sum_map_sub,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have he := (decomp2_spec _ _ hp).2.2
  have hC : p.1.Sublist B := by rw [← he];exact List.sublist_append_left _ _
  have hD : p.2.Sublist B := by rw [← he];exact List.sublist_append_right _ _
  have h1 : weighted (sp s x) x (domainCurrent s p.1) = edge (domainCurrent s) x p.1 :=
    funext (fun v => weighted_domain s x p.1 v (regular_sublist s hr hC))
  have h2 : weighted (sp s x) x (domainCurrent s p.2) = edge (domainCurrent s) x p.2 :=
    funext (fun v => weighted_domain s x p.2 v (regular_sublist s hr hD))
  simp only [cosineQuadratic,h1,h2,gradientCurrent]

end YMEYM.DiskCosineActualEquation
