import YMEYM.DiskCosineOperators

/-! Actual mass transport for the linear term in the cosine candidate. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineLinear
open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskDomainCubic DiskDomainQuadratic DiskDomainMass DiskCosineOperators
open DiskWeightedInsertion DiskEndpointOperator DiskInsertionMoments
open DiskWordConvolution CayleyRowIdentity
variable {K : Type*} [Field K]

theorem domain_empty (s : ℕ → ℕ → K) (A : List ℕ) :
    domainCurrent s [] A = 0 := by
  rw [domainCurrent,phi_fst_transpose]
  simp [phi_nil]

theorem leading_numerator_bracket (s : ℕ → ℕ → K) (B A : List ℕ) :
    (numer s A B).1 = bracketSum (domainCurrent s) (domainCurrent s) B A := by
  rw [bracketSum_decomp _ _ (domain_empty s) (domain_empty s)]
  exact leading_numerator_domain s A B

theorem gradient_cross_domain (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    gradient (sp s x) (fun C => gradient (sp s x) (domainCurrent s C) A) B =
      gradient2 (sp s x) (domainCurrent s B) A := by
  unfold gradient gradient2 domainCurrent
  by_cases hp : B.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
    ring
  · simp only [phi_zero_of_not_perm s hp,mul_zero]

theorem endpoint_mass_inner_gradient (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B * endpoint x (fun C => gradient (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have he := endpoint_mass s x (fun C => gradient (sp s x) (domainCurrent s C) A) B
  have hc : gradient (sp s x)
      (fun D => gradient (sp s x) (domainCurrent s D) A) =
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) :=
    funext (fun C => gradient_cross_domain s x C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C * gradient (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) B := by
    apply endpoint_congr_sublist
    intro C hC
    unfold gradient
    dsimp only
    rw [← leading_mass_domain s A C (hr C hC)]
    ring
  rw [hm] at he
  linear_combination -he

theorem linear_mass_bracket (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B * cosineLinear s x B A =
      -3 * endpoint x (fun C => gradient (sp s x)
        (bracketSum (domainCurrent s) (domainCurrent s) C) A) B -
      3 * endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have hn : (fun C => gradient (sp s x) (fun v => (numer s v C).1) A) =
      (fun C => gradient (sp s x) (bracketSum (domainCurrent s) (domainCurrent s) C) A) := by
    funext C
    congr 1
    funext v
    exact leading_numerator_bracket s C v
  have h := endpoint_mass_inner_gradient s x B A hr
  rw [hn] at h
  unfold cosineLinear
  linear_combination -3*h

theorem endpoint_gradient_bracket (wt : ℕ → K) (x : ℕ)
    (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    endpoint x (fun C => gradient wt (bracketSum f g C) A) B =
      bracketSum (fun C v => endpoint x (fun D => gradient wt (f D) v) C) g B A +
      bracketSum (fun C => gradient wt (f C))
        (fun C v => endpoint x (fun D => g D v) C) B A +
      (bracketSum (fun C v => endpoint x (fun D => f D v) C)
        (fun C => gradient wt (g C)) B A +
      bracketSum f (fun C v => endpoint x (fun D => gradient wt (g D) v) C) B A) := by
  have h : (fun C => gradient wt (bracketSum f g C) A) =
      (fun C => bracketSum (fun D => gradient wt (f D)) g C A +
        bracketSum f (fun D => gradient wt (g D)) C A) :=
    funext (fun C => gradient_bracket_inner wt f g C A)
  rw [h,endpoint_add,endpoint_bracketSum,endpoint_bracketSum]

theorem linear_mass_expanded (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    sA s B * cosineLinear s x B A =
      -3 * (bracketSum
        (fun C v => endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C)
        (domainCurrent s) B A +
      bracketSum (fun C => gradient (sp s x) (domainCurrent s C))
        (fun C v => endpoint x (fun D => domainCurrent s D v) C) B A +
      (bracketSum (fun C v => endpoint x (fun D => domainCurrent s D v) C)
        (fun C => gradient (sp s x) (domainCurrent s C)) B A +
      bracketSum (domainCurrent s)
        (fun C v => endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C) B A)) -
      3 * endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  rw [linear_mass_bracket s x B A hr,endpoint_gradient_bracket]

end YMEYM.DiskCosineLinear
