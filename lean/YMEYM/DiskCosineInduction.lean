import YMEYM.DiskCosineActualEquation

/-! Arbitrary-length cosine monodromy for the literal disk BG recursion. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineInduction
open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskCosineOperators DiskCosineLinear
open DiskCosineLocal DiskCosineClosedEquation DiskCosineActualEquation DiskLeadingInsertion
open DiskWordConvolution DiskEndpointOperator DiskInsertionQuadratic DiskContactCuts
open CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

theorem closed_short (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hB : B.length ≤ 1) : cosineClosed s x B A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) := funext (domain_empty s)
  cases B with
  | nil => simp [cosineClosed,cosineLinear,cosineContact,endpoint_nil,triSum,cutSum,cuts,
      letter,anti,hn,convolution_zero_left,convolution_zero_right]
  | cons b B =>
    have hb : B=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hB;omega)
    subst B
    simp [cosineClosed,cosineLinear,cosineContact,endpoint_single,triSum,cutSum,cuts,
      letter,anti,hn,convolution_zero_left,convolution_zero_right]

theorem closed_empty (s : ℕ → ℕ → K) (x : ℕ) (A : List ℕ) :
    cosineClosed s x [] A = 0 := closed_short s x [] A (by simp)

theorem cosine_closed_aux (s : ℕ → ℕ → K) (x : ℕ) :
    ∀ n : ℕ, ∀ B : List ℕ, B.length=n → Regular s B → ∀ A : List ℕ,
      cosineCurrent s (sp s x) x B A = cosineClosed s x B A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hn hr A
    by_cases hB : 2 ≤ B.length
    · have hs : ∀ U : List ℕ,U.Sublist B → U.length < B.length →
          cosineCurrent s (sp s x) x U = cosineClosed s x U := by
        intro U hu hl
        funext v
        exact ih U.length (by omega) U rfl (regular_sublist s hr hu) v
      have hq1 : bracketSum (domainCurrent s) (cosineCurrent s (sp s x) x) B A =
          bracketSum (domainCurrent s) (cosineClosed s x) B A := by
        rw [bracketSum_decomp _ _ (domain_empty s) (cosine_empty s (sp s x) x),
          bracketSum_decomp _ _ (domain_empty s) (closed_empty s x)]
        congr 1
        apply List.map_congr_left
        intro p hp
        have he := (decomp2_spec _ _ hp).2.2
        have hu : p.2.Sublist B := by rw [← he];exact List.sublist_append_right _ _
        rw [hs p.2 hu (decomp2_len hp).2]
      have hq2 : bracketSum (cosineCurrent s (sp s x) x) (domainCurrent s) B A =
          bracketSum (cosineClosed s x) (domainCurrent s) B A := by
        rw [bracketSum_decomp _ _ (cosine_empty s (sp s x) x) (domain_empty s),
          bracketSum_decomp _ _ (closed_empty s x) (domain_empty s)]
        congr 1
        apply List.map_congr_left
        intro p hp
        have he := (decomp2_spec _ _ hp).2.2
        have hu : p.1.Sublist B := by rw [← he];exact List.sublist_append_left _ _
        rw [hs p.1 hu (decomp2_len hp).1]
      have hm : sA s B*cosineCurrent s (sp s x) x B A = sA s B*cosineClosed s x B A := by
        rw [actual_mass_equation s x B A hr,closed_mass_equation s x B A hr,hq1,hq2]
      exact mul_left_cancel₀ (hr B (List.Sublist.refl B) hB) hm
    · rw [cosine_short s (sp s x) x B A (by omega),closed_short s x B A (by omega)]

/-- All ingredients are the literal BG currents. Regularity asserts only that the
original second-word subword denominators are nonzero. No distinctness or target
monodromy identity is assumed. -/
theorem cosine_closed (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    cosineCurrent s (sp s x) x B A = cosineClosed s x B A :=
  cosine_closed_aux s x B.length B rfl hr A

end YMEYM.DiskCosineInduction
