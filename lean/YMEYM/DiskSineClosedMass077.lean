import YMEYM.DiskSineSourceAssembly077

/-! The proposed sine expression's mass equation, with the actual contact
mass split and without a sine identity hypothesis. -/
set_option autoImplicit false
namespace YMEYM.DiskSineClosedMass077

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic
open DiskSineCandidate074 DiskSineContactMass077
open DiskWeightedInsertion DiskInsertionMoments DiskEndpointOperator
open DiskCosineOperators DiskLeadingInsertion

variable {K : Type*} [Field K]

theorem gradient_smul_current (wt : ℕ → K) (c : K)
    (f : List ℕ → K) (A : List ℕ) :
    c * gradient wt f A = gradient wt (fun v => c * f v) A := by
  unfold gradient
  ring

theorem sine_closed_mass (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * sineClosed s x B A =
      endpoint x (fun C => (numer s A C).2) B -
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B -
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B +
      gradient (sp s x) (higherSineContact s x B) A +
      gradient (sp s x) (crossSineContact s x B) A := by
  unfold sineClosed
  rw [mul_add, sine_linear_mass s x B A hr]
  rw [gradient_smul_current]
  have hm : (fun v => sA s B * sineContact s x B v) =
      fun v => higherSineContact s x B v + crossSineContact s x B v :=
    funext (fun v => sine_contact_mass_split s x B v hr)
  rw [hm]
  simp only [gradient, mul_add]
  ring

end YMEYM.DiskSineClosedMass077
