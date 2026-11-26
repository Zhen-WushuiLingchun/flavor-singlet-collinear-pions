import YMEYM.DiskCosineForcing

/-! The proposed cosine expression satisfies the actual forced mass equation. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineClosedEquation
open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskCosineCubic DiskCosineOperators
open DiskCosineLinear DiskCosineQuartic DiskCosineForcing DiskCosineEndpointCuts
open DiskInsertionMoments DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskInsertionQuadratic DiskContactCuts DiskCorrectionContactCalculus
variable {K : Type*} [Field K]

theorem bracket_add_left (f g h : List ℕ → List ℕ → K) (B A : List ℕ) :
    bracketSum (fun C v => f C v+g C v) h B A = bracketSum f h B A+bracketSum g h B A := by
  simp only [bracketSum_cut,commutator_add_left,cutSum_add]

theorem bracket_add_right (f g h : List ℕ → List ℕ → K) (B A : List ℕ) :
    bracketSum f (fun C v => g C v+h C v) B A = bracketSum f g B A+bracketSum f h B A := by
  simp only [bracketSum_cut,commutator_add_right,cutSum_add]

theorem bracket_smul_left (c : K) (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    bracketSum (fun C v => c*f C v) g B A = c*bracketSum f g B A := by
  simp only [bracketSum_cut,commutator_smul_left,cutSum_smul]

theorem bracket_smul_right (c : K) (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    bracketSum f (fun C v => c*g C v) B A = c*bracketSum f g B A := by
  simp only [bracketSum_cut,commutator_smul_right,cutSum_smul]

theorem linear_remainder (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : DiskLeadingInsertion.Regular s B) :
    sA s B*cosineLinear s x B A -
      bracketSum (domainCurrent s) (cosineLinear s x) B A -
      bracketSum (cosineLinear s x) (domainCurrent s) B A =
      -3*gradientCross s x B A -
      3*endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  have hl := linear_mass_expanded s x B A hr
  rw [hl]
  have hf : cosineLinear s x = fun C v =>
      -3*endpoint x (fun D => gradient (sp s x) (domainCurrent s D) v) C := rfl
  rw [hf,bracket_smul_left,bracket_smul_right]
  unfold gradientCross gradientCurrent edge
  ring

theorem closed_mass_equation (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : DiskLeadingInsertion.Regular s B) :
    sA s B*cosineClosed s x B A =
      bracketSum (domainCurrent s) (cosineClosed s x) B A +
      bracketSum (cosineClosed s x) (domainCurrent s) B A -
      6*quadraticCross s x B A -
      3*endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B +
      ((decomp3 B).map fun p => cubicDomainBoundary s x p.1 p.2.1 p.2.2 A).sum +
      ((decomp4 B).map fun p => quarticDomainBoundary s x p.1 p.2.1 p.2.2.1 p.2.2.2 A).sum := by
  have h1 := linear_remainder s x B A hr
  have h2 := contact_mass_split s x B A hr
  have h3 := actual_higherContact_identity s x B A
  have h4 := cubic_forcing s x B A
  have hc : cosineClosed s x = fun C v => cosineLinear s x C v+cosineContact s x C v := rfl
  rw [hc,bracket_add_left,bracket_add_right]
  dsimp only
  linear_combination h1+h2+h3+h4

end YMEYM.DiskCosineClosedEquation
