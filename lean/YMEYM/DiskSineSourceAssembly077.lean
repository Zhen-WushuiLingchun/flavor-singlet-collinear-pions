import YMEYM.DiskSineCubicThree077

/-! An exact source-side identity for the literal order-two BG recursion.
Both weighted sources are the actual `cubPart` and `quartPart` from 029;
the endpoint sources are the same actual vertices in the second word. -/
set_option autoImplicit false
namespace YMEYM.DiskSineSourceAssembly077

open DiskPeriodBG DiskDomainCubic DiskDomainQuartic
open DiskSineQuarticAssembly077 DiskSineCubicTransport077
open DiskSineCubicThree077 DiskSineCubicVertex077
open DiskWeightedInsertion DiskEndpointOperator DiskContactCuts
open DiskLeadingInsertion

variable {K : Type*} [Field K]

theorem actual_source_assembly (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      cubicWeightedPart s x B A +
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
  have hc := cubic_source_defect_split s x B A hr
  have hq := actual_quartic_mass_assembly s x B A hr
  linear_combination hc + hq

theorem actual_source_three_four (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    (weighted (sp s x) x (fun w => cubPart s (phi s) w B) A +
      weighted (sp s x) x (fun w => quartPart (phi s) w B) A) -
    (endpoint x (fun Z => cubPart s (phi s) A Z) B +
      endpoint x (fun Z => quartPart (phi s) A Z) B) =
      triSum (fun C D E =>
        scaledCross s x C D E A - 2 * g2Kernel s x C D E A -
        g3Kernel s x C D E A + 3 * t1Kernel s x C D E A +
        3 * t2Kernel s x C D E A) B +
      quadSum (fun C D E H => quarticMassKernel s x C D E H A) B := by
  rw [actual_source_assembly s x B A hr, cubic_weighted_part_expanded]

end YMEYM.DiskSineSourceAssembly077
