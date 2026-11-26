import YMEYM.DiskDomainMass
import YMEYM.DiskCosineLocal
import YMEYM.DiskContactMulticuts
import YMEYM.DiskContactTransport

/-! Operators and the explicitly stated candidate cosine solution. -/
set_option autoImplicit false
namespace YMEYM.DiskCosineOperators
open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskDomainCubic DiskDomainQuadratic DiskDomainMass DiskCosineLocal
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskContactCuts DiskContactMulticuts DiskContactTransport DiskCorrectionContactCalculus
open CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

theorem gradient_convolution (wt : ℕ → K) (f g : List ℕ → K) (A : List ℕ) :
    gradient wt (convolution f g) A =
      convolution (gradient wt f) g A + convolution f (gradient wt g) A := by
  unfold gradient convolution cutSum
  rw [← List.sum_map_mul_left,← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  have he : (A.map wt).sum = (p.1.map wt).sum + (p.2.map wt).sum := by
    rw [← mem_cuts.mp hp,List.map_append,List.sum_append]
  rw [he]
  ring

theorem gradient_commutator (wt : ℕ → K) (f g : List ℕ → K) (A : List ℕ) :
    gradient wt (DiskWordConvolution.commutator f g) A =
      DiskWordConvolution.commutator (gradient wt f) g A +
      DiskWordConvolution.commutator f (gradient wt g) A := by
  unfold DiskWordConvolution.commutator
  have hs : gradient wt (fun v => convolution f g v-convolution g f v) A =
      gradient wt (convolution f g) A-gradient wt (convolution g f) A := by
    simp only [gradient,mul_sub]
  rw [hs,gradient_convolution,gradient_convolution]
  ring

theorem gradient_bracket_inner (wt : ℕ → K) (f g : List ℕ → List ℕ → K)
    (B A : List ℕ) :
    gradient wt (bracketSum f g B) A =
      bracketSum (fun C => gradient wt (f C)) g B A +
      bracketSum f (fun C => gradient wt (g C)) B A := by
  unfold gradient bracketSum
  rw [← List.sum_map_mul_left,← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  exact gradient_commutator wt (f p.1) (g p.2) A

theorem endpoint_gradient_commute (wt : ℕ → K) (x : ℕ)
    (f : List ℕ → List ℕ → K) (B A : List ℕ) :
    endpoint x (fun C => gradient wt (f C) A) B =
      gradient wt (fun v => endpoint x (fun C => f C v) B) A := by
  simp only [gradient,endpoint_mul]

theorem gradient_domain (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    gradient (sp s x) (domainCurrent s B) A =
      (B.map (sp s x)).sum * domainCurrent s B A := by
  unfold gradient domainCurrent
  by_cases hp : B.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
  · simp only [phi_zero_of_not_perm s hp,mul_zero]

theorem weighted_domain (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : Regular s B) :
    weighted (sp s x) x (domainCurrent s B) A =
      endpoint x (fun C => domainCurrent s C A) B := by
  have hf : domainCurrent s B = (fun v => (phi s B v).1) :=
    funext (fun v => phi_fst_transpose s v B)
  rw [hf,weighted_current s x B A hr]
  unfold domainCurrent
  congr 1
  funext C
  exact phi_fst_transpose s C A

def cosineLinear (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  -3 * endpoint x (fun C => gradient (sp s x) (domainCurrent s C) A) B

def cosineContact (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    2 * letter x D * anti (domainCurrent s C) (domainCurrent s E) A -
    letter x E * anti (domainCurrent s C) (domainCurrent s D) A -
    letter x C * anti (domainCurrent s D) (domainCurrent s E) A) B

def cosineClosed (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  cosineLinear s x B A + cosineContact s x B A

end YMEYM.DiskCosineOperators
