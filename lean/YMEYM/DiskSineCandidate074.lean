import YMEYM.DiskSineActualEquation074

/-! The proposed sine expression from 072 is stated in actual BG objects.
Here its linear part is transported through the current mass equation.  The
three-cut contact mass and source matching remain separate obligations. -/
set_option autoImplicit false
namespace YMEYM.DiskSineCandidate074

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskDomainMass DiskDomainSine
open DiskCosineLocal DiskCosineLinear DiskCosineOperators
open DiskInsertionMoments DiskWeightedInsertion DiskEndpointOperator DiskInsertionMass
open DiskLeadingCollapse
open DiskLeadingInsertion DiskInsertionQuadratic DiskContactCuts
open DiskWordConvolution DiskShufflePrimitive
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def sineLinear (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  endpoint x (fun C => correctionCurrent s C A) B -
  endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B

def sineContact (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  triSum (fun C D E =>
    letter x D * anti (domainCurrent s C) (domainCurrent s E) A -
    letter x E * convolution (domainCurrent s C) (domainCurrent s D) A -
    letter x C * convolution (domainCurrent s E) (domainCurrent s D) A) B

def sineClosed (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  sineLinear s x B A + gradient (sp s x) (sineContact s x B) A

theorem actual_sine_short (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ)
    (B A : List ℕ) (hB : B.length ≤ 1) :
    sineCurrent s wt x B A = 0 := by
  cases A with
  | nil => simp [sineCurrent, weighted, moment3]
  | cons a A =>
    have hz (p : List ℕ × List ℕ) (hp : p ∈ cuts (a::A)) :
        phi s (p.1++x::p.2) B = (0,0) := by
      apply phi_zero_length
      have he := congrArg List.length (mem_cuts.mp hp)
      simp only [List.length_append, List.length_cons] at he ⊢
      omega
    unfold sineCurrent
    rw [DiskLeadingInsertion.weighted_cuts, moment3_cuts]
    have hw : ((cuts (a::A)).map fun p =>
        (p.1.map wt).sum * correctionCurrent s B (p.1++x::p.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      simp [correctionCurrent, hz p hp]
    have hm : ((cuts (a::A)).map fun p =>
        (p.1.map wt).sum^3 * domainCurrent s B (p.1++x::p.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      simp [domainCurrent, hz p hp]
    rw [hw, hm]
    ring

theorem sine_closed_short (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hB : B.length ≤ 1) :
    sineClosed s x B A = 0 := by
  have hn : domainCurrent s [] = (fun _ => (0:K)) := funext (domain_empty s)
  cases B with
  | nil => simp [sineClosed, sineLinear, sineContact, endpoint_nil,
      triSum, cutSum, cuts, gradient, letter, hn,
      anti, convolution_zero_left, convolution_zero_right]
  | cons b B =>
    have hb : B=[] := List.length_eq_zero_iff.mp
      (by simp only [List.length_cons] at hB; omega)
    subst B
    simp [sineClosed, sineLinear, sineContact, endpoint_single,
      triSum, cutSum, cuts, gradient, letter, hn,
      anti, convolution_zero_left, convolution_zero_right]

theorem gradient_cross_cubic (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) :
    gradient (sp s x)
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) B =
      gradient3 (sp s x) (domainCurrent s B) A := by
  unfold gradient gradient2 gradient3 domainCurrent
  by_cases hp : B.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
    ring
  · simp only [phi_zero_of_not_perm s hp, mul_zero]

theorem gradient_correction_support (s : ℕ → ℕ → K) (wt : ℕ → K)
    (B A : List ℕ) :
    gradient wt (fun C => correctionCurrent s C A) B =
      gradient wt (correctionCurrent s B) A := by
  unfold gradient correctionCurrent
  by_cases hp : B.Perm A
  · rw [(hp.map wt).sum_eq]
  · simp only [phi_zero_of_not_perm s hp, mul_zero]

theorem endpoint_correction_mass (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * endpoint x (fun C => correctionCurrent s C A) B =
      endpoint x (fun C => (numer s A C).2) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B := by
  have he := endpoint_mass s x (fun C => correctionCurrent s C A) B
  have hc : gradient (sp s x) (fun C => correctionCurrent s C A) =
      (fun C => gradient (sp s x) (correctionCurrent s C) A) :=
    funext (fun C => gradient_correction_support s (sp s x) C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C * correctionCurrent s C A) B =
      endpoint x (fun C => (numer s A C).2) B := by
    apply endpoint_congr_sublist
    intro C hC
    exact correction_mass_domain s A C (hr C hC)
  rw [hm] at he
  linear_combination -he

theorem endpoint_gradient2_mass (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * endpoint x
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B := by
  have he := endpoint_mass s x
    (fun C => gradient2 (sp s x) (domainCurrent s C) A) B
  have hc : gradient (sp s x)
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) =
      (fun C => gradient3 (sp s x) (domainCurrent s C) A) :=
    funext (fun C => gradient_cross_cubic s x C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C *
      gradient2 (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B := by
    apply endpoint_congr_sublist
    intro C hC
    unfold gradient2
    dsimp only
    rw [← leading_mass_domain s A C (hr C hC)]
    ring
  rw [hm] at he
  linear_combination -he

theorem sine_linear_mass (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : Regular s B) :
    sA s B * sineLinear s x B A =
      endpoint x (fun C => (numer s A C).2) B -
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B -
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B := by
  have h1 := endpoint_correction_mass s x B A hr
  have h2 := endpoint_gradient2_mass s x B A hr
  unfold sineLinear
  linear_combination h1 - h2

end YMEYM.DiskSineCandidate074
