import YMEYM.DiskProperCosineMass108

/-! The actual order-two BG cosine numerator row, before the whole-word root
mass is divided out. It equals the root mass times the 065 closed cosine
candidate whenever every strictly shorter second-word channel is regular, so
it vanishes on a zero-mass root. No whole-root inverse is used. -/
set_option autoImplicit false

namespace YMEYM.DiskAmputatedCosine108

open DiskPeriodBG DiskLeadingInsertion DiskInsertionQuadratic DiskInsertionMoments
open DiskDomainCubic DiskDomainQuadratic DiskDomainQuartic DiskDomainMass
open DiskCosineOperators DiskCosineLinear DiskCosineForcing DiskCosineEndpointCuts
open DiskEndpointOperator
open DiskCosineActualEquation DiskCosineInduction
open DiskAmputatedSine085 DiskProperCosineMass108
open DiskWeightedInsertion DiskWordConvolution CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

/-- Literal order-two cosine numerator row before dividing by the whole-word root mass. -/
def amputatedCosine (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  DiskWeightedInsertion.insert x (fun w => (numer s w B).2) A -
    3 * moment2 (sp s x) x (fun w => (numer s w B).1) A

/-- C1. Actual BG numerator recursion of the amputated cosine row (no hypotheses). -/
theorem amputatedCosine_recursion (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    amputatedCosine s x B A =
      ((decomp2 B).map fun b => cosineQuadratic s (sp s x) x b.1 b.2 A).sum +
      ((decomp3 B).map fun b => cubicDomainBoundary s x b.1 b.2.1 b.2.2 A).sum +
      ((decomp4 B).map fun b =>
        quarticDomainBoundary s x b.1 b.2.1 b.2.2.1 b.2.2.2 A).sum :=
  cosine_numerator_recursion s (sp s x) x A B

/-- C2. Dictionary to the accepted totalized current, valid only on a nonzero root. -/
theorem amputatedCosine_eq_root_mass_current (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : 2 ≤ B.length → sA s B ≠ 0) :
    amputatedCosine s x B A = sA s B * cosineCurrent s (sp s x) x B A :=
  (cosine_mass s (sp s x) x A B hr).symm

/-- On every two-block deconcatenation of `B`, the actual quadratic cosine source
equals the one built from the closed candidate. Only the two strictly shorter
blocks are required to be regular. -/
theorem quadratic_source_closed_proper (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) :
    ((decomp2 B).map fun b => cosineQuadratic s (sp s x) x b.1 b.2 A).sum =
      bracketSum (domainCurrent s) (cosineClosed s x) B A +
      bracketSum (cosineClosed s x) (domainCurrent s) B A -
      6 * quadraticCross s x B A -
      3 * endpoint x (fun C => gradient2 (sp s x) (domainCurrent s C) A) B := by
  rw [bracketSum_decomp _ _ (domain_empty s) (closed_empty s x),
    bracketSum_decomp _ _ (closed_empty s x) (domain_empty s),
    quadraticCross_decomp, endpoint_gradient2_decomp]
  simp only [← sum_map_add, ← sum_map_sub, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hC := proper_regular_decomp2_left s B hr p hp
  have hD := proper_regular_decomp2_right s B hr p hp
  have h1 : weighted (sp s x) x (domainCurrent s p.1) = edge (domainCurrent s) x p.1 :=
    funext (fun v => weighted_domain s x p.1 v hC)
  have h2 : weighted (sp s x) x (domainCurrent s p.2) = edge (domainCurrent s) x p.2 :=
    funext (fun v => weighted_domain s x p.2 v hD)
  have c1 : cosineCurrent s (sp s x) x p.1 = cosineClosed s x p.1 :=
    funext (fun v => cosine_closed s x p.1 v hC)
  have c2 : cosineCurrent s (sp s x) x p.2 = cosineClosed s x p.2 :=
    funext (fun v => cosine_closed s x p.2 v hD)
  simp only [cosineQuadratic, h1, h2, c1, c2, gradientCurrent]

/-- C3 (main). The actual amputated cosine row equals the whole-word root mass
times the 065 closed candidate. Only strictly shorter second-word channels are
assumed regular; the whole root may vanish and is never divided out. -/
theorem amputatedCosine_eq_root_mass_candidate (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) :
    amputatedCosine s x B A = sA s B * cosineClosed s x B A := by
  rw [amputatedCosine_recursion, closed_mass_equation_proper s x B A hr,
    quadratic_source_closed_proper s x B A hr]

/-- Short and empty second words: every strictly shorter sublist is empty. -/
theorem properRegular_short (s : ℕ → ℕ → K) (B : List ℕ) (hB : B.length ≤ 1) :
    ProperRegular s B := by
  intro U _ hU W hWs hW
  have hWU : W.length ≤ U.length := hWs.length_le
  exfalso
  omega

/-- Sanity corollary of C3 on short second words (no hypotheses beyond length). -/
theorem amputatedCosine_short (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hB : B.length ≤ 1) : amputatedCosine s x B A = 0 := by
  rw [amputatedCosine_eq_root_mass_candidate s x B A (properRegular_short s B hB),
    closed_short s x B A hB, mul_zero]

/-- C4. Zero-root vanishing of the actual amputated cosine row. -/
theorem amputatedCosine_zero_on_zero_root (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) (h0 : sA s B = 0) :
    amputatedCosine s x B A = 0 := by
  rw [amputatedCosine_eq_root_mass_candidate s x B A hr, h0, zero_mul]

/-- C4, insertion form. -/
theorem cosine_insertion_identity_zero_root (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) (h0 : sA s B = 0) :
    DiskWeightedInsertion.insert x (fun w => (numer s w B).2) A =
      3 * moment2 (sp s x) x (fun w => (numer s w B).1) A := by
  have h := amputatedCosine_zero_on_zero_root s x B A hr h0
  unfold amputatedCosine at h
  exact sub_eq_zero.mp h

/-- Positional cut form of the amputated cosine row (no hypotheses). -/
theorem amputatedCosine_cuts (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ) :
    amputatedCosine s x B A =
      ((cuts A).map fun p => (numer s (p.1 ++ x :: p.2) B).2).sum -
      3 * ((cuts A).map fun p =>
        ((p.1.map (sp s x)).sum) ^ 2 * (numer s (p.1 ++ x :: p.2) B).1).sum := by
  unfold amputatedCosine
  rw [DiskInsertionMoments.insert_cuts, moment2_cuts]

/-- General positional cut form of C3. -/
theorem cosine_cut_identity_root_mass (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) :
    ((cuts A).map fun p => (numer s (p.1 ++ x :: p.2) B).2).sum -
      3 * ((cuts A).map fun p =>
        ((p.1.map (sp s x)).sum) ^ 2 * (numer s (p.1 ++ x :: p.2) B).1).sum =
      sA s B * cosineClosed s x B A := by
  rw [← amputatedCosine_cuts, amputatedCosine_eq_root_mass_candidate s x B A hr]

/-- C5. Positional cut dictionary on a zero root. -/
theorem cosine_cut_identity_zero_root (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) (h0 : sA s B = 0) :
    ((cuts A).map fun p => (numer s (p.1 ++ x :: p.2) B).2).sum =
      3 * ((cuts A).map fun p =>
        ((p.1.map (sp s x)).sum) ^ 2 * (numer s (p.1 ++ x :: p.2) B).1).sum := by
  have h := cosine_cut_identity_root_mass s x B A hr
  rw [h0, zero_mul] at h
  exact sub_eq_zero.mp h

end YMEYM.DiskAmputatedCosine108
