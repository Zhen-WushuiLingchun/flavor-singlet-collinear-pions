import YMEYM.DiskSineSourceForcing077

/-! Second first-word moments of the quadratic BG bracket, and their exact
transport under the second-word endpoint operator. -/
set_option autoImplicit false
namespace YMEYM.DiskSineQuadraticCalculus077

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic
open DiskCosineLocal DiskCosineOperators DiskCosineForcing
open DiskCosineQuartic
open DiskSineTripleForcing077 DiskSineCandidate074
open DiskWordConvolution DiskShufflePrimitive DiskWeightedInsertion
open DiskEndpointOperator DiskInsertionQuadratic DiskInsertionMoments
open DiskContactCuts DiskContactMulticuts DiskCorrectionContactCalculus
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

theorem correction_empty (s : ℕ → ℕ → K) (A : List ℕ) :
    correctionCurrent s [] A = 0 := by
  cases A with
  | nil => simp [correctionCurrent, DiskPeriodBG.phi_nil]
  | cons a A =>
    simp [correctionCurrent, DiskLeadingCollapse.phi_zero_length s (a::A) [] (by simp)]

theorem quadratic_part_brackets (s : ℕ → ℕ → K)
    (B A : List ℕ) :
    (quadPart (phi s) A B).2 =
      bracketSum (domainCurrent s) (correctionCurrent s) B A +
      bracketSum (correctionCurrent s) (domainCurrent s) B A := by
  rw [bracketSum_decomp _ _ (DiskCosineLinear.domain_empty s)
    (correction_empty s),
    bracketSum_decomp _ _ (correction_empty s)
    (DiskCosineLinear.domain_empty s),
    ← sum_map_add]
  exact quadratic_domain s A B

theorem gradient2_list_sum {α : Type*} (wt : ℕ → K)
    (L : List α) (F : α → List ℕ → K) (A : List ℕ) :
    gradient2 wt (fun v => (L.map fun p => F p v).sum) A =
      (L.map fun p => gradient2 wt (F p) A).sum := by
  unfold gradient2
  simp only [← List.sum_map_mul_left]

theorem gradient2_convolution (wt : ℕ → K)
    (f g : List ℕ → K) (A : List ℕ) :
    gradient2 wt (convolution f g) A =
      convolution (gradient2 wt f) g A +
      2 * convolution (gradient wt f) (gradient wt g) A +
      convolution f (gradient2 wt g) A := by
  unfold gradient2 gradient convolution cutSum
  simp only [← List.sum_map_mul_left, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hm : (A.map wt).sum =
      (p.1.map wt).sum + (p.2.map wt).sum := by
    rw [← mem_cuts.mp hp, List.map_append, List.sum_append]
  rw [hm]
  ring

theorem gradient2_commutator (wt : ℕ → K)
    (f g : List ℕ → K) (A : List ℕ) :
    gradient2 wt (commutator f g) A =
      commutator (gradient2 wt f) g A +
      2 * commutator (gradient wt f) (gradient wt g) A +
      commutator f (gradient2 wt g) A := by
  unfold DiskWordConvolution.commutator
  have hs : gradient2 wt (fun v =>
      convolution f g v - convolution g f v) A =
      gradient2 wt (convolution f g) A -
      gradient2 wt (convolution g f) A := by
    unfold gradient2
    ring
  rw [hs, gradient2_convolution, gradient2_convolution]
  ring

theorem gradient2_bracket_inner (wt : ℕ → K)
    (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    gradient2 wt (bracketSum f g B) A =
      bracketSum (fun C => gradient2 wt (f C)) g B A +
      2 * bracketSum (fun C => gradient wt (f C))
        (fun C => gradient wt (g C)) B A +
      bracketSum f (fun C => gradient2 wt (g C)) B A := by
  unfold bracketSum
  rw [gradient2_list_sum]
  simp only [← List.sum_map_mul_left, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  exact gradient2_commutator wt (f p.1) (g p.2) A

theorem endpoint_gradient2_bracket (wt : ℕ → K) (x : ℕ)
    (f g : List ℕ → List ℕ → K) (B A : List ℕ) :
    endpoint x (fun C => gradient2 wt (bracketSum f g C) A) B =
      bracketSum (fun C v => endpoint x
        (fun D => gradient2 wt (f D) v) C) g B A +
      bracketSum (fun C => gradient2 wt (f C))
        (fun C v => endpoint x (fun D => g D v) C) B A +
      2 * (bracketSum (fun C v => endpoint x
        (fun D => gradient wt (f D) v) C)
        (fun C => gradient wt (g C)) B A +
        bracketSum (fun C => gradient wt (f C))
        (fun C v => endpoint x
          (fun D => gradient wt (g D) v) C) B A) +
      bracketSum (fun C v => endpoint x (fun D => f D v) C)
        (fun C => gradient2 wt (g C)) B A +
      bracketSum f (fun C v => endpoint x
        (fun D => gradient2 wt (g D) v) C) B A := by
  have h : (fun C => gradient2 wt (bracketSum f g C) A) =
      fun C => bracketSum (fun D => gradient2 wt (f D)) g C A +
        2 * bracketSum (fun D => gradient wt (f D))
          (fun D => gradient wt (g D)) C A +
        bracketSum f (fun D => gradient2 wt (g D)) C A :=
    funext (fun C => gradient2_bracket_inner wt f g C A)
  rw [h, endpoint_add, endpoint_add, endpoint_mul,
    endpoint_bracketSum, endpoint_bracketSum,
    endpoint_bracketSum]
  ring

end YMEYM.DiskSineQuadraticCalculus077
