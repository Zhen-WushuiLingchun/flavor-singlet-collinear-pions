import YMEYM.DiskDomainQuadratic

/-! The sine-order numerator recurrence coupled to the cosine current.
The complete closed monodromy identities are not hypotheses. -/
set_option autoImplicit false
namespace YMEYM.DiskDomainSine
open DiskPeriodBG DiskDomainCubic DiskDomainQuartic DiskDomainQuadratic
open DiskShufflePrimitive DiskWordConvolution DiskInsertionMoments DiskLeadingEquation
open CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

theorem weighted_commutator_left_primitive (wt : ℕ → K) (x : ℕ)
    (f g : List ℕ → K) (hf : Primitive f) (A : List ℕ) :
    DiskWeightedInsertion.weighted wt x (DiskWordConvolution.commutator f g) A =
      DiskWordConvolution.commutator (DiskWeightedInsertion.weighted wt x f) g A +
      DiskWordConvolution.commutator f (DiskWeightedInsertion.weighted wt x g) A +
      convolution (DiskWeightedInsertion.gradient wt f) (DiskWeightedInsertion.insert x g) A -
      DiskWeightedInsertion.gradient wt g A * f [x] := by
  unfold DiskWordConvolution.commutator
  rw [DiskWeightedInsertion.weighted_sub,DiskWeightedInsertion.weighted_convolution,
    DiskWeightedInsertion.weighted_convolution,
    DiskWeightedInsertion.convolution_insert_primitive x _ f hf]
  ring

theorem weighted_commutator_right_primitive (wt : ℕ → K) (x : ℕ)
    (f g : List ℕ → K) (hg : Primitive g) (A : List ℕ) :
    DiskWeightedInsertion.weighted wt x (DiskWordConvolution.commutator f g) A =
      DiskWordConvolution.commutator (DiskWeightedInsertion.weighted wt x f) g A +
      DiskWordConvolution.commutator f (DiskWeightedInsertion.weighted wt x g) A +
      DiskWeightedInsertion.gradient wt f A * g [x] -
      convolution (DiskWeightedInsertion.gradient wt g) (DiskWeightedInsertion.insert x f) A := by
  unfold DiskWordConvolution.commutator
  rw [DiskWeightedInsertion.weighted_sub,DiskWeightedInsertion.weighted_convolution,
    DiskWeightedInsertion.weighted_convolution,
    DiskWeightedInsertion.convolution_insert_primitive x _ g hg]
  ring

theorem moment3_list_sum {α : Type*} (wt : ℕ → K) (x : ℕ) (L : List α)
    (f : α → List ℕ → K) (A : List ℕ) :
    moment3 wt x (fun v => (L.map fun a => f a v).sum) A =
      (L.map fun a => moment3 wt x (f a) A).sum := by
  induction L with
  | nil =>
    have h := moment3_mul wt x (0:K) (fun _ => (0:K)) A
    simpa using h
  | cons a L ih => simp only [List.map_cons,List.sum_cons,moment3_add,ih]

def sineCurrent (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  DiskWeightedInsertion.weighted wt x (correctionCurrent s B) A -
    moment3 wt x (domainCurrent s B) A

def sineQuadratic (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (C D A : List ℕ) : K :=
  DiskWordConvolution.commutator (domainCurrent s C) (sineCurrent s wt x D) A +
  DiskWordConvolution.commutator (sineCurrent s wt x C) (domainCurrent s D) A +
  DiskWordConvolution.commutator (DiskWeightedInsertion.weighted wt x (domainCurrent s C))
    (correctionCurrent s D) A +
  DiskWordConvolution.commutator (correctionCurrent s C)
    (DiskWeightedInsertion.weighted wt x (domainCurrent s D)) A +
  convolution (DiskWeightedInsertion.gradient wt (domainCurrent s C))
    (cosineCurrent s wt x D) A -
  convolution (DiskWeightedInsertion.gradient wt (domainCurrent s D))
    (cosineCurrent s wt x C) A -
  3 * (convolution (gradient2 wt (domainCurrent s C))
      (DiskWeightedInsertion.weighted wt x (domainCurrent s D)) A -
    convolution (gradient2 wt (domainCurrent s D))
      (DiskWeightedInsertion.weighted wt x (domainCurrent s C)) A) +
  DiskWeightedInsertion.gradient wt (correctionCurrent s C) A * domainCurrent s D [x] -
  DiskWeightedInsertion.gradient wt (correctionCurrent s D) A * domainCurrent s C [x] -
  gradient3 wt (domainCurrent s C) A * domainCurrent s D [x] +
  gradient3 wt (domainCurrent s D) A * domainCurrent s C [x]

theorem sine_quadratic (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.weighted wt x (fun w => (quadPart (phi s) w B).2) A -
      moment3 wt x (fun w => (numer s w B).1) A =
    ((decomp2 B).map fun b => sineQuadratic s wt x b.1 b.2 A).sum := by
  have hq : (fun w => (quadPart (phi s) w B).2) = (fun w => ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (correctionCurrent s b.2) w +
      DiskWordConvolution.commutator (correctionCurrent s b.1) (domainCurrent s b.2) w).sum) :=
    funext (fun w => quadratic_domain s w B)
  have hn : (fun w => (numer s w B).1) = (fun w => ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (domainCurrent s b.2) w).sum) :=
    funext (fun w => leading_numerator_domain s w B)
  rw [hq,weighted_list_sum,hn,moment3_list_sum,← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [DiskWeightedInsertion.weighted_add,
    weighted_commutator_left_primitive wt x _ _ (domainCurrent_primitive s b.1),
    weighted_commutator_right_primitive wt x _ _ (domainCurrent_primitive s b.2),
    moment3_commutator wt x _ _ (domainCurrent_primitive s b.1) (domainCurrent_primitive s b.2)]
  unfold sineQuadratic sineCurrent cosineCurrent DiskWordConvolution.commutator
  simp only [convolution_sub_left,convolution_sub_right,convolution_smul_left,
    convolution_smul_right]
  ring

theorem sine_numerator_recursion (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ)
    (A B : List ℕ) :
    DiskWeightedInsertion.weighted wt x (fun w => (numer s w B).2) A -
      moment3 wt x (fun w => (numer s w B).1) A =
    ((decomp2 B).map fun b => sineQuadratic s wt x b.1 b.2 A).sum +
    DiskWeightedInsertion.weighted wt x (fun w => cubPart s (phi s) w B) A +
    DiskWeightedInsertion.weighted wt x (fun w => quartPart (phi s) w B) A := by
  have hn : (fun w => (numer s w B).2) = (fun w =>
      (quadPart (phi s) w B).2 + cubPart s (phi s) w B + quartPart (phi s) w B) := rfl
  rw [hn,DiskWeightedInsertion.weighted_add,DiskWeightedInsertion.weighted_add]
  have hq := sine_quadratic s wt x A B
  linear_combination hq

end YMEYM.DiskDomainSine
