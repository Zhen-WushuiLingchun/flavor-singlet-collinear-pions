import YMEYM.DiskDomainQuartic
import YMEYM.DiskLeadingEquation

/-! Actual quadratic domain recursion, including its cosine-order defect. -/
set_option autoImplicit false
namespace YMEYM.DiskDomainQuadratic
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingDuality DiskLeadingShuffle DiskLeadingEquation
open DiskDomainCubic DiskDomainQuartic DiskShufflePrimitive DiskWordConvolution
open DiskInsertionMoments CayleyRowIdentity CayleyShuffleSplits
variable {K : Type*} [Field K]

def correctionCurrent (s : ℕ → ℕ → K) (B A : List ℕ) : K := (phi s A B).2

theorem correctionCurrent_nil (s : ℕ → ℕ → K) (B : List ℕ) :
    correctionCurrent s B [] = 0 := rfl

theorem quadratic_domain (s : ℕ → ℕ → K) (A B : List ℕ) :
    (quadPart (phi s) A B).2 = ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (correctionCurrent s b.2) A +
      DiskWordConvolution.commutator (correctionCurrent s b.1) (domainCurrent s b.2) A).sum := by
  simp only [quadPart,snd_list_sum,List.map_map,Function.comp_def]
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  unfold DiskWordConvolution.commutator
  rw [convolution_decomp _ _ (domainCurrent_primitive s b.1).1 (correctionCurrent_nil s b.2),
    convolution_decomp _ _ (correctionCurrent_nil s b.2) (domainCurrent_primitive s b.1).1,
    convolution_decomp _ _ (correctionCurrent_nil s b.1) (domainCurrent_primitive s b.2).1,
    convolution_decomp _ _ (domainCurrent_primitive s b.2).1 (correctionCurrent_nil s b.1)]
  simp only [← sum_map_sub,← sum_map_add,domainCurrent,correctionCurrent]
  congr 1
  apply List.map_congr_left
  intro a _
  ring

theorem leading_numerator_domain (s : ℕ → ℕ → K) (A B : List ℕ) :
    (numer s A B).1 = ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (domainCurrent s b.2) A).sum := by
  rw [numer_fst_transpose,numer_fst_commutators]
  congr 1
  apply List.map_congr_left
  intro b _
  have h (C : List ℕ) : (fun w => (phi s C w).1) = domainCurrent s C :=
    funext (fun w => phi_fst_transpose s C w)
  rw [h,h]

theorem insert_commutator_left (x : ℕ) (f g : List ℕ → K) (hf : Primitive f) (A : List ℕ) :
    DiskWeightedInsertion.insert x (DiskWordConvolution.commutator f g) A =
      DiskWordConvolution.commutator f (DiskWeightedInsertion.insert x g) A := by
  unfold DiskWordConvolution.commutator
  rw [DiskWeightedInsertion.insert_sub,DiskWeightedInsertion.insert_convolution,
    DiskWeightedInsertion.insert_convolution,insertion_convolution_left x f g hf,
    DiskWeightedInsertion.convolution_insert_primitive x g f hf]
  ring

theorem insert_commutator_right (x : ℕ) (f g : List ℕ → K) (hg : Primitive g) (A : List ℕ) :
    DiskWeightedInsertion.insert x (DiskWordConvolution.commutator f g) A =
      DiskWordConvolution.commutator (DiskWeightedInsertion.insert x f) g A := by
  unfold DiskWordConvolution.commutator
  rw [DiskWeightedInsertion.insert_sub,DiskWeightedInsertion.insert_convolution,
    DiskWeightedInsertion.insert_convolution,insertion_convolution_left x g f hg,
    DiskWeightedInsertion.convolution_insert_primitive x f g hg]
  ring

theorem quadratic_domain_insertion (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.insert x (fun w => (quadPart (phi s) w B).2) A =
      ((decomp2 B).map fun b =>
        DiskWordConvolution.commutator (domainCurrent s b.1)
          (DiskWeightedInsertion.insert x (correctionCurrent s b.2)) A +
        DiskWordConvolution.commutator (DiskWeightedInsertion.insert x (correctionCurrent s b.1))
          (domainCurrent s b.2) A).sum := by
  have hq : (fun w => (quadPart (phi s) w B).2) = (fun w => ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (correctionCurrent s b.2) w +
      DiskWordConvolution.commutator (correctionCurrent s b.1) (domainCurrent s b.2) w).sum) :=
    funext (fun w => quadratic_domain s w B)
  rw [hq,insert_list_sum]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [DiskWeightedInsertion.insert_add,
    insert_commutator_left x _ _ (domainCurrent_primitive s b.1),
    insert_commutator_right x _ _ (domainCurrent_primitive s b.2)]

theorem moment2_list_sum {α : Type*} (wt : ℕ → K) (x : ℕ) (L : List α)
    (f : α → List ℕ → K) (A : List ℕ) :
    moment2 wt x (fun v => (L.map fun a => f a v).sum) A =
      (L.map fun a => moment2 wt x (f a) A).sum := by
  induction L with
  | nil =>
    have h := moment2_mul wt x (0:K) (fun _ => (0:K)) A
    simpa using h
  | cons a L ih => simp only [List.map_cons,List.sum_cons,moment2_add,ih]

def cosineCurrent (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (B A : List ℕ) : K :=
  DiskWeightedInsertion.insert x (correctionCurrent s B) A -
    3 * moment2 wt x (domainCurrent s B) A

def cosineQuadratic (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (C D A : List ℕ) : K :=
  DiskWordConvolution.commutator (domainCurrent s C) (cosineCurrent s wt x D) A +
  DiskWordConvolution.commutator (cosineCurrent s wt x C) (domainCurrent s D) A -
  6 * (convolution (DiskWeightedInsertion.gradient wt (domainCurrent s C))
        (DiskWeightedInsertion.weighted wt x (domainCurrent s D)) A -
      convolution (DiskWeightedInsertion.gradient wt (domainCurrent s D))
        (DiskWeightedInsertion.weighted wt x (domainCurrent s C)) A) -
  3 * (gradient2 wt (domainCurrent s C) A * domainCurrent s D [x] -
    gradient2 wt (domainCurrent s D) A * domainCurrent s C [x])

theorem cosine_quadratic (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.insert x (fun w => (quadPart (phi s) w B).2) A -
      3 * moment2 wt x (fun w => (numer s w B).1) A =
    ((decomp2 B).map fun b => cosineQuadratic s wt x b.1 b.2 A).sum := by
  rw [quadratic_domain_insertion]
  have hn : (fun w => (numer s w B).1) = (fun w => ((decomp2 B).map fun b =>
      DiskWordConvolution.commutator (domainCurrent s b.1) (domainCurrent s b.2) w).sum) :=
    funext (fun w => leading_numerator_domain s w B)
  rw [hn,moment2_list_sum,← List.sum_map_mul_left,← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [moment2_commutator wt x _ _ (domainCurrent_primitive s b.1)
    (domainCurrent_primitive s b.2)]
  unfold cosineQuadratic cosineCurrent DiskWordConvolution.commutator
  simp only [convolution_sub_left,convolution_sub_right,convolution_smul_left,
    convolution_smul_right]
  ring

theorem cosine_numerator_recursion (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ)
    (A B : List ℕ) :
    DiskWeightedInsertion.insert x (fun w => (numer s w B).2) A -
      3 * moment2 wt x (fun w => (numer s w B).1) A =
    ((decomp2 B).map fun b => cosineQuadratic s wt x b.1 b.2 A).sum +
    ((decomp3 B).map fun b => cubicDomainBoundary s x b.1 b.2.1 b.2.2 A).sum +
    ((decomp4 B).map fun b => quarticDomainBoundary s x b.1 b.2.1 b.2.2.1 b.2.2.2 A).sum := by
  have hn : (fun w => (numer s w B).2) = (fun w =>
      (quadPart (phi s) w B).2 + cubPart s (phi s) w B + quartPart (phi s) w B) := rfl
  rw [hn,DiskWeightedInsertion.insert_add,DiskWeightedInsertion.insert_add,
    cubic_domain_insertion,quartic_domain_insertion]
  have hq := cosine_quadratic s wt x A B
  linear_combination hq

end YMEYM.DiskDomainQuadratic
