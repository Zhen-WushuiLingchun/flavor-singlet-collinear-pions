import YMEYM.DiskInsertionMoments
import YMEYM.DiskLeadingDuality

/-! The literal cubic BG correction as a convolution in the domain word.
This exposes why integrand shuffle primitivity does not automatically give
second-order domain shuffle primitivity. -/
set_option autoImplicit false
namespace YMEYM.DiskDomainCubic
open DiskPeriodBG DiskLeadingDuality DiskLeadingShuffle DiskShufflePrimitive
open DiskWordConvolution CayleyRowIdentity
variable {K : Type*} [Field K]

theorem kdot_perm_left (s : ℕ → ℕ → K) {U V : List ℕ} (h : U.Perm V)
    (W : List ℕ) : kdot s U W = kdot s V W := by
  exact (h.map (fun a => (W.map fun b => sp s a b).sum)).sum_eq

theorem kdot_perm_right (s : ℕ → ℕ → K) (U : List ℕ) {V W : List ℕ}
    (h : V.Perm W) : kdot s U V = kdot s U W := by
  unfold kdot
  congr 1
  apply List.map_congr_left
  intro a _
  exact (h.map (sp s a)).sum_eq

theorem kdot_comm (s : ℕ → ℕ → K) (U V : List ℕ) :
    kdot s U V = kdot s V U := by
  unfold kdot
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  exact DiskPeriodBG.sp_comm s a b

theorem kdot_leading_pair (s : ℕ → ℕ → K) (U V C D : List ℕ) :
    kdot s U V * (phi s U C).1 * (phi s V D).1 =
      kdot s C D * (phi s U C).1 * (phi s V D).1 := by
  by_cases hU : C.Perm U
  · by_cases hV : D.Perm V
    · rw [kdot_perm_left s hU.symm,kdot_perm_right s C hV.symm]
    · simp [phi_zero_of_not_perm s hV]
  · simp [phi_zero_of_not_perm s hU]

theorem kdot_leading_triple12 (s : ℕ → ℕ → K) (U V W C D E : List ℕ) :
    kdot s U V * ((phi s U C).1 * (phi s V D).1 * (phi s W E).1) =
      kdot s C D * ((phi s U C).1 * (phi s V D).1 * (phi s W E).1) := by
  simpa only [mul_assoc] using congrArg (fun z => z * (phi s W E).1)
    (kdot_leading_pair s U V C D)

theorem kdot_leading_triple23 (s : ℕ → ℕ → K) (U V W C D E : List ℕ) :
    kdot s V W * ((phi s U C).1 * (phi s V D).1 * (phi s W E).1) =
      kdot s D E * ((phi s U C).1 * (phi s V D).1 * (phi s W E).1) := by
  have h := congrArg (fun z => (phi s U C).1 * z) (kdot_leading_pair s V W D E)
  calc
    _ = (phi s U C).1 * (kdot s V W * (phi s V D).1 * (phi s W E).1) := by ring
    _ = (phi s U C).1 * (kdot s D E * (phi s V D).1 * (phi s W E).1) := h
    _ = _ := by ring

def domainCurrent (s : ℕ → ℕ → K) (B A : List ℕ) : K := (phi s A B).1

theorem domainCurrent_primitive (s : ℕ → ℕ → K) (B : List ℕ) :
    Primitive (domainCurrent s B) := by
  have h : domainCurrent s B = (fun A => (phi s B A).1) :=
    funext (fun A => phi_fst_transpose s A B)
  rw [h]
  exact phiFuel_leading_primitive s B.length B

def triple (s : ℕ → ℕ → K) (C D E : List ℕ) : List ℕ → K :=
  convolution (domainCurrent s C) (convolution (domainCurrent s D) (domainCurrent s E))

theorem triple_decomp (s : ℕ → ℕ → K) (C D E A : List ℕ) :
    triple s C D E A = ((decomp3 A).map fun a =>
      (phi s a.1 C).1 * (phi s a.2.1 D).1 * (phi s a.2.2 E).1).sum :=
  convolution_three (domainCurrent s C) (domainCurrent s D) (domainCurrent s E)
    (domainCurrent_primitive s C).1 (domainCurrent_primitive s D).1
    (domainCurrent_primitive s E).1 A

def cubicDomainVertex (s : ℕ → ℕ → K) (C D E A : List ℕ) : K :=
  kdot s C E * (triple s C E D A + triple s E C D A +
    triple s D C E A + triple s D E C A) -
  (kdot s C D + kdot s D E) * (triple s C D E A + triple s E D C A)

theorem cubic_domain (s : ℕ → ℕ → K) (A B : List ℕ) :
    cubPart s (phi s) A B = ((decomp3 B).map fun b =>
      cubicDomainVertex s b.1 b.2.1 b.2.2 A).sum := by
  unfold cubPart
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  unfold cubicDomainVertex
  simp only [triple_decomp,← List.sum_map_mul_left,← sum_map_add,← CayleyShuffleSplits.sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [mul_add,mul_sub]
  rw [kdot_leading_triple12 s a.1 a.2.1 a.2.2 b.1 b.2.2 b.2.1,
    kdot_leading_triple12 s a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2,
    kdot_leading_triple12 s a.1 a.2.1 a.2.2 b.2.2 b.1 b.2.1,
    kdot_leading_triple12 s a.1 a.2.1 a.2.2 b.2.2 b.2.1 b.1,
    kdot_leading_triple23 s a.1 a.2.1 a.2.2 b.2.1 b.1 b.2.2,
    kdot_leading_triple23 s a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2,
    kdot_leading_triple23 s a.1 a.2.1 a.2.2 b.2.1 b.2.2 b.1,
    kdot_leading_triple23 s a.1 a.2.1 a.2.2 b.2.2 b.2.1 b.1]
  rw [kdot_comm s b.2.2 b.1,kdot_comm s b.2.2 b.2.1,kdot_comm s b.2.1 b.1]
  ring

theorem insertion_convolution_left (x : ℕ) (f g : List ℕ → K)
    (hf : Primitive f) (A : List ℕ) :
    convolution (DiskWeightedInsertion.insert x f) g A = f [x] * g A := by
  cases A with
  | nil => simp [convolution_nil,DiskWeightedInsertion.insert]
  | cons a A =>
    rw [convolution_cons,DiskWeightedInsertion.insert]
    have hz : (fun v => DiskWeightedInsertion.insert x f (a::v)) = (fun _ => 0) := by
      funext v
      simp only [DiskWeightedInsertion.insert_primitive x f hf,List.cons_ne_nil,if_false]
    rw [hz]
    simp [convolution,cutSum]

def tripleBoundary (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  (phi s [x] C).1 * convolution (domainCurrent s D) (domainCurrent s E) A +
  (phi s [x] D).1 * convolution (domainCurrent s C) (domainCurrent s E) A +
  (phi s [x] E).1 * convolution (domainCurrent s C) (domainCurrent s D) A

theorem insert_triple (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) :
    DiskWeightedInsertion.insert x (triple s C D E) A = tripleBoundary s x C D E A := by
  unfold triple
  rw [DiskWeightedInsertion.insert_convolution,
    insertion_convolution_left x _ _ (domainCurrent_primitive s C)]
  have hi : DiskWeightedInsertion.insert x
      (convolution (domainCurrent s D) (domainCurrent s E)) =
      (fun v => (phi s [x] D).1 * domainCurrent s E v +
        (phi s [x] E).1 * domainCurrent s D v) := by
    funext v
    rw [DiskWeightedInsertion.insert_convolution,
      insertion_convolution_left x _ _ (domainCurrent_primitive s D),
      DiskWeightedInsertion.convolution_insert_primitive x _ _ (domainCurrent_primitive s E)]
    simp only [domainCurrent]
    ring
  rw [hi,convolution_add_right,convolution_smul_right,convolution_smul_right]
  simp only [tripleBoundary,domainCurrent]
  ring

def cubicDomainBoundary (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) : K :=
  kdot s C E * (tripleBoundary s x C E D A + tripleBoundary s x E C D A +
    tripleBoundary s x D C E A + tripleBoundary s x D E C A) -
  (kdot s C D + kdot s D E) *
    (tripleBoundary s x C D E A + tripleBoundary s x E D C A)

theorem insert_cubic_vertex (s : ℕ → ℕ → K) (x : ℕ) (C D E A : List ℕ) :
    DiskWeightedInsertion.insert x (cubicDomainVertex s C D E) A =
      cubicDomainBoundary s x C D E A := by
  unfold cubicDomainVertex
  simp only [DiskWeightedInsertion.insert_sub,
    DiskWeightedInsertion.insert_mul,DiskWeightedInsertion.insert_add,insert_triple,
    cubicDomainBoundary]

theorem insert_list_sum {α : Type*} (x : ℕ) (L : List α) (f : α → List ℕ → K)
    (A : List ℕ) :
    DiskWeightedInsertion.insert x (fun v => (L.map fun a => f a v).sum) A =
      (L.map fun a => DiskWeightedInsertion.insert x (f a) A).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction A with
    | nil => rfl
    | cons a A ih => simpa [DiskWeightedInsertion.insert] using ih
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,DiskWeightedInsertion.insert_add,ih]

theorem cubic_domain_insertion (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.insert x (fun w => cubPart s (phi s) w B) A =
      ((decomp3 B).map fun b => cubicDomainBoundary s x b.1 b.2.1 b.2.2 A).sum := by
  have hc : (fun w => cubPart s (phi s) w B) =
      (fun w => ((decomp3 B).map fun b => cubicDomainVertex s b.1 b.2.1 b.2.2 w).sum) :=
    funext (fun w => cubic_domain s w B)
  rw [hc,insert_list_sum]
  simp only [insert_cubic_vertex]

end YMEYM.DiskDomainCubic
