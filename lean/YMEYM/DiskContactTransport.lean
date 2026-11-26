import YMEYM.DiskContactCuts

/-! Linear momentum transport through endpoints and letter convolutions. -/
set_option autoImplicit false
namespace YMEYM.DiskContactTransport
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass
open DiskCorrectionContactCalculus DiskContactCuts DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem endpoint_gradient (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (A : List ℕ) :
    endpoint x (gradient wt f) A =
      ((A.map wt).sum-wt x)*endpoint x f A := by
  induction A using List.reverseRecOn with
  | nil => simp [endpoint_nil]
  | append_singleton A a _ =>
    cases A with
    | nil => simp [endpoint_single]
    | cons b M =>
      rw [List.cons_append,endpoint_edges,endpoint_edges]
      by_cases ha : a=x <;> by_cases hb : b=x <;>
        simp only [ha,hb,gradient,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
          List.map_nil,List.sum_nil,ite_true,ite_false] <;> ring

theorem endpoint_kdot_left (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → K)
    (A V : List ℕ) :
    endpoint x (fun U => kdot s U V*f U) A =
      (kdot s A V-(V.map (sp s x)).sum)*endpoint x f A := by
  exact endpoint_gradient (fun a => (V.map (sp s a)).sum) x f A

theorem kdot_comm (s : ℕ → ℕ → K) (U V : List ℕ) :
    kdot s U V=kdot s V U := by
  unfold kdot
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  exact sp_comm s a b

theorem endpoint_kdot_right (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → K)
    (U A : List ℕ) :
    endpoint x (fun V => kdot s U V*f V) A =
      (kdot s U A-(U.map (sp s x)).sum)*endpoint x f A := by
  simp_rw [kdot_comm s U]
  exact endpoint_kdot_left s x f A U

theorem mass_left_letter (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → K) (A : List ℕ) :
    sA s A*convolution (letter x) f A =
      convolution (letter x) (fun U => (sA s U+(U.map (sp s x)).sum)*f U) A := by
  cases A with
  | nil => simp [convolution_nil,letter,sA]
  | cons a A =>
    rw [convolution_letter_left,convolution_letter_left]
    by_cases ha : a=x <;> simp only [ha,sA,ite_true,ite_false,mul_zero] <;> ring

theorem mass_right_letter (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → K) (A : List ℕ) :
    sA s A*convolution f (letter x) A =
      convolution (fun U => (sA s U+(U.map (sp s x)).sum)*f U) (letter x) A := by
  induction A using List.reverseRecOn with
  | nil => simp [convolution_nil,letter,sA]
  | append_singleton A a _ =>
    rw [convolution_letter_right,convolution_letter_right]
    by_cases ha : a=x <;> simp only [ha,sA_snoc,ite_true,ite_false,mul_zero] <;> ring

theorem left_letter_cutSum (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    convolution (letter x) (cutSum F) A =
      cutSum (fun U V => convolution (letter x) (fun W => F W V) U) A := by
  simp only [convolution,← cutSum_smul,cutSum_assoc]

theorem right_letter_cutSum (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    convolution (cutSum F) (letter x) A =
      cutSum (fun U V => convolution (F U) (letter x) V) A := by
  simp only [convolution,← cutSum_mul_right,cutSum_assoc]

theorem middle_letter_cutSum (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    cutSum (fun U V => convolution (fun W => F W V) (letter x) U) A =
      cutSum (fun U V => convolution (letter x) (F U) V) A := by
  simp only [convolution,cutSum_assoc]
  simp_rw [mul_comm (letter x _) (F _ _)]

end YMEYM.DiskContactTransport
