import YMEYM.DiskContactTransport
import YMEYM.DiskContactMulticuts

/-! The literal BG vertices in complete-cut form and their operator calculus. -/
set_option autoImplicit false
namespace YMEYM.DiskContactVertices
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem commutator_zero_left (f : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun _ => 0) f B=0 := by
  simp [DiskWordConvolution.commutator,convolution,cutSum]

theorem commutator_zero_right (f : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun _ => 0) B=0 := by
  simp [DiskWordConvolution.commutator,convolution,cutSum]

theorem commutator_zero_left_fun (f : List ℕ → K) :
    DiskWordConvolution.commutator (fun _ => 0) f=(fun _ => 0) :=
  funext (commutator_zero_left f)

theorem commutator_zero_right_fun (f : List ℕ → K) :
    DiskWordConvolution.commutator f (fun _ => 0)=(fun _ => 0) :=
  funext (commutator_zero_right f)

theorem commutator_neg_left (f g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun W => -f W) g B =
      -DiskWordConvolution.commutator f g B := by
  simpa using commutator_smul_left (-1) f g B

theorem commutator_neg_right (f g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun W => -g W) B =
      -DiskWordConvolution.commutator f g B := by
  simpa using commutator_smul_right (-1) f g B

theorem commutator_swap (f g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f g B = -DiskWordConvolution.commutator g f B := by
  unfold DiskWordConvolution.commutator
  ring

theorem endpoint_commutator_left (x : ℕ) (f : List ℕ → List ℕ → K)
    (g : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => DiskWordConvolution.commutator (f U) g B) A =
      DiskWordConvolution.commutator (fun W => endpoint x (fun U => f U W) A) g B := by
  induction A using List.reverseRecOn with
  | nil => simp only [endpoint_nil,commutator_zero_left]
  | append_singleton A b _ =>
    cases A with
    | nil => simp only [List.nil_append,endpoint_single,commutator_zero_left]
    | cons a M =>
      rw [List.cons_append,endpoint_edges]
      have he := funext (fun W => endpoint_edges x a b (fun U => f U W) M)
      rw [he]
      by_cases hb : b=x <;> by_cases ha : a=x <;>
        simp only [hb,ha,ite_true,ite_false,sub_zero,zero_sub,
          commutator_sub_left,commutator_neg_left,commutator_zero_left]

theorem endpoint_commutator_right (x : ℕ) (f : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => DiskWordConvolution.commutator f (g U) B) A =
      DiskWordConvolution.commutator f (fun W => endpoint x (fun U => g U W) A) B := by
  have hs : (fun U => DiskWordConvolution.commutator f (g U) B) =
      (fun U => -(DiskWordConvolution.commutator (g U) f B)) :=
    funext (fun U => commutator_swap f (g U) B)
  rw [hs]
  have he := endpoint_mul x (-1:K) (fun U => DiskWordConvolution.commutator (g U) f B) A
  simp only [neg_one_mul] at he
  rw [he,endpoint_commutator_left,commutator_swap]
  ring

theorem weighted_cutSum_parameter (wt : ℕ → K) (x : ℕ)
    (F : List ℕ → List ℕ → List ℕ → K) (A B : List ℕ) :
    weighted wt x (fun W => cutSum (fun U V => F U V W) A) B =
      cutSum (fun U V => weighted wt x (F U V) B) A :=
  DiskLeadingEquation.weighted_list_sum wt x (cuts A) (fun p W => F p.1 p.2 W) B

theorem weighted_triSum_parameter (wt : ℕ → K) (x : ℕ)
    (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A B : List ℕ) :
    weighted wt x (fun T => triSum (fun U V W => F U V W T) A) B =
      triSum (fun U V W => weighted wt x (F U V W) B) A := by
  simp only [triSum,weighted_cutSum_parameter]

theorem weighted_quadSum_parameter (wt : ℕ → K) (x : ℕ)
    (F : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → K) (A B : List ℕ) :
    weighted wt x (fun Z => quadSum (fun U V W T => F U V W T Z) A) B =
      quadSum (fun U V W T => weighted wt x (F U V W T) B) A := by
  simp only [quadSum,weighted_cutSum_parameter,weighted_triSum_parameter]

def current0 (s : ℕ → ℕ → K) (A B : List ℕ) : K := (phi s A B).1

theorem current0_nil (s : ℕ → ℕ → K) : current0 s []=(fun _ => 0) := by
  funext B
  simp [current0,DiskPeriodBG.phi_nil]

def cubicVertex (s : ℕ → ℕ → K) (U V W B : List ℕ) : K :=
  kdot s U V * DiskWordConvolution.commutator (current0 s U)
    (DiskWordConvolution.commutator (current0 s W) (current0 s V)) B +
  kdot s V W * DiskWordConvolution.commutator
    (DiskWordConvolution.commutator (current0 s V) (current0 s U)) (current0 s W) B

def quarticVertex (s : ℕ → ℕ → K) (U V W T B : List ℕ) : K :=
  DiskWordConvolution.commutator
    (DiskWordConvolution.commutator (current0 s U) (current0 s V))
    (DiskWordConvolution.commutator (current0 s T) (current0 s W)) B +
  DiskWordConvolution.commutator
    (DiskWordConvolution.commutator (current0 s U) (current0 s W))
    (DiskWordConvolution.commutator (current0 s V) (current0 s T)) B

theorem cubic_allCuts (s : ℕ → ℕ → K) (A B : List ℕ) :
    cubPart s (phi s) A B=triSum (fun U V W => cubicVertex s U V W B) A := by
  rw [triSum_decomp _
    (by intro U V; simp [cubicVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])
    (by intro U V; simp [cubicVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])
    (by intro U V; simp [cubicVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])]
  exact cub_commutators s A B

theorem quartic_allCuts (s : ℕ → ℕ → K) (A B : List ℕ) :
    quartPart (phi s) A B=quadSum (fun U V W T => quarticVertex s U V W T B) A := by
  rw [quadSum_decomp _
    (by intro U V W; simp [quarticVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])
    (by intro U V W; simp [quarticVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])
    (by intro U V W; simp [quarticVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])
    (by intro U V W; simp [quarticVertex,current0_nil,commutator_zero_left_fun,commutator_zero_right_fun])]
  exact quart_commutators s A B

end YMEYM.DiskContactVertices
