import YMEYM.DiskCorrectionContactCalculus

/-! Associative all-cut summation and endpoint transport, including empty cuts. -/
set_option autoImplicit false
namespace YMEYM.DiskContactCuts
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass
open DiskCorrectionContactCalculus CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem cutSum_nil (F : List ℕ → List ℕ → K) : cutSum F []=F [] [] := by simp [cutSum,cuts_nil]

theorem cutSum_add (F G : List ℕ → List ℕ → K) (A : List ℕ) :
    cutSum (fun U V => F U V+G U V) A=cutSum F A+cutSum G A := by
  exact sum_map_add (cuts A) _ _

theorem cutSum_sub (F G : List ℕ → List ℕ → K) (A : List ℕ) :
    cutSum (fun U V => F U V-G U V) A=cutSum F A-cutSum G A := by
  exact sum_map_sub (cuts A) _ _

theorem cutSum_smul (c : K) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    cutSum (fun U V => c*F U V) A=c*cutSum F A := by
  exact List.sum_map_mul_left _ _ _

theorem cutSum_mul_right (F : List ℕ → List ℕ → K) (c : K) (A : List ℕ) :
    cutSum (fun U V => F U V*c) A=cutSum F A*c := by
  simp only [cutSum,List.sum_map_mul_right]

theorem cutSum_assoc (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    cutSum (fun UV W => cutSum (fun U V => F U V W) UV) A =
      cutSum (fun U VW => cutSum (F U) VW) A := by
  induction A generalizing F with
  | nil => simp [cutSum_nil]
  | cons a A ih =>
    simp only [cutSum_cons,cutSum_nil,cutSum_add]
    rw [ih]
    ring

theorem endpoint_cutSum (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    endpoint x (cutSum F) A =
      cutSum (fun U V => endpoint x (fun W => F W V) U) A+
      cutSum (fun U V => endpoint x (F U) V) A := by
  unfold endpoint convolution
  simp only [cutSum_sub]
  have hR : (fun U V => cutSum F U*letter x V) =
      (fun U V => cutSum (fun P Q => F P Q*letter x V) U) := by
    funext U V; exact (cutSum_mul_right F _ U).symm
  have hL : (fun U V => letter x U*cutSum F V) =
      (fun U V => cutSum (fun P Q => letter x U*F P Q) V) := by
    funext U V; exact (cutSum_smul _ F V).symm
  rw [hR,hL]
  simp only [cutSum_assoc]
  simp_rw [mul_comm (letter x _) (F _ _)]
  ring

def triSum (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) : K :=
  cutSum (fun U VW => cutSum (F U) VW) A

def quadSum (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) : K :=
  cutSum (fun U VWZ => triSum (F U) VWZ) A

theorem endpoint_triSum (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    endpoint x (triSum F) A =
      triSum (fun U V W => endpoint x (fun Z => F Z V W) U) A+
      triSum (fun U V W => endpoint x (fun Z => F U Z W) V) A+
      triSum (fun U V W => endpoint x (F U V) W) A := by
  unfold triSum
  rw [endpoint_cutSum]
  have hleft : (fun U VW => endpoint x (fun Z => cutSum (F Z) VW) U) =
      (fun U VW => cutSum (fun V W => endpoint x (fun Z => F Z V W) U) VW) := by
    funext U VW
    exact endpoint_list_sum x (cuts VW) (fun p Z => F Z p.1 p.2) U
  rw [hleft]
  simp only [endpoint_cutSum,← cutSum_add]
  congr 1
  funext U V
  ring

end YMEYM.DiskContactCuts
