import YMEYM.DiskLeadingEquation

/-! The endpoint insertion is an inner derivation of word convolution. This
packages the telescoping terms in the leading BG insertion induction. -/
set_option autoImplicit false
namespace YMEYM.DiskEndpointOperator
open DiskShufflePrimitive DiskWordConvolution DiskLeadingDuality CayleyRowIdentity
variable {K : Type*} [CommRing K]

def letter (x : ℕ) (A : List ℕ) : K := if A=[x] then 1 else 0

def endpoint (x : ℕ) (f : List ℕ → K) (A : List ℕ) : K :=
  convolution f (letter x) A-convolution (letter x) f A

theorem endpoint_add (x : ℕ) (f g : List ℕ → K) (A : List ℕ) :
    endpoint x (fun w => f w+g w) A=endpoint x f A+endpoint x g A := by
  simp only [endpoint,convolution_add_left,convolution_add_right]
  ring

theorem endpoint_sub (x : ℕ) (f g : List ℕ → K) (A : List ℕ) :
    endpoint x (fun w => f w-g w) A=endpoint x f A-endpoint x g A := by
  simp only [endpoint,convolution_sub_left,convolution_sub_right]
  ring

theorem endpoint_mul (x : ℕ) (c : K) (f : List ℕ → K) (A : List ℕ) :
    endpoint x (fun w => c*f w) A=c*endpoint x f A := by
  simp only [endpoint,convolution_smul_left,convolution_smul_right]
  ring

theorem endpoint_convolution (x : ℕ) (f g : List ℕ → K) (A : List ℕ) :
    endpoint x (convolution f g) A =
      convolution (endpoint x f) g A+convolution f (endpoint x g) A := by
  unfold endpoint
  simp only [convolution_sub_left,convolution_sub_right,convolution_assoc]
  ring

theorem convolution_empty_support (c : K) (f : List ℕ → K) (A : List ℕ) :
    convolution (fun w => if w=[] then c else 0) f A=c*f A := by
  induction A generalizing f with
  | nil => simp [convolution_nil]
  | cons a A ih =>
    rw [convolution_cons]
    simp only [ite_true,List.cons_ne_nil,if_false]
    have hz : (fun w : List ℕ => (0:K)) = (fun w => 0*f w) := by funext w;simp
    rw [hz,convolution_smul_left]
    ring

theorem convolution_letter_left (x a : ℕ) (f : List ℕ → K) (A : List ℕ) :
    convolution (letter x) f (a::A) = if a=x then f A else 0 := by
  rw [convolution_cons]
  have h : (fun w => letter (K:=K) x (a::w)) =
      (fun w => if w=[] then (if a=x then 1 else 0) else 0) := by
    funext w;by_cases hw : w=[] <;> by_cases ha : a=x <;> simp [letter,hw,ha]
  rw [h,convolution_empty_support]
  simp [letter]

theorem convolution_letter_right (x a : ℕ) (f : List ℕ → K) (A : List ℕ) :
    convolution f (letter x) (A++[a]) = if a=x then f A else 0 := by
  induction A generalizing f with
  | nil => simp [convolution_cons,convolution_nil,letter]
  | cons b A ih =>
    rw [List.cons_append,convolution_cons,ih]
    have hn : b::(A++[a]) ≠ [x] := by
      intro h
      have he := congrArg List.length h
      simp only [List.length_cons,List.length_append,List.length_nil] at he
      omega
    simp [letter,hn]

theorem endpoint_nil (x : ℕ) (f : List ℕ → K) : endpoint x f []=0 := by
  simp [endpoint,convolution_nil,letter]

theorem endpoint_single (x a : ℕ) (f : List ℕ → K) : endpoint x f [a]=0 := by
  unfold endpoint
  rw [convolution_letter_left]
  have h := convolution_letter_right x a f []
  simp only [List.nil_append] at h
  rw [h,sub_self]

theorem endpoint_edges (x a b : ℕ) (f : List ℕ → K) (M : List ℕ) :
    endpoint x f (a::(M++[b])) =
      (if b=x then f (a::M) else 0)-(if a=x then f (M++[b]) else 0) := by
  unfold endpoint
  rw [convolution_letter_left]
  have h := convolution_letter_right x b f (a::M)
  simpa only [List.cons_append] using congrArg (fun z => z-(if a=x then f (M++[b]) else 0)) h

theorem endpoint_list_sum {I : Type*} (x : ℕ) (L : List I) (f : I → List ℕ → K) (A : List ℕ) :
    endpoint x (fun w => (L.map fun i => f i w).sum) A =
      (L.map fun i => endpoint x (f i) A).sum := by
  induction L with
  | nil =>
    have h := endpoint_mul x (0:K) (fun _ => (0:K)) A
    simpa using h
  | cons i L ih => simp only [List.map_cons,List.sum_cons,endpoint_add,ih]

end YMEYM.DiskEndpointOperator
