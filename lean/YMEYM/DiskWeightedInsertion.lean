import YMEYM.DiskWordConvolution

/-! Insertion operators on word coefficients. The weighted product rule
retains the prefix-weight boundary term needed in a BG/KLT induction. -/
set_option autoImplicit false
namespace YMEYM.DiskWeightedInsertion
open DiskShufflePrimitive DiskWordConvolution CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {α K : Type*} [CommRing K]

def insert (x : α) : (List α → K) → List α → K
  | f, [] => f [x]
  | f, b::B => f (x::b::B)+insert x (fun w => f (b::w)) B

def weighted (wt : α → K) (x : α) : (List α → K) → List α → K
  | _, [] => 0
  | f, b::B => weighted wt x (fun w => f (b::w)) B +
      wt b * insert x (fun w => f (b::w)) B

def gradient (wt : α → K) (f : List α → K) (B : List α) : K :=
  (B.map wt).sum * f B

theorem insert_add (x : α) (f g : List α → K) (B : List α) :
    insert x (fun w => f w+g w) B=insert x f B+insert x g B := by
  induction B generalizing f g with
  | nil => rfl
  | cons b B ih => simp only [insert,ih];ring

theorem insert_mul (x : α) (c : K) (f : List α → K) (B : List α) :
    insert x (fun w => c*f w) B=c*insert x f B := by
  induction B generalizing f with
  | nil => rfl
  | cons b B ih => simp only [insert,ih];ring

theorem weighted_add (wt : α → K) (x : α) (f g : List α → K) (B : List α) :
    weighted wt x (fun w => f w+g w) B=weighted wt x f B+weighted wt x g B := by
  induction B generalizing f g with
  | nil => simp [weighted]
  | cons b B ih => simp only [weighted,ih,insert_add];ring

theorem weighted_mul (wt : α → K) (x : α) (c : K) (f : List α → K) (B : List α) :
    weighted wt x (fun w => c*f w) B=c*weighted wt x f B := by
  induction B generalizing f with
  | nil => simp [weighted]
  | cons b B ih => simp only [weighted,ih,insert_mul];ring

theorem insert_convolution (x : α) (f g : List α → K) (B : List α) :
    insert x (convolution f g) B =
      convolution (insert x f) g B+convolution f (insert x g) B := by
  induction B generalizing f g with
  | nil => simp [insert,convolution_nil,convolution_cons,add_comm]
  | cons b B ih =>
    have hp : (fun w => convolution f g (b::w)) =
        (fun w => f [] * g (b::w)+convolution (fun u => f (b::u)) g w) := by
      funext w; exact convolution_cons f g b w
    rw [insert,hp,insert_add,insert_mul,ih]
    simp only [convolution_cons,insert,convolution_add_left,convolution_add_right,
      convolution_smul_left,convolution_smul_right]
    ring

theorem weighted_convolution (wt : α → K) (x : α) (f g : List α → K) (B : List α) :
    weighted wt x (convolution f g) B =
      convolution (weighted wt x f) g B+convolution f (weighted wt x g) B+
      convolution (gradient wt f) (insert x g) B := by
  induction B generalizing f g with
  | nil => simp [weighted,convolution_nil,gradient]
  | cons b B ih =>
    have hp : (fun w => convolution f g (b::w)) =
        (fun w => f [] * g (b::w)+convolution (fun u => f (b::u)) g w) := by
      funext w; exact convolution_cons f g b w
    have hg : (fun w => gradient wt f (b::w)) =
        (fun w => wt b * f (b::w)+gradient wt (fun u => f (b::u)) w) := by
      funext w; simp [gradient,add_mul]
    rw [weighted,hp,weighted_add,weighted_mul,insert_add,insert_mul,ih,insert_convolution]
    simp only [convolution_cons,weighted,insert,gradient,List.map_nil,List.sum_nil,
      zero_mul,zero_add]
    -- Reassemble the gradient prefix before linearity of convolution.
    change _ = _ + _ + convolution (fun w => gradient wt f (b::w)) (insert x g) B
    rw [hg,convolution_add_left,convolution_smul_left]
    simp only [convolution_add_left,convolution_add_right,convolution_smul_left,
      convolution_smul_right]
    ring

theorem insert_eq_shuffle (x : α) (f : List α → K) (B : List α) :
    insert x f B = shuffleSum f [x] B := by
  induction B generalizing f with
  | nil => simp [insert,shuffleSum]
  | cons b B ih =>
    simp only [insert,shuffleSum,shuffles_cons_cons,shuffles_nil_left,List.map_append,
      List.map_cons,List.map_nil,List.map_map,List.sum_append,List.sum_cons,List.sum_nil,
      add_zero,Function.comp_def]
    rw [ih]
    rfl

theorem insert_primitive (x : α) (f : List α → K) (hf : Primitive f) (B : List α) :
    insert x f B = if B=[] then f [x] else 0 := by
  classical
  rw [insert_eq_shuffle,primitive_shuffle f hf]
  simp

theorem convolution_insert_primitive (x : α) (f g : List α → K)
    (hg : Primitive g) (B : List α) :
    convolution f (insert x g) B = f B*g [x] := by
  induction B generalizing f with
  | nil => simp [convolution_nil,insert]
  | cons b B ih =>
    rw [convolution_cons,insert_primitive x g hg]
    simp only [List.cons_ne_nil,if_false,mul_zero,zero_add]
    exact ih _

theorem insert_sub (x : α) (f g : List α → K) (B : List α) :
    insert x (fun w => f w-g w) B=insert x f B-insert x g B := by
  induction B generalizing f g with
  | nil => rfl
  | cons b B ih => simp only [insert,ih];ring

theorem weighted_sub (wt : α → K) (x : α) (f g : List α → K) (B : List α) :
    weighted wt x (fun w => f w-g w) B=weighted wt x f B-weighted wt x g B := by
  induction B generalizing f g with
  | nil => simp [weighted]
  | cons b B ih => simp only [weighted,ih,insert_sub];ring

/-- Prefix momentum contributes a boundary term in addition to the two
weighted insertions. Dropping it would invalidate the off-shell BCJ step. -/
theorem weighted_commutator (wt : α → K) (x : α) (f g : List α → K)
    (hf : Primitive f) (hg : Primitive g) (B : List α) :
    weighted wt x (DiskWordConvolution.commutator f g) B =
      DiskWordConvolution.commutator (weighted wt x f) g B+
      DiskWordConvolution.commutator f (weighted wt x g) B+
      gradient wt f B*g [x]-gradient wt g B*f [x] := by
  unfold DiskWordConvolution.commutator
  rw [weighted_sub,weighted_convolution,weighted_convolution,
    convolution_insert_primitive x _ _ hg,convolution_insert_primitive x _ _ hf]
  ring

end YMEYM.DiskWeightedInsertion
