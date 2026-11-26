import YMEYM.DiskWeightedInsertion

/-! Prefix moments required by second-order domain monodromy. -/
set_option autoImplicit false
namespace YMEYM.DiskInsertionMoments
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [CommRing K]

def moment2 (wt : ℕ → K) (x : ℕ) : (List ℕ → K) → List ℕ → K
  | _, [] => 0
  | f, b :: B => moment2 wt x (fun w => f (b :: w)) B +
      2 * wt b * weighted wt x (fun w => f (b :: w)) B +
      wt b ^ 2 * insert x (fun w => f (b :: w)) B

def moment3 (wt : ℕ → K) (x : ℕ) : (List ℕ → K) → List ℕ → K
  | _, [] => 0
  | f, b :: B => moment3 wt x (fun w => f (b :: w)) B +
      3 * wt b * moment2 wt x (fun w => f (b :: w)) B +
      3 * wt b ^ 2 * weighted wt x (fun w => f (b :: w)) B +
      wt b ^ 3 * insert x (fun w => f (b :: w)) B

def gradient2 (wt : ℕ → K) (f : List ℕ → K) (B : List ℕ) : K :=
  (B.map wt).sum ^ 2 * f B

def gradient3 (wt : ℕ → K) (f : List ℕ → K) (B : List ℕ) : K :=
  (B.map wt).sum ^ 3 * f B

theorem moment2_add (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment2 wt x (fun w => f w + g w) B = moment2 wt x f B + moment2 wt x g B := by
  induction B generalizing f g with
  | nil => simp [moment2]
  | cons b B ih => simp only [moment2,ih,weighted_add,insert_add];ring

theorem moment2_mul (wt : ℕ → K) (x : ℕ) (c : K) (f : List ℕ → K) (B : List ℕ) :
    moment2 wt x (fun w => c * f w) B = c * moment2 wt x f B := by
  induction B generalizing f with
  | nil => simp [moment2]
  | cons b B ih => simp only [moment2,ih,weighted_mul,insert_mul];ring

theorem moment3_add (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment3 wt x (fun w => f w + g w) B = moment3 wt x f B + moment3 wt x g B := by
  induction B generalizing f g with
  | nil => simp [moment3]
  | cons b B ih => simp only [moment3,ih,moment2_add,weighted_add,insert_add];ring

theorem moment3_mul (wt : ℕ → K) (x : ℕ) (c : K) (f : List ℕ → K) (B : List ℕ) :
    moment3 wt x (fun w => c * f w) B = c * moment3 wt x f B := by
  induction B generalizing f with
  | nil => simp [moment3]
  | cons b B ih => simp only [moment3,ih,moment2_mul,weighted_mul,insert_mul];ring

theorem moment2_convolution (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment2 wt x (convolution f g) B =
      convolution (moment2 wt x f) g B + convolution f (moment2 wt x g) B +
      2 * convolution (DiskWeightedInsertion.gradient wt f) (weighted wt x g) B +
      convolution (gradient2 wt f) (insert x g) B := by
  induction B generalizing f g with
  | nil => simp [moment2,convolution_nil,DiskWeightedInsertion.gradient,gradient2]
  | cons b B ih =>
    have hp : (fun w => convolution f g (b :: w)) =
        (fun w => f [] * g (b :: w) + convolution (fun u => f (b :: u)) g w) := by
      funext w;exact convolution_cons f g b w
    have hg : (fun w => DiskWeightedInsertion.gradient wt f (b :: w)) =
        (fun w => wt b * f (b :: w) + DiskWeightedInsertion.gradient wt (fun u => f (b :: u)) w) := by
      funext w;simp [DiskWeightedInsertion.gradient,add_mul]
    have hg2 : (fun w => gradient2 wt f (b :: w)) =
        (fun w => wt b ^ 2 * f (b :: w) +
          2 * wt b * DiskWeightedInsertion.gradient wt (fun u => f (b :: u)) w +
          gradient2 wt (fun u => f (b :: u)) w) := by
      funext w;simp only [gradient2,DiskWeightedInsertion.gradient,List.map_cons,List.sum_cons];ring
    rw [moment2,hp,moment2_add,moment2_mul,weighted_add,weighted_mul,insert_add,insert_mul,
      ih,weighted_convolution,insert_convolution]
    simp only [convolution_cons,moment2,weighted,DiskWeightedInsertion.insert]
    rw [hg,hg2]
    simp only [convolution_add_left,convolution_smul_left,
      DiskWeightedInsertion.gradient,gradient2,List.map_nil,List.sum_nil,
      zero_mul,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    unfold DiskWeightedInsertion.gradient gradient2
    ring

theorem moment3_convolution (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment3 wt x (convolution f g) B =
      convolution (moment3 wt x f) g B + convolution f (moment3 wt x g) B +
      3 * convolution (DiskWeightedInsertion.gradient wt f) (moment2 wt x g) B +
      3 * convolution (gradient2 wt f) (weighted wt x g) B +
      convolution (gradient3 wt f) (insert x g) B := by
  induction B generalizing f g with
  | nil => simp [moment3,convolution_nil,DiskWeightedInsertion.gradient,gradient2,gradient3]
  | cons b B ih =>
    have hp : (fun w => convolution f g (b :: w)) =
        (fun w => f [] * g (b :: w) + convolution (fun u => f (b :: u)) g w) := by
      funext w;exact convolution_cons f g b w
    have hg : (fun w => DiskWeightedInsertion.gradient wt f (b :: w)) =
        (fun w => wt b * f (b :: w) + DiskWeightedInsertion.gradient wt (fun u => f (b :: u)) w) := by
      funext w;simp [DiskWeightedInsertion.gradient,add_mul]
    have hg2 : (fun w => gradient2 wt f (b :: w)) =
        (fun w => wt b ^ 2 * f (b :: w) +
          2 * wt b * DiskWeightedInsertion.gradient wt (fun u => f (b :: u)) w +
          gradient2 wt (fun u => f (b :: u)) w) := by
      funext w;simp only [gradient2,DiskWeightedInsertion.gradient,List.map_cons,List.sum_cons];ring
    have hg3 : (fun w => gradient3 wt f (b :: w)) =
        (fun w => wt b ^ 3 * f (b :: w) +
          3 * wt b ^ 2 * DiskWeightedInsertion.gradient wt (fun u => f (b :: u)) w +
          3 * wt b * gradient2 wt (fun u => f (b :: u)) w +
          gradient3 wt (fun u => f (b :: u)) w) := by
      funext w;simp only [gradient3,gradient2,DiskWeightedInsertion.gradient,List.map_cons,List.sum_cons];ring
    rw [moment3,hp,moment3_add,moment3_mul,moment2_add,moment2_mul,
      weighted_add,weighted_mul,insert_add,insert_mul,ih,moment2_convolution,
      weighted_convolution,insert_convolution]
    simp only [convolution_cons,moment3,moment2,weighted,DiskWeightedInsertion.insert]
    rw [hg,hg2,hg3]
    simp only [convolution_add_left,convolution_smul_left,
      DiskWeightedInsertion.gradient,gradient2,gradient3,List.map_nil,List.sum_nil,
      zero_mul,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    unfold DiskWeightedInsertion.gradient gradient2 gradient3
    ring

theorem moment2_sub (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment2 wt x (fun w => f w - g w) B = moment2 wt x f B - moment2 wt x g B := by
  induction B generalizing f g with
  | nil => simp [moment2]
  | cons b B ih => simp only [moment2,ih,weighted_sub,insert_sub];ring

theorem moment3_sub (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K) (B : List ℕ) :
    moment3 wt x (fun w => f w - g w) B = moment3 wt x f B - moment3 wt x g B := by
  induction B generalizing f g with
  | nil => simp [moment3]
  | cons b B ih => simp only [moment3,ih,moment2_sub,weighted_sub,insert_sub];ring

theorem moment2_commutator (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (B : List ℕ) :
    moment2 wt x (commutator f g) B =
      commutator (moment2 wt x f) g B + commutator f (moment2 wt x g) B +
      2 * (convolution (DiskWeightedInsertion.gradient wt f) (weighted wt x g) B -
        convolution (DiskWeightedInsertion.gradient wt g) (weighted wt x f) B) +
      gradient2 wt f B * g [x] - gradient2 wt g B * f [x] := by
  unfold DiskWordConvolution.commutator
  rw [moment2_sub,moment2_convolution,moment2_convolution,
    convolution_insert_primitive x _ g hg,convolution_insert_primitive x _ f hf]
  ring

theorem moment3_commutator (wt : ℕ → K) (x : ℕ) (f g : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (B : List ℕ) :
    moment3 wt x (commutator f g) B =
      commutator (moment3 wt x f) g B + commutator f (moment3 wt x g) B +
      3 * (convolution (DiskWeightedInsertion.gradient wt f) (moment2 wt x g) B -
        convolution (DiskWeightedInsertion.gradient wt g) (moment2 wt x f) B) +
      3 * (convolution (gradient2 wt f) (weighted wt x g) B -
        convolution (gradient2 wt g) (weighted wt x f) B) +
      gradient3 wt f B * g [x] - gradient3 wt g B * f [x] := by
  unfold DiskWordConvolution.commutator
  rw [moment3_sub,moment3_convolution,moment3_convolution,
    convolution_insert_primitive x _ g hg,convolution_insert_primitive x _ f hf]
  ring

theorem insert_cuts (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    insert x f B=((cuts B).map fun p => f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [DiskWeightedInsertion.insert,cuts_nil]
  | cons b B ih =>
    simp only [DiskWeightedInsertion.insert,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def]
    rw [ih]

theorem weighted_cuts (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    weighted wt x f B=((cuts B).map fun p =>
      (p.1.map wt).sum*f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [weighted,cuts_nil]
  | cons b B ih =>
    simp only [weighted,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def,List.map_nil,List.sum_nil,
      zero_mul,zero_add]
    rw [ih,insert_cuts]
    simp only [add_mul,CayleyRowIdentity.sum_map_add,List.sum_map_mul_left]
    ring

theorem moment2_cuts (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    moment2 wt x f B=((cuts B).map fun p =>
      (p.1.map wt).sum^2*f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [moment2,cuts_nil]
  | cons b B ih =>
    simp only [moment2,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def,List.map_nil,List.sum_nil]
    rw [ih,weighted_cuts,insert_cuts]
    simp only [← List.sum_map_mul_left,← CayleyRowIdentity.sum_map_add]
    norm_num only [zero_pow,zero_mul,zero_add]
    congr 1
    apply List.map_congr_left
    intro p _
    ring

theorem moment3_cuts (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    moment3 wt x f B=((cuts B).map fun p =>
      (p.1.map wt).sum^3*f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [moment3,cuts_nil]
  | cons b B ih =>
    simp only [moment3,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def,List.map_nil,List.sum_nil]
    rw [ih,moment2_cuts,weighted_cuts,insert_cuts]
    simp only [← List.sum_map_mul_left,← CayleyRowIdentity.sum_map_add]
    norm_num only [zero_pow,zero_mul,zero_add]
    congr 1
    apply List.map_congr_left
    intro p _
    ring

end YMEYM.DiskInsertionMoments
