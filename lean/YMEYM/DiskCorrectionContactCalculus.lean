import YMEYM.DiskCorrectionInsertionRecursion

/-! Exact insertion calculus for nested primitive vertices. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionContactCalculus
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass
open DiskEndpointOperator DiskCorrectionEquation DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem commutator_single (f g : List ℕ → K) (hf : f []=0) (hg : g []=0) (x : ℕ) :
    DiskWordConvolution.commutator f g [x]=0 := by
  simp [DiskWordConvolution.commutator,convolution_cons,convolution_nil,hf,hg]

theorem commutator_add_left (f g h : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun W => f W+g W) h B =
      DiskWordConvolution.commutator f h B+DiskWordConvolution.commutator g h B := by
  simp only [DiskWordConvolution.commutator,convolution_add_left,convolution_add_right]
  ring

theorem commutator_add_right (f g h : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun W => g W+h W) B =
      DiskWordConvolution.commutator f g B+DiskWordConvolution.commutator f h B := by
  simp only [DiskWordConvolution.commutator,convolution_add_left,convolution_add_right]
  ring

theorem commutator_sub_right (f g h : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun W => g W-h W) B =
      DiskWordConvolution.commutator f g B-DiskWordConvolution.commutator f h B := by
  simp only [DiskWordConvolution.commutator,convolution_sub_left,convolution_sub_right]
  ring

theorem commutator_smul_right (c : K) (f g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun W => c*g W) B =
      c*DiskWordConvolution.commutator f g B := by
  simp only [DiskWordConvolution.commutator,convolution_smul_left,convolution_smul_right]
  ring

theorem gradient_convolution (wt : ℕ → K) (f g : List ℕ → K) (B : List ℕ) :
    gradient wt (convolution f g) B =
      convolution (gradient wt f) g B+convolution f (gradient wt g) B := by
  simp only [gradient,convolution,cutSum,← sum_map_add,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hm : (B.map wt).sum=(p.1.map wt).sum+(p.2.map wt).sum := by
    rw [← mem_cuts.mp hp,List.map_append,List.sum_append]
  rw [hm]
  ring

theorem gradient_commutator (wt : ℕ → K) (f g : List ℕ → K) (B : List ℕ) :
    gradient wt (DiskWordConvolution.commutator f g) B =
      DiskWordConvolution.commutator (gradient wt f) g B+
      DiskWordConvolution.commutator f (gradient wt g) B := by
  have h : gradient wt (DiskWordConvolution.commutator f g) B =
      gradient wt (convolution f g) B-gradient wt (convolution g f) B := by
    simp [gradient,DiskWordConvolution.commutator,mul_sub]
  rw [h,gradient_convolution,gradient_convolution]
  unfold DiskWordConvolution.commutator
  ring

theorem weighted_nested_right (wt : ℕ → K) (x : ℕ) (f g h : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) (B : List ℕ) :
    weighted wt x (DiskWordConvolution.commutator f (DiskWordConvolution.commutator g h)) B =
      DiskWordConvolution.commutator (weighted wt x f) (DiskWordConvolution.commutator g h) B +
      DiskWordConvolution.commutator f (DiskWordConvolution.commutator (weighted wt x g) h) B +
      DiskWordConvolution.commutator f (DiskWordConvolution.commutator g (weighted wt x h)) B +
      h [x]*DiskWordConvolution.commutator f (gradient wt g) B -
      g [x]*DiskWordConvolution.commutator f (gradient wt h) B -
      f [x]*gradient wt (DiskWordConvolution.commutator g h) B := by
  have hD := funext (weighted_commutator wt x g h hg hh)
  have hs : (fun W => gradient wt g W*h [x])=(fun W => h [x]*gradient wt g W) := by
    funext W;ring
  have hs' : (fun W => gradient wt h W*g [x])=(fun W => g [x]*gradient wt h W) := by
    funext W;ring
  rw [weighted_commutator wt x f _ hf (commutator_primitive g h hg hh),
    commutator_single g h hg.1 hh.1,hD]
  simp only [commutator_sub_right,commutator_add_right,hs,hs',commutator_smul_right]
  ring



theorem commutator_sub_left (f g h : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun W => f W-g W) h B =
      DiskWordConvolution.commutator f h B-DiskWordConvolution.commutator g h B := by
  simp only [DiskWordConvolution.commutator,convolution_sub_left,convolution_sub_right]
  ring

theorem commutator_smul_left (c : K) (f g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun W => c*f W) g B =
      c*DiskWordConvolution.commutator f g B := by
  simp only [DiskWordConvolution.commutator,convolution_smul_left,convolution_smul_right]
  ring

theorem weighted_double_commutator (wt : ℕ → K) (x : ℕ) (f g h j : List ℕ → K)
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) (hj : Primitive j) (B : List ℕ) :
    weighted wt x (DiskWordConvolution.commutator (DiskWordConvolution.commutator f g)
      (DiskWordConvolution.commutator h j)) B =
      DiskWordConvolution.commutator (DiskWordConvolution.commutator (weighted wt x f) g)
        (DiskWordConvolution.commutator h j) B +
      DiskWordConvolution.commutator (DiskWordConvolution.commutator f (weighted wt x g))
        (DiskWordConvolution.commutator h j) B +
      DiskWordConvolution.commutator (DiskWordConvolution.commutator f g)
        (DiskWordConvolution.commutator (weighted wt x h) j) B +
      DiskWordConvolution.commutator (DiskWordConvolution.commutator f g)
        (DiskWordConvolution.commutator h (weighted wt x j)) B +
      g [x]*DiskWordConvolution.commutator (gradient wt f) (DiskWordConvolution.commutator h j) B -
      f [x]*DiskWordConvolution.commutator (gradient wt g) (DiskWordConvolution.commutator h j) B +
      j [x]*DiskWordConvolution.commutator (DiskWordConvolution.commutator f g) (gradient wt h) B -
      h [x]*DiskWordConvolution.commutator (DiskWordConvolution.commutator f g) (gradient wt j) B := by
  rw [weighted_commutator wt x _ _ (commutator_primitive f g hf hg) (commutator_primitive h j hh hj),
    commutator_single h j hh.1 hj.1,commutator_single f g hf.1 hg.1,
    funext (weighted_commutator wt x f g hf hg),funext (weighted_commutator wt x h j hh hj)]
  simp only [commutator_sub_left,commutator_sub_right,commutator_add_left,commutator_add_right]
  simp_rw [mul_comm (gradient wt f _) (g [x]),mul_comm (gradient wt g _) (f [x]),
    mul_comm (gradient wt h _) (j [x]),mul_comm (gradient wt j _) (h [x])]
  simp only [commutator_smul_left,commutator_smul_right]
  ring

/-- The cubic-vertex insertion rule instantiated with the actual leading BG currents. -/
theorem actual_nested_right (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) :
    weighted (sp s x) x (DiskWordConvolution.commutator (fun b => (phi s U b).1)
      (DiskWordConvolution.commutator (fun b => (phi s V b).1) (fun b => (phi s W b).1))) B =
      DiskWordConvolution.commutator (fun b => endpoint x (fun u => (phi s u b).1) U)
        (DiskWordConvolution.commutator (fun b => (phi s V b).1) (fun b => (phi s W b).1)) B +
      DiskWordConvolution.commutator (fun b => (phi s U b).1)
        (DiskWordConvolution.commutator (fun b => endpoint x (fun u => (phi s u b).1) V)
          (fun b => (phi s W b).1)) B +
      DiskWordConvolution.commutator (fun b => (phi s U b).1)
        (DiskWordConvolution.commutator (fun b => (phi s V b).1)
          (fun b => endpoint x (fun u => (phi s u b).1) W)) B +
      letter x W*(V.map (sp s x)).sum*
        DiskWordConvolution.commutator (fun b => (phi s U b).1) (fun b => (phi s V b).1) B -
      letter x V*(W.map (sp s x)).sum*
        DiskWordConvolution.commutator (fun b => (phi s U b).1) (fun b => (phi s W b).1) B -
      letter x U*((V.map (sp s x)).sum+(W.map (sp s x)).sum)*
        DiskWordConvolution.commutator (fun b => (phi s V b).1) (fun b => (phi s W b).1) B := by
  rw [weighted_nested_right (sp s x) x (fun b => (phi s U b).1)
    (fun b => (phi s V b).1) (fun b => (phi s W b).1)
    (phiFuel_leading_primitive s U.length U) (phiFuel_leading_primitive s V.length V)
    (phiFuel_leading_primitive s W.length W),
    funext (fun b => weighted_current s x U b hU),
    funext (fun b => weighted_current s x V b hV),
    funext (fun b => weighted_current s x W b hW),
    gradient_commutator,
    funext (gradient_current s x V),funext (gradient_current s x W),
    current_singleton,current_singleton,current_singleton]
  simp only [commutator_smul_left,commutator_smul_right]
  ring

theorem commutator_jacobi (f g h : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator g (DiskWordConvolution.commutator f h) B =
      DiskWordConvolution.commutator f (DiskWordConvolution.commutator g h) B -
      DiskWordConvolution.commutator (DiskWordConvolution.commutator f g) h B := by
  unfold DiskWordConvolution.commutator
  simp only [convolution_sub_left,convolution_sub_right,convolution_assoc]
  ring

open DiskInsertionQuadratic

theorem sA_append (s : ℕ → ℕ → K) (U V : List ℕ) :
    sA s (U++V)=sA s U+sA s V+kdot s U V := by
  induction U with
  | nil => simp [sA,kdot]
  | cons a U ih =>
    simp only [List.cons_append,sA,List.map_append,List.sum_append,ih,kdot,
      List.map_cons,List.sum_cons]
    ring

def dotBracketSum (s : ℕ → ℕ → K) (f g : List ℕ → List ℕ → K) (A B : List ℕ) : K :=
  ((cuts A).map fun p => kdot s p.1 p.2 * DiskWordConvolution.commutator (f p.1) (g p.2) B).sum

theorem mass_bracketSum (s : ℕ → ℕ → K) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    sA s A*bracketSum f g A B =
      bracketSum (fun U W => sA s U*f U W) g A B +
      bracketSum f (fun U W => sA s U*g U W) A B + dotBracketSum s f g A B := by
  simp only [bracketSum,dotBracketSum,commutator_smul_left,commutator_smul_right,
    ← sum_map_add,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hm : sA s A=sA s p.1+sA s p.2+kdot s p.1 p.2 := by
    rw [← mem_cuts.mp hp,sA_append]
  rw [hm]
  ring

theorem gradient_bracketSum (wt : ℕ → K) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    (A.map wt).sum*bracketSum f g A B =
      bracketSum (fun U W => (U.map wt).sum*f U W) g A B +
      bracketSum f (fun U W => (U.map wt).sum*g U W) A B := by
  simp only [bracketSum,commutator_smul_left,commutator_smul_right,
    ← sum_map_add,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hm : (A.map wt).sum=(p.1.map wt).sum+(p.2.map wt).sum := by
    rw [← mem_cuts.mp hp,List.map_append,List.sum_append]
  rw [hm]
  ring

end YMEYM.DiskCorrectionContactCalculus
