import YMEYM.DiskContactVertices

/-! Exact first-word letter algebra and the mass of the explicit contact term. -/
set_option autoImplicit false
namespace YMEYM.DiskContactMass
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskContactVertices DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

def leftLift (x : ℕ) (f : List ℕ → List ℕ → K) (A B : List ℕ) : K :=
  convolution (letter x) (fun U => f U B) A

def rightLift (x : ℕ) (f : List ℕ → List ℕ → K) (A B : List ℕ) : K :=
  convolution (fun U => f U B) (letter x) A

theorem leftLift_add (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => f U W+g U W) A B=leftLift x f A B+leftLift x g A B :=
  convolution_add_right _ _ _ A

theorem leftLift_sub (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => f U W-g U W) A B=leftLift x f A B-leftLift x g A B :=
  convolution_sub_right _ _ _ A

theorem rightLift_add (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => f U W+g U W) A B=rightLift x f A B+rightLift x g A B :=
  convolution_add_left _ _ _ A

theorem rightLift_sub (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => f U W-g U W) A B=rightLift x f A B-rightLift x g A B :=
  convolution_sub_left _ _ _ A

theorem bracketSum_add_left (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum (fun U W => f U W+g U W) h A B=bracketSum f h A B+bracketSum g h A B := by
  simp only [bracketSum,commutator_add_left,sum_map_add]

theorem bracketSum_add_right (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum f (fun U W => g U W+h U W) A B=bracketSum f g A B+bracketSum f h A B := by
  simp only [bracketSum,commutator_add_right,sum_map_add]

theorem leftLift_commutator_left (x : ℕ) (f : List ℕ → List ℕ → K)
    (g : List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => DiskWordConvolution.commutator (f U) g W) A B =
      DiskWordConvolution.commutator (leftLift x f A) g B := by
  cases A with
  | nil => unfold leftLift; simp [convolution_nil,letter,commutator_zero_left]
  | cons a A =>
    unfold leftLift
    rw [convolution_letter_left]
    rw [funext (fun W => convolution_letter_left x a (fun U => f U W) A)]
    by_cases ha : a=x <;> simp [ha,commutator_zero_left]

theorem leftLift_commutator_right (x : ℕ) (f : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => DiskWordConvolution.commutator f (g U) W) A B =
      DiskWordConvolution.commutator f (leftLift x g A) B := by
  cases A with
  | nil => unfold leftLift; simp [convolution_nil,letter,commutator_zero_right]
  | cons a A =>
    unfold leftLift
    rw [convolution_letter_left]
    rw [funext (fun W => convolution_letter_left x a (fun U => g U W) A)]
    by_cases ha : a=x <;> simp [ha,commutator_zero_right]

theorem rightLift_commutator_left (x : ℕ) (f : List ℕ → List ℕ → K)
    (g : List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => DiskWordConvolution.commutator (f U) g W) A B =
      DiskWordConvolution.commutator (rightLift x f A) g B := by
  induction A using List.reverseRecOn with
  | nil => unfold rightLift; simp [convolution_nil,letter,commutator_zero_left]
  | append_singleton A a _ =>
    unfold rightLift
    rw [convolution_letter_right]
    rw [funext (fun W => convolution_letter_right x a (fun U => f U W) A)]
    by_cases ha : a=x <;> simp [ha,commutator_zero_left]

theorem rightLift_commutator_right (x : ℕ) (f : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => DiskWordConvolution.commutator f (g U) W) A B =
      DiskWordConvolution.commutator f (rightLift x g A) B := by
  induction A using List.reverseRecOn with
  | nil => unfold rightLift; simp [convolution_nil,letter,commutator_zero_right]
  | append_singleton A a _ =>
    unfold rightLift
    rw [convolution_letter_right]
    rw [funext (fun W => convolution_letter_right x a (fun U => g U W) A)]
    by_cases ha : a=x <;> simp [ha,commutator_zero_right]

theorem bracketSum_cutSum (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum f g A B=cutSum (fun U V => DiskWordConvolution.commutator (f U) (g V) B) A := rfl

theorem leftLift_bracketSum (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (bracketSum f g) A B=bracketSum (leftLift x f) g A B := by
  change convolution (letter x) (cutSum (fun U V => DiskWordConvolution.commutator (f U) (g V) B)) A = _
  rw [left_letter_cutSum,bracketSum_cutSum]
  apply cutSum_congr
  intro U V _
  exact leftLift_commutator_left x f (g V) U B

theorem rightLift_bracketSum (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (bracketSum f g) A B=bracketSum f (rightLift x g) A B := by
  change convolution (cutSum (fun U V => DiskWordConvolution.commutator (f U) (g V) B)) (letter x) A = _
  rw [right_letter_cutSum,bracketSum_cutSum]
  apply cutSum_congr
  intro U V _
  exact rightLift_commutator_right x (f U) g V B

theorem middleLift_bracketSum (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum (rightLift x f) g A B=bracketSum f (leftLift x g) A B := by
  calc
    _ = cutSum (fun U V => convolution (fun W => DiskWordConvolution.commutator (f W) (g V) B)
        (letter x) U) A := by
      rw [bracketSum_cutSum]
      apply cutSum_congr
      intro U V _
      exact (rightLift_commutator_left x f (g V) U B).symm
    _ = cutSum (fun U V => convolution (letter x)
        (fun W => DiskWordConvolution.commutator (f U) (g W) B) V) A :=
      middle_letter_cutSum x _ A
    _ = _ := by
      rw [bracketSum_cutSum]
      apply cutSum_congr
      intro U V _
      exact leftLift_commutator_right x (f U) g V B

def grade (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → List ℕ → K) (A B : List ℕ) : K :=
  (A.map (sp s x)).sum*f A B

def leftContact (s : ℕ → ℕ → K) (x : ℕ) : List ℕ → List ℕ → K :=
  bracketSum (grade s x (current0 s)) (current0 s)

def rightContact (s : ℕ → ℕ → K) (x : ℕ) : List ℕ → List ℕ → K :=
  bracketSum (current0 s) (grade s x (current0 s))

def contact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  leftLift x (leftContact s x) A B-rightLift x (rightContact s x) A B

theorem mass_current0 (s : ℕ → ℕ → K) (A B : List ℕ) (hr : Regular s A) :
    sA s A*current0 s A B=bracketSum (current0 s) (current0 s) A B :=
  (mass_current s A B (hr A (List.Sublist.refl A))).trans (numer_eq_bracketSum s A B)

theorem mass_grade_current0 (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*grade s x (current0 s) A B=leftContact s x A B+rightContact s x A B := by
  calc
    _ = (A.map (sp s x)).sum*(sA s A*current0 s A B) := by unfold grade; ring
    _ = (A.map (sp s x)).sum*bracketSum (current0 s) (current0 s) A B := by
      rw [mass_current0 s A B hr]
    _ = _ := gradient_bracketSum (sp s x) (current0 s) (current0 s) A B

def leftMassExpr (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  bracketSum (leftContact s x) (current0 s) A B+
  bracketSum (rightContact s x) (current0 s) A B+
  bracketSum (grade s x (current0 s)) (bracketSum (current0 s) (current0 s)) A B+
  dotBracketSum s (grade s x (current0 s)) (current0 s) A B

def rightMassExpr (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  bracketSum (bracketSum (current0 s) (current0 s)) (grade s x (current0 s)) A B+
  bracketSum (current0 s) (leftContact s x) A B+
  bracketSum (current0 s) (rightContact s x) A B+
  dotBracketSum s (current0 s) (grade s x (current0 s)) A B

theorem mass_leftContact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*leftContact s x A B=leftMassExpr s x A B := by
  unfold leftContact
  rw [mass_bracketSum]
  have hL := bracketSum_congr_sublist
    (fun U W => sA s U*grade s x (current0 s) U W) (current0 s)
    (fun U W => leftContact s x U W+rightContact s x U W) (current0 s) A B
    (fun U hu W => mass_grade_current0 s x U W (regular_sublist s hr hu))
    (fun _ _ _ => rfl)
  have hR := bracketSum_congr_sublist
    (grade s x (current0 s)) (fun U W => sA s U*current0 s U W)
    (grade s x (current0 s)) (bracketSum (current0 s) (current0 s)) A B
    (fun _ _ _ => rfl) (fun U hu W => mass_current0 s U W (regular_sublist s hr hu))
  rw [hL,hR,bracketSum_add_left]
  rfl

theorem mass_rightContact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*rightContact s x A B=rightMassExpr s x A B := by
  unfold rightContact
  rw [mass_bracketSum]
  have hL := bracketSum_congr_sublist
    (fun U W => sA s U*current0 s U W) (grade s x (current0 s))
    (bracketSum (current0 s) (current0 s)) (grade s x (current0 s)) A B
    (fun U hu W => mass_current0 s U W (regular_sublist s hr hu)) (fun _ _ _ => rfl)
  have hR := bracketSum_congr_sublist
    (current0 s) (fun U W => sA s U*grade s x (current0 s) U W)
    (current0 s) (fun U W => leftContact s x U W+rightContact s x U W) A B
    (fun _ _ _ => rfl)
    (fun U hu W => mass_grade_current0 s x U W (regular_sublist s hr hu))
  rw [hL,hR,bracketSum_add_right]
  unfold rightMassExpr
  ring

def quadraticSource (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  leftLift x (fun U W => dotBracketSum s (grade s x (current0 s)) (current0 s) U W+
    grade s x (leftContact s x) U W) A B-
  rightLift x (fun U W => dotBracketSum s (current0 s) (grade s x (current0 s)) U W+
    grade s x (rightContact s x) U W) A B

def cubicSource (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  leftLift x (fun U W => bracketSum (rightContact s x) (current0 s) U W+
    bracketSum (grade s x (current0 s)) (bracketSum (current0 s) (current0 s)) U W) A B-
  bracketSum (current0 s) (leftLift x (leftContact s x)) A B+
  bracketSum (rightLift x (rightContact s x)) (current0 s) A B-
  rightLift x (fun U W => bracketSum (bracketSum (current0 s) (current0 s))
      (grade s x (current0 s)) U W+
    bracketSum (current0 s) (leftContact s x) U W) A B

theorem leftLift_congr_sublist (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ)
    (h : ∀ U, U.Sublist A → f U B=g U B) : leftLift x f A B=leftLift x g A B := by
  unfold leftLift convolution cutSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have hu : p.2.Sublist A := by rw [← mem_cuts.mp hp]; exact List.sublist_append_right _ _
  dsimp only
  rw [h p.2 hu]

theorem rightLift_congr_sublist (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ)
    (h : ∀ U, U.Sublist A → f U B=g U B) : rightLift x f A B=rightLift x g A B := by
  unfold rightLift convolution cutSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have hu : p.1.Sublist A := by rw [← mem_cuts.mp hp]; exact List.sublist_append_left _ _
  dsimp only
  rw [h p.1 hu]

theorem mass_leftLift_contact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*leftLift x (leftContact s x) A B =
      leftLift x (fun U W => leftMassExpr s x U W+grade s x (leftContact s x) U W) A B := by
  unfold leftLift
  rw [mass_left_letter]
  change leftLift x (fun U W => (sA s U+(U.map (sp s x)).sum)*leftContact s x U W) A B = _
  apply leftLift_congr_sublist
  intro U hu
  rw [add_mul,mass_leftContact s x U B (regular_sublist s hr hu)]
  rfl

theorem mass_rightLift_contact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*rightLift x (rightContact s x) A B =
      rightLift x (fun U W => rightMassExpr s x U W+grade s x (rightContact s x) U W) A B := by
  unfold rightLift
  rw [mass_right_letter]
  change rightLift x (fun U W => (sA s U+(U.map (sp s x)).sum)*rightContact s x U W) A B = _
  apply rightLift_congr_sublist
  intro U hu
  rw [add_mul,mass_rightContact s x U B (regular_sublist s hr hu)]
  rfl

/-- Actual leading currents satisfy the mass equation of the proposed contact.
The two explicit source terms will be matched with the literal cubic/quartic forcing. -/
theorem contact_mass (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*contact s x A B =
      bracketSum (current0 s) (contact s x) A B+
      bracketSum (contact s x) (current0 s) A B+
      quadraticSource s x A B+cubicSource s x A B := by
  have hL := mass_leftLift_contact s x A B hr
  have hR := mass_rightLift_contact s x A B hr
  unfold contact
  rw [mul_sub,hL,hR]
  unfold quadraticSource cubicSource leftMassExpr rightMassExpr
  simp only [leftLift_add,rightLift_add,bracketSum_sub_left,bracketSum_sub_right]
  rw [← leftLift_bracketSum x (leftContact s x) (current0 s) A B,
    ← rightLift_bracketSum x (current0 s) (rightContact s x) A B]
  ring

end YMEYM.DiskContactMass
