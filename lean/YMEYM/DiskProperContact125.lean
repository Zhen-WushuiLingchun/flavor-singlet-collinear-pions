import YMEYM.DiskCorrectionInsertionClosed
import YMEYM.DiskAmputatedSine085

/-! The 064 contact mass equation needs only proper first-word channels. -/
set_option autoImplicit false

namespace YMEYM.DiskProperContact125

open DiskPeriodBG DiskWeightedInsertion DiskLeadingInsertion DiskInsertionMass
open DiskInsertionQuadratic DiskEndpointOperator DiskWordConvolution
open DiskContactMass DiskContactForcing DiskContactQuartic
open DiskContactCovariance DiskCorrectionInsertionRecursion
open DiskContactTransport DiskContactVertices DiskCorrectionContactCalculus
open DiskAmputatedSine085 CayleyRowIdentity

variable {K : Type*} [Field K]

/-- A left letter lift only reads the word after removing its first letter. -/
theorem leftLift_congr_proper (x : ℕ) (f g : List ℕ → List ℕ → K)
    (A B : List ℕ)
    (h : ∀ U, U.Sublist A → U.length < A.length → f U B = g U B) :
    leftLift x f A B = leftLift x g A B := by
  cases A with
  | nil => simp [leftLift, convolution_nil, letter]
  | cons a T =>
    unfold leftLift
    rw [convolution_letter_left, convolution_letter_left]
    by_cases ha : a = x
    · simp only [ha]
      exact h T (List.sublist_append_right [a] T) (by simp)
    · simp [ha]

/-- A right letter lift only reads the word before its last letter. -/
theorem rightLift_congr_proper (x : ℕ) (f g : List ℕ → List ℕ → K)
    (A B : List ℕ)
    (h : ∀ U, U.Sublist A → U.length < A.length → f U B = g U B) :
    rightLift x f A B = rightLift x g A B := by
  induction A using List.reverseRecOn with
  | nil => simp [rightLift, convolution_nil, letter]
  | append_singleton T a _ =>
    unfold rightLift
    rw [convolution_letter_right, convolution_letter_right]
    by_cases ha : a = x
    · simp only [ha]
      exact h T (List.sublist_append_left T [a]) (by simp)
    · simp [ha]

theorem mass_leftLift_contact_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    sA s A * leftLift x (leftContact s x) A B =
      leftLift x (fun U W => leftMassExpr s x U W +
        grade s x (leftContact s x) U W) A B := by
  unfold leftLift
  rw [mass_left_letter]
  change leftLift x (fun U W =>
    (sA s U + (U.map (sp s x)).sum) * leftContact s x U W) A B = _
  apply leftLift_congr_proper
  intro U hU hshort
  rw [add_mul, mass_leftContact s x U B (hr U hU hshort)]
  rfl

theorem mass_rightLift_contact_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    sA s A * rightLift x (rightContact s x) A B =
      rightLift x (fun U W => rightMassExpr s x U W +
        grade s x (rightContact s x) U W) A B := by
  unfold rightLift
  rw [mass_right_letter]
  change rightLift x (fun U W =>
    (sA s U + (U.map (sp s x)).sum) * rightContact s x U W) A B = _
  apply rightLift_congr_proper
  intro U hU hshort
  rw [add_mul, mass_rightContact s x U B (hr U hU hshort)]
  rfl

/-- Contact mass without division by the full root; the original 064 source
expressions are unchanged. -/
theorem contact_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    sA s A * contact s x A B =
      bracketSum (current0 s) (contact s x) A B +
      bracketSum (contact s x) (current0 s) A B +
      quadraticSource s x A B + cubicSource s x A B := by
  have hL := mass_leftLift_contact_proper s x A B hr
  have hR := mass_rightLift_contact_proper s x A B hr
  unfold contact
  rw [mul_sub, hL, hR]
  unfold quadraticSource cubicSource leftMassExpr rightMassExpr
  simp only [leftLift_add, rightLift_add, bracketSum_sub_left,
    bracketSum_sub_right]
  rw [← leftLift_bracketSum x (leftContact s x) (current0 s) A B,
    ← rightLift_bracketSum x (current0 s) (rightContact s x) A B]
  ring

end YMEYM.DiskProperContact125
