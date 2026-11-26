import YMEYM.DiskContactQuartic

/-! Covariance of the actual cubic/quartic BG source. -/
set_option autoImplicit false
namespace YMEYM.DiskContactCovariance
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskContactVertices DiskContactMass
open DiskContactForcing DiskContactQuartic DiskLeadingDuality CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem edge0_lifts (s : ℕ → ℕ → K) (x : ℕ) :
    edge0 s x=(fun A B => rightLift x (current0 s) A B-leftLift x (current0 s) A B) := rfl

theorem source_cancellation (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    cubicTransport s x A B+quarticBoundary s x A B=cubicSource s x A B := by
  have hL : ∀ f g : List ℕ → List ℕ → K,
      leftLift x (bracketSum f g)=bracketSum (leftLift x f) g :=
    fun f g => funext (fun A => funext (leftLift_bracketSum x f g A))
  have hR : ∀ f g : List ℕ → List ℕ → K,
      rightLift x (bracketSum f g)=bracketSum f (rightLift x g) :=
    fun f g => funext (fun A => funext (rightLift_bracketSum x f g A))
  have hM : ∀ f g : List ℕ → List ℕ → K,
      bracketSum f (leftLift x g)=bracketSum (rightLift x f) g :=
    fun f g => (funext (fun A => funext (middleLift_bracketSum x f g A))).symm
  have hS1 : ∀ f g h : List ℕ → List ℕ → K,
      bracketSum (fun U W => f U W-g U W) h=
        (fun U W => bracketSum f h U W-bracketSum g h U W) :=
    fun f g h => funext (fun A => funext (bracketSum_sub_left f g h A))
  have hS2 : ∀ f g h : List ℕ → List ℕ → K,
      bracketSum f (fun U W => g U W-h U W)=
        (fun U W => bracketSum f g U W-bracketSum f h U W) :=
    fun f g h => funext (fun A => funext (bracketSum_sub_right f g h A))
  have hN : ∀ f g h : List ℕ → List ℕ → K,
      bracketSum f (bracketSum (leftLift x g) h)=bracketSum (rightLift x f) (bracketSum g h) := by
    intro f g h
    rw [← hL,hM]
  unfold cubicTransport quarticBoundary cubicSource leftContact rightContact
  rw [edge0_lifts]
  simp only [hS1,hS2,leftLift_add,leftLift_sub,rightLift_add,rightLift_sub,rightLift_neg]
  simp only [hL,hR,hM,hN]
  ring

theorem source_covariance (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (higher s A) B-endpoint x (fun U => higher s U B) A=
      quadraticSource s x A B+cubicSource s x A B := by
  have h1 := cubic_forcing s x A B hr
  have h2 := quartic_forcing s x A B hr
  have h3 := source_cancellation s x A B
  unfold higher
  rw [weighted_add,endpoint_add]
  linear_combination h1+h2+h3

theorem contact_equation (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    sA s A*contact s x A B=
      bracketSum (current0 s) (contact s x) A B+
      bracketSum (contact s x) (current0 s) A B+
      weighted (sp s x) x (higher s A) B-endpoint x (fun U => higher s U B) A := by
  have hm := contact_mass s x A B hr
  have hs := source_covariance s x A B hr
  linear_combination hm-hs

end YMEYM.DiskContactCovariance
