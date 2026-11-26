import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

/-!
Declaration-level pruned copy.
Original source: `formal/continuations/disk-pion-cancellation-052/DiskSoftConversion.lean`.
Original SHA-256: `e779235f32a49b1e569a7ac799f2c6a140b2d80fede319afd65f6b932d116bcc`.
-/
set_option autoImplicit false
namespace YMEYM.DiskSoftConversion
noncomputable section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The canceled representative has one exact soft factor whenever the
dimensionally reduced contraction Q.e = -epsilon * (P.khat). -/
theorem projected_representative (epsilon a b : K) :
    -((-epsilon*a)*b)/2 = epsilon*(a*b/2) := by ring

end
end YMEYM.DiskSoftConversion

