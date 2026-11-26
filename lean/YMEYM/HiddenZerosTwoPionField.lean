import YMEYM.HiddenZerosTwoPionArc
import YMEYM.HiddenZerosRootedFieldMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Descend the two-pion arc consequence to the original characteristic-zero field. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
universe u

noncomputable section

theorem twoPionArc_of_twoRoots (hroot : TwoRootContract.{u}) (hsupport : TwoRootSupportContract.{u}) :
    TwoPionArcContract.{u} := by
  intro K _ _ r s c hr he htable hreg hrect
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let _ : CharZero L := GramTableDeterminacy256.charZero_of_ringHom φ
  obtain ⟨im, him⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (n := 2) (by decide)
  have hz := twoPionArc_over_im hroot hsupport L im him r hr he (fun a b => φ (s a b)) c
    (table_map φ r s htable) (regular_map φ r s hreg) (rectangle_map φ r s c 2 hrect)
  apply φ.injective
  rw [map_zero, ← form_factor_map φ r s, hz]

end
end PionProjection.HiddenZeros

