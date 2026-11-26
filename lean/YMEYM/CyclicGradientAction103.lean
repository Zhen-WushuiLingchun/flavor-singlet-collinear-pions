import YMEYM.CyclicGradient103
import YMEYM.CyclicCauchyActual094

/-! Instantiate the positional cyclic-gradient count at the actual finite
Cayley coefficient `CyclicK4Direct.Kcoeff B P` of the accepted 089/094 source
action. The field hypotheses are at most `[Field K] [CharZero K]`, exactly
those of 089/094; nothing is added (the definitional identification does not
use `CharZero`). This is still a finite positional identity: it is
not the physical trace, the primitive KK/adjoint identity, or Theorem 1. -/
set_option autoImplicit false

namespace YMEYM.CyclicGradientAction103

noncomputable section
open CayleyTrees ChiralAction CyclicK4Direct CyclicCauchyData094
  CyclicCauchyActual094 CyclicGradient103

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

omit [CharZero K] in
/-- The frozen 094 unflattened cyclic quartic is, by definition, the generic
103 cyclic Cauchy coefficient `cyclicCoeff 4` of the actual `Kcoeff`: both sum
over every positional rotation and every positional nonempty four-cut
(`cutWords 4 = fourWords` definitionally). -/
theorem cyclicUnflattenedK4_eq_cyclicCoeff (w : List V) :
    CyclicCauchyData094.cyclicUnflattenedK4 B P w =
      cyclicCoeff 4 (CyclicK4Direct.Kcoeff B P) w := rfl

/-- The Cayley source-tree sum at a word `a::S`, with the inherited
normalization `48`, equals four times the literal anchor gradient of the
actual `Kcoeff`. No distinct-momentum hypothesis is used. -/
theorem treeSum_eq_anchorGradient_div (a : V) (S : List V) :
    48 * ChiralAction.treeSum B P (a::S) =
      4 * anchorGradient (CyclicK4Direct.Kcoeff B P) a S := by
  rw [← CyclicCauchyActual094.cyclicUnflattenedK4_eq_48_treeSum,
    cyclicUnflattenedK4_eq_cyclicCoeff,
    cyclicCoeff_four_eq_four_anchorGradient]

/-- Division form of `treeSum_eq_anchorGradient_div`, dividing only by the
nonzero rational constant `12` (using the inherited `CharZero K`). -/
theorem treeSum_eq_anchorGradient_div_twelve (a : V) (S : List V) :
    ChiralAction.treeSum B P (a::S) =
      anchorGradient (CyclicK4Direct.Kcoeff B P) a S / 12 := by
  have h := treeSum_eq_anchorGradient_div B P a S
  have h12 : (12 : K) ≠ 0 := by norm_num
  rw [eq_div_iff h12]
  linear_combination h / 4

end
end YMEYM.CyclicGradientAction103
