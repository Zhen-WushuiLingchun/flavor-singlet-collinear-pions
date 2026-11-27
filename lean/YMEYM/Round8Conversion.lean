import Mathlib

set_option autoImplicit false
universe u v
namespace PionProjection.Conversion

def ConversionIdentityContract : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (Q P k e f : V),
    (∀ x y, B x y = B y x) → B P P = 0 → B k k = 0 → B Q P = 0 → B Q k = 0 → B k P ≠ 0 →
    B (B Q k • e - B Q e • k) (B Q (-(P + k)) • f - B Q f • (-(P + k))) / B (P + k) (P + k)
      = -(B Q e * B Q f) / 2

end PionProjection.Conversion
