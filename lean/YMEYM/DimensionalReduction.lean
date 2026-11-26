import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

/-!
# The momentum-copy projection and its adjacent pole

Paper v1.14, Appendix A.3, `eq:pole-tensor`, `eq:pole-ideal`,
`eq:strict-match`. The doubled bilinear space is defined explicitly. The pole
identity is derived from its full three-vector numerator, before taking a
collinear limit. The separate coefficient vanishings use ideal membership
with regular coefficients, rather than inferring them from the full graph.

The world-sheet disk identity, the hard trace operation and membership of an
actual lifted Laurent coefficient in the stated ideal remain application
steps. No assertion about those objects is introduced as a custom axiom.
The ideal lemmas apply to the remaining substitution on already trace-extracted
coefficients; this substitution is the ring homomorphism used below.
-/

namespace YMEYM.DimensionalReduction

noncomputable section

section Tensor

variable {K V : Type*} [Field K]
  [AddCommGroup V] [Module K V]

/-- The direct sum uses a complex bilinear metric, not a Hermitian metric. -/
def doubledDot (g : LinearMap.BilinForm K V) (x y : V × V) : K :=
  g x.1 y.1 + g x.2 y.2

def physical (p : V) : V × V := (p, 0)

/-- `ii` will obey `ii^2 = -1`; the second copy carries the pion polarization. -/
def pion (ii : K) (p : V) : V × V := (0, ii • p)

theorem physical_dot (g : LinearMap.BilinForm K V) (p q : V) :
    doubledDot g (physical p) (physical q) = g p q := by
  simp [doubledDot, physical]

theorem pion_physical_dot (g : LinearMap.BilinForm K V) (ii : K) (p q : V) :
    doubledDot g (pion ii p) (physical q) = 0 := by
  simp [doubledDot, pion, physical]

theorem physical_pion_dot (g : LinearMap.BilinForm K V) (ii : K) (p q : V) :
    doubledDot g (physical p) (pion ii q) = 0 := by
  simp [doubledDot, pion, physical]

theorem pion_dot (g : LinearMap.BilinForm K V) (ii : K)
    (hi : ii^2 = -1) (p q : V) :
    doubledDot g (pion ii p) (pion ii q) = -g p q := by
  simp only [doubledDot, pion, map_zero, zero_add,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  calc
    ii * (ii * g p q) = ii^2 * g p q := by ring
    _ = -g p q := by rw [hi]; ring

theorem pion_transverse (g : LinearMap.BilinForm K V) (ii : K) (p : V) :
    doubledDot g (pion ii p) (physical p) = 0 :=
  pion_physical_dot g ii p p

def adjacentNumerator (g : LinearMap.BilinForm K V)
    (pa pb ea eb J : V × V) : K :=
  doubledDot g ea eb * doubledDot g (pa-pb) J +
    2 * doubledDot g ea pb * doubledDot g eb J -
    2 * doubledDot g eb pa * doubledDot g ea J

theorem adjacent_numerator_reduced (g : LinearMap.BilinForm K V)
    (ii : K) (hi : ii^2 = -1) (pa pb : V) (J : V × V) :
    adjacentNumerator g (physical pa) (physical pb) (pion ii pa) (pion ii pb) J =
      -(g pa pb) * g (pa-pb) J.1 := by
  rw [adjacentNumerator, pion_dot g ii hi,
    pion_physical_dot, pion_physical_dot]
  simp [doubledDot, physical]

variable [CharZero K]

/-- Cancellation is performed only where the original pair denominator is nonzero. -/
theorem adjacent_pole_reduced (g : LinearMap.BilinForm K V)
    (ii : K) (hi : ii^2 = -1) (pa pb : V) (J : V × V)
    (regular : g pa pb ≠ 0) :
    adjacentNumerator g (physical pa) (physical pb) (pion ii pa) (pion ii pb) J /
      (2*g pa pb) = -(1/2 : K) * g (pa-pb) J.1 := by
  rw [adjacent_numerator_reduced g ii hi]
  field_simp

/-- On a symmetric path the reduced graph has the displayed explicit soft factor. -/
theorem symmetric_path_pole (g : LinearMap.BilinForm K V)
    (ii : K) (hi : ii^2 = -1) (pa pb v : V) (J : V × V) (t : K)
    (regular : g pa pb ≠ 0) (path : pa-pb = t • v) :
    adjacentNumerator g (physical pa) (physical pb) (pion ii pa) (pion ii pb) J /
      (2*g pa pb) = t * (-(1/2 : K) * g v J.1) := by
  rw [adjacent_pole_reduced g ii hi pa pb J regular, path]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A bilinear response sees the endpoint tensor as one quarter of the tensor
built from the unsplit parent polarization. -/
theorem closed_response_quarter (T : LinearMap.BilinForm K V) (v : V) :
    T ((1/2 : K) • v) ((1/2 : K) • v) = (1/4 : K) * T v v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end Tensor

section RegularIdeal

open PowerSeries

variable {R S ι : Type*} [CommRing R] [CommRing S]

/-- Regular ideal coefficients preserve the order-two image of every generator. -/
theorem projected_ideal_order_two (D : R →+* S⟦X⟧) (generator : ι → R)
    (p : R) (hp : p ∈ Ideal.span (Set.range generator))
    (hg : ∀ i, (X : S⟦X⟧)^2 ∣ D (generator i)) :
    (X : S⟦X⟧)^2 ∣ D p := by
  have hs : Ideal.span (Set.range generator) ≤
      (Ideal.span ({(X : S⟦X⟧)^2} : Set S⟦X⟧)).comap D := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hg i)
  exact Ideal.mem_span_singleton.mp (hs hp)

/-- The two separate Laurent-coefficient contractions vanish. -/
theorem projected_ideal_coefficients (D : R →+* S⟦X⟧) (generator : ι → R)
    (p : R) (hp : p ∈ Ideal.span (Set.range generator))
    (hg : ∀ i, (X : S⟦X⟧)^2 ∣ D (generator i)) :
    coeff 0 (D p) = 0 ∧ coeff 1 (D p) = 0 := by
  have h := X_pow_dvd_iff.mp (projected_ideal_order_two D generator p hp hg)
  exact ⟨h 0 (by omega), h 1 (by omega)⟩

/-- The constant Laurent coefficient is coefficient one after multiplying by X.
An order-two image of the pole removes both possible finite-part mixing terms. -/
theorem finite_part_convolution (c pole finite rest : S⟦X⟧)
    (hp : (X : S⟦X⟧)^2 ∣ pole) :
    coeff 1 (c * (pole + X*finite + X^2*rest)) =
      constantCoeff c * constantCoeff finite := by
  obtain ⟨q, hq⟩ := hp
  have he : c * (pole + X*finite + X^2*rest) =
      X*(c*finite) + X^2*(c*(q+rest)) := by
    rw [hq]
    ring
  rw [he, map_add]
  have hz : coeff 1 (X^2*(c*(q+rest))) = 0 := by
    exact X_pow_dvd_iff.mp (dvd_mul_right (X^2) (c*(q+rest))) 1 (by omega)
  rw [hz, add_zero]
  simp

end RegularIdeal

end

end YMEYM.DimensionalReduction
