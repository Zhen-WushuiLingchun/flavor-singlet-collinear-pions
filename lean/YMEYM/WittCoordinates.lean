import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Actual adapted coordinates at nonzero null momentum

The hyperbolic partner is constructed from nondegeneracy. The complement,
projection, inverse maps, norm decomposition and nondegeneracy of the
transverse restriction are derived, rather than supplied as chart axioms.
-/

namespace YMEYM.WittCoordinates

noncomputable section

variable {K V : Type*} [Field K]
variable [AddCommGroup V] [Module K V]

/-- A nonzero null vector has a normalized null partner. -/
theorem exists_null_partner [CharZero K] (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft)
    (k : V) (hk : k ≠ 0) (hkk : B k k = 0) :
    ∃ l : V, B k l = 1 ∧ B l l = 0 := by
  have he : ∃ w : V, B k w ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (hB k h)
  obtain ⟨w, hw⟩ := he
  let l₀ := (B k w)⁻¹ • w
  have hkl : B k l₀ = 1 := by simp [l₀, hw]
  have hlk : B l₀ k = 1 := by rw [hs, hkl]
  refine ⟨l₀ - (B l₀ l₀ / 2) • k, ?_, ?_⟩
  · simp [hkl, hkk]
  · simp only [map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hkl, hlk, hkk]
    ring

/-- Vectors orthogonal to both members of the actual hyperbolic pair. -/
def transverse (B : LinearMap.BilinForm K V) (k l : V) : Submodule K V :=
  (B k).ker ⊓ (B l).ker

theorem mem_transverse (B : LinearMap.BilinForm K V) (k l v : V) :
    v ∈ transverse B k l ↔ B k v = 0 ∧ B l v = 0 := Iff.rfl

def transversePart (B : LinearMap.BilinForm K V) (k l v : V) : V :=
  v - (B l v) • k - (B k v) • l

theorem transversePart_mem (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) (v : V) :
    transversePart B k l v ∈ transverse B k l := by
  have hlk : B l k = 1 := by rw [hs, hkl]
  simp [mem_transverse, transversePart, hkk, hll, hkl, hlk]

/-- Coordinate map (coefficient of k, coefficient of l, transverse part). -/
def toCoordinates (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) :
    V →ₗ[K] (K × K) × transverse B k l where
  toFun v := ((B l v, B k v),
    ⟨transversePart B k l v, transversePart_mem B hs k l hkk hll hkl v⟩)
  map_add' x y := by
    ext <;> simp [transversePart]
    all_goals module
  map_smul' a x := by
    ext <;> simp [transversePart]
    all_goals module

def fromCoordinates (B : LinearMap.BilinForm K V) (k l : V) :
    (K × K) × transverse B k l →ₗ[K] V where
  toFun x := x.1.1 • k + x.1.2 • l + x.2
  map_add' x y := by simp; module
  map_smul' a x := by simp; module

theorem from_to (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) (v : V) :
    fromCoordinates B k l (toCoordinates B hs k l hkk hll hkl v) = v := by
  simp only [fromCoordinates, toCoordinates, LinearMap.coe_mk, AddHom.coe_mk,
    transversePart]
  module

theorem to_from (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1)
    (x : (K × K) × transverse B k l) :
    toCoordinates B hs k l hkk hll hkl (fromCoordinates B k l x) = x := by
  have hlk : B l k = 1 := by rw [hs, hkl]
  have hkt : B k x.2 = 0 := x.2.property.1
  have hlt : B l x.2 = 0 := x.2.property.2
  ext <;> simp [fromCoordinates, toCoordinates, transversePart, hkk, hll, hkl,
    hlk, hkt, hlt]
  all_goals module

/-- The adapted coordinates are an actual linear equivalence. -/
def coordinateEquiv (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) :
    V ≃ₗ[K] (K × K) × transverse B k l :=
  LinearEquiv.ofLinearMap (toCoordinates B hs k l hkk hll hkl)
    (fromCoordinates B k l)
    (LinearMap.ext fun x => to_from B hs k l hkk hll hkl x)
    (LinearMap.ext fun v => from_to B hs k l hkk hll hkl v)

theorem norm_fromCoordinates (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1)
    (x : (K × K) × transverse B k l) :
    B (fromCoordinates B k l x) (fromCoordinates B k l x) =
      2*x.1.1*x.1.2 + B x.2 x.2 := by
  have hlk : B l k = 1 := by rw [hs, hkl]
  have hkt : B k x.2 = 0 := x.2.property.1
  have hlt : B l x.2 = 0 := x.2.property.2
  have htk : B x.2 k = 0 := by rw [hs, hkt]
  have htl : B x.2 l = 0 := by rw [hs, hlt]
  simp only [fromCoordinates, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hkk, hll, hkl, hlk, hkt, hlt, htk, htl]
  ring

theorem transverse_separatingLeft (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) :
    (B.restrict (transverse B k l)).SeparatingLeft := by
  intro t ht
  apply Subtype.ext
  change (t : V) = 0
  apply hB
  intro v
  have htk : B t k = 0 := by rw [hs]; exact t.property.1
  have htl : B t l = 0 := by rw [hs]; exact t.property.2
  have hp := ht ⟨transversePart B k l v, transversePart_mem B hs k l hkk hll hkl v⟩
  change B t (v - B l v • k - B k v • l) = 0 at hp
  simpa [htk, htl] using hp

theorem finrank_transverse [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k l : V)
    (hkk : B k k = 0) (hll : B l l = 0) (hkl : B k l = 1) :
    Module.finrank K V = 2 + Module.finrank K (transverse B k l) := by
  have h := (coordinateEquiv B hs k l hkk hll hkl).finrank_eq
  simpa using h

end

end YMEYM.WittCoordinates

namespace YMEYM.NonNullCoordinates

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def transverse (B : LinearMap.BilinForm K V) (k : V) : Submodule K V := (B k).ker

def transversePart (B : LinearMap.BilinForm K V) (k v : V) : V :=
  v - (B k v / B k k) • k

theorem transversePart_mem (B : LinearMap.BilinForm K V) (k v : V)
    (hk : B k k ≠ 0) : transversePart B k v ∈ transverse B k := by
  change B k (v - (B k v / B k k) • k) = 0
  simp [hk]

def toCoordinates (B : LinearMap.BilinForm K V) (k : V) (hk : B k k ≠ 0) :
    V →ₗ[K] K × transverse B k where
  toFun v := (B k v / B k k, ⟨transversePart B k v, transversePart_mem B k v hk⟩)
  map_add' x y := by
    ext <;> simp [transversePart, add_div]
    all_goals module
  map_smul' a x := by
    ext <;> simp [transversePart, mul_div_assoc]
    all_goals module

def fromCoordinates (B : LinearMap.BilinForm K V) (k : V) :
    K × transverse B k →ₗ[K] V where
  toFun x := x.1 • k + x.2
  map_add' x y := by simp; module
  map_smul' a x := by simp; module

theorem from_to (B : LinearMap.BilinForm K V) (k : V) (hk : B k k ≠ 0) (v : V) :
    fromCoordinates B k (toCoordinates B k hk v) = v := by
  simp only [fromCoordinates, toCoordinates, LinearMap.coe_mk, AddHom.coe_mk,
    transversePart]
  module

theorem to_from (B : LinearMap.BilinForm K V) (k : V) (hk : B k k ≠ 0)
    (x : K × transverse B k) :
    toCoordinates B k hk (fromCoordinates B k x) = x := by
  have ht : B k x.2 = 0 := x.2.property
  ext <;> simp [fromCoordinates, toCoordinates, transversePart, ht, hk]

def coordinateEquiv (B : LinearMap.BilinForm K V) (k : V) (hk : B k k ≠ 0) :
    V ≃ₗ[K] K × transverse B k :=
  LinearEquiv.ofLinearMap (toCoordinates B k hk) (fromCoordinates B k)
    (LinearMap.ext fun x => to_from B k hk x)
    (LinearMap.ext fun v => from_to B k hk v)

theorem norm_fromCoordinates (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (k : V) (x : K × transverse B k) :
    B (fromCoordinates B k x) (fromCoordinates B k x) =
      x.1^2 * B k k + B x.2 x.2 := by
  have ht : B k x.2 = 0 := x.2.property
  have htk : B x.2 k = 0 := by rw [hs, ht]
  simp only [fromCoordinates, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht, htk]
  ring

theorem transverse_separatingLeft (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hB : B.SeparatingLeft) (k : V) (hk : B k k ≠ 0) :
    (B.restrict (transverse B k)).SeparatingLeft := by
  intro t ht
  apply Subtype.ext
  change (t : V) = 0
  apply hB
  intro v
  have htk : B t k = 0 := by rw [hs]; exact t.property
  have hp := ht ⟨transversePart B k v, transversePart_mem B k v hk⟩
  change B t (v - (B k v / B k k) • k) = 0 at hp
  simpa [htk] using hp

theorem finrank_transverse [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (k : V) (hk : B k k ≠ 0) :
    Module.finrank K V = 1 + Module.finrank K (transverse B k) := by
  have h := (coordinateEquiv B k hk).finrank_eq
  simpa using h

end

end YMEYM.NonNullCoordinates
