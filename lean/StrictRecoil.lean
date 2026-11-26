import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The symmetric on-shell recoil in Appendix A.3

Coordinates are ordered as the null parent `P`, the null spectator `ℓ` and
the transverse direction `u`. Their two nonzero Gram entries are `x = P·ℓ`
and `y = u²`. The same Gram polynomial works over the formal series ring.
-/

namespace YMEYM.StrictRecoil

noncomputable section
open PowerSeries

abbrev Coords (R : Type*) := R × R × R

def gram {R : Type*} [CommRing R] (x y : R) (a b : Coords R) : R :=
  x * (a.1 * b.2.1 + a.2.1 * b.1) + y * a.2.2 * b.2.2

def vector {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P ℓ u : V) (a : Coords R) : V :=
  a.1 • P + a.2.1 • ℓ + a.2.2 • u

/-- Pull back the physical bilinear form to the three path coordinates. -/
theorem frame_gram {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (g : LinearMap.BilinForm R V) (symm : ∀ v w, g v w = g w v)
    (P ℓ u : V) (hP : g P P = 0) (hℓ : g ℓ ℓ = 0)
    (huP : g P u = 0) (huℓ : g ℓ u = 0) (a b : Coords R) :
    g (vector P ℓ u a) (vector P ℓ u b) = gram (g P ℓ) (g u u) a b := by
  have hℓP := symm ℓ P
  have huP' : g u P = 0 := (symm u P).trans huP
  have huℓ' : g u ℓ = 0 := (symm u ℓ).trans huℓ
  simp only [vector, gram, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hP, hℓ, huP, huℓ, huP', huℓ', hℓP]
  ring

def legPlus {R : Type*} [CommRing R] (half δ t : R) : Coords R := (half, -δ, t)
def legMinus {R : Type*} [CommRing R] (half δ t : R) : Coords R := (half, -δ, -t)
def spectator {R : Type*} [CommRing R] (δ : R) : Coords R := (0, 1 + 2 * δ, 0)

variable {K : Type*} [Field K] [CharZero K]

def recoilAmount (x y : K) : K⟦X⟧ := X ^ 2 * C (y / x)
def kPlus (x y : K) : Coords K⟦X⟧ := legPlus (C (1 / 2 : K)) (recoilAmount x y) X
def kMinus (x y : K) : Coords K⟦X⟧ := legMinus (C (1 / 2 : K)) (recoilAmount x y) X
def pairInvariant (x y : K) : K⟦X⟧ := 2 * gram (C x) (C y) (kPlus x y) (kMinus x y)

private theorem half_add_half : C (1 / 2 : K) + C (1 / 2 : K) = (1 : K⟦X⟧) := by
  rw [← map_add]
  norm_num

omit [CharZero K] in
private theorem recoil_mul (x y : K) (hx : x ≠ 0) :
    recoilAmount x y * C x = X ^ 2 * C y := by
  rw [recoilAmount, mul_assoc, ← map_mul, div_mul_cancel₀ y hx]

/-- Both split legs and the recoiling spectator are null. Their sum is
the original parent plus spectator, identically as a power series. -/
theorem onShell_path (x y : K) (hx : x ≠ 0) :
    let a := kPlus x y
    let b := kMinus x y
    let l := spectator (recoilAmount x y)
    gram (C x) (C y) a a = 0 ∧ gram (C x) (C y) b b = 0 ∧
      gram (C x) (C y) l l = 0 ∧ a + b + l = (1, 1, 0) := by
  dsimp only
  have hhalf := half_add_half (K := K)
  have hδ := recoil_mul x y hx
  simp only [gram, kPlus, kMinus, legPlus, legMinus, spectator]
  refine ⟨?_, ?_, by ring, ?_⟩
  · linear_combination -(recoilAmount x y * C x) * hhalf - hδ
  · linear_combination -(recoilAmount x y * C x) * hhalf - hδ
  · apply Prod.ext
    · change C (1 / 2 : K) + C (1 / 2 : K) + 0 = 1
      simpa only [add_zero] using hhalf
    · apply Prod.ext <;> dsimp <;> ring

/-- The adjacent inverse propagator equals `-4 X² u²` exactly. -/
theorem pairInvariant_eq (x y : K) (hx : x ≠ 0) :
    pairInvariant x y = X ^ 2 * C (-4 * y) := by
  simp only [pairInvariant, gram, kPlus, kMinus, legPlus, legMinus, map_mul, map_neg,
    map_ofNat]
  linear_combination -2 * (recoilAmount x y * C x) * half_add_half (K := K) -
    2 * recoil_mul x y hx

/-- The trace-extracted momentum-copy pair contraction along the path. -/
theorem pionPairDot_eq (x y : K) (hx : x ≠ 0) :
    -(gram (C x) (C y) (kPlus x y) (kMinus x y)) = X ^ 2 * C (2 * y) := by
  have h := pairInvariant_eq x y hx
  simp only [pairInvariant, map_mul, map_neg, map_ofNat] at h ⊢
  linear_combination (-(C (1 / 2 : K))) * h +
    (gram (C x) (C y) (kPlus x y) (kMinus x y) + 2 * X ^ 2 * C y) *
      half_add_half (K := K)

end
end YMEYM.StrictRecoil
