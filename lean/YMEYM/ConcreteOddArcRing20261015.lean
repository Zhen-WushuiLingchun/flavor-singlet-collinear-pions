import Mathlib.RingTheory.Localization.FractionRing
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.RegularDomainWitness20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ConcreteOddArcRing20261015.lean`.
Original SHA-256 `4a3613d16f03ec6801cff454da5983e59ca48f100bfd4f7ee2f5b3e965c74587`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ConcreteOddArcRing20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.RegularDomainWitness20261015 (InvertedArc)
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)
open YMEYM.ActualArcOrderedBG20261015 (metricSquare_map)

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

def Sodd (g : ι → ι → K) (h : ℕ) [NeZero h] : Submonoid (R0 K ι h) :=
  Submonoid.closure {x | ∃ d : Fin h →₀ ℕ, InvertedArc d ∧ x = polyChannel g d}

abbrev B (g : ι → ι → K) (h : ℕ) [NeZero h] := Localization (Sodd g h)

abbrev F (K ι : Type*) [CommRing K] (h : ℕ) := FractionRing (R0 K ι h)

section GenericEmbedding

variable (g : ι → ι → K) (h : ℕ) [NeZero h]
  (v : ι → K) (hv : metricSquare g v ≠ 0)

include v hv in
theorem fraction_denominators_unit :
    ∀ y : Sodd g h, IsUnit ((algebraMap (R0 K ι h) (F K ι h)) y) := by
  have hs : Sodd g h ≤ (IsUnit.submonoid (F K ι h)).comap
      (algebraMap (R0 K ι h) (F K ι h)).toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro x ⟨d, hd, rfl⟩
    change IsUnit ((algebraMap (R0 K ι h) (F K ι h)) (polyChannel g d))
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply proper_channel_ne_zero g v hv d hd.1
    exact IsFractionRing.injective (R0 K ι h) (F K ι h) (by simpa using hz)
  exact fun y => hs y.prop

def psi : B g h →+* F K ι h :=
  IsLocalization.lift (fraction_denominators_unit g h v hv)

theorem psi_algebraMap (x : R0 K ι h) :
    psi g h v hv ((algebraMap (R0 K ι h) (B g h)) x) =
      (algebraMap (R0 K ι h) (F K ι h)) x :=
  IsLocalization.lift_eq _ x

theorem psi_injective : Function.Injective (psi g h v hv) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Sodd g h) (S := B g h) (psi g h v hv)
  intro x hx
  rw [psi_algebraMap] at hx
  have hz : x = 0 := IsFractionRing.injective (R0 K ι h) (F K ι h) (by simpa using hx)
  simp [hz]

end GenericEmbedding

theorem odd_channel_unit (g : ι → ι → K) (h : ℕ) [NeZero h]
    (d : Fin h →₀ ℕ) (hd : InvertedArc d) :
    IsUnit ((algebraMap (R0 K ι h) (B g h)) (polyChannel g d)) :=
  IsLocalization.map_units (M := Sodd g h) (B g h)
    ⟨polyChannel g d, Submonoid.subset_closure ⟨d, hd, rfl⟩⟩

section Evaluation

variable {h : ℕ}

def eval0 (kPhys : ι → Fin h → K) (pPhys : ι → K) : R0 K ι h →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K)
    (Sum.elim (fun x : ι × Fin h => kPhys x.1 x.2) pPhys)

theorem eval0_hard (kPhys : ι → Fin h → K) (pPhys : ι → K) (mu : ι) (i : Fin h) :
    eval0 kPhys pPhys (hard mu i) = kPhys mu i := by simp [eval0, hard]

theorem eval0_channel (g : ι → ι → K) (kPhys : ι → Fin h → K) (pPhys : ι → K)
    (d : Fin h →₀ ℕ) :
    eval0 kPhys pPhys (polyChannel g d) =
      metricSquare g (fun mu => ∑ i, (d i : K) * kPhys mu i) := by
  rw [polyChannel, ← metricSquare_map (eval0 kPhys pPhys)]
  have hg : (fun mu nu => eval0 kPhys pPhys (C (g mu nu))) = g := by
    funext mu nu
    simp [eval0]
  have ht : (fun mu => eval0 kPhys pPhys (total d mu)) =
      fun mu => ∑ i, (d i : K) * kPhys mu i := by
    funext mu
    simp only [total, map_sum, map_mul, map_natCast, eval0_hard]
  rw [hg, ht]

variable [NeZero h] (g : ι → ι → K) (kPhys : ι → Fin h → K) (pPhys : ι → K)
  (hodd : ∀ d, InvertedArc d →
    metricSquare g (fun mu => ∑ i, (d i : K) * kPhys mu i) ≠ 0)

include hodd in
theorem evaluation_denominators_unit :
    ∀ y : Sodd g h, IsUnit (eval0 kPhys pPhys y) := by
  have hs : Sodd g h ≤ (IsUnit.submonoid K).comap (eval0 kPhys pPhys).toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro x ⟨d, hd, rfl⟩
    change IsUnit (eval0 kPhys pPhys (polyChannel g d))
    rw [eval0_channel]
    exact isUnit_iff_ne_zero.mpr (hodd d hd)
  exact fun y => hs y.prop

def evalOdd : B g h →+* K :=
  IsLocalization.lift (evaluation_denominators_unit g kPhys pPhys hodd)

theorem evalOdd_algebraMap (x : R0 K ι h) :
    evalOdd g kPhys pPhys hodd ((algebraMap (R0 K ι h) (B g h)) x) =
      eval0 kPhys pPhys x :=
  IsLocalization.lift_eq _ x

theorem evalOdd_hard (mu : ι) (i : Fin h) :
    evalOdd g kPhys pPhys hodd ((algebraMap (R0 K ι h) (B g h)) (hard mu i)) =
      kPhys mu i := by rw [evalOdd_algebraMap, eval0_hard]

end Evaluation

end

end YMEYM.ConcreteOddArcRing20261015

