import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/GenericChannelPolynomial20261015.lean`.
Original SHA-256 `a90837c694dd14b8cdd8a3a97b34930b648859e4aa78dccea4d0d7d35c500018`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.GenericChannelPolynomial20261015

open MvPolynomial
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.ActualArcOrderedBG20261015 (metricSquare_map)

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ}

abbrev Coord (ι : Type*) (h : ℕ) := (ι × Fin h) ⊕ ι

abbrev R0 (K ι : Type*) [CommRing K] (h : ℕ) := MvPolynomial (Coord ι h) K

def hard (mu : ι) (i : Fin h) : R0 K ι h := X (Sum.inl (mu, i))

def total (d : Fin h →₀ ℕ) (mu : ι) : R0 K ι h := ∑ i, (d i : R0 K ι h) * hard mu i

def polyChannel (g : ι → ι → K) (d : Fin h →₀ ℕ) : R0 K ι h :=
  metricSquare (fun mu nu => C (g mu nu)) (total d)

def witnessEval (v : ι → K) : R0 K ι h →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (Sum.elim (fun x : ι × Fin h => v x.1) (fun _ => 0))

theorem witness_hard (v : ι → K) (mu : ι) (i : Fin h) :
    witnessEval v (hard (K := K) mu i) = v mu := by
  simp [witnessEval, hard]

theorem witness_total (v : ι → K) (d : Fin h →₀ ℕ) (mu : ι) :
    witnessEval v (total (K := K) d mu) = (degree d : K) * v mu := by
  simp only [total, map_sum, map_mul, map_natCast, witness_hard]
  rw [← Finset.sum_mul]
  congr 1
  rw [show degree d = ∑ i : Fin h, d i from
    Finsupp.sum_fintype d (fun _ m => m) (fun _ => rfl)]
  simp only [Nat.cast_sum]

theorem metricSquare_scale (g : ι → ι → K) (v : ι → K) (a : K) :
    metricSquare g (fun mu => a * v mu) = a ^ 2 * metricSquare g v := by
  simp only [metricSquare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  ring

theorem witness_channel (g : ι → ι → K) (v : ι → K) (d : Fin h →₀ ℕ) :
    witnessEval v (polyChannel g d) = (degree d : K) ^ 2 * metricSquare g v := by
  rw [polyChannel, ← metricSquare_map (witnessEval v)]
  have hg : (fun mu nu => witnessEval (h := h) v (C (g mu nu))) = g := by
    funext mu nu
    simp [witnessEval]
  have ht : (fun mu => witnessEval v (total (K := K) d mu)) =
      fun mu => (degree d : K) * v mu := funext (witness_total v d)
  rw [hg, ht, metricSquare_scale]

theorem polyChannel_ne_zero (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
    (d : Fin h →₀ ℕ) (hd : 0 < degree d) : polyChannel g d ≠ 0 := by
  intro hz
  have he := congrArg (witnessEval v) hz
  rw [witness_channel, map_zero] at he
  have hn : (degree d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (pow_ne_zero 2 hn) hv) he

theorem proper_channel_ne_zero (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
    (d : Fin h →₀ ℕ) (hd : ProperPosition d) : polyChannel g d ≠ 0 :=
  polyChannel_ne_zero g v hv d (by have := hd.1; omega)

end

end YMEYM.GenericChannelPolynomial20261015

