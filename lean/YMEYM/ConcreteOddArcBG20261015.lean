import YMEYM.MappedOrderedBG20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.ConcreteOddArcRing20261015
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.MappedActualCurrent20261015
import YMEYM.OrderedBGMap20261015
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ConcreteOddArcBG20261015.lean`.
Original SHA-256 `514ca43921d107d42779326f328cbd9ff6b093b36c0f8134fa182ec9c9120e20`. -/

set_option autoImplicit false

set_option maxHeartbeats 2000000

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ConcreteOddArcBG20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.ConcreteOddArcRing20261015
open YMEYM.ConcreteOddArcCurrent20261015
open YMEYM.RegularDomainWitness20261015 (InvertedArc)
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.ArcOddSplits20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcProductCoefficient20261015
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.ActualArcOrderedBG20261015
open YMEYM.OrderedBGMap20261015
open YMEYM.MappedOrderedBG20261015

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

theorem dualMap_pair {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (a b : A) :
    dualMap f (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) =
      TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (f b) := by
  rw [map_add, dualMap_inl, dualMap_inr]

def wordChannel (g : ι → ι → K) (w : List (Fin h)) : B g h :=
  metricSquare (fun mu nu => baseMap (h := h) g (C (g mu nu)))
    (blockMomentum (fun mu i => baseMap (h := h) g (hard mu i)) w)

def inverseB (g : ι → ι → K) (w : List (Fin h)) : B g h :=
  if hu : IsUnit (wordChannel g w) then ↑hu.unit⁻¹ else 0

theorem inverseB_spec (g : ι → ι → K) (w : List (Fin h)) (hu : IsUnit (wordChannel g w)) :
    wordChannel g w * inverseB g w = 1 := by
  rw [inverseB, dite_eq_left hu]
  exact IsUnit.mul_val_inv hu

theorem inverted_path (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m < h) (hodd : m % 2 = 1) :
    InvertedArc (pathDegree i m) := by
  refine ⟨pathDegree_proper i (by omega) hmh, ⟨i, ?_, ?_, ?_⟩, ?_⟩
  · rw [pathDegree_degree]; omega
  · rwa [pathDegree_degree]
  · rw [pathDegree_degree]
  · rw [pathDegree_degree]
    exact Nat.odd_iff.mpr hodd

theorem inverseB_path (g : ι → ι → K) (ii : K) (hii : ii * ii = -1)
    (i : Fin h) (m : ℕ) (hm : 3 ≤ m) (hmh : m < h) (hodd : m % 2 = 1) :
    wordChannel g (pathWord id i m) * inverseB g (pathWord id i m) = 1 := by
  apply inverseB_spec
  have hch : wordChannel g (pathWord id i m) = baseMap (h := h) g (polyChannel g (pathDegree i m)) := by
    unfold wordChannel
    rw [blockMomentum_map (baseMap (h := h) g), metricSquare_map (baseMap (h := h) g)]
    apply congrArg (baseMap (h := h) g)
    rw [polyChannel, blockMomentum_arc]
    apply congrArg (metricSquare (fun mu nu => C (g mu nu)))
    funext mu
    unfold YMEYM.CyclicPositionDerivation20261014.positionWeight total
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hch]
  exact odd_channel_unit g h _ (inverted_path i m hm hmh hodd)

def pairB (g : ι → ι → K) (ii half third : K) (fuel : ℕ) (w : List (Fin h)) : B g h × B g h :=
  bgCurrent (K := B g h) (α := Fin h) (ι := ι)
    (fun mu nu => baseMap (h := h) g (C (g mu nu))) (baseMap (h := h) g (C ii)) (baseMap (h := h) g (C half))
    (baseMap (h := h) g (C third)) (fun mu i => baseMap (h := h) g (hard mu i)) (inverseB g) fuel w

section Endpoint

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii * ii = -1) (hhalf : 2 * half = 1)
  (cutoff : ℕ) (hcutoff : h ≤ cutoff)

include hcutoff

theorem descended_endpoint_BG (fuel : ℕ) (i : Fin h) (m : ℕ)
    (hm : 0 < m) (hmh : m < h) (hmn : m ≤ fuel) :
    descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff (i, advance i m) (pathDegree i m) =
      TrivSqZeroExt.inl (pairB g ii half third fuel (pathWord id i m)).1 +
        TrivSqZeroExt.inr (pairB g ii half third fuel (pathWord id i m)).2 := by
  let f := psi g h v hv
  have hiB : baseMap (h := h) g (C ii) * baseMap (h := h) g (C ii) = -1 := by
    rw [← map_mul, ← map_mul, hii, map_neg, map_one, map_neg, map_one]
  have hhB : 2 * baseMap (h := h) g (C half) = 1 := by
    let fc : K →+* B g h := (baseMap (h := h) g).comp C
    have he := congrArg fc hhalf
    rw [map_mul, map_ofNat fc 2, map_one] at he
    exact he
  have hinvB : ∀ (a : Fin h) (r : ℕ), 3 ≤ r → r < h → r % 2 = 1 →
      metricSquare (fun mu nu => baseMap (h := h) g (C (g mu nu)))
        (blockMomentum (fun mu j => baseMap (h := h) g (hard mu j)) (pathWord id a r)) *
          inverseB g (pathWord id a r) = 1 := by
    intro a r hr3 hrh hro
    exact inverseB_path g ii hii a r hr3 hrh hro
  let q0 := @mapped_ordered_BG (R0 K ι h) (B g h) (F K ι h) ι
    inferInstance inferInstance inferInstance inferInstance h inferInstance
  let q1 := q0 (baseMap (h := h) g)
  let q2 := q1 f
  let q3 := q2 (fun mu nu => C (g mu nu))
  let q4 := q3 (C ii)
  let q5 := q4 (C half)
  let q6 := q5 (C third)
  let q7 := q6 hiB
  let q8 := q7 hhB
  let q9 := q8 cutoff
  let q10 := q9 hcutoff
  let q11 := q10 (fun mu j => hard mu j)
  let q12 := q11 (mapped_regular (h := h) g v hv ii hii)
  let q13 := q12 (inverseB g)
  let q14 := q13 hinvB
  let q15 := q14 fuel
  let q16 := q15 i
  let q17 := q16 m
  let q18 := q17 hm
  let q19 := q18 hmh
  have hc := q19 hmn
  apply dualMap_injective (psi g h v hv) (psi_injective g h v hv)
  rw [descendedCoeff_spec]
  rw [dualMap_pair]
  have he : endpointCoefficient (genericActualCurrent (h := h) g v hv ii half third hii cutoff)
      (pathWord id i m) =
        TrivSqZeroExt.inl (f (pairB g ii half third fuel (pathWord id i m)).1) +
          TrivSqZeroExt.inr (f (pairB g ii half third fuel (pathWord id i m)).2) := by
    unfold genericActualCurrent
    exact hc
  rw [endpointCoefficient_arc _ i hm] at he
  exact he

end Endpoint

section Evaluation

variable (g : ι → ι → K) (kPhys : ι → Fin h → K) (pPhys : ι → K)
  (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K) * kPhys mu i) ≠ 0)

theorem evalOdd_constant (a : K) : evalOdd g kPhys pPhys hodd (baseMap (h := h) g (C a)) = a := by
  rw [show baseMap (h := h) g (C a) = (algebraMap (R0 K ι h) (B g h)) (C a) from rfl,
    evalOdd_algebraMap]
  simp [eval0]

theorem evaluated_inverseB_path (ii : K) (hii : ii * ii = -1) (i : Fin h) (m : ℕ)
    (hm : 3 ≤ m) (hmh : m < h) (hmo : m % 2 = 1) :
    evalOdd g kPhys pPhys hodd (inverseB g (pathWord id i m)) =
      (metricSquare g (blockMomentum kPhys (pathWord id i m)))⁻¹ := by
  let ev := evalOdd g kPhys pPhys hodd
  have hk (mu : ι) (j : Fin h) : ev (baseMap (h := h) g (hard mu j)) = kPhys mu j :=
    evalOdd_hard g kPhys pPhys hodd mu j
  have hch : ev (wordChannel g (pathWord id i m)) =
      metricSquare g (blockMomentum kPhys (pathWord id i m)) := by
    have he := metricSquare_map ev (fun mu nu => baseMap (h := h) g (C (g mu nu)))
      (blockMomentum (fun mu j => baseMap (h := h) g (hard mu j)) (pathWord id i m))
    rw [← blockMomentum_map] at he
    simpa only [ev, evalOdd_constant, hk, wordChannel] using he.symm
  have he := congrArg ev (inverseB_path g ii hii i m hm hmh hmo)
  have hmul : metricSquare g (blockMomentum kPhys (pathWord id i m)) *
      ev (inverseB g (pathWord id i m)) = 1 := by
    simpa only [map_mul, map_one, hch] using he
  have hn : metricSquare g (blockMomentum kPhys (pathWord id i m)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmul
    exact zero_ne_one hmul
  apply mul_left_cancel₀ hn
  rw [hmul, mul_inv_cancel₀ hn]

theorem evaluated_descended_endpoint_BG (v : ι → K) (hv : metricSquare g v ≠ 0)
    (ii half third : K) (hii : ii * ii = -1) (hhalf : 2 * half = 1)
    (cutoff : ℕ) (hcutoff : h ≤ cutoff) (fuel : ℕ) (i : Fin h) (m : ℕ)
    (hm : 0 < m) (hmh : m < h) (hmn : m ≤ fuel) :
    dualMap (evalOdd g kPhys pPhys hodd)
      (descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff (i, advance i m) (pathDegree i m)) =
        TrivSqZeroExt.inl (bgCurrent g ii half third kPhys
          (fun w => evalOdd g kPhys pPhys hodd (inverseB g w)) fuel (pathWord id i m)).1 +
        TrivSqZeroExt.inr (bgCurrent g ii half third kPhys
          (fun w => evalOdd g kPhys pPhys hodd (inverseB g w)) fuel (pathWord id i m)).2 := by
  rw [descended_endpoint_BG g v hv ii half third hii hhalf cutoff hcutoff fuel i m hm hmh hmn]
  rw [dualMap_pair]
  have he := bgCurrent_map (evalOdd g kPhys pPhys hodd)
    (fun mu nu => baseMap (h := h) g (C (g mu nu))) (baseMap (h := h) g (C ii)) (baseMap (h := h) g (C half))
    (baseMap (h := h) g (C third)) (fun mu x => baseMap (h := h) g (hard mu x)) (inverseB g) fuel (pathWord id i m)
  have hk (mu : ι) (j : Fin h) : evalOdd g kPhys pPhys hodd (baseMap (h := h) g (hard mu j)) = kPhys mu j :=
    evalOdd_hard g kPhys pPhys hodd mu j
  simp only [evalOdd_constant, hk] at he
  rw [he]
  rfl

end Evaluation

end

end YMEYM.ConcreteOddArcBG20261015

