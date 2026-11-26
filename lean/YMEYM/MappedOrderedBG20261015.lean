import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.MappedActualCurrent20261015
import YMEYM.OrderedBGMap20261015
import YMEYM.ProperEulerCurrentStep20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/MappedOrderedBG20261015.lean`.
Original SHA-256 `062056232a9bc112c07483862bedb582cb99867e07338cfba8b3a7d466c6a428`. -/

set_option autoImplicit false

set_option maxHeartbeats 2000000

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.MappedOrderedBG20261015

open MvPolynomial
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.ActualArcProductCoefficient20261015
open YMEYM.ActualArcOrderedBG20261015
open YMEYM.OrderedBGMap20261015
open YMEYM.MappedActualCurrent20261015
open YMEYM.ConcreteOddArcCurrent20261015 (dualMap dualMap_inl dualMap_inr)

noncomputable section

variable {A B R ι : Type*} [CommRing A] [CommRing B] [CommRing R] [Fintype ι]
  {h : ℕ} [NeZero h]

theorem actual_current_data_congr {S : Type*} [CommRing S]
    (g g' : ι → ι → S) (ii ii' half half' third third' coupling coupling' : S)
    (cutoff : ℕ) (omega omega' : ι → Fin h → S)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (hreg' : ∀ d, ProperPosition d → IsUnit (kineticChannel g' omega' d))
    (hg : g = g') (hi : ii = ii') (hh : half = half') (ht : third = third')
    (he : coupling = coupling') (ho : omega = omega') :
    actualCayleyCurrent (R := S) (c := Fin h) (P := Fin h) (ι := ι)
      g ii half third coupling cutoff omega hreg cyclicWave =
    actualCayleyCurrent (R := S) (c := Fin h) (P := Fin h) (ι := ι)
      g' ii' half' third' coupling' cutoff omega' hreg' cyclicWave := by
  cases hg
  cases hi
  cases hh
  cases ht
  cases he
  cases ho
  rfl

theorem mapped_ordered_BG (p : A →+* B) (f : B →+* R) (g : ι → ι → A)
    (ii half third : A) (hii : p ii * p ii = -1) (hhalf : 2 * p half = 1)
    (cutoff : ℕ) (hcutoff : h ≤ cutoff) (k : ι → Fin h → A)
    (hreg : ∀ d : Fin h →₀ ℕ, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => dualMap (A := B) (R := R) f (TrivSqZeroExt.inl (p (g mu nu))))
      (fun mu i => dualMap (A := B) (R := R) f (TrivSqZeroExt.inl (p (ii * k mu i)))) d))
    (inv : List (Fin h) → B)
    (hinv : ∀ (i : Fin h) (m : ℕ), 3 ≤ m → m < h → m % 2 = 1 →
      metricSquare (fun mu nu => p (g mu nu))
        (blockMomentum (fun mu i => p (k mu i)) (pathWord id i m)) * inv (pathWord id i m) = 1)
    (fuel : ℕ) (i : Fin h) (m : ℕ) (hm : 0 < m) (hmh : m < h) (hmn : m ≤ fuel) :
    endpointCoefficient (R := TrivSqZeroExt R R) (h := h)
      (mappedActualCurrent (A := TrivSqZeroExt B B) (R := TrivSqZeroExt R R) (ι := ι) (h := h)
      (dualMap (A := B) (R := R) f)
      (fun mu nu => TrivSqZeroExt.inl (p (g mu nu)))
      (TrivSqZeroExt.inl (p ii)) (TrivSqZeroExt.inl (p half)) (TrivSqZeroExt.inl (p third))
      (TrivSqZeroExt.inr 1) cutoff (fun mu j => TrivSqZeroExt.inl (p (ii * k mu j))) hreg)
        (pathWord id i m) =
      TrivSqZeroExt.inl (f (bgCurrent (fun mu nu => p (g mu nu)) (p ii) (p half) (p third)
        (fun mu j => p (k mu j)) inv fuel (pathWord id i m)).1) +
      TrivSqZeroExt.inr (f (bgCurrent (fun mu nu => p (g mu nu)) (p ii) (p half) (p third)
        (fun mu j => p (k mu j)) inv fuel (pathWord id i m)).2) := by
  have hiR : f (p ii) * f (p ii) = -1 := by
    simpa only [map_mul, map_neg, map_one] using congrArg f hii
  have hhR : 2 * f (p half) = 1 := by
    have he := congrArg f hhalf
    rw [map_mul, map_ofNat f 2, map_one] at he
    exact he
  have hr : ∀ d : Fin h →₀ ℕ, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => (TrivSqZeroExt.inl (f (p (g mu nu))) : TrivSqZeroExt R R))
      (fun mu j => TrivSqZeroExt.inl (f (p ii)) * TrivSqZeroExt.inl (f (p (k mu j)))) d) := by
    intro d hd
    simpa only [dualMap_inl, map_mul, TrivSqZeroExt.inl_mul] using hreg d hd
  have hinvR : ∀ (a : Fin h) (r : ℕ), 3 ≤ r → r < h → r % 2 = 1 →
      metricSquare (fun mu nu => f (p (g mu nu)))
        (blockMomentum (fun mu j => f (p (k mu j))) (pathWord id a r)) *
          f (inv (pathWord id a r)) = 1 := by
    intro a r hr3 hrh hro
    rw [blockMomentum_map f, metricSquare_map f]
    simpa only [map_mul, map_one] using congrArg f (hinv a r hr3 hrh hro)
  have hc := actual_current_ordered_BG_dual
    (fun mu nu => f (p (g mu nu))) (f (p ii)) (f (p half)) (f (p third)) hiR hhR
    cutoff hcutoff (fun mu j => f (p (k mu j))) hr (fun w => f (inv w)) hinvR
    fuel i m hm hmh hmn
  rw [bgCurrent_map f (fun mu nu => p (g mu nu)) (p ii) (p half) (p third)
    (fun mu j => p (k mu j)) inv fuel (pathWord id i m)] at hc
  have hcur : mappedActualCurrent (A := TrivSqZeroExt B B) (R := TrivSqZeroExt R R)
      (ι := ι) (h := h) (dualMap (A := B) (R := R) f)
      (fun mu nu => TrivSqZeroExt.inl (p (g mu nu)))
      (TrivSqZeroExt.inl (p ii)) (TrivSqZeroExt.inl (p half)) (TrivSqZeroExt.inl (p third))
      (TrivSqZeroExt.inr 1) cutoff (fun mu j => TrivSqZeroExt.inl (p (ii * k mu j))) hreg =
      actualCayleyCurrent (R := TrivSqZeroExt R R) (c := Fin h) (P := Fin h) (ι := ι)
        (fun mu nu => TrivSqZeroExt.inl (f (p (g mu nu))))
        (TrivSqZeroExt.inl (f (p ii))) (TrivSqZeroExt.inl (f (p half)))
        (TrivSqZeroExt.inl (f (p third))) (TrivSqZeroExt.inr 1) cutoff
        (fourierFrequency (TrivSqZeroExt.inl (f (p ii)))
          (fun mu j => TrivSqZeroExt.inl (f (p (k mu j))))) hr cyclicWave := by
    unfold mappedActualCurrent
    apply actual_current_data_congr (S := TrivSqZeroExt R R)
    · funext mu nu
      exact dualMap_inl f (p (g mu nu))
    · exact dualMap_inl f (p ii)
    · exact dualMap_inl f (p half)
    · exact dualMap_inl f (p third)
    · rw [dualMap_inr, map_one]
    · funext mu j
      change dualMap (A := B) (R := R) f (TrivSqZeroExt.inl (p (ii * k mu j))) =
        TrivSqZeroExt.inl (f (p ii)) * TrivSqZeroExt.inl (f (p (k mu j)))
      rw [dualMap_inl, map_mul p, map_mul f, TrivSqZeroExt.inl_mul]
  rw [hcur]
  exact hc

end

end YMEYM.MappedOrderedBG20261015

