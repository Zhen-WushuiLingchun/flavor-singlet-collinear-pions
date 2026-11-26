import YMEYM.MappedEulerJet20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.ConcreteOddArcField20261015
import YMEYM.ConcreteOddArcRing20261015
import YMEYM.CyclicEulerJetProperties20261015
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.EulerCoefficientMap20261015
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.MappedActualCurrent20261015
import YMEYM.ProperEulerCurrentStep20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/DescendedEulerJet20261015.lean`.
Original SHA-256 `10a715ae61c6f5df71f3679f434ff18adcfb4b4aecd8471c0d49b0969957b6d1`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.DescendedEulerJet20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.ConcreteOddArcRing20261015
open YMEYM.ConcreteOddArcCurrent20261015
open YMEYM.ConcreteOddArcField20261015
open YMEYM.MappedActualCurrent20261015
open YMEYM.MappedEulerJet20261015
open YMEYM.CyclicEulerUniqueness20261015
open YMEYM.CyclicEulerJetProperties20261015
open YMEYM.EulerCoefficientMap20261015
open YMEYM.ActualArcEulerOddSplits20261015 (metricSquare)

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ)

include hii in
theorem base_ii_norm : dualBase (h := h) g (C ii)*dualBase (h := h) g (C ii)= -1 := by
  let f : K →+* TrivSqZeroExt (B g h) (B g h) := (dualBase (h := h) g).comp C
  have he := congrArg f hii
  simpa only [f,map_mul,map_neg,map_one,RingHom.comp_apply] using he

include hhalf in
theorem base_half_norm : (2 : TrivSqZeroExt (B g h) (B g h))*dualBase (h := h) g (C half)=1 := by
  let f : K →+* TrivSqZeroExt (B g h) (B g h) := (dualBase (h := h) g).comp C
  have he := congrArg f hhalf
  simpa only [f,map_mul,map_ofNat,map_one,RingHom.comp_apply] using he

include hhalf

theorem generic_actual_admitted (hh : 2 ≤ h) :
    AdmittedCyclicJet (R := TrivSqZeroExt (F K ι h) (F K ι h)) (h := h)
      (genericActualCurrent (h := h) g v hv ii half third hii cutoff) := by
  let f0 := @mapped_current_admitted
    (TrivSqZeroExt (B g h) (B g h)) (TrivSqZeroExt (F K ι h) (F K ι h)) ι
    inferInstance inferInstance inferInstance h inferInstance
  let f1 := f0 (psiDual (h := h) g v hv)
  let f2 := f1 (fun mu nu => dualBase (h := h) g (C (g mu nu)))
  let f3 := f2 (dualBase (h := h) g (C ii))
  let f4 := f3 (dualBase (h := h) g (C half))
  let f5 := f4 (dualBase (h := h) g (C third))
  let f6 := f5 (TrivSqZeroExt.inr 1)
  let f7 := f6 (base_ii_norm (h := h) g ii hii)
  let f8 := f7 (base_half_norm (h := h) g half hhalf)
  let f9 := f8 cutoff
  let f10 := f9 (fun mu i => dualBase (h := h) g (C ii*hard mu i))
  let f11 := f10 (mapped_regular (h := h) g v hv ii hii)
  have he := f11 hh
  unfold genericActualCurrent
  exact he

theorem descendedField_admitted (hh : 2 ≤ h) :
    AdmittedCyclicJet (R := TrivSqZeroExt (B g h) (B g h)) (h := h)
      (descendedField (h := h) g v hv ii half third hii hhalf cutoff) := by
  apply AdmittedCyclicJet.of_map (R := TrivSqZeroExt (B g h) (B g h))
    (S := TrivSqZeroExt (F K ι h) (F K ι h)) (psiDual (h := h) g v hv)
    (dualMap_injective (psi g h v hv) (psi_injective g h v hv))
  have hm : mapModes (A := TrivSqZeroExt (B g h) (B g h))
      (R := TrivSqZeroExt (F K ι h) (F K ι h))
      (F := Fin h×Fin h) (P := Fin h) (psiDual (h := h) g v hv)
      (descendedField (h := h) g v hv ii half third hii hhalf cutoff) =
        genericActualCurrent (h := h) g v hv ii half third hii cutoff := by
    funext a
    exact map_descendedField (h := h) g v hv ii half third hii hhalf cutoff a
  rw [hm]
  exact generic_actual_admitted g v hv ii half third hii hhalf cutoff hh

theorem generic_actual_Euler (hg : ∀ mu nu, g mu nu=g nu mu) (hcutoff : 2 ≤ cutoff) :
    SolvesProperEuler
      (fun mu nu => psiDual (h := h) g v hv (dualBase (h := h) g (C (g mu nu))))
      (psiDual (h := h) g v hv (dualBase (h := h) g (C ii)))
      (psiDual (h := h) g v hv (dualBase (h := h) g (C half)))
      (psiDual (h := h) g v hv (dualBase (h := h) g (C third)))
      (psiDual (h := h) g v hv (TrivSqZeroExt.inr 1)) cutoff
      (fun mu i => psiDual (h := h) g v hv (dualBase (h := h) g (C ii*hard mu i)))
      (genericActualCurrent (h := h) g v hv ii half third hii cutoff) := by
  let f0 := @mapped_current_Euler
    (TrivSqZeroExt (B g h) (B g h)) (TrivSqZeroExt (F K ι h) (F K ι h)) ι
    inferInstance inferInstance inferInstance h inferInstance
  let f1 := f0 (psiDual (h := h) g v hv)
  let f2 := f1 (fun mu nu => dualBase (h := h) g (C (g mu nu)))
  let f3 := f2 (fun mu nu => congrArg (fun a => dualBase (h := h) g (C a)) (hg mu nu))
  let f4 := f3 (dualBase (h := h) g (C ii))
  let f5 := f4 (dualBase (h := h) g (C half))
  let f6 := f5 (dualBase (h := h) g (C third))
  let f7 := f6 (TrivSqZeroExt.inr 1)
  let f8 := f7 (base_half_norm (h := h) g half hhalf)
  let f9 := f8 cutoff hcutoff
  let f10 := f9 (fun mu i => dualBase (h := h) g (C ii*hard mu i))
  have he := f10 (mapped_regular (h := h) g v hv ii hii)
  unfold genericActualCurrent
  exact he

theorem descendedField_Euler (hg : ∀ mu nu, g mu nu=g nu mu) (hcutoff : 2 ≤ cutoff) :
    SolvesProperEuler (fun mu nu => dualBase (h := h) g (C (g mu nu)))
      (dualBase (h := h) g (C ii)) (dualBase (h := h) g (C half)) (dualBase (h := h) g (C third))
      (TrivSqZeroExt.inr 1) cutoff (fun mu i => dualBase (h := h) g (C ii*hard mu i))
      (descendedField (h := h) g v hv ii half third hii hhalf cutoff) := by
  apply SolvesProperEuler.of_map (R := TrivSqZeroExt (B g h) (B g h))
    (S := TrivSqZeroExt (F K ι h) (F K ι h)) (psiDual (h := h) g v hv)
    (dualMap_injective (psi g h v hv) (psi_injective g h v hv))
    _ _ _ _ _ cutoff hcutoff
  have hm : mapModes (A := TrivSqZeroExt (B g h) (B g h))
      (R := TrivSqZeroExt (F K ι h) (F K ι h))
      (F := Fin h×Fin h) (P := Fin h) (psiDual (h := h) g v hv)
      (descendedField (h := h) g v hv ii half third hii hhalf cutoff) =
        genericActualCurrent (h := h) g v hv ii half third hii cutoff := by
    funext a
    exact map_descendedField (h := h) g v hv ii half third hii hhalf cutoff a
  rw [hm]
  exact generic_actual_Euler g v hv ii half third hii hhalf cutoff hg hcutoff

end

end YMEYM.DescendedEulerJet20261015

