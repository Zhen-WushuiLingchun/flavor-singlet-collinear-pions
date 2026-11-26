import YMEYM.DescendedEulerJet20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.ConcreteOddArcField20261015
import YMEYM.ConcreteOddArcRing20261015
import YMEYM.CyclicEulerJetProperties20261015
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.EulerCoefficientMap20261015
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/PhysicalEulerJet20261015.lean`.
Original SHA-256 `db6266222688f8569fc5afab2adb4bc0f7129db0d3922472e98eb7e6463ef4b2`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.PhysicalEulerJet20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.ConcreteOddArcRing20261015
open YMEYM.ConcreteOddArcCurrent20261015
open YMEYM.ConcreteOddArcField20261015
open YMEYM.DescendedEulerJet20261015
open YMEYM.CyclicEulerUniqueness20261015
open YMEYM.CyclicEulerJetProperties20261015
open YMEYM.EulerCoefficientMap20261015
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.RegularDomainWitness20261015

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ)
  (k : ι → Fin h → K) (p : ι → K)
  (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K)*k mu i) ≠ 0)

theorem eval_dualBase (x : R0 K ι h) :
    dualMap (evalOdd g k p hodd) (dualBase (h := h) g x) =
      TrivSqZeroExt.inl (eval0 k p x) := by
  change dualMap (evalOdd g k p hodd)
    (TrivSqZeroExt.inl ((algebraMap (R0 K ι h) (B g h)) x)) = _
  rw [dualMap_inl,evalOdd_algebraMap]

theorem eval_dualBase_const (a : K) :
    dualMap (evalOdd g k p hodd) (dualBase (h := h) g (C a)) =
      TrivSqZeroExt.inl a := by
  rw [eval_dualBase]
  simp [eval0]

theorem eval_dualBase_frequency (mu : ι) (i : Fin h) :
    dualMap (evalOdd g k p hodd) (dualBase (h := h) g (C ii*hard mu i)) =
      TrivSqZeroExt.inl (ii*k mu i) := by
  rw [eval_dualBase]
  simp [eval0,hard]

theorem physicalField_admitted (hh : 2 ≤ h) :
    AdmittedCyclicJet (R := TrivSqZeroExt K K) (h := h)
      (physicalField g v hv ii half third hii hhalf cutoff k p hodd) := by
  exact AdmittedCyclicJet.map (R := TrivSqZeroExt (B g h) (B g h)) (S := TrivSqZeroExt K K)
    (dualMap (evalOdd g k p hodd)) _
    (descendedField_admitted (h := h) g v hv ii half third hii hhalf cutoff hh)

theorem physicalField_Euler (hg : ∀ mu nu, g mu nu=g nu mu) (hcutoff : 2 ≤ cutoff) :
    SolvesProperEuler (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
      (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
      (TrivSqZeroExt.inr 1) cutoff (fun mu i => TrivSqZeroExt.inl (ii*k mu i))
      (physicalField g v hv ii half third hii hhalf cutoff k p hodd) := by
  have hm : mapModes (A := TrivSqZeroExt (B g h) (B g h)) (R := TrivSqZeroExt K K)
      (F := Fin h×Fin h) (P := Fin h) (dualMap (evalOdd g k p hodd))
      (descendedField (h := h) g v hv ii half third hii hhalf cutoff) =
        physicalField g v hv ii half third hii hhalf cutoff k p hodd := rfl
  rw [← hm]
  have hd := descendedField_Euler (h := h) g v hv ii half third hii hhalf cutoff hg hcutoff
  have he := SolvesProperEuler.map (R := TrivSqZeroExt (B g h) (B g h)) (S := TrivSqZeroExt K K)
    (dualMap (evalOdd g k p hodd))
    (fun mu nu => dualBase (h := h) g (C (g mu nu)))
    (dualBase (h := h) g (C ii)) (dualBase (h := h) g (C half))
    (dualBase (h := h) g (C third)) (TrivSqZeroExt.inr 1) cutoff hcutoff
    (fun mu i => dualBase (h := h) g (C ii*hard mu i)) _ hd
  simpa only [eval_dualBase_const,eval_dualBase_frequency,dualMap_inr,map_one] using he

include hii in
theorem physical_kineticChannel (d : Fin h →₀ ℕ) :
    kineticChannel
      (fun mu nu => (TrivSqZeroExt.inl (g mu nu) : TrivSqZeroExt K K))
      (fun mu i => TrivSqZeroExt.inl (ii*k mu i)) d =
        TrivSqZeroExt.inl (metricSquare g (fun mu => ∑ i, (d i : K)*k mu i)) := by
  let f : R0 K ι h →+* TrivSqZeroExt K K :=
    (TrivSqZeroExt.inlHom K K).comp (eval0 k (fun _ => 0))
  have he := kineticChannel_data f g ii hii d
  have hf1 (a : K) : f (C a)=TrivSqZeroExt.inl a := by simp [f,eval0]
  have hf2 (mu : ι) (i : Fin h) : f (C ii*hard mu i)=TrivSqZeroExt.inl (ii*k mu i) := by
    simp [f,eval0,hard]
  simp only [hf1,hf2] at he
  rw [he]
  change TrivSqZeroExt.inl (eval0 k (fun _ => 0) (polyChannel g d)) = _
  rw [eval0_channel]

end

end YMEYM.PhysicalEulerJet20261015

