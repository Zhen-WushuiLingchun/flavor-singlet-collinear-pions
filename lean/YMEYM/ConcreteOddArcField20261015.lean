import YMEYM.ConcreteOddArcCurrent20261015
import YMEYM.CurrentWordMap20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ConcreteOddArcRing20261015
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ConcreteOddArcField20261015.lean`.
Original SHA-256 `de9367d04b2b3748cb51171d8c6d4d8ab79b5b5a27aefe7d07e1bd98b46a2ba5`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ConcreteOddArcField20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.ConcreteOddArcRing20261015
open YMEYM.ConcreteOddArcCurrent20261015
open YMEYM.CurrentWordMap20261015
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.RegularDomainWitness20261015

noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ)

def descendedField (ab : Fin h × Fin h) : MvPolynomial (Fin h) (TrivSqZeroExt (B g h) (B g h)) :=
  ∑ d ∈ (genericActualCurrent (h := h) g v hv ii half third hii cutoff ab).support,
    monomial d (descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff ab d)

theorem map_descendedField (ab : Fin h × Fin h) :
    MvPolynomial.map (psiDual (h := h) g v hv)
      (descendedField g v hv ii half third hii hhalf cutoff ab) =
        genericActualCurrent (h := h) g v hv ii half third hii cutoff ab := by
  have hc (d : Fin h →₀ ℕ) : psiDual (h := h) g v hv
      (descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff ab d) =
        (genericActualCurrent (h := h) g v hv ii half third hii cutoff ab).coeff d :=
    descendedCoeff_spec (h := h) g v hv ii half third hii hhalf cutoff ab d
  unfold descendedField
  simp only [map_sum, MvPolynomial.map_monomial, hc]
  exact (MvPolynomial.as_sum _).symm

theorem descendedField_coeff (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    (descendedField g v hv ii half third hii hhalf cutoff ab).coeff d =
      descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff ab d := by
  have he := congrArg (fun p : MvPolynomial (Fin h) (TrivSqZeroExt (F K ι h) (F K ι h)) => p.coeff d)
    (map_descendedField g v hv ii half third hii hhalf cutoff ab)
  rw [MvPolynomial.coeff_map] at he
  apply dualMap_injective (psi g h v hv) (psi_injective g h v hv)
  exact he.trans (descendedCoeff_spec (h := h) g v hv ii half third hii hhalf cutoff ab d).symm

section Evaluation

variable (kPhys : ι → Fin h → K) (pPhys : ι → K)
  (hodd : ∀ d, InvertedArc d → metricSquare g (fun mu => ∑ i, (d i : K) * kPhys mu i) ≠ 0)

def physicalField : (Fin h × Fin h) → MvPolynomial (Fin h) (TrivSqZeroExt K K) :=
  mapField (A := TrivSqZeroExt (B g h) (B g h)) (R := TrivSqZeroExt K K)
    (c := Fin h) (n := h) (dualMap (evalOdd g kPhys pPhys hodd))
    (descendedField (h := h) g v hv ii half third hii hhalf cutoff)

theorem physicalField_coeff (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    (physicalField g v hv ii half third hii hhalf cutoff kPhys pPhys hodd ab).coeff d =
      dualMap (evalOdd g kPhys pPhys hodd)
        (descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff ab d) := by
  unfold physicalField mapField
  rw [MvPolynomial.coeff_map, descendedField_coeff]

end Evaluation

end

end YMEYM.ConcreteOddArcField20261015

