import YMEYM.CyclicEulerJetProperties20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CyclicEulerUniqueness20261015
import YMEYM.MappedActualCurrent20261015
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerOffShell20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/MappedEulerJet20261015.lean`.
Original SHA-256 `97fc86822a84c841ad2efbfcd731cc669f542b8718d925bbf1ca38333a645e18`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.MappedEulerJet20261015

open MvPolynomial
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.MappedActualCurrent20261015
open YMEYM.CyclicEulerUniqueness20261015
open YMEYM.CyclicEulerJetProperties20261015
open YMEYM.ProperEulerOffShell20261015

noncomputable section

variable {A R ι : Type*} [CommRing A] [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

theorem mapped_current_admitted (f : A →+* R) (g : ι → ι → A)
    (ii half third coupling : A) (hii : ii*ii= -1) (hhalf : 2*half=1)
    (cutoff : ℕ) (omega : ι → Fin h → A)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => f (g mu nu)) (fun mu i => f (omega mu i)) d)) (hh : 2 ≤ h) :
    AdmittedCyclicJet (mappedActualCurrent f g ii half third coupling cutoff omega hreg) := by
  have hi : f ii*f ii= -1 := by rw [← map_mul,hii,map_neg,map_one]
  have hhf : 2*f half=1 := by
    have he := congrArg f hhalf
    simpa only [map_mul,map_ofNat,map_one] using he
  exact actual_current_admitted (fun mu nu => f (g mu nu)) (f ii) (f half) (f third) (f coupling)
    hi hhf cutoff hh (fun mu i => f (omega mu i)) hreg

theorem mapped_current_Euler (f : A →+* R) (g : ι → ι → A)
    (hg : ∀ mu nu, g mu nu=g nu mu) (ii half third coupling : A) (hhalf : 2*half=1)
    (cutoff : ℕ) (hcutoff : 2 ≤ cutoff) (omega : ι → Fin h → A)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun mu nu => f (g mu nu)) (fun mu i => f (omega mu i)) d)) :
    SolvesProperEuler (fun mu nu => f (g mu nu)) (f ii) (f half) (f third) (f coupling) cutoff
      (fun mu i => f (omega mu i)) (mappedActualCurrent f g ii half third coupling cutoff omega hreg) := by
  have hhf : 2*f half=1 := by
    have he := congrArg f hhalf
    simpa only [map_mul,map_ofNat,map_one] using he
  intro a d hd
  exact actual_Cayley_proper_Euler_offshell (fun mu nu => f (g mu nu))
    (fun mu nu => congrArg f (hg mu nu)) (f ii) (f half) (f third) (f coupling)
    hhf cutoff hcutoff (fun mu i => f (omega mu i)) hreg _ a d hd

end

end YMEYM.MappedEulerJet20261015

