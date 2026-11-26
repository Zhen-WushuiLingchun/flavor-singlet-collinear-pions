import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.RegularDomainWitness20261015
import YMEYM.MinkowskiMomentCurve20261016

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-soft-shift-domain-20261019/PureSoftActionArcDomain20261019.lean`.
Original SHA-256 `7ede8013c7f8ddd5c329040133d96e2292497a9716e5d1d9ca963334a08d65fc`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.PureSoftShiftDomain20261019

open Finset MinkowskiMomentCurve20261016
open PolynomialProperOrder20261014 ProperEulerCurrentStep20261014
open RegularDomainWitness20261015 ActualArcEulerOddSplits20261015

noncomputable section

variable {N h : ℕ}

theorem metricSquare_eta (x : V4) : metricSquare eta x=B x x := by
  simp [metricSquare,eta,B_apply,Fin.sum_univ_succ]
  ring

end

end YMEYM.PureSoftShiftDomain20261019

