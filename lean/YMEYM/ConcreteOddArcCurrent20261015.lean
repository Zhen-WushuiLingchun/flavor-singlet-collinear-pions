import YMEYM.ConcreteOddArcRing20261015
import YMEYM.MappedActualCurrent20261015
import YMEYM.OddArcLocalization20261015
import YMEYM.OrderedBGMap20261015
import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.GenericChannelPolynomial20261015
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.RegularDomainWitness20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ConcreteOddArcCurrent20261015.lean`.
Original SHA-256 `d3a13cd241abfbbd38a2e81070c4c456a98806fc5345ae903664940a65a4a41e`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ConcreteOddArcCurrent20261015

open MvPolynomial
open YMEYM.GenericChannelPolynomial20261015
open YMEYM.ConcreteOddArcRing20261015
open YMEYM.RegularDomainWitness20261015
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ActualArcEulerOddSplits20261015
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.OddArcLocalization20261015
open YMEYM.MappedActualCurrent20261015

noncomputable section

section DualMap

variable {A R : Type*} [CommRing A] [CommRing R]

def dualMap (f : A →+* R) : TrivSqZeroExt A A →+* TrivSqZeroExt R R where
  toFun z := (f z.fst, f z.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change f (x.fst + y.fst) = f x.fst + f y.fst
      exact map_add f _ _
    · change f (x.snd + y.snd) = f x.snd + f y.snd
      exact map_add f _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change f (x.fst * y.fst) = f x.fst * f y.fst
      exact map_mul f _ _
    · change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
      simp only [map_add, map_mul]

@[simp] theorem dualMap_inl (f : A →+* R) (a : A) :
    dualMap f (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl (f a) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact map_zero f

@[simp] theorem dualMap_inr (f : A →+* R) (a : A) :
    dualMap f (TrivSqZeroExt.inr a) = TrivSqZeroExt.inr (f a) := by
  apply TrivSqZeroExt.ext
  · exact map_zero f
  · rfl

theorem dualMap_injective (f : A →+* R) (hf : Function.Injective f) :
    Function.Injective (dualMap f) := by
  intro x y he
  apply TrivSqZeroExt.ext
  · exact hf (congrArg TrivSqZeroExt.fst he)
  · exact hf (congrArg TrivSqZeroExt.snd he)

end DualMap

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {h : ℕ} [NeZero h]

def g0 (g : ι → ι → K) : ι → ι → R0 K ι h := fun mu nu => C (g mu nu)

def omega0 (ii : K) : ι → Fin h → R0 K ι h := fun mu i => C ii * hard mu i

theorem kineticChannel_poly (g : ι → ι → K) (ii : K) (hii : ii * ii = -1)
    (d : Fin h →₀ ℕ) : kineticChannel (g0 g) (omega0 ii) d = polyChannel g d := by
  have hi : (C ii : R0 K ι h) * C ii = -1 := by
    rw [← map_mul, hii, map_neg, map_one]
  change kineticChannel (g0 g) (scaledFrequency (C ii) (fun i mu => hard mu i)) d = _
  rw [kineticChannel_scaled_of_ii _ _ hi]
  have hp : positionMomentum (fun i mu => (hard mu i : R0 K ι h)) d = total d := by
    funext mu
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hp]
  rfl

theorem kineticChannel_data {S : Type*} [CommRing S] (f : R0 K ι h →+* S)
    (g : ι → ι → K) (ii : K) (hii : ii * ii = -1) (d : Fin h →₀ ℕ) :
    kineticChannel (fun mu nu => f (C (g mu nu)))
      (fun mu i => f (C ii * hard mu i)) d = f (polyChannel g d) := by
  change kineticChannel (fun mu nu => f (g0 g mu nu)) (fun mu i => f (omega0 ii mu i)) d = _
  rw [kineticChannel_map, kineticChannel_poly g ii hii]

def baseMap (g : ι → ι → K) : R0 K ι h →+* B g h := algebraMap _ _

def fracMap : R0 K ι h →+* F K ι h := algebraMap _ _

def dualBase (g : ι → ι → K) : R0 K ι h →+* TrivSqZeroExt (B g h) (B g h) :=
  (TrivSqZeroExt.inlHom (B g h) (B g h)).comp (baseMap (h := h) g)

def dualFrac : R0 K ι h →+* TrivSqZeroExt (F K ι h) (F K ι h) :=
  (TrivSqZeroExt.inlHom (F K ι h) (F K ι h)).comp fracMap

section GenericDomain

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii : K) (hii : ii * ii = -1)

include v hv hii in
theorem generic_regular : ∀ d : Fin h →₀ ℕ, ProperPosition d →
    IsUnit (kineticChannel (fun mu nu => dualFrac (K := K) (ι := ι) (h := h) (C (g mu nu)))
      (fun mu i => dualFrac (K := K) (ι := ι) (h := h) (C ii * hard mu i)) d) := by
  intro d hd
  rw [kineticChannel_data _ g ii hii]
  change IsUnit (TrivSqZeroExt.inl (fracMap (polyChannel g d)))
  apply IsUnit.map (TrivSqZeroExt.inlHom (F K ι h) (F K ι h))
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply proper_channel_ne_zero g v hv d hd
  exact IsFractionRing.injective (R0 K ι h) (F K ι h) (by simpa [fracMap] using hz)

include hii in
theorem base_odd_regular (d : Fin h →₀ ℕ) (hd : InvertedArc d) :
    IsUnit (kineticChannel (fun mu nu => dualBase (h := h) g (C (g mu nu)))
      (fun mu i => dualBase (h := h) g (C ii * hard mu i)) d) := by
  rw [kineticChannel_data _ g ii hii]
  exact (odd_channel_unit g h d hd).map (TrivSqZeroExt.inlHom (B g h) (B g h))

end GenericDomain

def psiDual (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0) :
    TrivSqZeroExt (B g h) (B g h) →+* TrivSqZeroExt (F K ι h) (F K ι h) :=
  dualMap (psi g h v hv)

theorem psiDual_base (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
    (x : R0 K ι h) :
    psiDual (h := h) g v hv (dualBase (h := h) g x) = dualFrac (K := K) (ι := ι) (h := h) x := by
  apply TrivSqZeroExt.ext
  · change psi g h v hv (baseMap (h := h) g x) = fracMap x
    exact psi_algebraMap g h v hv x
  · change psi g h v hv 0 = 0
    exact map_zero _

theorem mapped_regular (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
    (ii : K) (hii : ii * ii = -1) : ∀ d : Fin h →₀ ℕ, ProperPosition d →
    IsUnit (kineticChannel
      (fun mu nu => psiDual (h := h) g v hv (dualBase (h := h) g (C (g mu nu))))
      (fun mu i => psiDual (h := h) g v hv (dualBase (h := h) g (C ii * hard mu i))) d) := by
  simpa only [psiDual_base] using generic_regular (h := h) g v hv ii hii

section ActualDescent

variable (g : ι → ι → K) (v : ι → K) (hv : metricSquare g v ≠ 0)
  (ii half third : K) (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ)

def genericActualCurrent : Fin h × Fin h → MvPolynomial (Fin h) (TrivSqZeroExt (F K ι h) (F K ι h)) :=
  mappedActualCurrent (A := TrivSqZeroExt (B g h) (B g h))
    (R := TrivSqZeroExt (F K ι h) (F K ι h)) (ι := ι) (h := h)
    (psiDual (h := h) g v hv) (fun mu nu => dualBase (h := h) g (C (g mu nu)))
    (dualBase (h := h) g (C ii)) (dualBase (h := h) g (C half))
    (dualBase (h := h) g (C third)) (TrivSqZeroExt.inr 1) cutoff
    (fun mu i => dualBase (h := h) g (C ii * hard mu i))
    (mapped_regular (h := h) g v hv ii hii)

include hhalf in
theorem actual_coeff_descends_unique (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    ∃! y : TrivSqZeroExt (B g h) (B g h),
      dualMap (psi g h v hv) y = (genericActualCurrent (h := h) g v hv ii half third hii cutoff ab).coeff d := by
  have hiB : dualBase (h := h) g (C ii) * dualBase (h := h) g (C ii) = -1 := by
    rw [← map_mul, ← map_mul, hii, map_neg, map_one, map_neg, map_one]
  have hhB : 2 * dualBase (h := h) g (C half) = 1 := by
    let f : K →+* TrivSqZeroExt (B g h) (B g h) := (dualBase (h := h) g).comp C
    have he := congrArg f hhalf
    rw [map_mul, map_ofNat f 2, map_one] at he
    exact he
  have hInjective : Function.Injective (psiDual (h := h) g v hv) := by
    change Function.Injective (dualMap (psi g h v hv))
    exact dualMap_injective (A := B g h) (R := F K ι h)
      (psi g h v hv) (psi_injective g h v hv)
  have hUnits : ∀ e : Fin h →₀ ℕ, InvertedArc e →
      IsUnit (kineticChannel (fun mu nu => dualBase (h := h) g (C (g mu nu)))
        (fun mu i => dualBase (h := h) g (C ii * hard mu i)) e) := by
    intro e he
    exact base_odd_regular (h := h) g ii hii e he
  -- Incremental application keeps the concrete localization implementations
  -- out of the elaborator's simultaneous argument/target search.
  let e0 := @mapped_coeff_descends_unique
    (TrivSqZeroExt (B g h) (B g h)) (TrivSqZeroExt (F K ι h) (F K ι h)) ι
    inferInstance inferInstance inferInstance h inferInstance
  let e1 := e0 (psiDual (h := h) g v hv)
  let e2 := e1 hInjective
  let e3 := e2 (fun mu nu => dualBase (h := h) g (C (g mu nu)))
  let e4 := e3 (dualBase (h := h) g (C ii))
  let e5 := e4 (dualBase (h := h) g (C half))
  let e6 := e5 (dualBase (h := h) g (C third))
  let e7 := e6 (TrivSqZeroExt.inr 1)
  let e8 := e7 hiB
  let e9 := e8 hhB
  let e10 := e9 cutoff
  let e11 := e10 (fun mu i => dualBase (h := h) g (C ii * hard mu i))
  let e12 := e11 (mapped_regular (h := h) g v hv ii hii)
  let e13 := e12 hUnits
  let e14 := e13 ab
  let e15 := e14 d
  change ∃! y : TrivSqZeroExt (B g h) (B g h),
    psiDual (h := h) g v hv y = (genericActualCurrent (h := h) g v hv ii half third hii cutoff ab).coeff d
  unfold genericActualCurrent
  exact e15

def descendedCoeff (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) : TrivSqZeroExt (B g h) (B g h) :=
  (actual_coeff_descends_unique (h := h) g v hv ii half third hii hhalf cutoff ab d).choose

theorem descendedCoeff_spec (ab : Fin h × Fin h) (d : Fin h →₀ ℕ) :
    dualMap (psi g h v hv) (descendedCoeff (h := h) g v hv ii half third hii hhalf cutoff ab d) =
      (genericActualCurrent (h := h) g v hv ii half third hii cutoff ab).coeff d :=
  (actual_coeff_descends_unique (h := h) g v hv ii half third hii hhalf cutoff ab d).choose_spec.1

end ActualDescent

end

end YMEYM.ConcreteOddArcCurrent20261015

