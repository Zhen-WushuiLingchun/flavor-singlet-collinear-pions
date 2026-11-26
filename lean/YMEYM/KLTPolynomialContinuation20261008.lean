import YMEYM.ActualRegularKLT20261008
import YMEYM.BGAffineTransverse20261008

/-! Restrict the independently proved 081 polynomial to the explicit free
coordinate ring of the sole total-pair-zero slice. Its agreement with the
actual KLT contraction is proved on a nonempty open regular domain. This fixes
the polynomial continuation at singular endpoints; no totalized BG summand or
nonintegrable endpoint chamber is identified with that continued value. -/
noncomputable section
namespace YMEYM.KLTPolynomialContinuation20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MvPolynomial Set Filter
open scoped BigOperators Topology
open YMEYM.ActualPeriodTransport20261007 YMEYM.FinitePairQuotient20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.DiskKernelRows
open YMEYM.KLTRegularDomain20261008 YMEYM.ActualRegularKLT20261008
open YMEYM.ChannelOpenRemainder20261008
open YMEYM.BGAffineTransverse20261008

/-- This is a pullback of the already proved 081 representative, not a
definition of an original chamber integral or of a BG equality. -/
def freePeriodPolynomial (m : ℕ) (β δ : List ℕ) : FreePolynomial m :=
  eval₂Hom (algebraMap ℚ (FreePolynomial m))
    (fun ij : ℕ × ℕ => freeEntry m ij.1 ij.2)
    (YMEYM.DiskActualPeriodFamily.family (m+3) β δ)

theorem freePeriodPolynomial_eval {m : ℕ} (q : FreeParameter m) (β δ : List ℕ) :
    eval q (freePeriodPolynomial m β δ) =
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (bgTable (totalZeroTableMap m q)) β δ := by
  unfold freePeriodPolynomial
  rw [map_eval₂Hom]
  have hc : (eval q).comp (algebraMap ℚ (FreePolynomial m)) = algebraMap ℚ ℂ := by
    exact Subsingleton.elim _ _
  rw [hc]
  simp only [freeEntry_eval]
  rfl

def continuedPolynomial (m : ℕ) (β δ : List ℕ) : FreePolynomial m :=
  C (riemannZeta 2) * freePeriodPolynomial m β δ

theorem continuedPolynomial_eval {m : ℕ} (q : FreeParameter m) (β δ : List ℕ) :
    eval q (continuedPolynomial m β δ) = riemannZeta 2 *
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (bgTable (totalZeroTableMap m q)) β δ := by
  rw [continuedPolynomial,map_mul,eval_C,freePeriodPolynomial_eval]

theorem continuedPolynomial_actualKLT {m : ℕ} (hm : 0 < m) (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    eval q (continuedPolynomial m β δ) = actualKLT 2 (totalZeroTableMap m q) β δ hβ := by
  rw [continuedPolynomial_eval,actualKLT_weight_two hm q hq β δ hβ hδ]

theorem actualKLT_polynomial_unique {m : ℕ} (hm : 0 < m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) (P : FreePolynomial m)
    (hP : ∀ q ∈ regularDomain m, eval q P = actualKLT 2 (totalZeroTableMap m q) β δ hβ) :
    P = continuedPolynomial m β δ := by
  apply sub_eq_zero.mp
  apply polynomial_zero_of_nonempty_open _ (regularDomain m)
    (regularDomain_isOpen m) (regularDomain_nonempty hm)
  intro q hq
  rw [map_sub,hP q hq,continuedPolynomial_actualKLT hm q hq β δ hβ hδ,sub_self]

theorem actualKLT_polynomial_exists_unique {m : ℕ} (hm : 0 < m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    ∃! P : FreePolynomial m,
      ∀ q ∈ regularDomain m, eval q P = actualKLT 2 (totalZeroTableMap m q) β δ hβ := by
  refine ⟨continuedPolynomial m β δ,?_,?_⟩
  · intro q hq
    exact continuedPolynomial_actualKLT hm q hq β δ hβ hδ
  · intro P hP
    exact actualKLT_polynomial_unique hm β δ hβ hδ P hP

/-- Every polynomial agreeing with the genuine regular contraction has this
value at every endpoint of the slice, with no denominator premise. -/
theorem actualKLT_continued_endpoint {m : ℕ} (hm : 0 < m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) (P : FreePolynomial m)
    (hP : ∀ q ∈ regularDomain m, eval q P = actualKLT 2 (totalZeroTableMap m q) β δ hβ)
    (q0 : FreeParameter m) : eval q0 P = riemannZeta 2 *
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (bgTable (totalZeroTableMap m q0)) β δ := by
  rw [actualKLT_polynomial_unique hm β δ hβ hδ P hP,continuedPolynomial_eval]

theorem actualKLT_continued_original_endpoint {m : ℕ} (_hm : 0 < m) (β δ : List ℕ)
    (_hβ : β ∈ columns (m+3)) (_hδ : δ ∈ columns (m+3)) (s : CommonParameter m)
    (htotal : ∑ ab, s ab = 0) :
    eval (fun ab : FreePair m => s ab.val) (continuedPolynomial m β δ) = riemannZeta 2 *
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable s) β δ := by
  rw [continuedPolynomial_eval,totalZeroTableMap_exhausts s htotal]

/-- A genuine regular path has the polynomial endpoint limit. The hypotheses
require eventual regularity, not a pointwise totalized singular value. -/
theorem actualKLT_regular_path_limit {m : ℕ} (hm : 0 < m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    {A : Type*} (l : Filter A) (f : A → FreeParameter m) (q0 : FreeParameter m)
    (hf : Tendsto f l (𝓝 q0)) (hreg : ∀ᶠ a in l, f a ∈ regularDomain m) :
    Tendsto (fun a => actualKLT 2 (totalZeroTableMap m (f a)) β δ hβ) l
      (𝓝 (riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (bgTable (totalZeroTableMap m q0)) β δ)) := by
  have hp := ((polynomial_evaluation_continuous (continuedPolynomial m β δ)).tendsto q0).comp hf
  rw [continuedPolynomial_eval] at hp
  apply hp.congr'
  filter_upwards [hreg] with a ha
  exact continuedPolynomial_actualKLT hm (f a) ha β δ hβ hδ

end YMEYM.KLTPolynomialContinuation20261008
