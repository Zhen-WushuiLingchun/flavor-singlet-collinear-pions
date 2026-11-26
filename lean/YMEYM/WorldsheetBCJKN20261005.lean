import YMEYM.WorldsheetBCJPT20261005
import YMEYM.WorldsheetKNCollision20261005
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The complete literal labelled pair product, including its actual spatial
derivative. Hard marks and KN data are fixed while the PT word is permuted. -/

namespace YMEYM.WorldsheetBCJKN20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter Set Complex
open scoped Topology BigOperators
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetKNCollision20261005

def distanceLog (z y : ℝ) : ℂ := (Real.log |y-z| : ℂ)

theorem distanceLog_hasDerivAt (z y : ℝ) (hy : y-z ≠ 0) :
    HasDerivAt (distanceLog z) ((y:ℂ)-(z:ℂ))⁻¹ y := by
  change HasDerivAt (fun u : ℝ => (Real.log |u-z| : ℂ)) _ y
  simpa [Real.log_abs] using!
    (((hasDerivAt_id y).sub_const z).log hy).ofReal_comp

section Finite
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def softKN (z : ι → ℝ) (w : ι → ℂ) (a : ℂ) (y : ℝ) : ℂ :=
  ∏ i, distancePower (y-z i) (a*w i)

def actualKN (z : ι → ℝ) (q : ι → ι → ℂ) (w : ι → ℂ) (a : ℂ) (y : ℝ) : ℂ :=
  softKN z w a y * externalKN z q a

def rowLog (z : ι → ℝ) (w : ι → ℂ) (y : ℝ) : ℂ := ∑ i, w i*distanceLog (z i) y
def rowReciprocal (z : ι → ℝ) (w : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ i, w i/((y:ℂ)-(z i:ℂ))

def sourcePair (q : ι → ι → ℂ) (w : ι → ℂ) :
    (Fin 1 ⊕ ι) → (Fin 1 ⊕ ι) → ℂ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl _, Sum.inr j => w j
  | Sum.inr i, Sum.inl _ => w i
  | Sum.inr i, Sum.inr j => q i j

/-- Binding to the existing complete literal pair product, not a desired RHS. -/
theorem actualKN_eq_literalLabelKN (z : ι → ℝ) (q : ι → ι → ℂ) (w : ι → ℂ)
    (a : ℂ) (y : ℝ) :
    actualKN z q w a y = literalLabelKN 1 (fun _ : Fin 1 => y) z (sourcePair q w) a := by
  have hI : upperPairs (Fin 1) = ∅ := by
    ext p
    have hlt : ¬p.1 < p.2 := by
      have hbd := p.2.isLt
      simp only [Fin.lt_def]
      omega
    simp [upperPairs,hlt]
  rw [literalLabelKN_eq_grouped]
  simp [actualKN,softKN,groupedKN,crossingKN,sourcePair,hI]

omit [LinearOrder ι] in
theorem softKN_eq_exp (z : ι → ℝ) (w : ι → ℂ) (a : ℂ) (y : ℝ)
    (hy : ∀ i, y-z i ≠ 0) : softKN z w a y = exp (a*rowLog z w y) := by
  unfold softKN
  simp_rw [distancePower_eq_exp _ _ (hy _)]
  rw [← exp_sum]
  congr 1
  unfold rowLog distanceLog
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [LinearOrder ι] in
theorem rowLog_hasDerivAt (z : ι → ℝ) (w : ι → ℂ) (y : ℝ)
    (hy : ∀ i, y-z i ≠ 0) : HasDerivAt (rowLog z w) (rowReciprocal z w y) y := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (distanceLog_hasDerivAt (z i) y (hy i)).const_mul (w i))
  change HasDerivAt (fun u : ℝ => ∑ i, w i*distanceLog (z i) u) _ y
  simpa only [rowReciprocal,div_eq_mul_inv] using! hd

omit [LinearOrder ι] in
theorem softKN_hasDerivAt (z : ι → ℝ) (w : ι → ℂ) (a : ℂ) (y : ℝ)
    (hy : ∀ i, y-z i ≠ 0) :
    HasDerivAt (softKN z w a) (a*rowReciprocal z w y*softKN z w a y) y := by
  have hn : ∀ᶠ u in 𝓝 y, ∀ i, u-z i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have ho : IsOpen {u : ℝ | u-z i ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    exact ho.mem_nhds (hy i)
  have hd := ((rowLog_hasDerivAt z w y hy).const_mul a).cexp
  rw [← softKN_eq_exp z w a y hy] at hd
  simpa only [mul_comm] using!
    hd.congr_of_eventuallyEq (hn.mono (fun u hu => softKN_eq_exp z w a u hu))

theorem actualKN_hasDerivAt (z : ι → ℝ) (q : ι → ι → ℂ) (w : ι → ℂ)
    (a : ℂ) (y : ℝ) (hy : ∀ i, y-z i ≠ 0) :
    HasDerivAt (actualKN z q w a) (a*actualKN z q w a y*rowReciprocal z w y) y := by
  change HasDerivAt (fun u => softKN z w a u*externalKN z q a) _ y
  simpa only [actualKN,mul_assoc,mul_comm,mul_left_comm] using!
    (softKN_hasDerivAt z w a y hy).mul_const (externalKN z q a)

end Finite

theorem hardWord_sum_eq_fin_sum {m : ℕ} (first last : Fin m) (M : List (Fin m))
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (g : Fin m → ℂ) : ((hardWord first M last).map g).sum = ∑ i, g i := by
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using (hperm.map g).sum_eq

theorem integrandBCJ_differential {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (y : ℝ) (first last : Fin m) (M : List (Fin m))
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) (hrow : (∑ i, w i) = 0) :
    a*actualKN z q w a y*
      insertionSum (fun i => (z i:ℂ)) w (y:ℂ) first M last =
      -literalPT ((hardWord first M last).map (fun i => (z i:ℂ)))*
        deriv (actualKN z q w a) y := by
  have hw : ((hardWord first M last).map w).sum = 0 := by
    rw [hardWord_sum_eq_fin_sum first last M hperm w]
    exact hrow
  have hx : ∀ i ∈ hardWord first M last, (y:ℂ)-(z i:ℂ) ≠ 0 := by
    intro i _
    simpa only [← ofReal_sub] using ofReal_ne_zero.mpr (hy i)
  rw [insertionSum_eq_negative_logDerivative _ _ _ _ _ _ hbase hx hw,
    (actualKN_hasDerivAt z q w a y hy).deriv,
    hardWord_sum_eq_fin_sum first last M hperm]
  unfold rowReciprocal
  ring

end
end YMEYM.WorldsheetBCJKN20261005
