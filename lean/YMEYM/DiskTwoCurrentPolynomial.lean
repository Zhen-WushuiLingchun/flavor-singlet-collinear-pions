import YMEYM.DiskTwoCurrentLinear
import YMEYM.DiskKernelUniversal
import YMEYM.DiskTwoCurrentKLT

/-! The actual 076 contraction has an explicit degree-one polynomial lift.
No claimed polynomiality is placed in a hypothesis. -/
set_option autoImplicit false
namespace YMEYM.DiskTwoCurrentPolynomial

noncomputable section
open MvPolynomial DiskPeriodBG DiskPeriodPolynomialDegree DiskKernelUniversal
open DiskTwoCurrentRecursion DiskTwoCurrentLinear DiskTwoCurrentKLT
open DiskEndpointOperator DiskWordConvolution DiskShufflePrimitive
open CayleyRowIdentity CayleyShuffleSplits

/-- Explicit polynomial; the only arithmetic operations in `linearRec` are
addition, subtraction and multiplication by endpoint indicators. -/
def representative (U V D : List ℕ) : PeriodPolynomial :=
  linearRec pairPolynomial U V D

theorem representative_map (U V D : List ℕ) :
    algebraMap PeriodPolynomial PeriodField (representative U V D) =
      linearRec (sp universalTable) U V D := by
  simp only [representative, linearRec_map, pairPolynomial_map]

theorem pairPolynomial_degree (i j : ℕ) : (pairPolynomial i j).totalDegree ≤ 1 := by
  simp only [pairPolynomial]
  split <;> simp

theorem sum_pairs_degree (x : ℕ) (U : List ℕ) :
    ((U.map (pairPolynomial x)).sum).totalDegree ≤ 1 := by
  induction U with
  | nil => simp
  | cons u U ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (pairPolynomial_degree x u) ih)

theorem right_endpoint_degree (f : List ℕ → PeriodPolynomial) (x : ℕ)
    (U : List ℕ) (hf : ∀ W, (f W).totalDegree ≤ 1) :
    (convolution f (letter x) U).totalDegree ≤ 1 := by
  cases U using List.reverseRecOn with
  | nil => simp [convolution_nil, letter]
  | append_singleton U b =>
    rw [convolution_letter_right]
    by_cases h : b = x <;> simp [h, hf]

theorem endpoint_degree (f : List ℕ → PeriodPolynomial) (x : ℕ)
    (V : List ℕ) (hf : ∀ W, (f W).totalDegree ≤ 1) :
    (endpoint x f V).totalDegree ≤ 1 := by
  cases V using List.reverseRecOn with
  | nil => simp [endpoint_nil]
  | append_singleton V b =>
    cases V with
    | nil => simp [endpoint_single]
    | cons a M =>
      rw [List.cons_append, endpoint_edges]
      have hL : (if b = x then f (a :: M) else 0).totalDegree ≤ 1 := by
        split <;> simp [hf]
      have hR : (if a = x then f (M ++ [b]) else 0).totalDegree ≤ 1 := by
        split <;> simp [hf]
      exact (totalDegree_sub _ _).trans (max_le hL hR)

theorem linearAux_degree (D U V : List ℕ) :
    (linearAux pairPolynomial D U V).totalDegree ≤ 1 := by
  induction D generalizing U V with
  | nil => simp [linearAux]
  | cons x D ih =>
    rw [linearAux]
    have hsource : (((1 :: U).map (pairPolynomial x)).sum *
        letter x V * (if U = D.reverse then 1 else 0)).totalDegree ≤ 1 := by
      by_cases hV : V = [x] <;> by_cases hU : U = D.reverse <;>
        simp only [letter, hV, hU, ite_true, ite_false, mul_zero, mul_one]
      · exact sum_pairs_degree x (1 :: D.reverse)
      all_goals simp
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le
        (right_endpoint_degree _ x U (fun W => ih W V))
        (endpoint_degree _ x V (fun W => ih U W)))) hsource)

theorem representative_degree (U V D : List ℕ) :
    (representative U V D).totalDegree ≤ 1 := linearAux_degree D.reverse U V

variable {K : Type*} [Field K]

/-- Definitional bridge to the frozen 076 all-deconcatenation object. -/
theorem pairKLT_eq_twoCurrentKLT (s : ℕ → ℕ → K) (E V D : List ℕ) :
    pairKLT s E V D = twoCurrentKLT s E V D := by
  unfold pairKLT twoCurrentKLT
  congr 1
  apply List.map_congr_left
  intro C _
  rw [pairCurrent_decomp, ← List.sum_map_mul_right]

/-- Exact equality on the actual currents' regular off-shell domain. -/
theorem twoCurrentKLT_eq_linearRec (s : ℕ → ℕ → K) (U V D : List ℕ)
    (hd : D.Nodup) (h1 : 1 ∉ D)
    (hU : DiskLeadingInsertion.Regular s (1 :: U))
    (hV : DiskLeadingInsertion.Regular s V) :
    twoCurrentKLT s (1 :: U) V D = linearRec (sp s) U V D := by
  rw [← pairKLT_eq_twoCurrentKLT]
  exact pairKLT_eq_linearRec s U V D hd h1 hU hV

/-- The literal actual contraction in the universal function field. The
universal regularity obligations are discharged by component 050. -/
theorem twoCurrentKLT_eq_representative (U V D : List ℕ)
    (hd : D.Nodup) (h1 : 1 ∉ D) :
    twoCurrentKLT universalTable (1 :: U) V D =
      algebraMap PeriodPolynomial PeriodField (representative U V D) := by
  rw [twoCurrentKLT_eq_linearRec universalTable U V D hd h1
    (universal_regular (1 :: U)) (universal_regular V), representative_map]

end
end YMEYM.DiskTwoCurrentPolynomial

namespace YMEYM.DiskTwoCurrentKLT
open DiskPeriodPolynomialDegree DiskTwoCurrentPolynomial

/-- Solves the 076 all-length lift target. The conclusion holds even without
the extra nonempty/support premises proposed in the helper packet. -/
theorem twoCurrentKLT_linear_lift (U V D : List ℕ)
    (hd : D.Nodup) (h1 : 1 ∉ D) :
    ∃ p : PeriodPolynomial, p.totalDegree ≤ 1 ∧
      twoCurrentKLT universalTable (1 :: U) V D =
        algebraMap PeriodPolynomial PeriodField p :=
  ⟨representative U V D, representative_degree U V D,
    twoCurrentKLT_eq_representative U V D hd h1⟩

end YMEYM.DiskTwoCurrentKLT
