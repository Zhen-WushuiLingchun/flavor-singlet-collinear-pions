import YMEYM.DiskKernelInverse
import YMEYM.DiskPeriodPolynomialDegree

/-! The actual leading BG/KLT identity on the free Mandelstam function field.
No conservation or on-shell specialization is made in this module. -/
set_option autoImplicit false
namespace YMEYM.DiskKernelUniversal
noncomputable section
open MvPolynomial DiskPeriodBG DiskPeriodPolynomialDegree DiskKernelRows

/-- The polynomial selected by the literal sorted-pair convention. -/
def pairPolynomial (i j : ℕ) : PeriodPolynomial :=
  if i ≤ j then X (i,j) else X (j,i)

/-- A division-free lift of the literal region invariant. -/
def regionPolynomial : List ℕ → PeriodPolynomial
  | [] => 0
  | a :: A => (A.map (pairPolynomial a)).sum + regionPolynomial A

/-- Number of pairs of positions, including repeated labels if present. -/
def positionPairs : List ℕ → ℕ
  | [] => 0
  | _ :: A => A.length + positionPairs A

theorem positionPairs_eq_choose (A : List ℕ) :
    positionPairs A = A.length.choose 2 := by
  induction A with
  | nil => simp [positionPairs]
  | cons a A ih => simp [positionPairs, List.length_cons, Nat.choose_succ_succ, ih]

theorem pairPolynomial_map (i j : ℕ) :
    algebraMap PeriodPolynomial PeriodField (pairPolynomial i j) =
      sp universalTable i j := by
  simp only [pairPolynomial, sp, universalTable]
  split <;> rfl

theorem regionPolynomial_map (A : List ℕ) :
    algebraMap PeriodPolynomial PeriodField (regionPolynomial A) =
      sA universalTable A := by
  induction A with
  | nil => simp [regionPolynomial, sA]
  | cons a A ih =>
    simp only [regionPolynomial, sA, map_add, map_list_sum, List.map_map,
      Function.comp_def, pairPolynomial_map, ih]

theorem pairPolynomial_eval_one (i j : ℕ) :
    MvPolynomial.eval (fun _ => (1:ℚ)) (pairPolynomial i j) = 1 := by
  simp only [pairPolynomial]
  split <;> simp

theorem regionPolynomial_eval_one (A : List ℕ) :
    MvPolynomial.eval (fun _ => (1:ℚ)) (regionPolynomial A) =
      (positionPairs A : ℚ) := by
  induction A with
  | nil => simp [regionPolynomial, positionPairs]
  | cons a A ih =>
    simp [regionPolynomial, positionPairs, map_list_sum, List.map_map,
      Function.comp_def, pairPolynomial_eval_one, ih]

theorem positionPairs_positive (A : List ℕ) (hA : 2 ≤ A.length) :
    0 < positionPairs A := by
  cases A with
  | nil => simp at hA
  | cons a A =>
    cases A with
    | nil => simp at hA
    | cons b B => simp only [positionPairs, List.length_cons]; omega

theorem regionPolynomial_ne_zero (A : List ℕ) (hA : 2 ≤ A.length) :
    regionPolynomial A ≠ 0 := by
  intro h
  have he := regionPolynomial_eval_one A
  rw [h, map_zero] at he
  have hp : (0:ℚ) < (positionPairs A : ℚ) := by
    exact_mod_cast positionPairs_positive A hA
  linarith

/-- Every nontrivial region is nonzero in the free function field. -/
theorem sA_universal_ne_zero (A : List ℕ) (hA : 2 ≤ A.length) :
    sA universalTable A ≠ 0 := by
  rw [← regionPolynomial_map]
  intro h
  apply regionPolynomial_ne_zero A hA
  apply IsFractionRing.injective PeriodPolynomial PeriodField
  simpa using h

/-- The regularity domain is supplied, rather than imposed as a premise. -/
theorem universal_regular (A : List ℕ) :
    DiskLeadingInsertion.Regular universalTable A := by
  intro U _ hU
  exact sA_universal_ne_zero U hU

/-- Actual `ZS`, in the unchanged 043 function field, at every legal multiplicity. -/
theorem ZS_identity (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    ZS n universalTable β δ = if β = δ then 1 else 0 :=
  DiskKernelInverse.ZS_identity universalTable n hn β δ hβ hδ
    (universal_regular (1 :: β))

end
end YMEYM.DiskKernelUniversal
