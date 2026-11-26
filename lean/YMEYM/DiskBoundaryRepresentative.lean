import YMEYM.DiskTwoCurrentPolynomial
import YMEYM.DiskTwoCurrentKLT

/-! The literal cubic endpoint boundary has an explicit degree-two lift. The
only input is the proved all-word two-leading-current theorem from 079. -/
set_option autoImplicit false
namespace YMEYM.DiskBoundaryRepresentative

noncomputable section
open MvPolynomial DiskPeriodBG DiskPeriodPolynomialDegree DiskKernelUniversal
open DiskTwoCurrentKLT DiskTwoCurrentPolynomial DiskPeriodElimination

def kdotPoly (x : ℕ) (V : List ℕ) : PeriodPolynomial :=
  (V.map fun i => pairPolynomial i x).sum

theorem kdotPoly_map (x : ℕ) (V : List ℕ) :
    algebraMap PeriodPolynomial PeriodField (kdotPoly x V) =
      kdot universalTable V [x] := by
  simp [kdotPoly, kdot, map_list_sum]
  simp only [Function.comp_def, pairPolynomial_map]

theorem kdotPoly_degree (x : ℕ) (V : List ℕ) :
    (kdotPoly x V).totalDegree ≤ 1 := by
  induction V with
  | nil => simp [kdotPoly]
  | cons i V ih =>
      simp only [kdotPoly, List.map_cons, List.sum_cons] at ih ⊢
      exact (totalDegree_add _ _).trans
        (max_le (pairPolynomial_degree i x) ih)

theorem cut_first_anchor {β : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ decomp2 (1 :: β)) : p.1 = 1 :: p.1.tail := by
  obtain ⟨hne, _, he⟩ := decomp2_spec _ _ hp
  cases h : p.1 with
  | nil => exact (hne h).elim
  | cons a U =>
      have ha : a = 1 := by
        have he' : a :: (U ++ p.2) = 1 :: β := by simpa [h] using he
        exact (List.cons.inj he').1
      simp [ha]

/-- The actual first-word cuts of 051, with the explicit 079 linear polynomial
for the two-current factor and the literal pair-sum external momentum. -/
def representative (x : ℕ) (β δ : List ℕ) : PeriodPolynomial :=
  ((decomp2 (1 :: β)).map fun p =>
    kdotPoly x p.2 *
      DiskTwoCurrentPolynomial.representative p.1.tail p.2 δ).sum

theorem representative_map (x : ℕ) (β δ : List ℕ)
    (hd : δ.Nodup) (h1 : 1 ∉ δ) :
    boundaryKLT universalTable x β δ =
      algebraMap PeriodPolynomial PeriodField (representative x β δ) := by
  rw [boundaryKLT_eq_sum_twoCurrentKLT]
  simp only [representative, map_list_sum, List.map_map, Function.comp_def, map_mul]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [← kdotPoly_map, cut_first_anchor hp,
    DiskTwoCurrentPolynomial.twoCurrentKLT_eq_representative
      p.1.tail p.2 δ hd h1]
  simp only [List.tail_cons]

theorem representative_degree (x : ℕ) (β δ : List ℕ) :
    (representative x β δ).totalDegree ≤ 2 := by
  unfold representative
  have h (L : List (List ℕ × List ℕ)) :
      ((L.map fun p => kdotPoly x p.2 *
        DiskTwoCurrentPolynomial.representative p.1.tail p.2 δ).sum).totalDegree ≤ 2 := by
    induction L with
    | nil => simp
    | cons p L ih =>
        simp only [List.map_cons, List.sum_cons]
        apply (totalDegree_add _ _).trans
        apply max_le
        · apply (totalDegree_mul _ _).trans
          have hp := kdotPoly_degree x p.2
          have hq := DiskTwoCurrentPolynomial.representative_degree p.1.tail p.2 δ
          omega
        · exact ih
  exact h _

end
end YMEYM.DiskBoundaryRepresentative
