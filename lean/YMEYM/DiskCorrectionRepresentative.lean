import YMEYM.DiskBoundaryRepresentative
import YMEYM.DiskPeriodRemainder

/-! Constructive polynomial recursion for the actual corrected BG current
contracted with the positive KLT kernel. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionRepresentative

noncomputable section
open MvPolynomial DiskPeriodBG DiskPeriodPolynomialDegree DiskKernelUniversal
open DiskPeriodElimination DiskPeriodRemainder DiskBoundaryRepresentative
open DiskLeadingCollapse

/-- The last-column recurrence is structurally recursive on the reverse
column word. Every correction is the explicit 081 boundary polynomial. -/
def aux : List ℕ → List ℕ → PeriodPolynomial
  | _, [] => 0
  | β, x :: D =>
      match β.reverse with
      | [] => 0
      | b :: R =>
          if b = x then aux R.reverse D - representative x R.reverse D.reverse else 0

def representative (β δ : List ℕ) : PeriodPolynomial := aux β δ.reverse

theorem representative_nil_col (β : List ℕ) : representative β [] = 0 := by
  simp [representative, aux]

theorem representative_nil_row (δ : List ℕ) : representative [] δ = 0 := by
  cases δ using List.reverseRecOn with
  | nil => simp [representative, aux]
  | append_singleton D x => simp [representative, aux]

theorem representative_snoc (U D : List ℕ) (b x : ℕ) :
    representative (U ++ [b]) (D ++ [x]) =
      if b = x then representative U D -
        DiskBoundaryRepresentative.representative x U D else 0 := by
  simp [representative, aux, List.reverse_append]

variable {K : Type*} [Field K]

theorem correctionKLT_nil_col (s : ℕ → ℕ → K) (β : List ℕ) :
    correctionKLT s β [] = 0 := by
  by_cases h : β = []
  · subst β; simp [correctionKLT, phi_single, Srec, SrecAux, List.permutations']
  · have hl : (1 :: β).length ≠ ([1] : List ℕ).length := by
      simpa using h
    simp [correctionKLT, List.permutations', phi_zero_length s (1 :: β) [1] hl]

theorem correctionKLT_nil_row (s : ℕ → ℕ → K) (δ : List ℕ) :
    correctionKLT s [] δ = 0 := by
  unfold correctionKLT
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hz
  by_cases h : γ = []
  · subst γ; simp [phi_single]
  · have hl : ([1] : List ℕ).length ≠ (1 :: γ).length := by
      simpa [eq_comm] using h
    rw [phi_zero_length s [1] (1 :: γ) hl]
    simp

theorem representative_degree (β δ : List ℕ) :
    (representative β δ).totalDegree ≤ 2 := by
  induction δ using List.reverseRecOn generalizing β with
  | nil => simp [representative_nil_col]
  | append_singleton D x ih =>
      cases β using List.reverseRecOn with
      | nil => simp [representative_nil_row]
      | append_singleton U b =>
          rw [representative_snoc]
          by_cases h : b = x
          · simp only [h, ite_true]
            exact (totalDegree_sub _ _).trans
              (max_le (ih U) (DiskBoundaryRepresentative.representative_degree x U D))
          · simp [h]

/-- The actual corrected-current contraction agrees with the division-free
representative on every anchored, distinct-letter off-shell row. -/
theorem representative_map (β δ : List ℕ)
    (hd : δ.Nodup) (h1 : 1 ∉ δ) (hβ1 : 1 ∉ β) :
    correctionKLT universalTable β δ =
      algebraMap PeriodPolynomial PeriodField (representative β δ) := by
  induction δ using List.reverseRecOn generalizing β with
  | nil =>
      rw [correctionKLT_nil_col, representative_nil_col, map_zero]
  | append_singleton D x ih =>
      have hdD : D.Nodup := hd.of_append_left
      have h1D : 1 ∉ D := by
        intro h
        exact h1 (List.mem_append_left _ h)
      cases β using List.reverseRecOn with
      | nil =>
          rw [correctionKLT_nil_row, representative_nil_row, map_zero]
      | append_singleton U b =>
          have hU : 1 ∉ U := by
            intro h
            exact hβ1 (List.mem_append_left _ h)
          rw [correctionKLT_snoc_boundary universalTable U D b x hd h1 hU
            (universal_regular (1 :: (U ++ [b]))), representative_snoc]
          by_cases h : b = x
          · simp only [h, ite_true, map_sub]
            rw [ih U hdD h1D hU,
              DiskBoundaryRepresentative.representative_map x U D hdD h1D]
          · simp [h]

end
end YMEYM.DiskCorrectionRepresentative
