import YMEYM.DiskPeriodRecurrence085

/-! Agreement of the polynomial actual period with the literal BG period on
its explicit regular domain, over any characteristic-zero field. The proof
evaluates the constructive polynomial recursions and uses no evaluation map
from the universal fraction field at a potentially singular table. -/
set_option autoImplicit false
namespace YMEYM.ActualPeriodRegular138
open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskLeadingCollapse
open DiskPeriodElimination DiskPeriodRemainder DiskTwoCurrentKLT
open DiskTwoCurrentPolynomial DiskActualPeriodBoundary085 DiskPeriodRecurrence085
open DiskActualPeriodSpecialization

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

theorem boundaryKLT_eq_eval (s : ℕ → ℕ → K) (x : ℕ) (β δ : List ℕ)
    (hd : δ.Nodup) (h1 : 1 ∉ δ) (hr : Regular s (1 :: β)) :
    boundaryKLT s x β δ =
      evalHom s (DiskBoundaryRepresentative.representative x β δ) := by
  rw [boundaryKLT_eq_sum_twoCurrentKLT]
  simp only [DiskBoundaryRepresentative.representative, map_list_sum,
    List.map_map, Function.comp_def, map_mul,
    kdot_polynomial_eval, linear_representative_eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have he := (decomp2_spec (1 :: β) p hp).2.2
  have hr1 : Regular s p.1 := regular_sublist s hr (by
    rw [← he]
    exact List.sublist_append_left _ _)
  have hr2 : Regular s p.2 := regular_sublist s hr (by
    rw [← he]
    exact List.sublist_append_right _ _)
  have ha := DiskBoundaryRepresentative.cut_first_anchor hp
  have hrU : Regular s (1 :: p.1.tail) := by rw [← ha]; exact hr1
  rw [ha, twoCurrentKLT_eq_linearRec s p.1.tail p.2 δ hd h1 hrU hr2]
  rfl

theorem correctionKLT_eq_entry (s : ℕ → ℕ → K) (β δ : List ℕ)
    (hd : δ.Nodup) (h1 : 1 ∉ δ) (hβ1 : 1 ∉ β)
    (hr : Regular s (1 :: β)) :
    correctionKLT s β δ = correctionEntry s β δ := by
  induction δ using List.reverseRecOn generalizing β with
  | nil =>
      rw [DiskCorrectionRepresentative.correctionKLT_nil_col]
      simp [correctionEntry, DiskCorrectionRepresentative.representative_nil_col]
  | append_singleton D x ih =>
      have hdD : D.Nodup := hd.of_append_left
      have h1D : 1 ∉ D := fun h => h1 (List.mem_append_left _ h)
      cases β using List.reverseRecOn with
      | nil =>
          rw [DiskCorrectionRepresentative.correctionKLT_nil_row]
          simp [correctionEntry, DiskCorrectionRepresentative.representative_nil_row]
      | append_singleton U b =>
          have hU : 1 ∉ U := fun h => hβ1 (List.mem_append_left _ h)
          have hrU : Regular s (1 :: U) := regular_sublist s hr
            ((List.sublist_append_left U [b]).cons_cons 1)
          rw [correctionKLT_snoc_boundary s U D b x hd h1 hU hr,
            correction_entry_snoc]
          by_cases h : b = x
          · simp only [h, ite_true]
            rw [ih U hdD h1D hU hrU, boundaryKLT_eq_eval s x U D hdD h1D hrU]
          · simp [h]

/-- The actual 081/083 continuation equals `Z2*Smat` on its regular BG
domain. The whole amputated root may have zero mass; only `(1 :: β)` and
its sublists are required regular. -/
theorem actual_period_eq_BG_on_regular (n : ℕ) (hn : 4 ≤ n)
    (s : ℕ → ℕ → K) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n)
    (hr : Regular s (1 :: β)) :
    actualPeriod K n s β δ = P2BG n s β δ := by
  have hd := DiskActualPeriodRepresentative.column_nodup n δ hδ
  have h1 := DiskActualPeriodRepresentative.row_no_anchor n δ hδ
  have hβ1 := DiskActualPeriodRepresentative.row_no_anchor n β hβ
  rw [actual_period_correction_sub_boundary n hn s β δ hβ hδ,
    P2BG_eq_correction_sub_boundary s n hn β δ hβ hδ,
    correctionKLT_eq_entry s β δ hd h1 hβ1 hr,
    boundaryKLT_eq_eval s (n - 1) β δ hd h1 hr]
  rfl

end
end YMEYM.ActualPeriodRegular138
