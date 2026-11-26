import YMEYM.DiskCorrectionRepresentative

/-! An explicit quadratic polynomial representative for the actual all-n
second-order BG period on every legal basis row and column. Equality is in
the universal fraction field before any singular physical specialization. -/
set_option autoImplicit false
namespace YMEYM.DiskActualPeriodRepresentative

noncomputable section
open MvPolynomial DiskPeriodBG DiskKernelRows DiskPeriodPolynomialDegree
open DiskPeriodElimination DiskKernelUniversal
open DiskCorrectionRepresentative DiskBoundaryRepresentative

/-- The actual all-n representative is the corrected-current polynomial
minus the cubic endpoint-boundary polynomial, in the orientation of 029. -/
def representative (n : ℕ) (β δ : List ℕ) : PeriodPolynomial :=
  DiskCorrectionRepresentative.representative β δ -
    DiskBoundaryRepresentative.representative (n - 1) β δ

theorem representative_degree (n : ℕ) (β δ : List ℕ) :
    (representative n β δ).totalDegree ≤ 2 := by
  exact (totalDegree_sub _ _).trans
    (max_le (DiskCorrectionRepresentative.representative_degree β δ)
      (DiskBoundaryRepresentative.representative_degree (n - 1) β δ))

theorem row_no_anchor (n : ℕ) (β : List ℕ) (hβ : β ∈ columns n) : 1 ∉ β := by
  intro h
  have hp := List.mem_permutations'.mp hβ
  have hm := hp.mem_iff.mp h
  have hrange := List.mem_range'_1.mp hm
  omega

theorem column_nodup (n : ℕ) (δ : List ℕ) (hδ : δ ∈ columns n) : δ.Nodup :=
  (List.mem_permutations'.mp hδ).nodup_iff.mpr List.nodup_range'

/-- The free-field equality uses only actual BG recursion, the actual KLT
kernel, and the proved 079 two-current cancellation. -/
theorem P2BG_eq_representative (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    P2BG n universalTable β δ =
      algebraMap PeriodPolynomial PeriodField (representative n β δ) := by
  have hd : δ.Nodup := column_nodup n δ hδ
  have hδ1 : 1 ∉ δ := row_no_anchor n δ hδ
  have hβ1 : 1 ∉ β := row_no_anchor n β hβ
  rw [P2BG_eq_correction_sub_boundary universalTable n hn β δ hβ hδ,
    DiskCorrectionRepresentative.representative_map β δ hd hδ1 hβ1,
    DiskBoundaryRepresentative.representative_map (n - 1) β δ hd hδ1]
  simp [representative, map_sub]

theorem representative_represents (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    Represents (representative n β δ) n β δ := by
  exact (P2BG_eq_representative n hn β δ hβ hδ).symm

/-- The requested all-n regular polynomial representative, with an explicit
construction and degree bound. No polynomiality premise appears here. -/
theorem exists_quadratic_representative (n : ℕ) (hn : 4 ≤ n)
    (β δ : List ℕ) (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    ∃ p : PeriodPolynomial, p.totalDegree ≤ 2 ∧ Represents p n β δ :=
  ⟨representative n β δ, representative_degree n β δ,
    representative_represents n hn β δ hβ hδ⟩

end
end YMEYM.DiskActualPeriodRepresentative
