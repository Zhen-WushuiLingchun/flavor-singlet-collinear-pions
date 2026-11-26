import YMEYM.DiskActualPeriodRepresentative
import YMEYM.DiskShiftDegree

/-! Put the actual all-n representative into the 031 polynomial-family type,
retaining its frozen six-input extension on all words. -/
set_option autoImplicit false
namespace YMEYM.DiskActualPeriodFamily

noncomputable section
open DiskPeriodBG DiskKernelRows DiskPeriodPolynomialDegree
open DiskActualPeriodRepresentative DiskShiftFamily DiskShiftDegree

theorem colSix_mem_columns (i : Fin 6) : colSix i ∈ columns 6 := by
  fin_cases i <;> decide

theorem colSix_idxSix_of_mem (β : List ℕ) (hβ : β ∈ columns 6) :
    colSix (idxSix β) = β := by
  simp only [columns_six, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with h | h | h | h | h | h <;> subst β <;> decide

/-- The new all-n polynomial and the uniquely pinned 030 six-input
representative agree, as polynomials, on each of the 36 basis entries. -/
theorem representative_six_pin (i j : Fin 6) :
    DiskActualPeriodRepresentative.representative 6 (colSix i) (colSix j) =
      DiskPeriodRegular.regularRepresentative i j := by
  apply IsFractionRing.injective PeriodPolynomial PeriodField
  calc
    algebraMap PeriodPolynomial PeriodField
        (DiskActualPeriodRepresentative.representative 6 (colSix i) (colSix j)) =
        P2BG 6 universalTable (colSix i) (colSix j) :=
      (P2BG_eq_representative 6 (by omega) (colSix i) (colSix j)
        (colSix_mem_columns i) (colSix_mem_columns j)).symm
    _ = algebraMap PeriodPolynomial PeriodField
        (DiskPeriodRegular.regularRepresentative i j) := by
      exact (DiskPeriodRegular.regularRepresentative_spec i j).symm

/-- The special n=6 branch implements 031's all-word `Extends6` interface;
at other multiplicities use the constructed actual representative. -/
def family : PeriodFamily := fun n β δ =>
  if n = 6 then
    DiskPeriodRegular.regularRepresentative (idxSix β) (idxSix δ)
  else DiskActualPeriodRepresentative.representative n β δ

theorem family_extends6 : Extends6 family := by
  intro β δ
  simp [family]

theorem family_degree : PeriodDegree family 2 := by
  intro n β δ
  by_cases h : n = 6
  · simp only [family, h, if_pos]
    exact regularRepresentative_totalDegree_le _ _
  · simp only [family, if_neg h]
    exact DiskActualPeriodRepresentative.representative_degree n β δ

/-- On every legal basis pair, including n=6, the pinned family represents
the literal actual BG period in the universal fraction field. -/
theorem family_represents (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    Represents (family n β δ) n β δ := by
  by_cases h : n = 6
  · subst n
    have eβ := colSix_idxSix_of_mem β hβ
    have eδ := colSix_idxSix_of_mem δ hδ
    change Represents
      (DiskPeriodRegular.regularRepresentative (idxSix β) (idxSix δ))
      6 β δ
    rw [← eβ, ← eδ]
    simp only [idxSix_colSix]
    rw [← representative_six_pin (idxSix β) (idxSix δ)]
    exact representative_represents 6 (by omega) _ _
      (colSix_mem_columns _) (colSix_mem_columns _)
  · simp only [family, if_neg h]
    exact representative_represents n hn β δ hβ hδ

end
end YMEYM.DiskActualPeriodFamily
