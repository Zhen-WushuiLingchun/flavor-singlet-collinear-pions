import YMEYM.WorldsheetPeanoIdentities20261005

/-! Multiplication of the literal nested positive-alpha Peano limits.
The first-order cross term is retained in the second coefficient. -/
noncomputable section
namespace YMEYM.PeanoProductCoefficients20261008
set_option autoImplicit false
open Filter Set
open scoped Topology
open YMEYM.WorldsheetPeanoIdentities20261005

theorem coefficients_mul (f g : ℝ → ℂ) (f0 f1 f2 g0 g1 g2 : ℂ)
    (hf : HasRightCoefficients2 f f0 f1 f2) (hg : HasRightCoefficients2 g g0 g1 g2) :
    HasRightCoefficients2 (fun a => f a * g a)
      (f0 * g0) (f0 * g1 + f1 * g0) (f0 * g2 + f1 * g1 + f2 * g0) := by
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · exact ((hg.2.1.const_mul f0).add (hf.2.1.mul hg.1)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have haz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
      field_simp
      ring)
  · exact (((hg.2.2.const_mul f0).add (hf.2.1.mul hg.2.1)).add
      (hf.2.2.mul_const g0)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have haz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
      field_simp
      ring)

end YMEYM.PeanoProductCoefficients20261008
