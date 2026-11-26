import YMEYM.DoubleSoftG1Word
import YMEYM.DoubleSoftExtrapolation
import YMEYM.DoubleSoftG1Algebra

/-! Affine first coefficients along a split line with the hard path held fixed. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTwoJet ChiralSoftRegular
open CayleyCollinearDomain CayleyCollinearInterpolation

variable {K ι : Type*} [Field K]

private def affineSlopes (K : Type*) [Field K] : Submodule K (K → K) where
  carrier := {f | ∃ a m : K, ∀ t : K, f t = a + t * m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, b, hf⟩ ⟨c, d, hg⟩
    refine ⟨a + c, b + d, fun t => ?_⟩
    change f t + g t = a + c + t * (b + d)
    rw [hf, hg]
    ring
  smul_mem' := by
    rintro c f ⟨a, m, hf⟩
    refine ⟨c * a, c * m, fun t => ?_⟩
    change c * f t = c * a + t * (c * m)
    rw [hf]
    ring

private def fixedLeaf (h : ι → PowerSeries K) : Leaf (affineSlopes K) ι where
  series := fun _ => h
  reference := h
  jet := by
    intro i
    let a := PowerSeries.coeff 1 (h i)
    exact ⟨⟨fun _ => a, ⟨a, 0, by simp⟩⟩, fun _ => jet_series (h i)⟩

/-- Only the soft direction varies. The existing positional domain supplies all unit channels
used in the regular remainder and the shifted numerator. -/
theorem psi_splitLine_regular [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K) (p P : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (D : PositionalDomain G P l M r) :
    ∃ C : K, RegularJet (fun t => psi G l M r (parent (splitLine P p t))) C := by
  let softAlong (t : K) := parent (splitLine P p t)
  let ms := M.map fixedLeaf
  have hSoft (i : ι) : FamilyJet (affineSlopes K) (fun t => inclusion (softAlong t i)) 0 := by
    let a := ((2 : K)⁻¹ • P) i
    let m := (p - (2 : K)⁻¹ • P) i
    refine ⟨⟨fun t => a + t * m, ⟨a, m, fun _ => rfl⟩⟩, fun t => ?_⟩
    have h := jet_series (softAlong t i)
    change Jet (inclusion (softAlong t i)) (atZero (softAlong t) i) (first (softAlong t) i) at h
    simpa [softAlong, splitLine, a, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hDomain : PositionalDomain G P (fixedLeaf l).reference (ms.map Leaf.reference)
      (fixedLeaf r).reference := by
    simpa [ms, fixedLeaf, List.map_map, Function.comp_def] using D
  obtain ⟨C, d, hd⟩ := psiFamilyJet G P (fixedLeaf l) ms (fixedLeaf r) softAlong hSoft hDomain
  have hAffine : ∃ a m : K, ∀ t, d.val t = a + t * m := d.property
  obtain ⟨a, m, hLine⟩ := hAffine
  refine ⟨C, a, m, fun t => ?_⟩
  simpa [softAlong, ms, fixedLeaf, List.map_map, Function.comp_def, hLine t] using hd t

end
end PionProjection.DoubleSoft.G1
