import YMEYM.Round8Batch3
import YMEYM.Round8DRSeeds
import YMEYM.Round8PlanarExpansion

/-! Exact frozen interfaces for the doubled-frame seeds and Cayley tree expansion. -/
set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM

theorem OddZero.projectedOddContract : OddZero.ProjectedOddContract := by
  intro K _ _ σ _ _ G k i j W h
  exact projected_odd G k i j W h

theorem Residues.anchorCurrentContract : Residues.AnchorCurrentContract := by
  intro K _ _ σ _ _ G k i j I hI hi hj
  exact single_anchor_current G k i j I hI hi hj

theorem Residues.fourPointContract : Residues.FourPointContract := by
  intro K _ _ σ _ _ G k a b c d hab hac had hbc hbd hcd
  exact projected_four G k a b c d hab hac had hbc hbd hcd

theorem PlanarTrees.treeExpansionContract : PlanarTrees.TreeExpansionContract := by
  intro K _ V _ _ B k w
  refine ⟨PlanarTrees.curr_eq_treeSum B k w, ?_⟩
  rw [CayleyTrees.amplitude, ← List.map_dropLast]
  exact PlanarTrees.numer_eq_rootSum B k w.dropLast

end
end PionProjection
