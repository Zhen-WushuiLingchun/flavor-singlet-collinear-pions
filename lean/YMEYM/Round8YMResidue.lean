import YMEYM.Round8YMResidueLocal
import YMEYM.Round8ChannelPolynomials

/-! Exact frozen YM residue interface. -/
set_option autoImplicit false

namespace PionProjection.Residues

theorem ymResidueContract : YMResidueContract := by
  intro K _ _ σ _ _ G k n i j pre I post hc hi hj
  apply ymResidue_of_channel_ne_zero G k n i j pre I post hc hi hj
  have hP := hc.1
  have hI := (List.nodup_append'.mp (List.nodup_append'.mp (word_nodup hP)).1).2.1
  exact channel_ne_zero n I hI (fun r hr => word_range hP r (by simp [hr])) hc.2.2.1 hc.2.2.2.1

end PionProjection.Residues
