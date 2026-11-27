import YMEYM.Round8SoftFaceRegular
import YMEYM.Round8SoftFaceDensity
import YMEYM.Round8CopySoft

/-! The exact frozen single-soft-face interface. -/
set_option autoImplicit false

namespace PionProjection.Contact

theorem softFace : SoftFaceContract := by
  intro n i j ℓ A hn he hi hin hj hjn hij hℓ hℓn hℓi hℓj hDiff
  apply dense_soft_table hn hℓ hℓn A
  intro s hs hd hr hsoft hhard
  exact softFace_regular copySoft A (by omega) he hi hin hj hjn hij hℓ hℓn hℓi hℓj hDiff s hs hd hr hsoft hhard

#check (softFace : SoftFaceContract)
#print axioms softFace

end PionProjection.Contact
