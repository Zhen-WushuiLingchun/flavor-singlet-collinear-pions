import YMEYM.HiddenZerosEightRect3
import YMEYM.HiddenZerosEightRect4
import YMEYM.HiddenZerosEightRotation

namespace PionProjection.HiddenZeros

theorem wideEight.{u} : WideEightContract.{u} := by
  intro K _ _ s c a shape tab regular rect
  obtain ⟨val,tab',reg'⟩ := Eight.shiftData s (Fin.ofNat 8 c) tab regular
  rw [val]
  have rect' := Eight.shiftRectangle s c a shape rect
  obtain rfl|rfl := shape
  · exact Eight.rect3 _ tab' reg' rect'
  · exact Eight.rect4 _ tab' reg' rect'

end PionProjection.HiddenZeros
