import YMEYM.HiddenZerosRooted
import YMEYM.HiddenZerosRootedGeometry
import YMEYM.HiddenZerosTwoPionField
import YMEYM.HiddenZerosTwoRootSupport

namespace PionProjection.HiddenZeros

universe u

theorem skinnyRelease : SkinnyReleaseContract.{u} :=
  skinnyRelease_of_rooted rootedIdentity

theorem twoRoot : TwoRootContract.{u} :=
  twoRoot_of_skinnyRelease skinnyRelease

theorem twoPionArc : TwoPionArcContract.{u} :=
  twoPionArc_of_twoRoots twoRoot twoRootSupport

end PionProjection.HiddenZeros
