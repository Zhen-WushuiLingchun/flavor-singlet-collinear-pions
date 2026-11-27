import YMEYM.Round8AssemblyCore
import YMEYM.Round8SoftFace

/-! The exact frozen Appendix A.1 assembly contract. -/
set_option autoImplicit false

namespace PionProjection.Contact

universe u v

theorem assembly : AssemblyContract.{u, v} :=
  assembly_of_soft_face softFace

end PionProjection.Contact
