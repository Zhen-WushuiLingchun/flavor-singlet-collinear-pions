import YMEYM.DoubleSoftResponseAssembly
import YMEYM.DoubleSoftG1

set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft

theorem g2 : G2Contract.{u, v} := g2_of_g1 g1

end PionProjection.DoubleSoft
