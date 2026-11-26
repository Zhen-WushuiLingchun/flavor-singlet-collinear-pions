import YMEYM.DoubleSoftG1Good
import YMEYM.DoubleSoftG1AxisAffine
import YMEYM.DoubleSoftG1Physical

/-! Adjacent double-soft expansion on the full frozen positional domain. -/

set_option autoImplicit false

universe u v

namespace PionProjection.DoubleSoft
noncomputable section

open YMEYM CayleyTwoJet ChiralSoftRegular CayleyCollinearInterpolation CayleyCollinearDomain

namespace G1

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
local notation "Vₛ" => ι → PowerSeries K

/-- The remainder has zero constant and linear coefficients at the requested split. -/
theorem psi_zero (G : Matrix ι ι K) (p q : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ)
    (h : AdjacentPhysical G p q l M r) : Jet (psi G l M r (parent p)) 0 0 := by
  let P := p + q
  obtain ⟨C, hC⟩ := psi_splitLine_regular G p P l M r h.domain
  have good : ∀ t : K,
      let a := splitLine P p t
      let b := P - a
      Matrix.toBilin' G (atZero l) a ≠ 0 → Matrix.toBilin' G (atZero l) b ≠ 0 →
      Matrix.toBilin' G (atZero r) a ≠ 0 → Matrix.toBilin' G (atZero r) b ≠ 0 →
      Jet (psi G l M r (parent (splitLine P p t))) 0 0 := by
    intro t a b hLa hLb hRa hRb
    have hP : a + b = P := by dsimp only [b]; abel
    have hc : (hardWord l M r).sum + parent a + parent b = 0 := by
      rw [add_assoc, ← parent_add, hP]
      simpa only [P, parent_add, add_assoc] using h.cons
    have hd : PositionalDomain G (a+b) l M r := hP.symm ▸ h.domain
    exact psi_zero_of_good G a b l M r h.symm h.two_le h.even hc h.null hd hLa hLb hRa hRb
  have hz := zeroJet_at_one_of_good (Matrix.toBilin' G) (atZero l) (atZero r) p P
    h.domain.left h.domain.right hC (by simpa only [splitLine, one_div] using good)
  simpa only [splitLine_one] using hz

end G1

/-- The frozen adjacent double-soft expansion, with no individual soft-pairing hypotheses. -/
theorem g1 : G1Contract.{u,v} :=
  G1.g1_of_psi (fun K _ _ ι _ _ G p q l M r h => G1.psi_zero G p q l M r h)

end
end PionProjection.DoubleSoft
