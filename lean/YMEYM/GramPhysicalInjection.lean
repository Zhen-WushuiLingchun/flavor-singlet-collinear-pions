import YMEYM.GramContraction

/-! # Actual physical vanishing and low-degree conserved scalar contacts -/
namespace YMEYM.GramPhysicalInjection
set_option autoImplicit false
noncomputable section
open MvPolynomial ConstrainedGramActual
variable {K ι σ : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]
attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- Actual physical vanishing on any nonempty principal regular chart implies
zero in the conserved Mandelstam quotient, through degree D. -/
theorem generic_vanishing (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hD : 4≤Fintype.card σ) (hN : 4≤Fintype.card ι+1)
    {g : Component (K:=K) (ι:=ι) (σ:=σ)} (hg : g∉shellIdeal G)
    (p : Mandelstam (K:=K) (ι:=ι)) (hp : p.totalDegree≤Fintype.card σ)
    (hv : ∀ x : ι×σ→K, x∈zeroLocus K (shellIdeal G) →
      aeval x g≠0 → aeval x (raw G p)=0) :
    Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) p=0 := by
  apply (GramContraction.constrained_eq_zero_iff_low G hs hG p hp).mp
  exact generic_vanishing_constrained_zero G hs hG hD hN hg p hv

/-- Pairwise equality is also literal quotient equality, not equality of chosen
unconstrained representatives or a conclusion based on sampled points. -/
theorem generic_equality (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (hD : 4≤Fintype.card σ) (hN : 4≤Fintype.card ι+1)
    {g : Component (K:=K) (ι:=ι) (σ:=σ)} (hg : g∉shellIdeal G)
    (p q : Mandelstam (K:=K) (ι:=ι))
    (hp : p.totalDegree≤Fintype.card σ) (hq : q.totalDegree≤Fintype.card σ)
    (hv : ∀ x : ι×σ→K, x∈zeroLocus K (shellIdeal G) →
      aeval x g≠0 → aeval x (raw G p)=aeval x (raw G q)) :
    Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) p=
      Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) q := by
  have h := generic_vanishing G hs hG hD hN hg (p-q)
    ((totalDegree_sub p q).trans (max_le hp hq)) (by
      intro x hx hreg
      rw [map_sub,map_sub,hv x hx hreg,sub_self])
  rw [map_sub] at h
  exact sub_eq_zero.mp h

omit [Fintype σ] [DecidableEq σ] in
/-- The paper's degree-four contact statement for the actual four-dimensional
component substitution, with every retained-leg count N>=4. -/
theorem four_dimensional_contact (G : Matrix (Fin 4) (Fin 4) K)
    (hs : ∀ x y, Matrix.toBilin' G x y=Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (hN : 4≤Fintype.card ι+1)
    {g : Component (K:=K) (ι:=ι) (σ:=Fin 4)} (hg : g∉shellIdeal G)
    (p : Mandelstam (K:=K) (ι:=ι)) (hp : p.totalDegree≤4)
    (hv : ∀ x : ι×Fin 4→K, x∈zeroLocus K (shellIdeal G) →
      aeval x g≠0 → aeval x (raw G p)=0) :
    Ideal.Quotient.mk (rowIdeal (K:=K) (ν:=Option ι)) p=0 :=
  generic_vanishing G hs hG (by simp) hN hg p (by simpa using hp) hv

end
end YMEYM.GramPhysicalInjection
