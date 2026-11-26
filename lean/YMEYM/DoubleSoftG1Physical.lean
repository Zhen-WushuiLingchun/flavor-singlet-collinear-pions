import YMEYM.DoubleSoftG1Roots

namespace PionProjection.DoubleSoft.G1
universe u v
open YMEYM ChiralSoftRegular CayleyCollinearInterpolation CayleyTwoJet
noncomputable section

theorem g1_of_psi
    (hPsi : ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
      (G : Matrix ι ι K) (p q : ι → K) (l : ι → PowerSeries K)
      (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K),
      AdjacentPhysical G p q l M r → Jet (psi G l M r (parent p)) 0 0) :
    G1Contract.{u,v} := by
  intro K _ _ ι _ _ G p q l M r h
  dsimp only
  have symm (v w : ι → LaurentSeries K) : metric G v w = metric G w v := by
    simp only [metric,Matrix.toBilin'_apply,Matrix.map_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h.symm j i]
    ring
  let a := lift (parent p)
  let b := lift (parent q)
  have ha : metric G a a = 0 := parent_null G p h.nullp
  have hb : metric G b b = 0 := parent_null G q h.nullq
  have hlu := h.null l (by simp [hardWord])
  have hru := h.null r (by simp [hardWord])
  have hrl : metric G (lift r) (lift r) = 0 := by simp [metric_lift,hru]
  have hll : metric G (lift l) (lift l) = 0 := by simp [metric_lift,hlu]
  have sq (k : ι → PowerSeries K) (hk : seriesMetric G k k = 0)
      (hpq : Matrix.toBilin' G (atZero k) (p+q) ≠ 0) :
      metric G (lift k+a+b) (lift k+a+b) ≠ 0 := by
    have hv := shiftedSquare_ne G h.symm k (p+q) hk hpq
    simpa only [parent_add,lift_add,add_assoc,a,b] using hv
  have hsL := sq r hru h.domain.right
  have hsR := sq l hlu h.domain.left
  have hdL := hsL
  have hdR := hsR
  rw [null_square_pair (metric G) symm _ _ _ hrl ha hb] at hdL
  rw [null_square_pair (metric G) symm _ _ _ hll ha hb] at hdR
  obtain ⟨E,hE⟩ := (hPsi K ι G p q l M r h).order_two
  refine ⟨right_ne_zero_of_mul hdL,right_ne_zero_of_mul hdR,E,?_⟩
  have hrts := lifted_square_split G l M r (parent p) (parent q) h.two_le h.even h.cons hsL hsR
  rw [null_squareWeightL (metric G) symm _ _ _ hrl ha hb (left_ne_zero_of_mul hdL),
      null_squareWeightR (metric G) symm _ _ _ hll ha hb (left_ne_zero_of_mul hdR)] at hrts
  rw [actual_eq_numer]
  unfold psi at hE
  linear_combination hrts + hE

end
end PionProjection.DoubleSoft.G1
