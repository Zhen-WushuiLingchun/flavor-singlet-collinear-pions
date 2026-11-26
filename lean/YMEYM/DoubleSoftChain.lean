import YMEYM.DoubleSoftOperators
import YMEYM.CayleyFunctorial

/-! The collinear specialization and its deduction directly from the general
adjacent double-soft contract. -/

set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM ChiralSoftRegular CayleyTwoJet CayleyCollinearInterpolation

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

private theorem parent_smul_eq_soft (Q : ι → K) (z : K) :
    parent (z • Q) = soft Q z := by
  funext i
  simp [parent, soft]

private theorem parent_add (p q : ι → K) :
    parent (p + q) = parent p + parent q := by
  funext i
  simp [parent, soft, mul_add]

private theorem metric_parent_ne_zero (G : Matrix ι ι K) (k : ι → PowerSeries K)
    (Q : ι → K) (h : Matrix.toBilin' G (atZero k) Q ≠ 0) :
    metric G (lift k) (lift (parent Q)) ≠ 0 := by
  rw [metric_lift, CayleyCollinearDomain.parent_eq_smul, map_smul, smul_eq_mul]
  intro hzero
  have hs : PowerSeries.X * seriesMetric G k (CayleyCollinearDomain.cQ Q) ≠ 0 :=
    mul_ne_zero PowerSeries.X_ne_zero (CayleyCollinearDomain.seriesMetric_cQ_ne_zero G Q k h)
  apply hs
  apply CayleyCollinearDomain.inclusion_injective
  simpa only [map_zero] using hzero

theorem chain : ChainContract.{u, v} := by
  intro K _ _ ι _ _ G Q l M r z h
  dsimp only
  have hsum : z • Q + (1 - z) • Q = Q := by
    rw [← add_smul, show z + (1 - z) = 1 by ring, one_smul]
  have hcol (c : K) : Matrix.toBilin' G (c • Q) (c • Q) = 0 := by
    simp [map_smul, LinearMap.smul_apply, h.nullQ]
  have hphysical : AdjacentPhysical G (z • Q) ((1 - z) • Q) l M r := by
    refine ⟨h.symm, h.two_le, h.even, ?_, h.null, hcol z, hcol (1 - z), ?_⟩
    · rw [add_assoc, ← parent_add, hsum]
      exact h.cons
    · rw [hsum]
      exact h.domain
  let B := metric G
  let Q' := lift (parent Q)
  have hQ' : B Q' Q' = 0 := parent_null G Q h.nullQ
  have hL : B (lift r) Q' ≠ 0 := metric_parent_ne_zero G r Q h.domain.right
  have hR : B (lift l) Q' ≠ 0 := metric_parent_ne_zero G l Q h.domain.left
  have hz : constant z + constant (1 - z) ≠ 0 := by
    rw [← map_add, show z + (1 - z) = 1 by ring, map_one]
    exact one_ne_zero
  refine ⟨hphysical, ?_, ?_, ?_, ?_⟩
  · rw [parent_smul_eq_soft, parent_smul_eq_soft, lift_soft, lift_soft]
    exact (a2 (LaurentSeries K) (ι → LaurentSeries K) B (lift r) (lift l) (lift r) Q'
      (constant z) (constant (1 - z))).2.1 hQ' hz hL hR
  · exact (a2 K (ι → K) (Matrix.toBilin' G) (atZero r) (atZero l) (atZero r) Q z (1 - z)).2.2
  · exact (a2 K (ι → K) (Matrix.toBilin' G) (atZero r) (atZero l) (atZero l) Q (1 - z) z).2.2
  · rw [actual, parent_smul_eq_soft, parent_smul_eq_soft]

private theorem lineVec_zero (k : ι → K) : lineVec k 0 = constVec k := by
  funext i
  simp [lineVec, constVec]

private theorem constant_numerator_jet (G : Matrix ι ι K) (w : List (ι → K)) :
    Jet (CayleyTrees.numer (metric G) (w.map fun k => lift (constVec k)))
      (CayleyTrees.numer (Matrix.toBilin' G) w) 0 := by
  change Jet (CayleyTrees.numer (Matrix.toBilin' (G.map constant))
    (w.map (CayleyFunctorial.mapVec constant))) _ _
  rw [CayleyFunctorial.numer_map]
  exact jet_constant _

theorem advisorChain : AdvisorChainContract.{u, v} := by
  intro general specialize K _ _ ι _ _ G Q l M r z h
  have hc := specialize K ι G Q l M r z h
  dsimp only at hc
  obtain ⟨hphysical, hleading, hL, hR, hactual⟩ := hc
  have hg := general K ι G (z • Q) ((1 - z) • Q) l M r 0 hphysical
  dsimp only at hg
  obtain ⟨A, δL, δR, E, hδL, hδR, hexpansion⟩ := hg
  rw [hL, lineVec_zero] at hδL
  rw [hR, lineVec_zero] at hδR
  let w := atZero l :: (M.map atZero ++ [atZero r])
  have hw : hardWord (constVec (atZero l)) (M.map fun h => constVec (atZero h))
      (constVec (atZero r)) = w.map constVec := by
    simp [w, hardWord, List.map_map, Function.comp_def]
  rw [hw] at hδL hδR
  have hjet := constant_numerator_jet G (rootedHard 0 w)
  have hmap : rootedHard 0 (w.map constVec) = (rootedHard 0 w).map constVec := by
    simp [rootedHard, List.map_rotate, List.map_dropLast]
  rw [hmap, List.map_map] at hδL hδR
  have hzL := (hδL.unique hjet).2
  have hzR := (hδR.unique hjet).2
  rw [hleading, hzL, hzR, hactual] at hexpansion
  exact ⟨E, by simpa using hexpansion⟩

end
end PionProjection.DoubleSoft
