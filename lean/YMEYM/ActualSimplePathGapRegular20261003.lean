import YMEYM.ActualInteriorSimplePath20261003
import YMEYM.ActualGapChannelSupport20261003
import YMEYM.ActualSplitMomGramDictionary20261003
import YMEYM.InteriorGramCutOpenDomain20261003
import YMEYM.StrictDividerKinematics20261003
import YMEYM.SepwordHalfCutAssembly20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-simple-path-gap-regular-20261003/ActualSimplePathGapRegular20261003.lean`.
Original SHA-256 `2940b9b5072310a8d4ecc1286a34b280645a074124df44fa139d8d780351693e`. -/

set_option autoImplicit false

namespace YMEYM.ActualSimplePathGapRegular20261003

open YMEYM.TensorGenerators275 YMEYM.FiniteEdgeGram20261003 YMEYM.ActualFiniteGramMass20261003 YMEYM.ActualSplitMomWord20261003 YMEYM.ActualSplitMomGramDictionary20261003 YMEYM.ActualGapWordSets20261003 YMEYM.ActualGapChannelSupport20261003 YMEYM.InteriorGramCutOpenDomain20261003 YMEYM.InteriorEdgeSimplePath20261003 YMEYM.ActualInteriorSimplePath20261003 YMEYM.ActualGramRealization20261003 YMEYM.FixedMetricSeriesGram208 YMEYM.SepwordGapDictionary283 YMEYM.SepwordHalfParentDomain283 YMEYM.CyclicInfixExact20261003 YMEYM.SepwordHalfCutAssembly20261003 YMEYM.TensorSpecialization281 YMEYM.ActualVectorCutLocal YMEYM.ChiralSoftRegular YMEYM.StrictDividerKinematics20261003 Matrix LocalSpec

noncomputable section

variable {h L : ℕ} {K : Type*} [Field K] [CharZero K]

attribute [local instance] laurent_charZero

omit [CharZero K] in
/-- Complementing the hard set does not change its finite half mass. -/
theorem finite_halfMass_compl (U : Finset (Fin h)) (x : Edge h → K) :
    FiniteEdgeGram20261003.halfMass Uᶜ x = FiniteEdgeGram20261003.halfMass U x := by
  simp only [FiniteEdgeGram20261003.halfMass, crossMass, crossCoeff_compl]

omit [CharZero K] in
theorem parameter_ne_zero : parameter (K := K) ≠ 0 := by
  have hi : Function.Injective (inclusion (K := K)) := HahnSeries.ofPowerSeries_injective
  exact (map_ne_zero_iff inclusion hi).mpr PowerSeries.X_ne_zero

theorem actualPath_word_mass_rel (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h)
    (v : List ℕ) :
    powerSeriesSpec.Rel
      (dot fixedMetric
        (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v)
        (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v))
      (dot fixedMetric
        (mom (splitMom h (momenta x) (Pdisk h (momenta x))) v)
        (mom (splitMom h (momenta x) (Pdisk h (momenta x))) v)) := by
  have hp := splitMom_rel (actualPath_rel x hL hJ)
    (Pdisk_rel (actualPath_rel x hL hJ) h) (by norm_num : (2 : K) ≠ 0) h
  exact rel_dot fixedMetric_rel (relV_mom hp v) (relV_mom hp v)

theorem exceptional_word_mass (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h)
    (hx : InteriorOpenDomain (cutHardSet h L) x) (v : List ℕ)
    (hn : v.Nodup) (hl : WordLabels h v) (hc : parentCount h v = 1)
    (hs : wordHardSet h v = cutHardSet h L ∨ wordHardSet h v = (cutHardSet h L)ᶜ) :
    dot fixedMetric
      (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v)
      (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v) =
      parameter (K := K) := by
  rw [splitMom_mass_one_parent _ metric_symm _ (actualPath_null x hL hJ) v hn hl hc]
  have hsimple := (affine_cut_mass scalar parameter x hL hJ hx.1 hx.2.1).2
  change FiniteEdgeGram20261003.halfMass (wordHardSet h v)
    (actualEdgeGram fixedMetric (momenta (edgePath x hL hJ))) = parameter
  rw [actualEdgeGram_eq]
  rcases hs with hs | hs
  · rw [hs]
    exact hsimple
  · rw [hs, finite_halfMass_compl]
    exact hsimple

theorem actualPath_gap_channel_nonzero (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h)
    (hx : InteriorOpenDomain (cutHardSet h L) x)
    {i j : ℕ} {left : Bool} {v : List ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ h)
    (hv : CyclicInfix v (gapWord h left i j)) (hv2 : 2 ≤ v.length) (hvh : v.length ≤ h) :
    dot fixedMetric
      (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v)
      (mom (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) v) ≠ 0 := by
  have hn := hv.nodup (gapWord_nodup h i j left hi hij hj)
  have hl := gap_cyclic_labels hij.le hj hv
  have hb := gap_hard_channel_bounds hi hij hj hv hv2 hvh
  have hr := actualPath_word_mass_rel x hL hJ v
  rcases parentCount_trichotomy (h := h) v hn with hc | hc | hc
  · apply rel_nonzero_generic hr
    rw [splitMom_mass_no_parent _ metric_symm _ (momenta_null x) v hn hl hc,
      actualEdgeGram_eq]
    exact hx.2.2.1 _ (hb.1 hc).1 (hb.1 hc).2
  · by_cases hs : wordHardSet h v = cutHardSet h L ∨
        wordHardSet h v = (cutHardSet h L)ᶜ
    · rw [exceptional_word_mass x hL hJ hx v hn hl hc hs]
      exact parameter_ne_zero
    · have hh := gap_half_channel_bounds hi hij hj hv hv2 hvh hc
      apply rel_nonzero_generic hr
      rw [splitMom_mass_one_parent _ metric_symm _ (momenta_null x) v hn hl hc,
        actualEdgeGram_eq]
      exact hx.2.2.2 _ hh.1 hh.2 (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))
  · apply rel_nonzero_generic hr
    rw [splitMom_mass_two_parents _ metric_symm _ (momenta_null x) v hn hl hc,
      actualEdgeGram_eq]
    exact hx.2.2.1 _ (hb.2 hc).1 (hb.2 hc).2

theorem actualPath_gapSeparatedRegular (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h)
    (hx : InteriorOpenDomain (cutHardSet h L) x) :
    GapSeparatedRegular fixedMetric
      (splitMom h (actualPath x hL hJ) (Pdisk h (actualPath x hL hJ))) h := by
  intro left i j hi hij hj r v hv hv2 hvh
  exact actualPath_gap_channel_nonzero x hL hJ hx hi hij hj ⟨r, hv⟩ hv2 hvh

end

end YMEYM.ActualSimplePathGapRegular20261003

