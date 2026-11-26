import YMEYM.BGCubicCut164
import YMEYM.BGQuarticCut165
import YMEYM.BGPairCurrentTransfer170

set_option autoImplicit false
namespace YMEYM.BGFullCut167
noncomputable section
open DiskPeriodBG CayleySoftRegular ChiralSoftRegular BGRightCut140
variable {K : Type*} [Field K]

/-- Both coefficients of the actual BG numerator factorize at a general
suffix cut. The only induction inputs are strictly shorter actual currents. -/
theorem numer_pair_suffix_cut
    (s : ℕ → ℕ → PowerSeries K) (I J : List ℕ) (q : ℕ)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    ∀ X, X ≠ [] → (X ++ I).Nodup → q ∉ X ++ I →
      (∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
        T.length < (X ++ I).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ Y, Y ≠ [] →
        SpecPair
          (scaledPair (sA (laurentTable s) I)
            (numer (laurentTable s) (X ++ I) (J ++ Y)))
          (truncatedProduct (numer (endpointTable s) I J)
            (numer (collapsedTable (endpointTable s) I q)
              (X ++ [q]) (q :: Y))) := by
  have main : ∀ n (X : List ℕ), X.length = n → X ≠ [] →
      (X ++ I).Nodup → q ∉ X ++ I →
      (∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
        T.length < (X ++ I).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ Y, Y ≠ [] →
        SpecPair
          (scaledPair (sA (laurentTable s) I)
            (numer (laurentTable s) (X ++ I) (J ++ Y)))
          (truncatedProduct (numer (endpointTable s) I J)
            (numer (collapsedTable (endpointTable s) I q)
              (X ++ [q]) (q :: Y))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X hXlen hX hA hq hother Y hY
      let t := collapsedTable (endpointTable s) I q
      have hIne : I ≠ [] := by
        intro h
        simp [h] at hI2
      have hJne : J ≠ [] := by
        intro h
        have hl := hJ.length_eq
        simp [h] at hl
        omega
      have hqX : q ∉ X := by
        intro h
        exact hq (List.mem_append.mpr (Or.inl h))
      have hreg : ∀ P, P.Sublist X → ∀ W,
          SpecPair (phi (laurentTable s) P W) (phi t P W) := by
        intro P hP W
        exact (phi_external_specializes_collapsed s X I P W q hA hIne
          hqX hP hother)
      have hcut : ∀ R, R.Sublist X → R.length < X.length → ∀ V,
          SpecPair
            (scaledPair (sA (laurentTable s) I)
              (phi (laurentTable s) (R ++ I) (J ++ V)))
            (truncatedProduct (numer (endpointTable s) I J)
              (phi t (R ++ [q]) (q :: V))) := by
        intro R hR hRlt V
        by_cases hRnil : R = []
        · subst R
          simpa only [List.nil_append, scaledPair, truncatedProduct] using
            (cut_current_base_all_V s t X I J q hX hI2 hJ U hU
              hcutmass hother V)
        by_cases hVnil : V = []
        · subst V
          simp only [List.append_nil]
          have hbad : ¬ J.Perm (R ++ I) := by
            intro hp
            have hl := hp.length_eq
            have hjl := hJ.length_eq
            simp only [List.length_append] at hl
            exact hRnil (List.length_eq_zero_iff.mp (by omega))
          have hbadq : ¬ [q].Perm (R ++ [q]) := by
            intro hp
            have hl := hp.length_eq
            simp only [List.length_append, List.length_singleton] at hl
            exact hRnil (List.length_eq_zero_iff.mp (by omega))
          rw [phi_zero_of_not_perm (laurentTable s) hbad,
            phi_zero_of_not_perm t hbadq]
          constructor <;> simpa [scaledPair, truncatedProduct] using (specializes_zero (K := K))
        have hRA : (R ++ I).Sublist (X ++ I) :=
          hR.append (List.Sublist.refl I)
        have hAnodup : (R ++ I).Nodup := hA.sublist hRA
        have hqR : q ∉ R ++ I := by
          intro z
          exact hq (hRA.mem z)
        have hotherR : ∀ T, T.Sublist (R ++ I) → 2 ≤ T.length →
            T.length < (R ++ I).length → ¬ T.Perm I →
              sA (endpointTable s) T ≠ 0 := by
          intro T hT hT2 hTp hnot
          apply hother T (hT.trans hRA) hT2
          · simp only [List.length_append] at hTp ⊢
            omega
          · exact hnot
        have hnum := ih R.length (by omega) R rfl hRnil hAnodup
          hqR hotherR V hVnil
        by_cases hVR : V.Perm R
        · exact BGPairCurrentTransfer170.current_cut_of_numer_pair s X I R J V q
            (numer (endpointTable s) I J) hI2 hR hRnil hRlt
            hq U hcutmass hother hJ hVR hnum
        · have hbad : ¬ (J ++ V).Perm (R ++ I) := by
            intro hp
            apply hVR
            apply (List.perm_append_left_iff I).mp
            exact (hJ.symm.append (List.Perm.refl V)).trans
              (hp.trans List.perm_append_comm)
          have hbadq : ¬ (q :: V).Perm (R ++ [q]) := by
            intro hp
            apply hVR
            apply (List.perm_append_left_iff [q]).mp
            exact hp.trans List.perm_append_comm
          rw [phi_zero_of_not_perm (laurentTable s) hbad,
            phi_zero_of_not_perm t hbadq]
          constructor <;> simpa [scaledPair,truncatedProduct] using (specializes_zero (K := K))
      have hquad := quadPart_cut_induction_step s t X I J Y q
        (numer (endpointTable s) I J) hA hX hIne hJ hJne hY
        hqX U hcutmass hother hreg hcut
      have hcub := BGCubicCut164.cubPart_suffix_cut_all_right_words s X I J Y q
        hX hI2 hJ hA hq U hU hcutmass hother
      have hquart := BGQuarticCut165.quartPart_leading_suffix_cut s X I J Y q
        hX hI2 hJ hA hq U hU hcutmass hother
      constructor
      · simpa only [scaledPair, truncatedProduct, numer, numerAux] using hquad.1
      · have hs := specializes_add (specializes_add hquad.2 hcub) hquart
        convert hs using 1 <;>
          simp only [scaledPair, truncatedProduct, numer, numerAux] <;> ring
  intro X hX hA hq hother Y hY
  exact main X.length X rfl hX hA hq hother Y hY

end
end YMEYM.BGFullCut167

