import YMEYM.BGRightCutGeneral140

/-! Transfer of a two-component numerator cut to the actual double current. -/
set_option autoImplicit false

namespace YMEYM.BGPairCurrentTransfer170

open DiskPeriodBG CayleySoftRegular ChiralSoftRegular BGRightCut140

noncomputable section
variable {K : Type*} [Field K]

/-- A strict child numerator cut transfers to the actual pair-valued current
when the right word lies in permutation support. The hypothesis is supplied
by the numerator induction; it is not a cut identity assumed for `phi`. -/
theorem current_cut_of_numer_pair
    (s : ℕ → ℕ → PowerSeries K) (X I R J V : List ℕ)
    (q : ℕ) (inner : K × K) (hI2 : 2 ≤ I.length)
    (hR : R.Sublist X) (hRne : R ≠ []) (hRlt : R.length < X.length)
    (hq : q ∉ X ++ I) (U : PowerSeries K)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (hJ : J.Perm I) (hV : V.Perm R)
    (hnum : SpecPair
      (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (R ++ I) (J ++ V)))
      (truncatedProduct inner
        (numer (collapsedTable (endpointTable s) I q)
          (R ++ [q]) (q :: V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (phi (laurentTable s) (R ++ I) (J ++ V)))
      (truncatedProduct inner
        (phi (collapsedTable (endpointTable s) I q)
          (R ++ [q]) (q :: V))) := by
  let t := collapsedTable (endpointTable s) I q
  let d := sA (laurentTable s) I
  have hRA : (R ++ I).Sublist (X ++ I) :=
    hR.append (List.Sublist.refl I)
  have hlen : (R ++ I).length < (X ++ I).length := by
    simp only [List.length_append]
    omega
  have hnot : ¬ (R ++ I).Perm I := by
    intro hp
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    exact hRne (List.length_eq_zero_iff.mp (by omega))
  have hm₀ : sA (endpointTable s) (R ++ I) ≠ 0 :=
    hother (R ++ I) hRA (by simp only [List.length_append]; omega)
      hlen hnot
  have hqR : q ∉ R := by
    intro h
    exact hq (List.mem_append.mpr (Or.inl (hR.mem h)))
  have hmass : sA t (R ++ [q]) = sA (endpointTable s) (R ++ I) :=
    mass_collapsed_suffix_at_cut s I q R hqR U hcutmass
  have hreginv := specializes_inv (sA_specializes s (R ++ I)) hm₀
  have hdiv₀ := specializes_mul hnum.1 hreginv
  have hdiv₂ := specializes_mul hnum.2 hreginv
  have hpL : (J ++ V).Perm (R ++ I) :=
    (hJ.append hV).trans List.perm_append_comm
  have hpR : (q :: V).Perm (R ++ [q]) := by
    have hcomm : (q :: R).Perm (R ++ [q]) := by
      simpa only [List.singleton_append] using
        (List.perm_append_comm : ([q] ++ R).Perm (R ++ [q]))
    exact (List.Perm.cons q hV).trans hcomm
  have hleft2 : 2 ≤ (R ++ I).length := by
    simp only [List.length_append]
    omega
  have hright2 : 2 ≤ (R ++ [q]).length := by
    have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRne
    simp only [List.length_append, List.length_singleton]
    omega
  rw [phi_val (laurentTable s) hleft2 hpL,
    phi_val t hright2 hpR]
  constructor
  · convert hdiv₀ using 1 <;>
      simp only [scaledPair, truncatedProduct, hmass,
        div_eq_mul_inv] <;> ring
  · convert hdiv₂ using 1 <;>
      simp only [scaledPair, truncatedProduct, hmass,
        div_eq_mul_inv] <;> ring

end
end YMEYM.BGPairCurrentTransfer170
