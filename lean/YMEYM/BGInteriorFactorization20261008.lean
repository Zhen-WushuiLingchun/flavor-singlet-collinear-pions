import YMEYM.BGInteriorSourceCut20261008
import YMEYM.BGSecondWordOffSupport20261008

/-! Direct arbitrary-interior factorization of the actual BG recursion.
The proof uses literal finite deconcatenations, the unique marked child,
strictly smaller encompassing-child induction, and actual source row linearity.
No cyclicity, root re-amputation, or target residue is a premise. -/
noncomputable section
namespace YMEYM.BGInteriorFactorization20261008
set_option autoImplicit false
set_option maxHeartbeats 8000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorExpansion20261008 BGInteriorVertexCut20261008
  BGInteriorInsertion20261008 BGInteriorVertexRow20261008
  BGInteriorChildCut20261008 BGInteriorSourceCut20261008
  BGInteriorCurrentTransfer20261008 BGSecondWordGrouping20261008
  BGSecondWordOffSupport20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Literal marked source after both genuine insertion dictionaries. -/
theorem markedNumer_two_sided_expansion (s : ℕ → ℕ → K)
    (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI : I ≠ []) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V) :
    markedNumer s (phi s) I (X ++ I ++ Z) (U ++ J ++ V) =
      ((decomp2 (X ++ [q] ++ Z)).map fun a =>
        ((decomp2 (U ++ [q] ++ V)).map fun b =>
          quadTerm (phi s) (inflate2 I q a) (inflate2 J q b)).sum).sum +
      ((decomp3 (X ++ [q] ++ Z)).map fun a =>
        ((decomp3 (U ++ [q] ++ V)).map fun b =>
          actualVertex3 s (phi s) (inflate3 I q a) (inflate3 J q b)).sum).sum +
      ((decomp4 (X ++ [q] ++ Z)).map fun a =>
        ((decomp4 (U ++ [q] ++ V)).map fun b =>
          actualVertex4 (phi s) (inflate4 I q a) (inflate4 J q b)).sum).sum := by
  have hJne : J ≠ [] := by intro h; exact hI (List.Perm.nil_eq (h ▸ hJ)).symm
  rw [markedNumer_second_word_grouping s X I Z U J V hA hJ,
    two_sided_decomp2_marked_insertion X I Z U J V q hA hB hI hJne hqA hqB,
    two_sided_decomp3_marked_insertion X I Z U J V q hA hB hI hJne hqA hqB,
    two_sided_decomp4_marked_insertion X I Z U J V q hA hB hI hJne hqA hqB]

/-- Recombine the complete signed marked source; only strictly shorter
numerator induction data is supplied. -/
theorem markedNumer_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (markedNumer (laurentTable s) (phi (laurentTable s)) I (X ++ I ++ Z) (U ++ J ++ V)))
      (truncatedProduct (numer (endpointTable s) I J)
        (numer (collapsedTable (endpointTable s) I q) (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  let t := collapsedTable (endpointTable s) I q
  have hnum := numerAux_vertex_sums t (phi t) (X ++ [q] ++ Z) (U ++ [q] ++ V)
  change numer t (X ++ [q] ++ Z) (U ++ [q] ++ V) = _ at hnum
  rw [markedNumer_two_sided_expansion (laurentTable s) X I Z U J V q hA hB hI hJ hqA hqB,
    hnum,scaledPair_add,scaledPair_add,truncatedProduct_add_right,truncatedProduct_add_right]
  apply specPair_add
  · apply specPair_add
    · apply double_sum_cut
      intro a ha b hb
      exact actualVertex2_cut_from_strict_data s X I Z U J V q hA hB hI2 hJ hqA hqB
        P hP hcut hother ih a b ha hb
    · apply double_sum_cut
      intro a ha b hb
      exact actualVertex3_cut_from_strict_data s X I Z U J V q hA hB hI2 hJ hqA hqB
        P hP hcut hother ih a b ha hb
  · apply double_sum_cut
    intro a ha b hb
    exact actualVertex4_cut_from_strict_data s X I Z U J V q hA hB hI2 hJ hqA hqB
      P hP hcut hother ih a b ha hb

/-- A genuine direct recursion step. Unsupported second words vanish in both
components; supported words supply their own Nodup and fresh-node dictionary. -/
theorem numer_interior_cut_step
    (s : ℕ → ℕ → PowerSeries K) (X I Z J : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (P : PowerSeries K)
    (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q) (U V : List ℕ) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (numer (laurentTable s) (X ++ I ++ Z) (U ++ J ++ V)))
      (truncatedProduct (numer (endpointTable s) I J)
        (numer (collapsedTable (endpointTable s) I q) (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
  by_cases hp : (U ++ J ++ V).Perm (X ++ I ++ Z)
  · have hB : (U ++ J ++ V).Nodup := hp.nodup_iff.mpr hA
    have hqB : q ∉ U ++ J ++ V := fun h => hqA (hp.mem_iff.mp h)
    have hmarked := markedNumer_cut_from_strict_data s X I Z U J V q hA hB hI2 hJ hqA hqB
      P hP hcut hother ih
    have hzero := numer_cut_marked_reduction s X I Z (U ++ J ++ V) hA P hcut hother
    have he := specPair_add hzero hmarked
    have hsum : ∀ a b : LaurentSeries K × LaurentSeries K,
        scaledPair (sA (laurentTable s) I) (a - b) + scaledPair (sA (laurentTable s) I) b =
          scaledPair (sA (laurentTable s) I) a := by
      intro a b
      ext <;> simp [scaledPair,mul_sub]
    simpa only [hsum,← Prod.zero_eq_mk,zero_add] using he
  · have hbad : ¬ (U ++ [q] ++ V).Perm (X ++ [q] ++ Z) := by
      intro h
      apply hp
      exact (context_perm_iff_exterior X I Z U J V hJ).mpr
        ((context_perm_iff_exterior X [q] Z U [q] V (List.Perm.refl _)).mp h)
    rw [numer_zero_of_not_perm (laurentTable s) (X ++ I ++ Z) (U ++ J ++ V) hp,
      numer_zero_of_not_perm (collapsedTable (endpointTable s) I q)
        (X ++ [q] ++ Z) (U ++ [q] ++ V) hbad]
    constructor <;> simpa only [scaledPair,truncatedProduct,mul_zero,add_zero] using
      (specializes_zero (K := K))

/-- Actual arbitrary-interior cut of both literal BG numerator components.
The strict-child data is CLOSED by well-founded induction on total exterior
length. All second contexts are allowed; off-support cases are derived zero.
The zero-exterior first-word case is included and yields the actual singleton
collapsed numerator. -/
theorem numer_pair_interior_cut
    (s : ℕ → ℕ → PowerSeries K) (I J : List ℕ) (q : ℕ)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P)) :
    ∀ X Z, (X ++ I ++ Z).Nodup → q ∉ X ++ I ++ Z →
      (∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
        T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ U V, SpecPair (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (X ++ I ++ Z) (U ++ J ++ V)))
        (truncatedProduct (numer (endpointTable s) I J)
          (numer (collapsedTable (endpointTable s) I q) (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
  have main : ∀ n (X Z : List ℕ), X.length + Z.length = n →
      (X ++ I ++ Z).Nodup → q ∉ X ++ I ++ Z →
      (∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
        T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ U V, SpecPair (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (X ++ I ++ Z) (U ++ J ++ V)))
        (truncatedProduct (numer (endpointTable s) I J)
          (numer (collapsedTable (endpointTable s) I q) (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ind =>
      intro X Z hlen hA hq hother U V
      have ih : StrictNumerCutData s X I Z J q := by
        intro R S hR hS hlt _ U' V'
        have hs : (R ++ I ++ S).Sublist (X ++ I ++ Z) :=
          (hR.append (List.Sublist.refl I)).append hS
        have hAr : (R ++ I ++ S).Nodup := hA.sublist hs
        have hqr : q ∉ R ++ I ++ S := fun h => hq (hs.mem h)
        have hotherr : ∀ T, T.Sublist (R ++ I ++ S) → 2 ≤ T.length →
            T.length < (R ++ I ++ S).length → ¬ T.Perm I →
              sA (endpointTable s) T ≠ 0 := by
          intro T hT hT2 hproper hnot
          exact hother T (hT.trans hs) hT2 (lt_of_lt_of_le hproper hs.length_le) hnot
        exact ind (R.length + S.length) (by omega) R S rfl hAr hqr hotherr U' V'
      exact numer_interior_cut_step s X I Z J q hA hI2 hJ hq P hP hcut hother ih U V
  intro X Z hA hq hother U V
  exact main (X.length + Z.length) X Z rfl hA hq hother U V

end YMEYM.BGInteriorFactorization20261008
