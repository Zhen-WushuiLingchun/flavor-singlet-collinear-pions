import YMEYM.DiskActualPeriodFamily
import YMEYM.DiskPionPeriodBoundary

/-! The actual all-n BG period has a polynomial continuation through singular
Mandelstam endpoints.  The continued value is the evaluation of the proved
081 representative, not the totalized BG recursion at the endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace YMEYM.DiskActualPeriodSpecialization

noncomputable section
open DiskActualPeriodFamily DiskPeriodPolynomialDegree DiskKernelRows
open DiskPionWeightedLimit DiskPionWeights CayleyConservingPath

/-- The actual period continued by the uniquely determined 081 polynomial family. -/
def actualPeriod (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (s : ℕ → ℕ → K) (β δ : List ℕ) : K :=
  DiskShiftFamily.P2of family K n s β δ

/-- Provenance in the generic rational-function field: this is the actual
Berends--Giele period on every legal basis row and column. -/
theorem actual_period_represents (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    Represents (family n β δ) n β δ :=
  family_represents n hn β δ hβ hδ

/-- Evaluation of the actual continuation on the universal Mandelstam table
is literally the actual BG period in the fraction field. -/
theorem actual_period_universal_BG (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    actualPeriod PeriodField n universalTable β δ =
      DiskPeriodBG.P2BG n universalTable β δ := by
  have heval :
      MvPolynomial.eval₂Hom (algebraMap ℚ PeriodField)
        (fun ab : ℕ × ℕ => universalTable ab.1 ab.2) =
        algebraMap PeriodPolynomial PeriodField := by
    ext x <;> simp [universalTable]
  change MvPolynomial.eval₂Hom (algebraMap ℚ PeriodField)
      (fun ab : ℕ × ℕ => universalTable ab.1 ab.2) (family n β δ) = _
  rw [heval]
  exact family_represents n hn β δ hβ hδ

/-- The polynomial continuation is unique among representatives of the
actual universal BG period. -/
theorem representative_unique (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n)
    (p : PeriodPolynomial) (hp : Represents p n β δ) :
    p = family n β δ := by
  apply IsFractionRing.injective PeriodPolynomial PeriodField
  exact hp.trans (family_represents n hn β δ hβ hδ).symm

/-- Every polynomial representative gives the same specialized value,
including at a singular table where totalized BG can differ. -/
theorem representative_endpoint_unique {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n)
    (p : PeriodPolynomial) (hp : Represents p n β δ) (s : ℕ → ℕ → K) :
    MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2) p =
      actualPeriod K n s β δ := by
  rw [representative_unique n hn β δ hβ hδ p hp]
  rfl

/-- No BG regularity is required to specialize a polynomial period along an
arbitrary Laurent-series Mandelstam table. -/
theorem actual_period_specializes {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ a b, CayleySoftRegular.Specializes (s' a b) (s a b))
    (β δ : List ℕ) :
    CayleySoftRegular.Specializes (actualPeriod (LaurentSeries K) n s' β δ)
      (actualPeriod K n s β δ) :=
  DiskShiftFamily.P2of_specializes family n s' s hs β δ

/-- In particular the continuation specializes on every power-series
momentum path, with no channel or root nonvanishing hypothesis. -/
theorem actual_period_mandelstam_specializes
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (β δ : List ℕ) :
    CayleySoftRegular.Specializes
      (actualPeriod (LaurentSeries K) n
        (DiskSource.mandelstam (ChiralSoftRegular.metric G)
          (fun a => ChiralSoftRegular.lift (q a)) (ChiralSoftRegular.lift Q) n) β δ)
      (actualPeriod K n
        (DiskSource.mandelstam (Matrix.toBilin' G)
          (fun a => ChiralSoftRegular.atZero (q a))
          (ChiralSoftRegular.atZero Q) n) β δ) := by
  apply actual_period_specializes
  exact DiskShiftFamily.mandelstam_specializes G q Q n

/-- The six-input continuation is exactly the frozen 030 regular matrix. -/
theorem actual_period_six {K : Type*} [Field K] [CharZero K]
    (s : ℕ → ℕ → K) : actualPeriod K 6 s = DiskPeriodRegular.periodWords s :=
  DiskShiftFamily.P2of_six family_extends6 s

/-- The singular endpoint can have a different literal totalized BG value;
the 081 continuation keeps the nonzero regular entry. -/
theorem totalized_endpoint_differs {K : Type*} [Field K] [CharZero K]
    (s : ℕ → ℕ → K) (hx : ∀ j, s 1 j = 0)
    (hne : s 2 4 * s 3 5 ≠ 0) :
    DiskPeriodBG.P2BG 6 s (colSix 0) (colSix 1) ≠
      actualPeriod K 6 s (colSix 0) (colSix 1) := by
  simpa only [actual_period_six, DiskPeriodRegular.periodWords,
    idxSix_colSix, DiskPeriodRegular.regularPeriod_eq_matrix] using
    (DiskPionPeriodBoundary.endpoint_values_differ s hx hne)

/-- Period entries on the constructed pion path specialize to the actual
polynomial endpoint values, without the false 069 literal-BG hypothesis. -/
theorem pion_period_specializes (L : ℕ) (i j : Fin L)
    (β δ : List ℕ) :
    CayleySoftRegular.Specializes
      (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j) β δ)
      (actualPeriod ℚ (L+3) (sEndpoint L i j) β δ) := by
  exact actual_period_specializes (L+3) (sPath L i j) (sEndpoint L i j)
    (mandelstam_limit L i j) β δ

/-- Full canonical pion-source limit with the actual all-n continued period.
The K3 term and K1 P2 / 6 term are both retained. -/
theorem pion_source_limit (L : ℕ) (hL : 3 ≤ L) (ho : L % 2 = 1)
    (i j : Fin L) (hij : i ≠ j) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j)
        (DiskPionCommonPath.path L) CayleyConservingPath.parent (L+3)
        (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j)))
      (weightedLower (L+3) (sEndpoint L i j)
        (actualPeriod ℚ (L+3) (sEndpoint L i j)) (lower L i j)) := by
  exact DiskPionPeriodLimit.polynomial_source_limit family L hL ho i j hij

/-- The same source limit holds on the explicit collinear path where the
complete hard root vanishes identically.  There is no `Regular` hypothesis. -/
theorem pion_source_limit_on_zero_root (L : ℕ) (hL : 3 ≤ L)
    (ho : L % 2 = 1) (i j : Fin L) (hij : i ≠ j) :
    CayleyTrees.prop (CayleyConservingPath.metric i j)
      (DiskPionCommonPath.path L 1 ::
        (DiskKernelRows.hardLabels (L+3)).map (DiskPionCommonPath.path L)) = 0 ∧
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j)
        (DiskPionCommonPath.path L) CayleyConservingPath.parent (L+3)
        (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j)))
      (weightedLower (L+3) (sEndpoint L i j)
        (actualPeriod ℚ (L+3) (sEndpoint L i j)) (lower L i j)) := by
  exact ⟨DiskPionLeading.complete_hard_root_null L i j,
    pion_source_limit L hL ho i j hij⟩

/-- The full weighted source itself is the exact remaining zero test. -/
theorem pion_source_zero_iff_weighted (L : ℕ) (hL : 3 ≤ L)
    (ho : L % 2 = 1) (i j : Fin L) (hij : i ≠ j) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j)
        (DiskPionCommonPath.path L) CayleyConservingPath.parent (L+3)
        (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j))) 0 ↔
      weightedLower (L+3) (sEndpoint L i j)
        (actualPeriod ℚ (L+3) (sEndpoint L i j)) (lower L i j) = 0 := by
  have hlim := pion_source_limit L hL ho i j hij
  constructor
  · intro hz
    exact CayleyPairingSpecialization.specializes_unique hlim hz
  · intro hz
    rw [hz] at hlim
    exact hlim

/-- Only the endpoint weighted Ward sum remains to force a zero finite
source.  This theorem assumes no period specialization and no Ward zero. -/
theorem pion_source_zero_iff (L : ℕ) (hL : 3 ≤ L) (ho : L % 2 = 1)
    (i j : Fin L) (hij : i ≠ j) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j)
        (DiskPionCommonPath.path L) CayleyConservingPath.parent (L+3)
        (actualPeriod (LaurentSeries ℚ) (L+3) (sPath L i j))) 0 ↔
      ((columns (L+3)).map fun t =>
        DiskPionReorder.effectiveWeight (L+3) (sEndpoint L i j)
          (actualPeriod ℚ (L+3) (sEndpoint L i j)) t * lower L i j t).sum = 0 := by
  apply DiskPionPeriodLimit.source_zero_iff L hL ho i j hij
  intro r hr t ht
  exact pion_period_specializes L i j r t

end
end YMEYM.DiskActualPeriodSpecialization
