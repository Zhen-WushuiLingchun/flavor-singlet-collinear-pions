import YMEYM.KLTFiniteSupport20261008

/-! The finite original convention q=B and the paper convention S=2B are
kept separate. The R71 parameter a equals twice the full-S parameter lambda.
The period has degree two at singular endpoints as well: the factor four is
derived on a genuine regular Laurent deformation and then specialized. -/
noncomputable section
namespace YMEYM.KLTHalfFullContinuation20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.FinitePairQuotient20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGActualReference20261008
open YMEYM.BGRawPhase20261008 YMEYM.DiskPeriodBG YMEYM.DiskKernelRows
open YMEYM.DiskPeriodHomogeneity YMEYM.KLTRegularDomain20261008
open YMEYM.KLTPolynomialContinuation20261008 YMEYM.KLTFiniteSupport20261008
open YMEYM.BGRightCut140 YMEYM.ChiralSoftRegular YMEYM.CayleySoftRegular
open YMEYM.ActualPeriodCutPath146 YMEYM.GenericZeroRootDeformation147

theorem rawBasisKernel_double {m : ℕ} (q : CommonParameter m) (γ δ : List ℕ)
    (hγ : γ ∈ columns (m+3)) :
    rawBasisKernel ((2:ℂ) • q) γ δ = (2:ℂ)^m * rawBasisKernel q γ δ := by
  have hl := (List.mem_permutations'.mp hγ).length_eq
  simp only [hardLabels,List.length_range',show m+3-3=m by omega] at hl
  rw [rawBasisKernel,bgTable_smul,Smat_scale,hl,rawBasisKernel]
  ring

/-- This equality holds at every endpoint table, not just the regular
ones used to derive it. Legal basis membership remains explicit. -/
theorem actual083_double_endpoint {m : ℕ} (hm : 0 < m) (s : ℕ → ℕ → ℂ)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (scaleTable 2 s) β δ =
      4 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) s β δ := by
  obtain ⟨q,hq⟩ := regularDomain_nonempty hm
  let u := bgTable (totalZeroTableMap m q)
  let p := affineTable s u
  have hu : YMEYM.DiskLeadingInsertion.Regular u (1 :: β) :=
    regularDomain_BG_basis_regular q hq β hβ
  have hr : YMEYM.DiskLeadingInsertion.Regular (laurentTable p) (1 :: β) := by
    intro T hT hT2
    exact mass_affine_ne_zero s u T (hu T hT hT2)
  have hr2 : YMEYM.DiskLeadingInsertion.Regular
      (scaleTable (2:LaurentSeries ℂ) (laurentTable p)) (1 :: β) := by
    intro T hT hT2
    rw [sA_scale]
    exact mul_ne_zero (by norm_num) (hr T hT hT2)
  have hb := (List.mem_permutations'.mp hβ).length_eq
  simp only [hardLabels,List.length_range'] at hb
  have he : YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
      (scaleTable 2 (laurentTable p)) β δ =
      4 * YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
        (laurentTable p) β δ := by
    rw [YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega)
        _ _ _ hβ hδ hr2,
      YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega)
        _ _ _ hβ hδ hr,
      P2BG_scale (2:LaurentSeries ℂ) (by norm_num) _ _ _ _ hb]
    norm_num
  have hs : Specializes
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
        (laurentTable p) β δ)
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) s β δ) := by
    apply YMEYM.DiskActualPeriodSpecialization.actual_period_specializes
    intro i j
    refine ⟨p i j,rfl,?_⟩
    simp [p,affineTable]
  have hs2 : Specializes
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
        (scaleTable 2 (laurentTable p)) β δ)
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (scaleTable 2 s) β δ) := by
    apply YMEYM.DiskActualPeriodSpecialization.actual_period_specializes
    intro i j
    refine ⟨PowerSeries.C 2 * p i j,?_,?_⟩
    · have h2 : inclusion (PowerSeries.C (2:ℂ)) = (2:LaurentSeries ℂ) :=
        map_ofNat (inclusion.comp PowerSeries.C) 2
      simp only [map_mul,h2,scaleTable,laurentTable]
    · simp [p,affineTable,scaleTable]
  have hc : Specializes (4:LaurentSeries ℂ) (4:ℂ) :=
    ⟨PowerSeries.C 4,map_ofNat (inclusion.comp PowerSeries.C) 4,by simp⟩
  rw [he] at hs2
  exact specializes_unique hs2 (specializes_mul hc hs)

theorem actual083_fullMandelstam_endpoint {m : ℕ} (hm : 0 < m) (q : CommonParameter m)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (fullMandelstamTable q) β δ =
      4 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable q) β δ := by
  rw [fullMandelstamTable,bgTable_smul]
  exact actual083_double_endpoint hm (bgTable q) β δ hβ hδ

/-- In paper coordinates, four times the half-table continued KLT value
equals zeta2 times the full-table P2. A real momentum adapter supplies hag;
it is not an assumption of a desired disk/BG or endpoint period identity. -/
theorem half_KLT_continued_paper_full_endpoint {m : ℕ} (hm : 0 < m)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (q : CommonParameter m) (htotal : ∑ ab, q ab = 0) (S : ℕ → ℕ → ℂ)
    (hag : AgreeOn (fullMandelstamTable q) S (domainWord m)) :
    4 * MvPolynomial.eval (fun ab : FreePair m => q ab.val) (continuedPolynomial m β δ) =
      riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) S β δ := by
  rw [actualKLT_continued_original_endpoint hm β δ hβ hδ q htotal,
    ← actual083_finite_table_congr hm (fullMandelstamTable q) S β δ hβ hδ hag,
    actual083_fullMandelstam_endpoint hm q β δ hβ hδ]
  ring

end YMEYM.KLTHalfFullContinuation20261008
