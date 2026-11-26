import YMEYM.KLTPolynomialContinuation20261008
import YMEYM.GenericZeroRootDeformation147

/-! The continued 083 period on legal basis words depends only on the finite
table entries used by those words, even when their masses vanish. The proof
uses a genuine regular affine Laurent deformation and polynomial specialization.
It never applies a regular BG theorem to a singular endpoint. -/
noncomputable section
namespace YMEYM.KLTFiniteSupport20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open YMEYM.ActualPeriodTransport20261007 YMEYM.FinitePairQuotient20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGActualReference20261008
open YMEYM.KLTFiniteWords20261008 YMEYM.KLTRegularDomain20261008
open YMEYM.KLTPolynomialContinuation20261008
open YMEYM.DiskPeriodBG YMEYM.DiskKernelRows YMEYM.BGRightCut140
open YMEYM.ChiralSoftRegular YMEYM.CayleySoftRegular
open YMEYM.ActualPeriodCutPath146 YMEYM.GenericZeroRootDeformation147

variable {K : Type*} [Field K]

theorem numer_field_congr (s t : ℕ → ℕ → K) (A B : List ℕ) (h : AgreeOn s t A) :
    numer s A B = numer t A B := by
  exact numerAux_congr_on s t (phi s) (phi t) A B h
    (fun U V hU => phi_congr_on s t U V (agreeOn_sublist s t A U h hU))

theorem SrecAux_congr_on (s t : ℕ → ℕ → K) (D : List ℕ) (h : AgreeOn s t D)
    (h1 : 1 ∈ D) (A B : List ℕ) (hA : A ⊆ D) (hB : B ⊆ D) :
    SrecAux s A B = SrecAux t A B := by
  induction A generalizing B with
  | nil => rfl
  | cons j A ih =>
    have hj : j ∈ D := hA List.mem_cons_self
    have hAt : A ⊆ D := fun i hi => hA (List.mem_cons_of_mem j hi)
    have hBt : B.erase j ⊆ D := fun i hi => hB (List.mem_of_mem_erase hi)
    have hm : ((B.take (B.idxOf j)).map (fun b => sp s b j)).sum =
        ((B.take (B.idxOf j)).map (fun b => sp t b j)).sum := by
      congr 1
      apply List.map_congr_left
      intro b hb
      exact h b (hB ((List.take_sublist _ _).mem hb)) j hj
    simp only [SrecAux,h 1 h1 j hj,hm,ih _ hAt hBt]

theorem P2BG_finite_congr {m : ℕ} (s t : ℕ → ℕ → K) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (hag : AgreeOn s t (domainWord m)) :
    P2BG (m+3) s β δ = P2BG (m+3) t β δ := by
  unfold P2BG
  congr 1
  apply List.map_congr_left
  intro γ hγ
  have hrow : AgreeOn s t (1 :: β ++ [m+2]) := by
    intro i hi j hj
    exact hag i ((basis_domain_perm β hβ).mem_iff.mp hi)
      j ((basis_domain_perm β hβ).mem_iff.mp hj)
  have hn := numer_field_congr s t _ ((m+2)::1::γ) hrow
  have hsub (L : List ℕ) (hL : L ∈ columns (m+3)) : L ⊆ domainWord m := by
    intro i hi
    exact (basis_domain_perm L hL).mem_iff.mp (by simp [hi])
  have hh1 : 1 ∈ domainWord m := by simp [domainWord]
  have hk := SrecAux_congr_on s t (domainWord m) hag hh1 γ.reverse δ
    (by intro i hi; exact hsub γ hγ (List.mem_reverse.mp hi)) (hsub δ hδ)
  simp only [Z2,Smat,Srec,show m+3-1=m+2 by omega,hn,hk]

theorem affine_laurent_agree (s t u : ℕ → ℕ → K) (D : List ℕ)
    (hag : AgreeOn s t D) :
    AgreeOn (laurentTable (affineTable s u)) (laurentTable (affineTable t u)) D := by
  intro i hi j hj
  have hs (a : ℕ → ℕ → K) : laurentTable (affineTable a u) =
      fun i j => (inclusion.comp PowerSeries.C) (a i j) +
        inclusion (PowerSeries.X : PowerSeries K) * (inclusion.comp PowerSeries.C) (u i j) := by
    funext i j
    simp [laurentTable,affineTable]
  rw [hs s,hs t,sp_linear_map,sp_linear_map,hag i hi j hj]

/-- Exact finite-entry locality of 083 at arbitrary, including singular,
endpoints. No regularity is imposed on either endpoint table. -/
theorem actual083_finite_table_congr {m : ℕ} (hm : 0 < m)
    (s t : ℕ → ℕ → ℂ) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (hag : AgreeOn s t (domainWord m)) :
    YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) s β δ =
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) t β δ := by
  obtain ⟨q,hq⟩ := regularDomain_nonempty hm
  let u := bgTable (totalZeroTableMap m q)
  have hu : YMEYM.DiskLeadingInsertion.Regular u (1 :: β) :=
    regularDomain_BG_basis_regular q hq β hβ
  have hreg (a : ℕ → ℕ → ℂ) :
      YMEYM.DiskLeadingInsertion.Regular (laurentTable (affineTable a u)) (1 :: β) := by
    intro T hT hT2
    exact mass_affine_ne_zero a u T (hu T hT hT2)
  have he : YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
      (laurentTable (affineTable s u)) β δ =
    YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
      (laurentTable (affineTable t u)) β δ := by
    rw [YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega)
      _ _ _ hβ hδ (hreg s),
      YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega)
      _ _ _ hβ hδ (hreg t)]
    exact P2BG_finite_congr _ _ β δ hβ hδ (affine_laurent_agree s t u _ hag)
  have hspec (a : ℕ → ℕ → ℂ) : Specializes
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod (LaurentSeries ℂ) (m+3)
        (laurentTable (affineTable a u)) β δ)
      (YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) a β δ) := by
    apply YMEYM.DiskActualPeriodSpecialization.actual_period_specializes
    intro i j
    refine ⟨(affineTable a u) i j,rfl,?_⟩
    simp [affineTable]
  have hs := hspec s
  rw [he] at hs
  exact specializes_unique hs (hspec t)

/-- The endpoint may be represented by an actual physical Nat table rather
than the algebraic zero extension. Its finite entries must be matched
literally, including the zero diagonal. A separate momentum adapter supplies
these hypotheses from masslessness and conservation. -/
theorem actualKLT_continued_finite_table_endpoint {m : ℕ} (hm : 0 < m)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (q : CommonParameter m) (htotal : ∑ ab, q ab = 0) (s : ℕ → ℕ → ℂ)
    (hag : AgreeOn (bgTable q) s (domainWord m)) :
    MvPolynomial.eval (fun ab : FreePair m => q ab.val) (continuedPolynomial m β δ) =
      riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) s β δ := by
  rw [actualKLT_continued_original_endpoint hm β δ hβ hδ q htotal,
    actual083_finite_table_congr hm (bgTable q) s β δ hβ hδ hag]

end YMEYM.KLTFiniteSupport20261008
