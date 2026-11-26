import YMEYM.BGRawPhase20261008
import YMEYM.BGRecursiveLowerDictionary20261008
import YMEYM.ActualPeriodRegular138
import YMEYM.BGFullCut167
import YMEYM.BGIntervalLocality172
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Literal BG reference homogeneity, q versus full S=2q, canonical word
ordering and 083 reference contraction. These theorems do not identify the
original chamber integral with BG. The actual recursive suffix cut is reused
with its explicit regularity hypotheses; arbitrary interior root rotation
and the original-integral comparison remain separate obligations. -/
noncomputable section
namespace YMEYM.BGActualReference20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.BGRawPhase20261008 YMEYM.BGRecursiveLowerDictionary20261008
open YMEYM.DiskPeriodBG YMEYM.DiskKernelRows YMEYM.DiskPeriodHomogeneity
open YMEYM.BGRightCut140 YMEYM.CayleySoftRegular YMEYM.ChiralSoftRegular

/-- Labels of the literal Fin array are exactly 1,...,m+2 in inorder. -/
theorem ofFn_finiteLabel (m : ℕ) : List.ofFn (@finiteLabel m) = domainWord m := by
  apply List.ext_getElem
  · simp [domainWord]
  · intro i hi hj
    simp only [List.getElem_ofFn, domainWord, List.getElem_range', finiteLabel]
    omega

theorem domainWord_finite_map (m : ℕ) :
    (List.finRange (m+2)).map finiteLabel = domainWord m := by
  rw [← List.ofFn_eq_map, ofFn_finiteLabel]

theorem integrandWord_perm {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) :
    (integrandWord Q).Perm (domainWord m) := by
  simpa only [integrandWord, Function.comp_def, ofFn_finiteLabel] using
    Q.ofFn_comp_perm (@finiteLabel m)

theorem domainWord_nodup (m : ℕ) : (domainWord m).Nodup := by
  rw [← ofFn_finiteLabel]
  exact List.nodup_ofFn_ofInjective finiteLabel_injective

/-- Homogeneity is inherited from the ACTUAL two-component BG recursion. -/
theorem rawBGPair_smul {m : ℕ} (c : ℂ) (hc : c ≠ 0) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    rawBGPair (c • q) Q =
      (c^(-(m:ℤ)) * (rawBGPair q Q).1, c^(2-(m:ℤ)) * (rawBGPair q Q).2) := by
  have hn := numer_scale c hc (bgTable q) (domainWord m) (integrandWord Q)
  have h0 : 2-((domainWord m).length:ℤ) = -(m:ℤ) := by simp only [domainWord,List.length_range', Nat.cast_add, Nat.cast_ofNat]; omega
  have h2 : 4-((domainWord m).length:ℤ) = 2-(m:ℤ) := by simp only [domainWord,List.length_range', Nat.cast_add, Nat.cast_ofNat]; omega
  rw [rawBGPair, bgTable_smul, hn, h0, h2, rawBGPair]
  apply Prod.ext <;> dsimp <;> ring

theorem rawBGCoefficient_smul {m : ℕ} (c : ℂ) (hc : c ≠ 0) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    rawBGCoefficient (c • q) Q w = c^((w.val:ℤ)-(m:ℤ)) * rawBGCoefficient q Q w := by
  have hn := rawBGPair_smul c hc q Q
  fin_cases w
  · simpa only [rawBGCoefficient, Fin.val_zero, ite_true, Int.natCast_zero, zero_sub]
      using congrArg Prod.fst hn
  · simp [rawBGCoefficient]
  · change riemannZeta 2 * (rawBGPair (c • q) Q).2 =
      c^(2-(m:ℤ)) * (riemannZeta 2 * (rawBGPair q Q).2)
    rw [hn]
    ring

/-- Exact original KN parameter map for full physical S=2q: the R71
parameter is alpha/2, not a silently renamed alpha. -/
theorem alpha_half_full_table {m : ℕ} (alpha : ℂ) (q : CommonParameter m) :
    alpha • q = (alpha/2) • ((2:ℂ) • q) := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem arrayKN_alpha_half_full {m : ℕ} (alpha : ℂ) (q : CommonParameter m)
    (z : CommonPoint m → ℝ) :
    arrayKN (alpha • q) z = arrayKN ((alpha/2) • ((2:ℂ) • q)) z := by
  rw [alpha_half_full_table]

/-- The ORIGINAL chamber period uses exactly the same parameter map,
by equality of its literal integrand parameters. -/
theorem originalPeriod_alpha_half_full {m : ℕ} (alpha : ℂ) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    YMEYM.ActualPeriodTransport20261007.actualPeriod (alpha • q) Q =
      YMEYM.ActualPeriodTransport20261007.actualPeriod ((alpha/2) • ((2:ℂ) • q)) Q := by
  rw [alpha_half_full_table]

/-- Exact normalized-period conversion: alpha^m contributes 2^m when
full S=2q is used at alpha/2. This does not assume any BG comparison. -/
theorem normalizedOriginal_half_full {m : ℕ} (alpha : ℂ) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    alpha^m * YMEYM.ActualPeriodTransport20261007.actualPeriod (alpha • q) Q =
      (2:ℂ)^m * ((alpha/2)^m *
        YMEYM.ActualPeriodTransport20261007.actualPeriod ((alpha/2) • ((2:ℂ) • q)) Q) := by
  rw [originalPeriod_alpha_half_full]
  have hp : alpha^m = (2:ℂ)^m * (alpha/2)^m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hp]
  ring

/-- Weight w has degree w-m, so full-S substitution has exactly this factor. -/
theorem raw_fullMandelstam_scaling {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    rawBGCoefficient ((2:ℂ) • q) Q w =
      (2:ℂ)^((w.val:ℤ)-(m:ℤ)) * rawBGCoefficient q Q w :=
  rawBGCoefficient_smul 2 (by norm_num) q Q w

/-- The standard finite canonical PT word starts at the last finite point. -/
def canonicalQ (m : ℕ) : Equiv.Perm (CommonPoint m) := (finRotate (m+2)).symm

theorem canonical_integrandWord (m : ℕ) :
    integrandWord (canonicalQ m) = (m+2) :: List.range' 1 (m+1) := by
  have h0 : canonicalQ m 0 = Fin.last (m+1) := by
    exact (finRotate (m+2)).symm_apply_eq.mpr finRotate_last.symm
  have ht : ∀ i : Fin (m+1), canonicalQ m i.succ = i.castSucc := by
    intro i
    apply (finRotate (m+2)).symm_apply_eq.mpr
    exact (finRotate_of_lt i.isLt).symm
  rw [integrandWord, List.ofFn_succ]
  simp only [h0, finiteLabel, Fin.val_last, ht, Fin.val_castSucc]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_range']
    omega

theorem canonical_domainWord (m : ℕ) :
    domainWord m = 1 :: hardLabels (m+3) ++ [m+2] := by
  simp only [domainWord, hardLabels, show m+3-3=m by omega]
  rw [show m+2=(m+1)+1 by omega, List.range'_succ, List.range'_concat]
  simp [Nat.add_comm,Nat.add_left_comm]

/-- Literal 029 Z0/Z2 ordering for the canonical domain and finite PT word. -/
theorem canonical_rawBGPair (m : ℕ) (q : CommonParameter m) :
    rawBGPair q (canonicalQ m) =
      (rawPhase m * Z0 (m+3) (bgTable q) (hardLabels (m+3)) (hardLabels (m+3)),
       rawPhase m * Z2 (m+3) (bgTable q) (hardLabels (m+3)) (hardLabels (m+3))) := by
  rw [rawBGPair, canonical_domainWord, canonical_integrandWord]
  have hw : List.range' 1 (m+1) = 1 :: hardLabels (m+3) := by
    simp only [hardLabels, show m+3-3=m by omega]
    rw [List.range'_succ]
  rw [hw]
  simp only [Z0, Z2, show m+3-1=m+2 by omega]

/-- 083's continuation equals the literal signed-reference contraction on
its accepted BG regular domain. No original integral is a premise or conclusion. -/
theorem reference_KLT_eq_actual083 {m : ℕ} (hm : 0 < m) (q : CommonParameter m)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (hr : YMEYM.DiskLeadingInsertion.Regular (bgTable q) (1 :: β)) :
    ((columns (m+3)).map fun γ =>
      (rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable q) β γ) *
        rawBasisKernel q γ δ).sum =
      riemannZeta 2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable q) β δ := by
  rw [raw_reference_KLT,
    YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega) _ _ _ hβ hδ hr]

/-- Actual BG regularity is preserved by the same nonzero pair scaling;
no second regular-domain hypothesis is needed. -/
theorem bg_regular_smul {m : ℕ} (c : ℂ) (hc : c ≠ 0) (q : CommonParameter m)
    (A : List ℕ) (hr : YMEYM.DiskLeadingInsertion.Regular (bgTable q) A) :
    YMEYM.DiskLeadingInsertion.Regular (bgTable (c • q)) A := by
  intro T hT hlen
  rw [bgTable_smul, sA_scale]
  exact mul_ne_zero hc (hr T hT hlen)

/-- In the same original pair convention the continued KLT reference has
exact degree two on its derived regular domain. -/
theorem actual083_smul_on_regular {m : ℕ} (c : ℂ) (hc : c ≠ 0) (hm : 0 < m)
    (q : CommonParameter m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (hr : YMEYM.DiskLeadingInsertion.Regular (bgTable q) (1 :: β)) :
    YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable (c • q)) β δ =
      c^2 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable q) β δ := by
  have hrc := bg_regular_smul c hc q (1 :: β) hr
  have hb : β.length = m+3-3 := by
    have hp := List.mem_permutations'.mp hβ
    simpa only [hardLabels, List.length_range'] using hp.length_eq
  rw [YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega) _ _ _ hβ hδ hrc,
    YMEYM.ActualPeriodRegular138.actual_period_eq_BG_on_regular (m+3) (by omega) _ _ _ hβ hδ hr,
    bgTable_smul, P2BG_scale c hc _ _ _ _ hb]

/-- Consequently the factor four for full physical S=2q is literal. -/
theorem actual083_fullMandelstam_on_regular {m : ℕ} (hm : 0 < m) (q : CommonParameter m)
    (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3))
    (hr : YMEYM.DiskLeadingInsertion.Regular (bgTable q) (1 :: β)) :
    YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (fullMandelstamTable q) β δ =
      4 * YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3) (bgTable q) β δ := by
  simpa only [fullMandelstamTable, show (2:ℂ)^2=4 by norm_num] using
    actual083_smul_on_regular (2:ℂ) (by norm_num) hm q β δ hβ hδ hr

/-- Truncated raw reference coefficients of an actual BG pair. Weight one
is literally zero in this reference, rather than removed from a general
Peano multiplication rule. -/
def referenceJet (m : ℕ) (a : ℂ × ℂ) : Fin 3 → ℂ :=
  fun w => if w.val=0 then rawPhase m*a.1 else
    if w.val=1 then 0 else riemannZeta 2*rawPhase m*a.2

theorem rawBGCoefficient_referenceJet {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) :
    rawBGCoefficient q Q = referenceJet m (numer (bgTable q) (domainWord m) (integrandWord Q)) := by
  funext w
  fin_cases w <;> simp [rawBGCoefficient,rawBGPair,referenceJet,mul_assoc]

/-- The actual BG truncated product has the SAME full w2 convolution as
Peano multiplication; the w1 cross term is retained in the theorem type.
Its vanishing is derived only for the literal two-component BG reference. -/
theorem referenceJet_cut_convolution {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (a b : ℂ × ℂ) :
    referenceJet (e+h-1) (truncatedProduct a b) 0 = referenceJet (h-1) a 0 * referenceJet (e-1) b 0 ∧
    referenceJet (e+h-1) (truncatedProduct a b) 1 =
      referenceJet (h-1) a 0 * referenceJet (e-1) b 1 + referenceJet (h-1) a 1 * referenceJet (e-1) b 0 ∧
    referenceJet (e+h-1) (truncatedProduct a b) 2 =
      referenceJet (h-1) a 0 * referenceJet (e-1) b 2 + referenceJet (h-1) a 1 * referenceJet (e-1) b 1 +
        referenceJet (h-1) a 2 * referenceJet (e-1) b 0 := by
  constructor
  · change rawPhase (e+h-1)*(a.1*b.1) = (rawPhase (h-1)*a.1)*(rawPhase (e-1)*b.1)
    rw [rawPhase_cut he hh]
    ring
  constructor
  · change (0:ℂ) = (rawPhase (h-1)*a.1)*0 + 0*(rawPhase (e-1)*b.1)
    ring
  · change riemannZeta 2*rawPhase (e+h-1)*(a.1*b.2+a.2*b.1) =
      (rawPhase (h-1)*a.1)*(riemannZeta 2*rawPhase (e-1)*b.2) + 0*0 +
        (riemannZeta 2*rawPhase (h-1)*a.2)*(rawPhase (e-1)*b.1)
    rw [rawPhase_cut he hh]
    ring

/-- Reuse of the accepted ACTUAL recursive suffix cut, now with the exact
original finite-pair endpoint table. All extra sublist masses are explicit;
they are not replaced by an assumed desired residue equality. -/
theorem bg_original_pair_suffix_cut {m : ℕ} (q : CommonParameter m)
    (s : ℕ → ℕ → PowerSeries ℂ) (hs : endpointTable s = bgTable q)
    (I J : List ℕ) (node : ℕ) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (U : PowerSeries ℂ) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (X : List ℕ) (hX : X ≠ []) (hA : (X ++ I).Nodup) (hfresh : node ∉ X ++ I)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length → T.length < (X ++ I).length →
      ¬ T.Perm I → sA (bgTable q) T ≠ 0)
    (Y : List ℕ) (hY : Y ≠ []) :
    SpecPair (scaledPair (sA (laurentTable s) I) (numer (laurentTable s) (X ++ I) (J ++ Y)))
      (truncatedProduct (numer (bgTable q) I J)
        (numer (collapsedTable (bgTable q) I node) (X ++ [node]) (node :: Y))) := by
  have hf := YMEYM.BGFullCut167.numer_pair_suffix_cut s I J node hI2 hJ U hU hcut
    X hX hA hfresh (by simpa only [hs] using hother) Y hY
  simpa only [hs] using hf

/-- Proper first-word intervals suffice for actual recursive numerator
specialization; the complete root mass is deliberately unrestricted. -/
theorem bg_original_pair_proper_interval_regular {m : ℕ} (q : CommonParameter m)
    (s : ℕ → ℕ → PowerSeries ℂ) (hs : endpointTable s = bgTable q)
    (Q : Equiv.Perm (CommonPoint m))
    (hr : YMEYM.BGIntervalLocality172.ProperIntervalRegular (bgTable q) (domainWord m)) :
    SpecPair (numer (laurentTable s) (domainWord m) (integrandWord Q))
      (numer (bgTable q) (domainWord m) (integrandWord Q)) := by
  have hf := YMEYM.BGIntervalLocality172.numer_specializes_proper_interval s
    (domainWord m) (integrandWord Q) (by simpa only [hs] using hr)
  simpa only [hs] using hf

end YMEYM.BGActualReference20261008
