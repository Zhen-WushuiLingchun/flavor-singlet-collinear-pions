import YMEYM.BGFullCut167
import YMEYM.BGNonSuffixCut175
import YMEYM.BGCutWordDictionary177
import YMEYM.ActualPeriodRootCut145

set_option autoImplicit false
namespace YMEYM.ActualPeriodGeneralCut176
noncomputable section
open DiskPeriodBG BGRightCut140 CayleySoftRegular ChiralSoftRegular
open BGCutWordDictionary177 DiskKernelRows DiskActualPeriodSpecialization
variable {K : Type*} [Field K]

/-- Literal endpoint residue: the actual two BG numerators on supported
suffixes, zero otherwise. No period or residue input enters this definition. -/
def cutNumer (s₀ : ℕ → ℕ → K) (I J Y B : List ℕ) (a q : ℕ) : K × K :=
  if (B.drop (B.length - I.length)).Perm I then
    truncatedProduct
      (numer s₀ (B.drop (B.length - I.length) ++ [a]) J)
      (numer (collapsedTable s₀ (I ++ [a]) q)
        (B.take (B.length - I.length) ++ [q]) (q :: Y))
  else (0, 0)

/-- Actual numerator residue with both supported and unsupported columns. -/
theorem numer_cut (s : ℕ → ℕ → PowerSeries K)
    (B I J Y : List ℕ) (x a q : ℕ)
    (hI : I ≠ []) (hx : x ∈ B) (hxI : x ∉ I) (hY : Y ≠ [])
    (hA : (B ++ [a]).Nodup) (hq : q ∉ B ++ [a])
    (hJ : J.Perm (I ++ [a]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) (I ++ [a]) = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (B ++ [a]) → 2 ≤ T.length →
      T.length < (B ++ [a]).length → ¬ T.Perm (I ++ [a]) →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair (sA (laurentTable s) (I ++ [a]))
      (numer (laurentTable s) (B ++ [a]) (J ++ Y)))
      (cutNumer (endpointTable s) I J Y B a q) := by
  by_cases hp : (B.drop (B.length - I.length)).Perm I
  · let L := B.take (B.length - I.length)
    let R := B.drop (B.length - I.length)
    have hLR : L ++ (R ++ [a]) = B ++ [a] := by
      rw [← List.append_assoc]
      exact congrArg (fun W => W ++ [a]) (List.take_append_drop _ B)
    have hRI : (R ++ [a]).Perm (I ++ [a]) := hp.append_right [a]
    have hmass := DiskLeadingDuality.sA_perm (laurentTable s) hRI
    have hlen : 2 ≤ (R ++ [a]).length := by
      have hl := hp.length_eq
      have hi := List.length_pos_of_ne_nil hI
      simp only [List.length_append, List.length_singleton]
      dsimp [R]
      omega
    have hL : L ≠ [] := prefix_ne_nil_of_supported B I x hx hxI hp
    have hr := BGFullCut167.numer_pair_suffix_cut s (R ++ [a]) J q hlen
      (hJ.trans hRI.symm) U hU (hmass.trans hcut) L hL
      (hLR.symm ▸ hA) (hLR.symm ▸ hq)
      (by
        intro T hT hT2 hTp hnot
        apply hother T (hLR ▸ hT) hT2 (hLR ▸ hTp)
        intro ht
        exact hnot (ht.trans hRI.symm)) Y hY
    rw [hLR, hmass, collapsedTable_perm (endpointTable s) (R ++ [a])
      (I ++ [a]) q hRI] at hr
    simpa only [cutNumer, ite_eq_left hp] using hr
  · have hz := BGNonSuffixCut175.non_suffix_scaled_numer_specializes_zero_of_sublist
      s (sA (laurentTable s) (I ++ [a])) U B I (J ++ Y) a hA
      (fun he => hp ((suffix_perm_iff B I).mpr he)) hcut hother
    simpa only [cutNumer, ite_eq_right hp] using hz

private theorem regular_along_cut (s : ℕ → ℕ → PowerSeries K) (A I : List ℕ)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist A → 2 ≤ T.length → T.length < A.length →
      ¬ T.Perm I → sA (endpointTable s) T ≠ 0) :
    DiskAmputatedSine085.ProperRegular (laurentTable s) A := by
  intro B hB hlen T hT hT2
  by_cases hp : T.Perm I
  · rw [DiskLeadingDuality.sA_perm _ hp]
    exact cut_channel_ne_zero s I U hU hcut
  · exact ActualPeriodRootCut145.specializes_ne_zero (sA_specializes s T)
      (hother T (hT.trans hB) hT2 (lt_of_le_of_lt hT.length_le hlen) hp)

private theorem column_full_nodup (n : ℕ) (hn : 4 ≤ n) (δ : List ℕ)
    (hδ : δ ∈ columns n) : (1 :: δ ++ [n - 1]).Nodup := by
  have hnd := DiskActualPeriodRepresentative.column_nodup n δ hδ
  have hno := DiskActualPeriodRepresentative.row_no_anchor n δ hδ
  have hlast : n - 1 ∉ δ := by
    intro h
    have hm := List.mem_range'_1.mp ((List.mem_permutations'.mp hδ).mem_iff.mp h)
    omega
  change (1 :: (δ ++ [n - 1])).Nodup
  exact List.nodup_cons.mpr ⟨by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hno h
    · have he := List.mem_singleton.mp h
      omega,
    hnd.append (by simp) (by simpa using hlast)⟩

/-- General marked-channel specialization of the actual polynomial-period
reconstruction. The displayed cutNumer factors are explicit actual BG
objects; this identity still precedes the lower-point matrix cancellation. -/
theorem actual_period_cut_reconstruction [CharZero K]
    (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I J Y : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (h1I : 1 ∉ I) (hY : Y ≠ [])
    (hJ : J.Perm (I ++ [n - 1]))
    (hC : (J ++ Y).Perm (1 :: β ++ [n - 1]))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) (I ++ [n - 1]) = inclusion (PowerSeries.X * U))
    (hroot : sA (laurentTable s) (1 :: β ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA (endpointTable s) T ≠ 0) :
    (cutNumer (endpointTable s) I J Y (1 :: β) (n - 1) q).2 =
      ((columns n).map fun δ => actualPeriod K n (endpointTable s) β δ *
        (cutNumer (endpointTable s) I J Y (1 :: δ) (n - 1) q).1).sum := by
  have hr := regular_along_cut s (1 :: β ++ [n - 1]) (I ++ [n - 1])
    U hU hcut (hother β hβ)
  have hres : ∀ δ ∈ columns n, SpecPair
      (scaledPair (sA (laurentTable s) (I ++ [n - 1]))
        (numer (laurentTable s) (1 :: δ ++ [n - 1]) (J ++ Y)))
      (cutNumer (endpointTable s) I J Y (1 :: δ) (n - 1) q) := by
    intro δ hδ
    have hp : (1 :: δ ++ [n - 1]).Perm (1 :: β ++ [n - 1]) :=
      (((List.mem_permutations'.mp hδ).trans
        (List.mem_permutations'.mp hβ).symm).append_right [n - 1]).cons 1
    exact numer_cut s (1 :: δ) I J Y 1 (n - 1) q hI (by simp) h1I hY
      (column_full_nodup n hn δ hδ) (fun h => hq (hp.mem_iff.mp h))
      hJ U hU hcut (hother δ hδ)
  have hrecon := ActualPeriodReconstruction137.actual_period_reconstruction
    (laurentTable s) n hn β (J ++ Y) hβ hr hroot hC
  have hsum := specializes_sum (columns n)
    (fun δ => actualPeriod (LaurentSeries K) n (laurentTable s) β δ *
      (sA (laurentTable s) (I ++ [n - 1]) *
        (numer (laurentTable s) (1 :: δ ++ [n - 1]) (J ++ Y)).1))
    (fun δ => actualPeriod K n (endpointTable s) β δ *
      (cutNumer (endpointTable s) I J Y (1 :: δ) (n - 1) q).1)
    (fun δ hδ => specializes_mul
      (actual_period_specializes n (laurentTable s) (endpointTable s)
        (fun i j => ⟨s i j, rfl, rfl⟩) β δ) (hres δ hδ).1)
  have heq : sA (laurentTable s) (I ++ [n - 1]) *
      (numer (laurentTable s) (1 :: β ++ [n - 1]) (J ++ Y)).2 =
      ((columns n).map fun δ => actualPeriod (LaurentSeries K) n (laurentTable s) β δ *
        (sA (laurentTable s) (I ++ [n - 1]) *
          (numer (laurentTable s) (1 :: δ ++ [n - 1]) (J ++ Y)).1)).sum := by
    rw [hrecon, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro δ _
    ring
  rw [← heq] at hsum
  exact BGRightCut140.specializes_unique (hres β hβ).2 hsum

end
end YMEYM.ActualPeriodGeneralCut176
