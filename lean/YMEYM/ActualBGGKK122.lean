import YMEYM.BraidedDifferenceWard113
import YMEYM.BraidedLastLetterUniqueness109
import YMEYM.WardPrefixBridge110

/-! The finite generalized KK equality from the actual 101 extension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YMEYM.ActualBGGKK122

open YMEYM.TruncatedPhase095 YMEYM.BraidedDynkin099
open YMEYM.BraidedExtension101 YMEYM.BraidedShuffleCoefficient102
open YMEYM.BraidedPhaseDictionary111 YMEYM.BraidedDifferenceWard113
open YMEYM.BraidedLastLetter109 YMEYM.CayleyRowIdentity
open YMEYM.DiskPeriodBG

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local instance propDecidable117 (p : Prop) : Decidable p := Classical.propDecidable p

theorem anchor_perm_erase (L W : List ℕ) (a : ℕ)
    (ha : a ∈ L) (hW : (W ++ [a]).Perm L) :
    W.Perm (L.erase a) := by
  have hrot : (W ++ [a]).Perm (a :: W) := by
    change (W ++ [a]).Perm ([a] ++ W)
    exact List.perm_append_comm
  have hLa : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  have h : (a :: W).Perm (a :: L.erase a) := hrot.symm.trans (hW.trans hLa)
  exact h.cons_inv

/-- The exact R3 equality `f = g` on every legal word. The conclusion is
derived from 109 uniqueness, not supplied as a hypothesis. -/
theorem reduce_f_eq_g (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L : List ℕ)
    (hL : L.Nodup) (ha : a ∈ L)
    (hreg : YMEYM.DiskLeadingInsertion.Regular s (L.erase a))
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum (phase s) true i f [] W = 0 ∧
      insertionSum (phase s) false i f [] W = 0) :
    ∀ w, w.Perm L → reduce K (f w) =
      reduce K (g (phase s) a f L w) := by
  have hAnchor : ∀ W, (W ++ [a]).Perm L →
      difference s a f L (W ++ [a]) = 0 := by
    intro W hW
    exact difference_anchor_last s a f L W hL (anchor_perm_erase L W a ha hW)
  have hCS := difference_CS_ward s a f L hL ha hWard
  have hCos : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      CosWard s i (difference s a f L) W := by
    intro i hi hia W hW
    simpa only [CosWard, BraidedLastLetter109.pref,
      BraidedDifferenceWard113.pref] using (hCS i hi hia W hW).1
  have hSine : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      SineWard s i (difference s a f L) W := by
    intro i hi hia W hW
    simpa only [SineWard, BraidedLastLetter109.pref,
      BraidedDifferenceWard113.pref] using (hCS i hi hia W hW).2
  have hzero := lastLetterUniqueness s L a hL ha
    (difference s a f L) hAnchor hCos hSine hreg
  intro w hw
  have hh := hzero w hw
  simp only [difference, map_sub] at hh
  exact sub_eq_zero.mp hh

theorem reduce_list_sum {α : Type*} (xs : List α) (F : α → R4 K) :
    reduce K ((xs.map F).sum) =
      (xs.map fun x => reduce K (F x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- 096(GKK) in R3, for the literal q-Dynkin extension and actual q4/q3
phases. The filtered permutation list is the exact positional shuffle set. -/
theorem generalized_KK_R3 (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L U V : List ℕ)
    (hL : L.Nodup) (ha : a ∈ L)
    (hreg : YMEYM.DiskLeadingInsertion.Regular s (L.erase a))
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum (phase s) true i f [] W = 0 ∧
      insertionSum (phase s) false i f [] W = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    reduce K (f (U ++ [a] ++ V)) =
      ((-1 : R3 K) ^ V.length * q3 K ((V.map (sp s a)).sum)) *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          q3 K (inversionExponent s P U V) *
            reduce K (f (P ++ [a]))).sum := by
  have hfg := reduce_f_eq_g s a f L hL ha hreg hWard
    (U ++ [a] ++ V) hword
  have hUV : (U ++ [a] ++ V).Nodup := hword.nodup_iff.mpr hL
  rw [hfg, g_coefficient_F_filtered s a f L U V hL hUV]
  rw [map_mul, map_mul, map_pow, map_neg,
    reduce_q4_eq_q3, reduce_list_sum]
  simp only [map_one, map_mul, reduce_q4_eq_q3]

/-- The 110 Ward rows for the actual 029 amputated BG numerator, translated
to the 111 unit-valued phase used by the finite q-Dynkin extension. -/
theorem actual_BG_two_sign_Ward (s : ℕ → ℕ → K) (B : List ℕ)
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) (i : ℕ) (W : List ℕ) :
    insertionSum (phase s) true i
      (YMEYM.DiskAmputatedWard110.actualF s B) [] W = 0 ∧
    insertionSum (phase s) false i
      (YMEYM.DiskAmputatedWard110.actualF s B) [] W = 0 := by
  constructor
  · change insertionSum (YMEYM.WardPrefixBridge110.pairPhase s) true i
        (YMEYM.DiskAmputatedWard110.actualF s B) [] W = 0
    exact (YMEYM.WardPrefixBridge110.actualWard_eq_insertionSum
      s true i B W).symm.trans
      (YMEYM.DiskAmputatedWard110.actual_ward_plus s i B W hproper hroot)
  · change insertionSum (YMEYM.WardPrefixBridge110.pairPhase s) false i
        (YMEYM.DiskAmputatedWard110.actualF s B) [] W = 0
    exact (YMEYM.WardPrefixBridge110.actualWard_eq_insertionSum
      s false i B W).symm.trans
      (YMEYM.DiskAmputatedWard110.actual_ward_minus s i B W hproper hroot)

/-- The actual amputated BG numerator obeys finite generalized KK through
degree two. The whole-word root is zero and is never inverted. -/
theorem actual_BG_generalized_KK_R3 (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (haway : YMEYM.DiskLeadingInsertion.Regular s (L.erase a))
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    reduce K (YMEYM.DiskAmputatedWard110.actualF s B (U ++ [a] ++ V)) =
      ((-1 : R3 K) ^ V.length * q3 K ((V.map (sp s a)).sum)) *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          q3 K (inversionExponent s P U V) *
            reduce K (YMEYM.DiskAmputatedWard110.actualF s B (P ++ [a]))).sum := by
  apply generalized_KK_R3 s a
    (YMEYM.DiskAmputatedWard110.actualF s B) L U V hL ha haway
  · intro i _ _ W _
    exact actual_BG_two_sign_Ward s B hproper hroot i W
  · exact hword

/-- Explicit 029 normalization after reducing `R4` to `R3`. -/
theorem actual_BG_reduced (s : ℕ → ℕ → K) (B W : List ℕ) :
    reduce K (YMEYM.DiskAmputatedWard110.actualF s B W) =
      const3 K (numer s W B).1 -
        z3 K ^ 2 * const3 K ((numer s W B).2 / 6) := by
  simp only [YMEYM.DiskAmputatedWard110.actualF, map_sub, map_mul,
    map_pow, reduce_const, reduce_z]

/-- The same actual theorem with every surviving coefficient displayed.
The `-N₂/6` term is literal, rather than an inferred normalization. -/
theorem actual_BG_generalized_KK_explicit (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (haway : YMEYM.DiskLeadingInsertion.Regular s (L.erase a))
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    (const3 K (numer s (U ++ [a] ++ V) B).1 -
      z3 K ^ 2 * const3 K ((numer s (U ++ [a] ++ V) B).2 / 6)) =
      ((-1 : R3 K) ^ V.length * q3 K ((V.map (sp s a)).sum)) *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          q3 K (inversionExponent s P U V) *
            (const3 K (numer s (P ++ [a]) B).1 -
              z3 K ^ 2 * const3 K ((numer s (P ++ [a]) B).2 / 6))).sum := by
  simpa only [actual_BG_reduced] using
    actual_BG_generalized_KK_R3 s a B L U V hL ha haway hproper hroot hword

end
end YMEYM.ActualBGGKK122
