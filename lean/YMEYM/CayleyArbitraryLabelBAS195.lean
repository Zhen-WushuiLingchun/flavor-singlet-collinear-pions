import YMEYM.ActualCayleyBAS156
import YMEYM.PhysicalMassDictionary160

/-!
The actual Cayley numerator lies in the leading BG/KLT column span for any
distinct label word.  The pair table reads the genuine bilinear pairings of
the chosen labelled legs, so no position within a fixed disk source is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.CayleyArbitraryLabelBAS195

open DiskPeriodBG DiskKernelRows DiskAmputatedSine085
open DiskLeadingInsertion DiskWeightedInsertion DiskLeadingCollapse DiskLeadingDuality
open DiskShufflePrimitive ActualPeriodReconstruction137
open MinimalBasis137 DeformedKLT107 KLTArbitraryAnchor106
open ActualCayleyPrimitive153 CayleyRowBCJ152 ActualCayleyBAS156
open PhysicalMassDictionary160

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem subperm_map_any {α β : Type*} {P Q : List α}
    (h : P.Subperm Q) (f : α → β) : (P.map f).Subperm (Q.map f) := by
  obtain ⟨R, hp, hs⟩ := h
  exact ⟨R.map f, hp.map f, hs.map f⟩

/-- The actual Cayley numerator on an arbitrary odd, on-shell label word is
the explicit 156 BG/KLT combination with the physical pair table `2B(kᵢ,kⱼ)`.
The 152 actual row identity supplies BCJ; the 137 uniqueness theorem extends
the 156 minimal-basis calculation to every permutation. -/
theorem actual_cayley_BG_expansion_arbitrary_labels
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (H : List ℕ) (b a : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
        CayleyTrees.prop B T ≠ 0)
    (hregular : ProperRegular (pairTable B k) H)
    (r : List ℕ) (hr : r.Perm H) :
    CayleyTrees.numer B (r.map k) =
      bgCombination B k (pairTable B k) H b a r := by
  let s := pairTable B k
  let f : List ℕ → K := fun W =>
    maskedNumer B k H W - bgCombination B k s H b a W
  have hoddLabel : ∀ T : List ℕ, T.Subperm H → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
      CayleyTrees.prop B (T.map k) ≠ 0 := by
    intro T hT hT3 hTl hTo
    exact hodd (T.map k) (subperm_map_any hT k) (by simpa using hT3)
      (by simpa using hTl) (by simpa using hTo)
  have hcayley : Primitive (maskedNumer B k H) :=
    maskedNumer_primitive B k hsymm H hnd h3 ho hnull hprop hoddLabel
  have hbg : Primitive (bgCombination B k s H b a) :=
    bg_combination_primitive B k s H b a
  have hf : Primitive f := by
    have hneg := DiskWordConvolution.primitive_smul (-1 : K)
      (bgCombination B k s H b a) hbg
    have hsum := DiskCorrectionShuffle.primitive_add
      (maskedNumer B k H)
      (fun W => (-1 : K) * bgCombination B k s H b a W)
      hcayley hneg
    simpa only [f, neg_one_mul, sub_eq_add_neg] using hsum
  have hKK : ∀ U V : List ℕ, (U ++ [b] ++ V).Perm H →
      f (U ++ [b] ++ V) = (-1 : K) ^ U.length *
        ((shuffles U.reverse V).map fun W => f (b :: W)).sum := by
    intro U V _
    exact primitive_front_KK f hf U V b
  have hroot : sA s H = 0 := by
    change sA (pairTable B k) H = 0
    rw [mass_pairTable B k hsymm H hnull]
    exact hprop
  have hBCJ : ∀ x ∈ H, ∀ W : List ℕ, W.Perm (H.erase x) →
      weighted (sp s x) x f W = 0 := by
    intro x hx W hW
    change weighted (sp s x) x
      (fun T => maskedNumer B k H T - bgCombination B k s H b a T) W = 0
    rw [weighted_sub]
    have hwt : ∀ i ∈ W, sp s x i = 2 * B (k i) (k x) := by
      intro i _
      change sp (pairTable B k) x i = 2 * B (k i) (k x)
      rw [sp_pairTable B k hsymm x i, hsymm (k x) (k i)]
    have hcayleyBCJ : weighted (sp s x) x (maskedNumer B k H) W = 0 := by
      rw [weighted_congr_on_word (sp s x)
        (fun i => 2 * B (k i) (k x)) x (maskedNumer B k H) W hwt]
      exact actual_cayley_weighted_BCJ B k H W x
        hsymm hnd h3 ho hx hW hnull hprop hodd
    rw [hcayleyBCJ]
    rw [bg_combination_weighted_zero B k s H b a hnd hb ha hab
      hregular hroot x W]
    simp
  have hbase : ∀ D : List ℕ, D.Perm (middle H b a) →
      f (b :: a :: D) = 0 := by
    intro D hD
    change maskedNumer B k H (b :: a :: D) -
      bgCombination B k s H b a (b :: a :: D) = 0
    rw [bgCombination, ← cayley_basis_expansion B k s H b a
      hnd hb ha hab hregular hD]
    exact sub_self _
  have hzero := ordinary_kk_bcj_minimal_basis_unique s H b a
    hnd (Ne.symm hab) hb ha hregular f hKK hBCJ hbase
  have hz := hzero r hr
  change maskedNumer B k H r - bgCombination B k s H b a r = 0 at hz
  rw [maskedNumer_on_support B k H r hr] at hz
  exact sub_eq_zero.mp hz

end
end YMEYM.CayleyArbitraryLabelBAS195
