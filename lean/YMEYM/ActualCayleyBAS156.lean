import YMEYM.CayleyRowBCJ152
import YMEYM.ActualPeriodReconstruction137
import YMEYM.DiskAmputatedLeading105
import YMEYM.DiskLeadingCollapse

/-! The actual Cayley on-shell numerator expanded in leading amputated BG
columns. The coefficients use the proved 106/107 inverse, and the extension
from the basis uses the ordinary KK/BCJ uniqueness theorem of 137. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.ActualCayleyBAS156

open DiskPeriodBG DiskKernelRows DiskAmputatedSine085
open DiskLeadingInsertion
open DiskWeightedInsertion DiskLeadingCollapse DiskLeadingDuality
open DiskShufflePrimitive ActualPeriodReconstruction137
open MinimalBasis137 DeformedKLT107 KLTArbitraryAnchor106
open ActualCayleyPrimitive153 CayleyRowBCJ152

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The permutation alphabet after removing the two distinct basis anchors. -/
def middle (H : List ℕ) (b a : ℕ) : List ℕ := (H.erase b).erase a

/-- The coefficient vector obtained by applying the actual momentum kernel
to the actual Cayley numerator on the minimal basis `b :: a :: D`. -/
def cayleyCoefficient (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ) (γ : List ℕ) : K :=
  -(((middle H b a).permutations').map fun D =>
    SrecAt s a γ D * maskedNumer B k H (b :: a :: D)).sum

/-- Explicit finite combination of actual leading BG numerator columns. -/
def bgCombination (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ) (W : List ℕ) : K :=
  (((middle H b a).permutations').map fun γ =>
    cayleyCoefficient B k s H b a γ *
      (DiskPeriodBG.numer s W (a :: γ ++ [b])).1).sum

omit [Field K] [CharZero K] in
private theorem middle_mem (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) (ha : a ∈ H) (hab : a ≠ b) : a ∈ H.erase b := by
  classical
  exact (hnd.mem_erase_iff).mpr ⟨hab, ha⟩

omit [Field K] [CharZero K] in
private theorem basis_word_perm (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    {D : List ℕ} (hD : D.Perm (middle H b a)) :
    (b :: a :: D).Perm H := by
  classical
  have hae : a ∈ H.erase b := middle_mem H b a hnd ha hab
  exact ((hD.cons a).cons b).trans
    (((List.perm_cons_erase hae).symm.cons b).trans
      (List.perm_cons_erase hb).symm)

omit [Field K] [CharZero K] in
private theorem column_word_perm (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    {γ : List ℕ} (hγ : γ.Perm (middle H b a)) :
    (a :: γ ++ [b]).Perm H := by
  have hrot : (a :: γ ++ [b]).Perm (b :: a :: γ) := by
    simpa only [List.cons_append, List.singleton_append, List.nil_append] using
      (List.perm_append_comm (l₁ := a :: γ) (l₂ := [b]))
  exact hrot.trans (basis_word_perm H b a hnd hb ha hab hγ)

omit [Field K] [CharZero K] in
private theorem middle_not_mem_a (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) : a ∉ middle H b a :=
  (hnd.erase b).not_mem_erase

omit [Field K] [CharZero K] in
private theorem middle_not_mem_b (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) : b ∉ middle H b a := by
  intro hb
  exact hnd.not_mem_erase
    ((List.erase_sublist (l := H.erase b) (a := a)).subset hb)

/-- The exact basis matrix is the negative BG current matrix in the
orientation used by the proved 106 recursive KLT inverse. -/
theorem basis_numer_eq_neg_phi (s : ℕ → ℕ → K)
    (H : List ℕ) (b a : ℕ) (hnd : H.Nodup) (hab : a ≠ b)
    {D γ : List ℕ} (hγ : γ.Perm (middle H b a)) :
    (DiskPeriodBG.numer s (b :: a :: D) (a :: γ ++ [b])).1 =
      -(phi s (a :: D) (a :: γ)).1 := by
  have haγ : a ∉ γ := fun h => middle_not_mem_a H b a hnd (hγ.mem_iff.mp h)
  have hbγ : b ∉ γ := fun h => middle_not_mem_b H b a hnd (hγ.mem_iff.mp h)
  have hba : b ≠ a := Ne.symm hab
  calc
    (DiskPeriodBG.numer s (b :: a :: D) (a :: γ ++ [b])).1 =
        (DiskPeriodBG.numer s (a :: γ ++ [b]) (b :: a :: D)).1 :=
      numer_fst_transpose s _ _
    _ = -(phi s (a :: γ) (a :: D)).1 :=
      numerator_collapse s a b γ D haγ (by simp [hba, hbγ])
    _ = -(phi s (a :: D) (a :: γ)).1 := by
      rw [phi_fst_transpose s (a :: γ) (a :: D)]

omit [CharZero K] in
private theorem middle_regular (s : ℕ → ℕ → K)
    (H : List ℕ) (b a : ℕ) (hnd : H.Nodup)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hr : ProperRegular s H) {D : List ℕ}
    (hD : D.Perm (middle H b a)) : Regular s (a :: D) := by
  have hp := basis_word_perm H b a hnd hb ha hab hD
  have hs : (a :: D).Subperm (b :: a :: D) :=
    ⟨a :: D, List.Perm.refl _, List.sublist_cons_self b _⟩
  have hsub : (a :: D).Subperm H := hs.trans hp.subperm
  have hlt : (a :: D).length < H.length := by
    have hl := hp.length_eq
    simp only [List.length_cons] at hl ⊢
    omega
  exact regular_of_proper_subperm s H (a :: D) hr hsub hlt

/-- The actual KLT coefficient reproduces each Cayley numerator on the
minimal first-word basis. This is a matrix-inverse consequence of 106, not
an assumed expansion. -/
theorem cayley_basis_expansion (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) (hb : b ∈ H) (ha : a ∈ H)
    (hab : a ≠ b) (hr : ProperRegular s H)
    {D : List ℕ} (hD : D.Perm (middle H b a)) :
    maskedNumer B k H (b :: a :: D) =
      (((middle H b a).permutations').map fun γ =>
        cayleyCoefficient B k s H b a γ *
          (DiskPeriodBG.numer s (b :: a :: D) (a :: γ ++ [b])).1).sum := by
  let E := middle H b a
  let T := E.permutations'
  have hEn : E.Nodup := (hnd.erase b).erase a
  have hT : T.Nodup := permutations'_nodup E hEn
  have haE : a ∉ E := middle_not_mem_a H b a hnd
  have hDm : D ∈ T := List.mem_permutations'.mpr hD
  have hinv : ∀ D' ∈ T, ∀ E' ∈ T,
      (T.map fun γ => (phi s (a :: D') (a :: γ)).1 *
        SrecAt s a γ E').sum = if D' = E' then 1 else 0 := by
    intro D' hD' E' hE'
    exact inverse_on_enumeration s a E hEn haE D' E' hD' hE'
      (middle_regular s H b a hnd hb ha hab hr
        (List.mem_permutations'.mp hD'))
  have hlin := left_inverse_apply T hT
    (fun D' γ => (phi s (a :: D') (a :: γ)).1)
    (fun γ E' => SrecAt s a γ E') D hDm (hinv D hDm)
    (fun E' => maskedNumer B k H (b :: a :: E'))
  calc
    maskedNumer B k H (b :: a :: D) =
        (T.map fun γ => (phi s (a :: D) (a :: γ)).1 *
          (T.map fun E' => SrecAt s a γ E' *
            maskedNumer B k H (b :: a :: E')).sum).sum := hlin.symm
    _ = (T.map fun γ => cayleyCoefficient B k s H b a γ *
          (DiskPeriodBG.numer s (b :: a :: D) (a :: γ ++ [b])).1).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro γ hγ
      have hγp : γ.Perm E := List.mem_permutations'.mp hγ
      rw [basis_numer_eq_neg_phi s H b a hnd hab hγp]
      simp only [cayleyCoefficient, E, T]
      ring

omit [CharZero K] in
theorem bg_combination_primitive (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ) :
    Primitive (bgCombination B k s H b a) := by
  unfold bgCombination
  apply DiskLeadingShuffle.primitive_list_sum
  intro γ _
  have hnum : Primitive (fun W =>
      (DiskPeriodBG.numer s W (a :: γ ++ [b])).1) := by
    have ht : (fun W => (DiskPeriodBG.numer s W (a :: γ ++ [b])).1) =
        (fun W => (DiskPeriodBG.numer s (a :: γ ++ [b]) W).1) := by
      funext W
      exact numer_fst_transpose s W _
    rw [ht]
    exact numer_leading_primitive s _
  exact DiskWordConvolution.primitive_smul
    (cayleyCoefficient B k s H b a γ) _ hnum

omit [CharZero K] in
theorem bg_combination_weighted_zero (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (s : ℕ → ℕ → K) (H : List ℕ) (b a : ℕ)
    (hnd : H.Nodup) (hb : b ∈ H) (ha : a ∈ H)
    (hab : a ≠ b) (hr : ProperRegular s H)
    (hroot : sA s H = 0) (x : ℕ) (W : List ℕ) :
    weighted (sp s x) x (bgCombination B k s H b a) W = 0 := by
  unfold bgCombination
  rw [DiskLeadingEquation.weighted_list_sum]
  apply list_sum_map_eq_zero
  intro γ hγ
  have hγp : γ.Perm (middle H b a) := List.mem_permutations'.mp hγ
  have hC : (a :: γ ++ [b]).Perm H :=
    column_word_perm H b a hnd hb ha hab hγp
  have hrC := proper_regular_perm s hC.symm hr
  have hrootC : sA s (a :: γ ++ [b]) = 0 := by
    rw [sA_perm s hC, hroot]
  rw [weighted_mul]
  rw [DiskAmputatedLeading105.weighted_numer_zero_on_zero_root
    s x (a :: γ ++ [b]) W hrC hrootC]
  simp

private theorem subperm_map_any {α β : Type*} {P Q : List α}
    (h : P.Subperm Q) (f : α → β) : (P.map f).Subperm (Q.map f) := by
  obtain ⟨R, hp, hs⟩ := h
  exact ⟨R.map f, hp.map f, hs.map f⟩

/-- Physical actual-Cayley numerator on every ordering of a fixed odd hard
word lies in the explicitly constructed span of leading amputated BG columns.
The only extra scalar-domain assumption for the KLT inverse is `ProperRegular
s H`, and the BCJ extension uses its displayed zero root. -/
theorem actual_cayley_BG_expansion (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (P : V) (n : ℕ) (H : List ℕ) (b a : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
        CayleyTrees.prop B T ≠ 0)
    (hregular : ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : sA (DiskSource.mandelstam B k P n) H = 0)
    (r : List ℕ) (hr : r.Perm H) :
    CayleyTrees.numer B (r.map k) =
      bgCombination B k (DiskSource.mandelstam B k P n) H b a r := by
  let s := DiskSource.mandelstam B k P n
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
  have hBCJ : ∀ x ∈ H, ∀ W : List ℕ, W.Perm (H.erase x) →
      weighted (sp s x) x f W = 0 := by
    intro x hx W hW
    change weighted (sp s x) x
      (fun T => maskedNumer B k H T - bgCombination B k s H b a T) W = 0
    rw [weighted_sub]
    rw [actual_cayley_weighted_BCJ_mandelstam B k P n H W x
      hsymm hnd h3 ho hx hW hhard hnull hprop hodd]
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
end YMEYM.ActualCayleyBAS156
