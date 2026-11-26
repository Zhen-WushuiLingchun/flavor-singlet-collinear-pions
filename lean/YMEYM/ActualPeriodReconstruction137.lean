import YMEYM.MinimalBasis137
import YMEYM.ActualPeriodRegular138
import YMEYM.DiskIntegrandBCJ125
import YMEYM.CayleyShuffleTail
import YMEYM.DiskCorrectionShuffle
import YMEYM.ShuffleMomentTelescope114

/-! The literal Eq. (2) reconstruction residual and its regular-point period bridge.
The basis uniqueness theorem is in `MinimalBasis137`. -/
set_option autoImplicit false

namespace YMEYM.ActualPeriodReconstruction137

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskAmputatedSine085
open DiskActualPeriodSpecialization ActualPeriodRegular138
open DiskLeadingCollapse KLTArbitraryAnchor106 DeformedKLT107
open MinimalBasis137
open CayleyRowIdentity CayleyShuffleTail DiskCorrectionShuffle DiskLeadingShuffle
open ShuffleMomentTelescope114
open DiskShufflePrimitive
open DiskWordConvolution

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem sum_shuffles_reverse {α : Type*} (A B : List α)
    (G : List α → K) :
    ((shuffles A B).map fun W => G W.reverse).sum =
      ((shuffles A.reverse B.reverse).map G).sum := by
  induction A using List.reverseRecOn generalizing B G with
  | nil => simp
  | append_singleton A x ihA =>
      induction B using List.reverseRecOn generalizing G with
      | nil => simp
      | append_singleton B y ihB =>
          have hlast := sum_shuffles_last A B x y
            (fun W => G W.reverse)
          simp only [List.reverse_append, List.reverse_singleton,
            List.singleton_append] at hlast
          simp only [List.reverse_append, List.reverse_singleton,
            List.singleton_append, shuffles_cons_cons, List.map_append,
            List.sum_append, List.map_map, Function.comp_def]
          rw [hlast]
          rw [ihA (B ++ [y]) (fun W => G (x :: W))]
          rw [ihB (fun W => G (y :: W))]
          simp only [List.reverse_append, List.reverse_singleton,
            List.singleton_append]

omit [CharZero K] in
theorem sum_shuffles_comm {α : Type*} (A B : List α)
    (G : List α → K) :
    ((shuffles A B).map G).sum = ((shuffles B A).map G).sum := by
  induction A generalizing B G with
  | nil => simp
  | cons x A ihA =>
      induction B generalizing G with
      | nil => simp
      | cons y B ihB =>
          simp only [shuffles_cons_cons, List.map_append, List.sum_append,
            List.map_map, Function.comp_def]
          rw [ihA (y :: B) (fun W => G (x :: W)),
            ihB (fun W => G (y :: W))]
          abel

omit [CharZero K] in
theorem reverse_primitive {α : Type*} (f : List α → K)
    (hf : Primitive f) : Primitive (fun W => f W.reverse) := by
  refine ⟨by simpa using hf.1, ?_⟩
  intro U V hU hV
  unfold shuffleSum
  rw [sum_shuffles_reverse U V f]
  exact hf.2 U.reverse V.reverse (by simpa using hU)
    (by simpa using hV)

omit [CharZero K] in
theorem primitive_tail_identity {α : Type*} (f : List α → K)
    (hf : Primitive f) (A : List α) (x : α) (C : List α) :
    tailSum f A x C = (-1 : K) ^ C.length * f (A ++ x :: C) := by
  rw [tailSum_eq_scalar, cuts_eq_cutsNE_concat,
    List.map_append, List.sum_append]
  have hz : ((cutsNE C).map fun cv => (-1 : K) ^ cv.1.length *
      ((shuffles (A ++ x :: cv.1) cv.2.reverse).map f).sum).sum = 0 := by
    apply list_sum_map_eq_zero
    intro cv hcv
    have hnonempty := (mem_cutsNE.mp hcv).2
    change (-1 : K) ^ cv.1.length *
      shuffleSum f (A ++ x :: cv.1) cv.2.reverse = 0
    rw [hf.2 (A ++ x :: cv.1) cv.2.reverse
      (by simp) (by simpa using hnonempty)]
    simp
  rw [hz]
  simp

omit [CharZero K] in
/-- The ordinary first-anchor KK identity follows from shuffle primitivity,
with all positional multiplicities retained. -/
theorem primitive_front_KK {α : Type*} (f : List α → K)
    (hf : Primitive f) (U V : List α) (a : α) :
    f (U ++ [a] ++ V) = (-1 : K) ^ U.length *
      ((shuffles U.reverse V).map fun P => f (a :: P)).sum := by
  have ht := primitive_tail_identity (fun W => f W.reverse)
    (reverse_primitive f hf) V.reverse a U.reverse
  have hleft :
      ((shuffles V.reverse U).map fun P => f (a :: P.reverse)).sum =
        ((shuffles U.reverse V).map fun P => f (a :: P)).sum := by
    calc
      _ = ((shuffles V U.reverse).map fun P => f (a :: P)).sum := by
        simpa only [List.reverse_reverse] using
          sum_shuffles_reverse V.reverse U (fun P => f (a :: P))
      _ = _ := sum_shuffles_comm V U.reverse (fun P => f (a :: P))
  simp only [tailSum, List.reverse_reverse, List.length_reverse,
    List.reverse_append, List.reverse_cons] at ht
  simp only [List.reverse_nil, List.nil_append, List.singleton_append] at ht
  rw [hleft] at ht
  have hsign : (-1 : K) ^ U.length * (-1 : K) ^ U.length = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    f (U ++ [a] ++ V) =
        ((-1 : K) ^ U.length * (-1 : K) ^ U.length) *
          f (U ++ [a] ++ V) := by rw [hsign, one_mul]
    _ = (-1 : K) ^ U.length *
          ((shuffles U.reverse V).map fun P => f (a :: P)).sum := by
        rw [ht]
        ring

omit [CharZero K] in
theorem numer_leading_primitive (s : ℕ → ℕ → K) (A : List ℕ) :
    Primitive (fun W => (numer s A W).1) := by
  change Primitive (fun W => (quadPart (phi s) A W).1)
  exact quad_fst_primitive (phi s)
    (fun C => phiFuel_leading_primitive s C.length C) A

omit [CharZero K] in
theorem numer_correction_primitive (s : ℕ → ℕ → K) (A : List ℕ) :
    Primitive (fun W => (numer s A W).2) := by
  change Primitive (fun W => (numerAux s (phi s) A W).2)
  exact numerAux_snd_primitive s (phi s)
    (fun C => phiFuel_leading_primitive s C.length C)
    (fun C => phiFuel_correction_primitive s C.length C) A

/-- The unreduced difference in 096 Eq. (2), with the second word still free. -/
def residual (s : ℕ → ℕ → K) (n : ℕ) (β : List ℕ)
    (C : List ℕ) : K :=
  (numer s (1 :: β ++ [n - 1]) C).2 -
    ((columns n).map fun δ =>
      actualPeriod K n s β δ *
        (numer s (1 :: δ ++ [n - 1]) C).1).sum

/-- The same literal difference with the 029 BG period, on its regular domain. -/
def bgResidual (s : ℕ → ℕ → K) (n : ℕ) (β : List ℕ)
    (C : List ℕ) : K :=
  (numer s (1 :: β ++ [n - 1]) C).2 -
    ((columns n).map fun δ =>
      P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) C).1).sum

omit [CharZero K] in
theorem bgResidual_primitive (s : ℕ → ℕ → K) (n : ℕ)
    (β : List ℕ) : Primitive (bgResidual s n β) := by
  have hsum : Primitive (fun W =>
      ((columns n).map fun δ => P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) W).1).sum) :=
    primitive_list_sum (columns n)
      (fun δ W => P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) W).1)
      (fun δ _ => DiskWordConvolution.primitive_smul
        (P2BG n s β δ) _ (numer_leading_primitive s _))
  have h := primitive_add
    (fun W => (numer s (1 :: β ++ [n - 1]) W).2)
    (fun W => (-1 : K) *
      ((columns n).map fun δ => P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) W).1).sum)
    (numer_correction_primitive s _)
    (DiskWordConvolution.primitive_smul (-1 : K) _ hsum)
  change Primitive (fun W => (numer s (1 :: β ++ [n - 1]) W).2 -
    ((columns n).map fun δ => P2BG n s β δ *
      (numer s (1 :: δ ++ [n - 1]) W).1).sum)
  simpa only [neg_one_mul, sub_eq_add_neg] using h

theorem residual_eq_bgResidual (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β C : List ℕ) (hβ : β ∈ columns n)
    (hr : Regular s (1 :: β)) :
    residual s n β C = bgResidual s n β C := by
  unfold residual bgResidual
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro δ hδ
  rw [actual_period_eq_BG_on_regular n hn s β δ hβ hδ hr]

omit [CharZero K] in
/-- Proper regularity of the whole root supplies every regular KLT row,
including nontrivial reorderings of the hard labels. -/
theorem regular_columns_of_proper (s : ℕ → ℕ → K) (n : ℕ)
    (β : List ℕ) (hβ : β ∈ columns n)
    (hr : ProperRegular s (1 :: β ++ [n - 1])) :
    ∀ δ ∈ columns n, Regular s (1 :: δ) := by
  intro δ hδ
  have hpδ : δ.Perm (hardLabels n) := List.mem_permutations'.mp hδ
  have hpβ : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
  have hp : δ.Perm β := hpδ.trans hpβ.symm
  have hsub : (1 :: δ).Subperm (1 :: β ++ [n - 1]) := by
    refine ⟨1 :: β, hp.symm.cons 1, ?_⟩
    simpa only [List.cons_append] using
      (List.sublist_append_left (1 :: β) [n - 1])
  have hlt : (1 :: δ).length < (1 :: β ++ [n - 1]).length := by
    have he := hp.length_eq
    simp only [List.length_cons, List.length_append]
    omega
  exact regular_of_proper_subperm s (1 :: β ++ [n - 1])
    (1 :: δ) hr hsub hlt

omit [CharZero K] in
theorem proper_regular_perm (s : ℕ → ℕ → K) {A B : List ℕ}
    (hp : A.Perm B) (hr : ProperRegular s A) : ProperRegular s B := by
  intro U hU hlt
  have hBA : B.Subperm A := ⟨A, hp, List.Sublist.refl A⟩
  have hUA : U.Subperm A := hU.subperm.trans hBA
  have hlen : U.length < A.length := by
    rw [hp.length_eq]
    exact hlt
  exact regular_of_proper_subperm s A U hr hUA hlen

omit [Field K] [CharZero K] in
theorem root_perm_of_columns (n : ℕ)
    (β δ : List ℕ) (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    (1 :: δ ++ [n - 1]).Perm (1 :: β ++ [n - 1]) := by
  have hδp := List.mem_permutations'.mp hδ
  have hβp := List.mem_permutations'.mp hβ
  exact ((hδp.trans hβp.symm).cons 1).append_right [n - 1]

omit [CharZero K] in
theorem bgResidual_BCJ (s : ℕ → ℕ → K) (n : ℕ)
    (β : List ℕ) (hβ : β ∈ columns n)
    (hr : ProperRegular s (1 :: β ++ [n - 1]))
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (x : ℕ) (W : List ℕ) :
    DiskWeightedInsertion.weighted (sp s x) x (bgResidual s n β) W = 0 := by
  have hcorr := DiskIntegrandBCJ125.weighted_numer_correction_zero_root
    s x (1 :: β ++ [n - 1]) W hr hroot
  have hlead : ∀ δ ∈ columns n,
      DiskWeightedInsertion.weighted (sp s x) x
        (fun T => (numer s (1 :: δ ++ [n - 1]) T).1) W = 0 := by
    intro δ hδ
    have hp := root_perm_of_columns n β δ hβ hδ
    have hrδ := proper_regular_perm s hp.symm hr
    have hrootδ : sA s (1 :: δ ++ [n - 1]) = 0 := by
      rw [DiskLeadingDuality.sA_perm s hp, hroot]
    rw [DiskAmputatedLeading105.weighted_numer_eq_root_mass_endpoint
      s x (1 :: δ ++ [n - 1]) W hrδ, hrootδ, zero_mul]
  have hsum : DiskWeightedInsertion.weighted (sp s x) x
      (fun T => ((columns n).map fun δ => P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) T).1).sum) W = 0 := by
    rw [DiskLeadingEquation.weighted_list_sum]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hy
    rw [DiskWeightedInsertion.weighted_mul, hlead δ hδ, mul_zero]
  change DiskWeightedInsertion.weighted (sp s x) x
    (fun T => (numer s (1 :: β ++ [n - 1]) T).2 -
      ((columns n).map fun δ => P2BG n s β δ *
        (numer s (1 :: δ ++ [n - 1]) T).1).sum) W = 0
  rw [DiskWeightedInsertion.weighted_sub, hcorr, hsum, sub_self]

/-- A proof of the actual Eq. (2) can pass through the literal BG residual.
No reconstruction equality is introduced as a hypothesis here. -/
theorem reconstruction_of_bgResidual_zero (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β C : List ℕ) (hβ : β ∈ columns n)
    (hr : Regular s (1 :: β))
    (hz : bgResidual s n β C = 0) : residual s n β C = 0 := by
  rw [residual_eq_bgResidual s n hn β C hβ hr]
  exact hz

omit [CharZero K] in
/-- The literal 029 sign conventions give a right inverse in the needed
orientation: `Smat * Z0 = I`, not merely `Z0 * Smat = I`. -/
theorem kernel_times_leading_basis (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β γ : List ℕ)
    (hβ : β ∈ columns n) (hγ : γ ∈ columns n)
    (hr : ∀ δ ∈ columns n, Regular s (1 :: δ)) :
    ((columns n).map fun δ => Smat n s β δ * Z0 n s δ γ).sum =
      if β = γ then 1 else 0 := by
  have hd : (hardLabels n).Nodup := List.nodup_range'
  have ha : 1 ∉ hardLabels n := by
    intro h
    have hm := List.mem_range'_1.mp h
    omega
  have hright := right_inverse_on_enumeration s 1 (hardLabels n) hd ha
    (by simpa only [columns] using hr) β γ
    (by simpa only [columns] using hβ)
    (by simpa only [columns] using hγ)
  rw [← hright]
  unfold columns
  apply congrArg List.sum
  apply List.map_congr_left
  intro δ hδ
  have hcol : δ ∈ columns n := by simpa only [columns] using hδ
  rw [Z0_eq_neg_current s n hn δ γ hcol, SrecAt_one]
  simp only [Smat]
  ring

omit [CharZero K] in
/-- On the literal 029 permutation basis, `P2BG * Z0 = Z2`. This fixes the
two matrix orientations and the global minus sign of `Smat`. -/
theorem bg_period_reconstructs_basis (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β γ : List ℕ)
    (hγ : γ ∈ columns n)
    (hr : ∀ δ ∈ columns n, Regular s (1 :: δ)) :
    ((columns n).map fun δ => P2BG n s β δ * Z0 n s δ γ).sum =
      Z2 n s β γ := by
  have hnodup : (columns n).Nodup :=
    permutations'_nodup (hardLabels n) List.nodup_range'
  calc
    _ = ((columns n).map fun δ =>
        ((columns n).map fun τ =>
          Z2 n s β τ * Smat n s τ δ * Z0 n s δ γ).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro δ _
      unfold P2BG
      rw [List.sum_map_mul_right]
    _ = ((columns n).map fun τ =>
        ((columns n).map fun δ =>
          Z2 n s β τ * Smat n s τ δ * Z0 n s δ γ).sum).sum :=
      list_sum_comm (columns n) (columns n)
        (fun δ τ => Z2 n s β τ * Smat n s τ δ * Z0 n s δ γ)
    _ = ((columns n).map fun τ =>
        Z2 n s β τ *
          ((columns n).map fun δ => Smat n s τ δ * Z0 n s δ γ).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro τ _
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro δ _
      ring
    _ = ((columns n).map fun τ =>
        (if γ = τ then (1 : K) else 0) * Z2 n s β τ).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro τ hτ
      rw [kernel_times_leading_basis s n hn τ γ hτ hγ hr]
      by_cases h : τ = γ
      · subst τ; simp
      · have h' : γ ≠ τ := Ne.symm h
        simp [h, h']
    _ = Z2 n s β γ := list_sum_kronecker (columns n) hnodup γ hγ
      (fun τ => Z2 n s β τ)

/-- Actual-period reconstruction on the literal leading-numerator minimal
basis. The all-word extension still requires the ordinary second-word KK
identity together with the on-shell BCJ relations. -/
theorem actual_period_reconstructs_basis (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β γ : List ℕ)
    (hβ : β ∈ columns n) (hγ : γ ∈ columns n)
    (hr : ProperRegular s (1 :: β ++ [n - 1])) :
    ((columns n).map fun δ =>
      actualPeriod K n s β δ * Z0 n s δ γ).sum = Z2 n s β γ := by
  have hrall := regular_columns_of_proper s n β hβ hr
  calc
    _ = ((columns n).map fun δ => P2BG n s β δ * Z0 n s δ γ).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro δ hδ
      rw [actual_period_eq_BG_on_regular n hn s β δ hβ hδ (hrall β hβ)]
    _ = Z2 n s β γ := bg_period_reconstructs_basis s n hn β γ hγ hrall

omit [CharZero K] in
/-- Literal BG version of 096 Eq. (2), for every legal integrand word.
The zero-root BCJ identities act in that word, and 137 minimal-basis
uniqueness extends the directly proved `Z2 = P2BG * Z0` basis identity. -/
theorem bg_reconstruction (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β C : List ℕ)
    (hβ : β ∈ columns n)
    (hr : ProperRegular s (1 :: β ++ [n - 1]))
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hC : C.Perm (1 :: β ++ [n - 1])) :
    bgResidual s n β C = 0 := by
  let A : List ℕ := (n - 1) :: 1 :: β
  have hAperm : A.Perm (1 :: β ++ [n - 1]) := by
    change ([n - 1] ++ (1 :: β)).Perm ((1 :: β) ++ [n - 1])
    exact List.perm_append_comm
  have hβnd := DiskActualPeriodRepresentative.column_nodup n β hβ
  have hβ1 := DiskActualPeriodRepresentative.row_no_anchor n β hβ
  have hβlast : n - 1 ∉ β := by
    intro h
    have hp := List.mem_permutations'.mp hβ
    have hm := List.mem_range'_1.mp (hp.mem_iff.mp h)
    omega
  have hA : A.Nodup := by
    change ((n - 1) :: 1 :: β).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | hmem
      · omega
      · exact hβlast hmem
    · exact List.nodup_cons.mpr ⟨hβ1, hβnd⟩
  have hab : n - 1 ≠ 1 := by omega
  have ha : n - 1 ∈ A := by simp [A]
  have hb : 1 ∈ A := by simp [A]
  have hrA : ProperRegular s A := proper_regular_perm s hAperm.symm hr
  have hrall := regular_columns_of_proper s n β hβ hr
  have hKK : ∀ U V : List ℕ, (U ++ [n - 1] ++ V).Perm A →
      bgResidual s n β (U ++ [n - 1] ++ V) =
        (-1 : K) ^ U.length *
          ((shuffles U.reverse V).map fun P =>
            bgResidual s n β ((n - 1) :: P)).sum := by
    intro U V _
    exact primitive_front_KK (bgResidual s n β)
      (bgResidual_primitive s n β) U V (n - 1)
  have hBCJ : ∀ x ∈ A, ∀ W : List ℕ,
      W.Perm (A.erase x) →
        DiskWeightedInsertion.weighted (sp s x) x (bgResidual s n β) W = 0 := by
    intro x _ W _
    exact bgResidual_BCJ s n β hβ hr hroot x W
  have hbase : ∀ D : List ℕ,
      D.Perm ((A.erase (n - 1)).erase 1) →
        bgResidual s n β ((n - 1) :: 1 :: D) = 0 := by
    intro D hD
    change D.Perm ((((n - 1) :: 1 :: β).erase (n - 1)).erase 1) at hD
    simp only [List.erase_cons_head] at hD
    have hγ : D ∈ columns n := by
      have hp := List.mem_permutations'.mp hβ
      exact List.mem_permutations'.mpr (hD.trans hp)
    change Z2 n s β D -
      ((columns n).map fun δ => P2BG n s β δ * Z0 n s δ D).sum = 0
    rw [bg_period_reconstructs_basis s n hn β D hγ hrall]
    exact sub_self _
  have hzero := ordinary_kk_bcj_minimal_basis_unique s A (n - 1) 1
    hA hab ha hb hrA (bgResidual s n β) hKK hBCJ hbase
  exact hzero C (hC.trans hAperm.symm)

/-- The actual 081/083 period version of 096 Eq. (2), with literal 029
numerators and no assumed reconstruction, KK or BCJ interface. -/
theorem actual_period_reconstruction (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β C : List ℕ)
    (hβ : β ∈ columns n)
    (hr : ProperRegular s (1 :: β ++ [n - 1]))
    (hroot : sA s (1 :: β ++ [n - 1]) = 0)
    (hC : C.Perm (1 :: β ++ [n - 1])) :
    (numer s (1 :: β ++ [n - 1]) C).2 =
      ((columns n).map fun δ => actualPeriod K n s β δ *
        (numer s (1 :: δ ++ [n - 1]) C).1).sum := by
  have hz := bg_reconstruction s n hn β C hβ hr hroot hC
  have hrβ := (regular_columns_of_proper s n β hβ hr) β hβ
  have hz' := reconstruction_of_bgResidual_zero s n hn β C hβ hrβ hz
  exact sub_eq_zero.mp hz'

end
end YMEYM.ActualPeriodReconstruction137
