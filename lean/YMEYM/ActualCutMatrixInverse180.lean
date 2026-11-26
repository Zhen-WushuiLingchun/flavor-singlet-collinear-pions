import YMEYM.DeformedKLTNullspace107

set_option autoImplicit false

namespace YMEYM.ActualCutMatrixInverse180

open DiskPeriodBG DiskLeadingInsertion DiskLeadingCollapse
  KLTArbitraryAnchor106 DeformedKLT107

noncomputable section

variable {K : Type*} [Field K]

/-- The literal leading amputated BG matrix, with the marked right label
placed first and the same anchor in the two unmarked words. -/
def leadingMatrix (t : ℕ → ℕ → K) (q : ℕ) (β γ : List ℕ) : K :=
  (numer t ((1 :: β) ++ [q]) (q :: 1 :: γ)).1

theorem leadingMatrix_eq_neg_current
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (β γ : List ℕ) (hβ : β ∈ E.permutations') :
    leadingMatrix t q β γ = -(phi t (1 :: β) (1 :: γ)).1 := by
  have hp : β.Perm E := List.mem_permutations'.mp hβ
  have h1β : 1 ∉ β := fun h => h1 (hp.mem_iff.mp h)
  have hq1 : q ≠ 1 := fun h => hq (by simp [h])
  have hqβ : q ∉ β := fun h => hq (by simp [hp.mem_iff.mp h])
  have hqword : q ∉ 1 :: β := by simp [hq1, hqβ]
  exact numerator_collapse t 1 q β γ h1β hqword

/-- The actual leading BG matrix times the globally negative recursive
momentum kernel is the identity on the permutation enumeration. -/
theorem leadingMatrix_mul_neg_kernel
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (β δ : List ℕ) (hβ : β ∈ E.permutations')
    (hδ : δ ∈ E.permutations') :
    (E.permutations'.map fun γ =>
      leadingMatrix t q β γ * (-Srec t γ δ)).sum =
        if β = δ then 1 else 0 := by
  calc
    (E.permutations'.map fun γ =>
        leadingMatrix t q β γ * (-Srec t γ δ)).sum
        = (E.permutations'.map fun γ =>
            (phi t (1 :: β) (1 :: γ)).1 * SrecAt t 1 γ δ).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro γ _
              rw [leadingMatrix_eq_neg_current t E q h1 hq β γ hβ,
                SrecAt_one]
              ring
    _ = if β = δ then 1 else 0 :=
      inverse_on_enumeration t 1 E hE h1 β δ hβ hδ (hr β hβ)

/-- The reverse multiplication order follows from the square finite-field
matrix argument in 107, with the same actual BG sign. -/
theorem neg_kernel_mul_leadingMatrix
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (γ δ : List ℕ) (hγ : γ ∈ E.permutations')
    (hδ : δ ∈ E.permutations') :
    (E.permutations'.map fun β =>
      (-Srec t γ β) * leadingMatrix t q β δ).sum =
        if γ = δ then 1 else 0 := by
  calc
    (E.permutations'.map fun β =>
        (-Srec t γ β) * leadingMatrix t q β δ).sum
        = (E.permutations'.map fun β =>
            SrecAt t 1 γ β * (phi t (1 :: β) (1 :: δ)).1).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro β hβ
              rw [leadingMatrix_eq_neg_current t E q h1 hq β δ hβ,
                SrecAt_one]
              ring
    _ = if γ = δ then 1 else 0 :=
      right_inverse_on_enumeration t 1 E hE h1 hr γ δ hγ hδ

/-- Right-multiplication by the negative recursive kernel extracts one
coefficient from a row contracted with the actual leading BG matrix. -/
theorem coefficient_extract
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (f : List ℕ → K) (δ : List ℕ) (hδ : δ ∈ E.permutations') :
    (E.permutations'.map fun γ =>
      (E.permutations'.map fun β => f β * leadingMatrix t q β γ).sum *
        (-Srec t γ δ)).sum = f δ := by
  let T := E.permutations'
  have hT : T.Nodup := permutations'_nodup E hE
  calc
    (T.map fun γ =>
        (T.map fun β => f β * leadingMatrix t q β γ).sum *
          (-Srec t γ δ)).sum
      = (T.map fun γ =>
          (T.map fun β => f β * leadingMatrix t q β γ *
            (-Srec t γ δ)).sum).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro γ _
            rw [List.sum_map_mul_right]
    _ = (T.map fun β =>
          (T.map fun γ => f β * leadingMatrix t q β γ *
            (-Srec t γ δ)).sum).sum :=
      list_sum_comm T T (fun γ β => f β * leadingMatrix t q β γ *
        (-Srec t γ δ))
    _ = (T.map fun β => f β *
          (T.map fun γ => leadingMatrix t q β γ *
            (-Srec t γ δ)).sum).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro β _
              simp only [mul_assoc, List.sum_map_mul_left]
    _ = (T.map fun β => f β * (if β = δ then 1 else 0)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro β hβ
          rw [leadingMatrix_mul_neg_kernel t E q hE h1 hq hr β δ hβ hδ]
    _ = (T.map fun β => (if δ = β then 1 else 0) * f β).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro β _
          rw [ite_eq_symm β δ]
          ring
    _ = f δ := list_sum_kronecker T hT δ hδ f

/-- Equality after right multiplication by the actual leading BG matrix
determines every coefficient on the permutation basis. -/
theorem coefficients_eq_of_mul_leadingMatrix_eq
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (f g : List ℕ → K)
    (hfg : ∀ γ ∈ E.permutations',
      (E.permutations'.map fun β => f β * leadingMatrix t q β γ).sum =
      (E.permutations'.map fun β => g β * leadingMatrix t q β γ).sum) :
    ∀ β ∈ E.permutations', f β = g β := by
  intro δ hδ
  rw [← coefficient_extract t E q hE h1 hq hr f δ hδ,
    ← coefficient_extract t E q hE h1 hq hr g δ hδ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro γ hγ
  rw [hfg γ hγ]

/-- The right inverse written directly with the literal 029 `numer` entry. -/
theorem actual_numer_mul_neg_kernel
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (β δ : List ℕ) (hβ : β ∈ E.permutations')
    (hδ : δ ∈ E.permutations') :
    (E.permutations'.map fun γ =>
      (numer t ((1 :: β) ++ [q]) (q :: 1 :: γ)).1 *
        (-Srec t γ δ)).sum =
      if β = δ then 1 else 0 :=
  leadingMatrix_mul_neg_kernel t E q hE h1 hq hr β δ hβ hδ

/-- Extraction formula written with the literal leading `numer` matrix. -/
theorem actual_numer_coefficient_extract
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (f : List ℕ → K) (δ : List ℕ) (hδ : δ ∈ E.permutations') :
    (E.permutations'.map fun γ =>
      (E.permutations'.map fun β =>
        f β * (numer t ((1 :: β) ++ [q]) (q :: 1 :: γ)).1).sum *
        (-Srec t γ δ)).sum = f δ :=
  coefficient_extract t E q hE h1 hq hr f δ hδ

/-- Equality of right contractions with the literal leading `numer` matrix
forces coefficient equality on the complete permutation enumeration. -/
theorem coefficients_eq_of_actual_numer_contraction
    (t : ℕ → ℕ → K) (E : List ℕ) (q : ℕ)
    (hE : E.Nodup) (h1 : 1 ∉ E) (hq : q ∉ 1 :: E)
    (hr : ∀ β ∈ E.permutations', Regular t (1 :: β))
    (f g : List ℕ → K)
    (hfg : ∀ γ ∈ E.permutations',
      (E.permutations'.map fun β =>
        f β * (numer t ((1 :: β) ++ [q]) (q :: 1 :: γ)).1).sum =
      (E.permutations'.map fun β =>
        g β * (numer t ((1 :: β) ++ [q]) (q :: 1 :: γ)).1).sum) :
    ∀ β ∈ E.permutations', f β = g β :=
  coefficients_eq_of_mul_leadingMatrix_eq t E q hE h1 hq hr f g hfg

end

end YMEYM.ActualCutMatrixInverse180
