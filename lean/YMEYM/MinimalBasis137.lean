import YMEYM.DeformedKLTNullspace107
import YMEYM.DiskAmputatedSine085

/-! Uniqueness on the ordinary KK and BCJ minimal basis.
The matrix below is the literal 106 recursive momentum kernel. -/
set_option autoImplicit false

namespace YMEYM.MinimalBasis137

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskWeightedInsertion CayleyRowIdentity
open DiskKernelInverse KLTArbitraryAnchor106 DeformedKLT107
open DiskAmputatedSine085

noncomputable section
variable {K : Type*} [Field K]

theorem cuts_append {α : Type*} (P Q : List α) :
    cuts (P ++ Q) =
      (cutsNE P).map (fun c => (c.1, c.2 ++ Q)) ++
      (cuts Q).map (fun c => (P ++ c.1, c.2)) := by
  induction P with
  | nil => simp [cutsNE_nil]
  | cons x xs ih =>
      simp only [List.cons_append, cuts_cons, cutsNE_cons, ih, List.map_append,
        List.map_cons, List.cons_append, List.map_map, Function.comp_def]

theorem anchored_weight_eq (s : ℕ → ℕ → K) (a x : ℕ) (P : List ℕ) :
    ((a :: P).map (sp s x)).sum =
      sp s a x + (P.map fun j => sp s j x).sum := by
  simp only [List.map_cons, List.sum_cons]
  rw [sp_comm s x a]
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  exact sp_comm s x j

/-- Removing insertions beyond a fixed separator leaves exactly the anchored
insertion sum before it. The full weighted operator is the ordinary 049 one. -/
theorem weighted_before_separator (s : ℕ → ℕ → K) (a b x : ℕ)
    (C V : List ℕ) (f : List ℕ → K)
    (hafter : ∀ p ∈ cuts V,
      f ((((a :: C) ++ [b]) ++ p.1) ++ x :: p.2) = 0) :
    weighted (sp s x) x f (((a :: C) ++ [b]) ++ V) =
      ((cuts C).map fun p =>
        (sp s a x + (p.1.map fun j => sp s j x).sum) *
          f (a :: (p.1 ++ x :: p.2) ++ b :: V)).sum := by
  rw [weighted_cuts, cuts_append ((a :: C) ++ [b]) V,
    List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def]
  have hz : ((cuts V).map fun p =>
      ((((a :: C) ++ [b]) ++ p.1).map (sp s x)).sum *
        f (((((a :: C) ++ [b]) ++ p.1) ++ x :: p.2))).sum = 0 := by
    apply DeformedKLT107.list_sum_map_eq_zero
    intro p hp
    rw [hafter p hp, mul_zero]
  rw [hz, add_zero, cutsNE_concat, List.map_map]
  simp only [Function.comp_def, cuts_cons, List.map_cons, List.sum_cons,
    List.map_map, List.map_nil, List.sum_nil, zero_mul, zero_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hw : sp s x a + (p.1.map (sp s x)).sum =
      sp s a x + (p.1.map fun j => sp s j x).sum := by
    simpa using anchored_weight_eq s a x p.1
  rw [hw]
  simp only [List.cons_append, List.append_assoc, List.nil_append]

/-- Proper regularity also controls every strictly shorter subpermutation,
since the mass invariant is unchanged by reordering letters. -/
theorem regular_of_proper_subperm (s : ℕ → ℕ → K) (A U : List ℕ)
    (hr : ProperRegular s A) (hU : U.Subperm A) (hlt : U.length < A.length) :
    Regular s U := by
  intro W hWU hWlen
  have hWA : W.Subperm A := hWU.subperm.trans hU
  obtain ⟨W', hp, hsub⟩ := hWA
  have hlen : W'.length < A.length := by
    have hle := hWU.length_le
    rw [hp.length_eq]
    omega
  have hreg := hr W' hsub hlen
  have hmass : sA s W' ≠ 0 := hreg W' (List.Sublist.refl W') (by
    simpa [hp.length_eq] using hWlen)
  rwa [DiskLeadingDuality.sA_perm s hp] at hmass

theorem inserted_perm_of_erased (A : List ℕ) (x : ℕ) (P Q : List ℕ)
    (hx : x ∈ A) (hW : (P ++ Q).Perm (A.erase x)) :
    (P ++ x :: Q).Perm A := by
  have hin := DiskKernelInverse.inserted_perm x hW
  have hrot : (A.erase x ++ [x]).Perm (x :: A.erase x) :=
    List.perm_append_comm
  exact hin.trans (hrot.trans (List.perm_cons_erase hx).symm)

/-- In the middle-length induction, BCJ insertions after the separator have
strictly shorter middle words; the remaining terms are anchored insertions. -/
theorem anchored_insertions_of_bcj (s : ℕ → ℕ → K) (A : List ℕ)
    (a b : ℕ) (hA : A.Nodup) (f : List ℕ → K)
    (hBCJ : ∀ x ∈ A, ∀ W, W.Perm (A.erase x) →
      weighted (sp s x) x f W = 0)
    (U V : List ℕ) (hword : (a :: (U ++ b :: V)).Perm A)
    (hIH : ∀ U' V', U'.length < U.length →
      (a :: (U' ++ b :: V')).Perm A → f (a :: (U' ++ b :: V')) = 0) :
    ∀ x ∈ U, ∀ C ∈ (U.erase x).permutations',
      ((cuts C).map fun p =>
        (sp s a x + (p.1.map fun j => sp s j x).sum) *
          f (a :: ((p.1 ++ x :: p.2) ++ b :: V))).sum = 0 := by
  intro x hx C hC
  have hCperm : C.Perm (U.erase x) := List.mem_permutations'.mp hC
  have hnd : (a :: (U ++ b :: V)).Nodup := hword.nodup_iff.mpr hA
  have hax : x ≠ a := by
    intro he
    subst x
    exact (List.nodup_cons.mp hnd).1 (by simp [hx])
  have hxA : x ∈ A := hword.mem_iff.mp (by simp [hx])
  have hWC : (((a :: C) ++ [b]) ++ V).Perm (A.erase x) := by
    have he := hword.erase x
    have hshape : a :: (U ++ b :: V) = (a :: U) ++ b :: V := by simp
    rw [hshape, List.erase_append_left (b :: V) (by simp [hx])] at he
    rw [List.erase_cons_tail (by simpa using Ne.symm hax)] at he
    have hc := (hCperm.cons a).append_right (b :: V)
    simpa [List.append_assoc] using hc.trans he
  have hshort : C.length < U.length := by
    have hce := hCperm.length_eq
    rw [hce, List.length_erase_of_mem hx]
    have hpos : 0 < U.length := List.length_pos_of_ne_nil (by
      intro he
      subst U
      simp at hx)
    omega
  have hafter : ∀ p ∈ cuts V,
      f (((((a :: C) ++ [b]) ++ p.1) ++ x :: p.2)) = 0 := by
    intro p hp
    have hcut : (((((a :: C) ++ [b]) ++ p.1) ++ p.2)).Perm (A.erase x) := by
      simpa [← mem_cuts.mp hp, List.append_assoc] using hWC
    have hin := inserted_perm_of_erased A x
      (((a :: C) ++ [b]) ++ p.1) p.2 hxA hcut
    have hz := hIH C (p.1 ++ x :: p.2) hshort (by
      simpa [List.append_assoc] using hin)
    simpa [List.append_assoc] using hz
  have hw := hBCJ x hxA (((a :: C) ++ [b]) ++ V) hWC
  rw [weighted_before_separator s a b x C V f hafter] at hw
  exact hw

/-- Inserting the final row letter into all permutations is exactly one row of
106's actual recursive momentum kernel. -/
theorem kernel_row_snoc (s : ℕ → ℕ → K) (a i : ℕ) (B ρ₀ : List ℕ)
    (hiB : i ∉ B) (v : List ℕ → K) :
    (((B ++ [i]).permutations').map fun σ =>
      SrecAt s a (ρ₀ ++ [i]) σ * v σ).sum =
    (B.permutations'.map fun C => SrecAt s a ρ₀ C *
      ((cuts C).map fun p =>
        (sp s a i + (p.1.map fun j => sp s j i).sum) *
          v (p.1 ++ i :: p.2)).sum).sum := by
  rw [DiskKernelInverse.sum_permutations_snoc]
  congr 1
  apply List.map_congr_left
  intro C hC
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hiC : i ∉ C := by
    intro h
    exact hiB ((List.mem_permutations'.mp hC).mem_iff.mp h)
  have hiP : i ∉ p.1 := by
    intro h
    exact hiC (by rw [← mem_cuts.mp hp]; simp [h])
  rw [KLTArbitraryAnchor106.left_last s a ρ₀ p.1 p.2 i hiP,
    mem_cuts.mp hp]
  ring

/-- Ordinary anchored insertion equations annihilate every row of SrecAt.
This is an algebraic conversion and assumes no matrix invertibility. -/
theorem kernel_annihilates_of_insertions (s : ℕ → ℕ → K) (a : ℕ)
    (B : List ℕ) (hB : B.Nodup) (hBn : B ≠ []) (v : List ℕ → K)
    (hins : ∀ i ∈ B, ∀ C ∈ (B.erase i).permutations',
      ((cuts C).map fun p =>
        (sp s a i + (p.1.map fun j => sp s j i).sum) *
          v (p.1 ++ i :: p.2)).sum = 0) :
    ∀ ρ ∈ B.permutations',
      (B.permutations'.map fun σ => SrecAt s a ρ σ * v σ).sum = 0 := by
  intro ρ hρ
  have hpρ : ρ.Perm B := List.mem_permutations'.mp hρ
  have hρn : ρ ≠ [] := by
    intro he
    have hp := hpρ.length_eq
    simp [he] at hp
    exact hBn (List.length_eq_zero_iff.mp hp.symm)
  obtain ⟨ρ₀, i, rfl⟩ : ∃ ρ₀ i, ρ = ρ₀ ++ [i] :=
    ⟨ρ.dropLast, ρ.getLast hρn, (List.dropLast_concat_getLast hρn).symm⟩
  have hi : i ∈ B := hpρ.mem_iff.mp (by simp)
  have hperm : B.Perm (B.erase i ++ [i]) := by
    have h := List.perm_cons_erase hi
    exact h.trans (by simpa using
      (List.perm_append_comm (l₁ := [i]) (l₂ := B.erase i)))
  calc
    (B.permutations'.map fun σ => SrecAt s a (ρ₀ ++ [i]) σ * v σ).sum
        = (((B.erase i ++ [i]).permutations').map fun σ =>
            SrecAt s a (ρ₀ ++ [i]) σ * v σ).sum :=
          (hperm.permutations'.map _).sum_eq
    _ = ((B.erase i).permutations'.map fun C => SrecAt s a ρ₀ C *
          ((cuts C).map fun p =>
            (sp s a i + (p.1.map fun j => sp s j i).sum) *
              v (p.1 ++ i :: p.2)).sum).sum :=
          kernel_row_snoc s a i (B.erase i) ρ₀ hB.not_mem_erase v
    _ = 0 := by
          apply DeformedKLT107.list_sum_map_eq_zero
          intro C hC
          rw [hins i hi C hC, mul_zero]

/-- The actual 107 inverse removes the scalar kernel nullspace. -/
theorem zero_of_insertions (s : ℕ → ℕ → K) (a : ℕ) (B : List ℕ)
    (hB : B.Nodup) (ha : a ∉ B) (hBn : B ≠ [])
    (hr : ∀ β ∈ B.permutations', Regular s (a :: β)) (v : List ℕ → K)
    (hins : ∀ i ∈ B, ∀ C ∈ (B.erase i).permutations',
      ((cuts C).map fun p =>
        (sp s a i + (p.1.map fun j => sp s j i).sum) *
          v (p.1 ++ i :: p.2)).sum = 0) :
    ∀ σ ∈ B.permutations', v σ = 0 := by
  exact SrecAt_nullspace_zero s a B hB ha hr v
    (kernel_annihilates_of_insertions s a B hB hBn v hins)

/-- The ordinary BCJ equations and the actual KLT inverse determine every
anchored word from the basis with b immediately after a. -/
theorem anchored_middle_zero (s : ℕ → ℕ → K) (A : List ℕ)
    (a b : ℕ) (hA : A.Nodup) (hr : ProperRegular s A)
    (f : List ℕ → K)
    (hBCJ : ∀ x ∈ A, ∀ W, W.Perm (A.erase x) →
      weighted (sp s x) x f W = 0)
    (hbase : ∀ D, D.Perm ((A.erase a).erase b) →
      f (a :: b :: D) = 0) :
    ∀ U V, (a :: (U ++ b :: V)).Perm A →
      f (a :: (U ++ b :: V)) = 0 := by
  have key : ∀ n : ℕ, ∀ U V : List ℕ, U.length = n →
      (a :: (U ++ b :: V)).Perm A → f (a :: (U ++ b :: V)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U V hlen hword
      by_cases hU : U = []
      · subst U
        have he₁ := hword.erase a
        simp only [List.nil_append, List.erase_cons_head] at he₁
        have he₂ := he₁.erase b
        simp only [List.erase_cons_head] at he₂
        exact hbase V he₂
      · have hnd : (a :: (U ++ b :: V)).Nodup := hword.nodup_iff.mpr hA
        have hprefix : (a :: U).Nodup := by
          have hs : ((a :: U) ++ b :: V).Nodup := by simpa using hnd
          exact (List.nodup_append.mp hs).1
        have haU : a ∉ U := (List.nodup_cons.mp hprefix).1
        have hUn : U.Nodup := (List.nodup_cons.mp hprefix).2
        have hreg : ∀ β ∈ U.permutations', Regular s (a :: β) := by
          intro β hβ
          have hpβ : β.Perm U := List.mem_permutations'.mp hβ
          have haβ : a ∉ β := fun h => haU (hpβ.mem_iff.mp h)
          have hβnd : (a :: β).Nodup :=
            List.nodup_cons.mpr ⟨haβ, hpβ.nodup_iff.mpr hUn⟩
          have hsubset : (a :: β) ⊆ A := by
            intro y hy
            apply hword.mem_iff.mp
            rcases List.mem_cons.mp hy with he | hyβ
            · subst y; simp
            · have hyU : y ∈ U := hpβ.mem_iff.mp hyβ
              simp [hyU]
          have hsub : (a :: β).Subperm A := hβnd.subperm hsubset
          have hlt : (a :: β).length < A.length := by
            have he := hword.length_eq
            have heβ := hpβ.length_eq
            simp only [List.length_cons, List.length_append] at he ⊢
            omega
          exact regular_of_proper_subperm s A (a :: β) hr hsub hlt
        have hIH : ∀ U' V', U'.length < U.length →
            (a :: (U' ++ b :: V')).Perm A →
              f (a :: (U' ++ b :: V')) = 0 := by
          intro U' V' hsmall hp
          exact ih U'.length (by omega) U' V' rfl hp
        have hins := anchored_insertions_of_bcj s A a b hA f hBCJ U V hword hIH
        have hz := zero_of_insertions s a U hUn haU hU hreg
          (fun σ => f (a :: (σ ++ b :: V))) hins
        exact hz U (List.mem_permutations'.mpr (List.Perm.refl U))
  intro U V hword
  exact key U.length U V rfl hword

/-- Ordinary rooted KK plus fundamental BCJ make the fixed a,b minimal basis
unique. The hypotheses are the unreduced word relations and basis values. -/
theorem ordinary_kk_bcj_minimal_basis_unique (s : ℕ → ℕ → K)
    (A : List ℕ) (a b : ℕ) (hA : A.Nodup) (hab : a ≠ b)
    (ha : a ∈ A) (hb : b ∈ A) (hr : ProperRegular s A)
    (f : List ℕ → K)
    (hKK : ∀ U V : List ℕ, (U ++ [a] ++ V).Perm A →
      f (U ++ [a] ++ V) =
        (-1 : K) ^ U.length *
          ((shuffles U.reverse V).map fun P => f (a :: P)).sum)
    (hBCJ : ∀ x ∈ A, ∀ W : List ℕ, W.Perm (A.erase x) →
      weighted (sp s x) x f W = 0)
    (hbase : ∀ D : List ℕ, D.Perm ((A.erase a).erase b) →
      f (a :: b :: D) = 0) :
    ∀ W : List ℕ, W.Perm A → f W = 0 := by
  intro W hW
  have haW : a ∈ W := hW.mem_iff.mpr ha
  obtain ⟨U, V, hshape⟩ := DiskKernelRecursion.split_of_mem a W haW
  subst W
  have hsum : ((shuffles U.reverse V).map fun P => f (a :: P)).sum = 0 := by
    apply DeformedKLT107.list_sum_map_eq_zero
    intro P hP
    have hpUV : P.Perm (U ++ V) :=
      (perm_of_mem_shuffles U.reverse V P hP).trans
        ((List.reverse_perm U).append_right V)
    have hrot : (a :: (U ++ V)).Perm (U ++ a :: V) := by
      have h := List.perm_append_comm (l₁ := [a]) (l₂ := U)
      simpa [List.append_assoc] using h.append_right V
    have hpA : (a :: P).Perm A :=
      (hpUV.cons a).trans (hrot.trans hW)
    have hbP : b ∈ P := by
      have hb' : b ∈ a :: P := hpA.mem_iff.mpr hb
      simpa [Ne.symm hab] using hb'
    obtain ⟨P₁, P₂, hPshape⟩ := DiskKernelRecursion.split_of_mem b P hbP
    subst P
    exact anchored_middle_zero s A a b hA hr f hBCJ hbase
      P₁ P₂ (by simpa using hpA)
  calc
    f (U ++ a :: V) = (-1 : K) ^ U.length *
        ((shuffles U.reverse V).map fun P => f (a :: P)).sum := by
      simpa [List.append_assoc] using hKK U V (by
        simpa [List.append_assoc] using hW)
    _ = 0 := by rw [hsum, mul_zero]

end
end YMEYM.MinimalBasis137
