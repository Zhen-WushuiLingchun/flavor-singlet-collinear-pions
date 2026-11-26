import YMEYM.BraidedLastLetterPrelude109

/-! Literal assembly of the `S3`-deformed KLT row from anchored insertion sums. -/
set_option autoImplicit false
namespace YMEYM.BraidedLastLetter109
noncomputable section
open DiskPeriodBG CayleyRowIdentity DeformedKLT107

variable {K : Type*} [Field K]

theorem pref_symm (s : ℕ → ℕ → K) (i : ℕ) (P : List ℕ) :
    pref s i P = (P.map fun b => sp s b i).sum := by
  unfold pref
  congr 1
  apply List.map_congr_left
  intro b _
  exact sp_comm s i b

theorem sum_map_flatMap {α β R : Type*} [AddCommMonoid R]
    (xs : List α) (k : α → List β) (F : β → R) :
    ((xs.flatMap k).map F).sum =
      (xs.map fun x => ((k x).map F).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Generic additive version of 049's permutation-by-insertion enumeration. -/
theorem sum_permutations_snoc {R : Type*} [AddCommMonoid R]
    (i : ℕ) (B : List ℕ) (f : List ℕ → R) :
    (((B ++ [i]).permutations').map f).sum =
      (B.permutations'.map fun C =>
        ((cuts C).map fun p => f (p.1 ++ i :: p.2)).sum).sum := by
  have hp : (B ++ [i]).Perm (i :: B) := List.perm_append_comm
  rw [(hp.permutations'.map f).sum_eq]
  change (((B.permutations').flatMap (List.permutations'Aux i)).map f).sum = _
  rw [sum_map_flatMap]
  simp only [DiskKernelInverse.permutationsAux_cuts, List.map_map, Function.comp_def]

/-- Reversal turns the suffix weight after an inserted letter into the
prefix weight in the anchored KLT recursion. -/
theorem reverse_insert_sine (s : ℕ → ℕ → K) (x i : ℕ) (P C : List ℕ)
    (f : List ℕ → TruncatedPhase095.R3 K) :
    ((cuts C).map fun p =>
      TruncatedPhase095.S3 K (sp s x i + pref s i p.1) *
        f (P ++ (p.1 ++ i :: p.2).reverse ++ [x])).sum =
      ((cuts C.reverse).map fun q =>
        TruncatedPhase095.S3 K (pref s i (q.2 ++ [x])) *
          f ((P ++ q.1) ++ i :: (q.2 ++ [x]))).sum := by
  rw [sum_cuts_reverse]
  congr 1
  apply List.map_congr_left
  intro p _
  have hw : pref s i p.1.reverse = pref s i p.1 :=
    pref_perm s i (List.reverse_perm p.1)
  have hweight : pref s i (p.1.reverse ++ [x]) =
      sp s x i + pref s i p.1 := by
    rw [pref_append, hw]
    simp [pref, sp_comm s i x]
    ring
  rw [hweight]
  simp only [List.reverse_append, List.reverse_cons,
    List.nil_append, List.cons_append, List.append_assoc]

/-- The actual deformed kernel row, with final row letter `i`, is the
weighted sum of anchored insertion equations over all permutations of `B`. -/
theorem kernel_row_snoc (s : ℕ → ℕ → K) (a i : ℕ) (B ρ₀ : List ℕ)
    (hiB : i ∉ B) (v : List ℕ → TruncatedPhase095.R3 K) :
    (((B ++ [i]).permutations').map fun σ =>
      SrecSAt s a (ρ₀ ++ [i]) σ * v σ).sum =
      (B.permutations'.map fun C => SrecSAt s a ρ₀ C *
        ((cuts C).map fun p =>
          TruncatedPhase095.S3 K (sp s a i + pref s i p.1) *
            v (p.1 ++ i :: p.2)).sum).sum := by
  rw [sum_permutations_snoc]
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
  rw [DeformedKLT107.left_last s a ρ₀ p.1 p.2 i hiP,
    mem_cuts.mp hp, pref_symm]
  ring

/-- If every anchored insertion equation vanishes, every row of the actual
deformed KLT matrix annihilates the vector. This has no inverse hypothesis. -/
theorem kernel_annihilates_of_insertions (s : ℕ → ℕ → K) (a : ℕ)
    (B : List ℕ) (hB : B.Nodup) (hBn : B ≠ [])
    (v : List ℕ → TruncatedPhase095.R3 K)
    (hins : ∀ i ∈ B, ∀ C ∈ (B.erase i).permutations',
      ((cuts C).map fun p =>
        TruncatedPhase095.S3 K (sp s a i + pref s i p.1) *
          v (p.1 ++ i :: p.2)).sum = 0) :
    ∀ ρ ∈ B.permutations',
      (B.permutations'.map fun σ => SrecSAt s a ρ σ * v σ).sum = 0 := by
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
    exact h.trans (by simpa using (List.perm_append_comm (l₁ := [i]) (l₂ := B.erase i)))
  calc
    (B.permutations'.map fun σ => SrecSAt s a (ρ₀ ++ [i]) σ * v σ).sum
        = (((B.erase i ++ [i]).permutations').map fun σ =>
            SrecSAt s a (ρ₀ ++ [i]) σ * v σ).sum :=
          (hperm.permutations'.map _).sum_eq
    _ = ((B.erase i).permutations'.map fun C => SrecSAt s a ρ₀ C *
          ((cuts C).map fun p =>
            TruncatedPhase095.S3 K (sp s a i + pref s i p.1) *
              v (p.1 ++ i :: p.2)).sum).sum :=
          kernel_row_snoc s a i (B.erase i) ρ₀ hB.not_mem_erase v
    _ = 0 := by
          apply DeformedKLT107.list_sum_map_eq_zero
          intro C hC
          rw [hins i hi C hC, mul_zero]

end
end YMEYM.BraidedLastLetter109
