import YMEYM.DiskLeadingShuffle

/-! Transposition and the domain-word shuffle relation of the actual leading
BG current. These identities are derived from the recursion, not assumed as
KLT or monodromy interfaces. No statement about the second-order domain word
is inferred from them. -/
set_option autoImplicit false
namespace YMEYM.DiskLeadingDuality
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingShuffle DiskShufflePrimitive
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem sA_perm (s : ℕ → ℕ → K) {A B : List ℕ} (h : A.Perm B) :
    sA s A = sA s B := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [sA, ih, (h.map (sp s a)).sum_eq]
  | swap a b t =>
    simp only [sA, List.map_cons, List.sum_cons, sp_comm s b a]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem double_sum_swap {α β : Type*} (L : List α) (M : List β) (f : α → β → K) :
    (L.map fun a => (M.map (f a)).sum).sum =
      (M.map fun b => (L.map fun a => f a b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, CayleyRowIdentity.sum_map_add]

theorem quad_fst_transpose (ph : List ℕ → List ℕ → K × K)
    (hs : ∀ A B,(ph A B).1=(ph B A).1) (A B : List ℕ) :
    (quadPart ph A B).1=(quadPart ph B A).1 := by
  simp only [quadPart, fst_list_sum, List.map_map, Function.comp_def]
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  rw [hs a.1 b.1,hs a.2 b.2,hs a.1 b.2,hs a.2 b.1]
  ring

theorem phiFuel_fst_transpose (s : ℕ → ℕ → K) (fuel : ℕ) (A B : List ℕ) :
    (phiFuel s fuel A B).1=(phiFuel s fuel B A).1 := by
  induction fuel generalizing A B with
  | zero => rfl
  | succ fuel ih =>
    by_cases hp : B.Perm A
    · have hlen := hp.length_eq
      have hgate : A.length=B.length ∧ B.Perm A := ⟨hlen.symm,hp⟩
      have hgate' : B.length=A.length ∧ A.Perm B := ⟨hlen,hp.symm⟩
      rw [phiFuel,phiFuel,if_pos hgate,if_pos hgate']
      rw [hlen]
      split
      · rfl
      · simp only [numerAux]
        rw [quad_fst_transpose _ ih A B,sA_perm s hp]
    · have hp' : ¬ A.Perm B := fun h => hp h.symm
      simp [phiFuel,hp,hp']

theorem phi_fst_transpose (s : ℕ → ℕ → K) (A B : List ℕ) :
    (phi s A B).1=(phi s B A).1 := by
  rw [phi_eq_phiFuel s (A.length+B.length) A B (by omega),
    phi_eq_phiFuel s (A.length+B.length) B A (by omega)]
  exact phiFuel_fst_transpose s _ A B

theorem numer_fst_transpose (s : ℕ → ℕ → K) (A B : List ℕ) :
    (numer s A B).1=(numer s B A).1 :=
  quad_fst_transpose _ (phi_fst_transpose s) A B

theorem phi_leading_domain_shuffle (s : ℕ → ℕ → K) (B u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun A => (phi s A B).1).sum=0 := by
  rw [show (fun A => (phi s A B).1) = (fun A => (phi s B A).1) from
    funext fun A => phi_fst_transpose s A B]
  exact phi_leading_shuffle s B u v hu hv

theorem numer_leading_domain_shuffle (s : ℕ → ℕ → K) (B u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun A => (numer s A B).1).sum=0 := by
  rw [show (fun A => (numer s A B).1) = (fun A => (numer s B A).1) from
    funext fun A => numer_fst_transpose s A B]
  exact numer_leading_shuffle s B u v hu hv

end YMEYM.DiskLeadingDuality
