import YMEYM.DiskLeadingCollapse
import YMEYM.DiskWeightedInsertion

/-! The actual leading BG recursion as an ungated word-function equation.
This permits insertion operators to act on the complete recursive sum. -/
set_option autoImplicit false
namespace YMEYM.DiskLeadingEquation
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingShuffle DiskLeadingDuality
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion
open CayleyRowIdentity DiskKernelRows
variable {K : Type*} [Field K]

theorem product_zero_not_perm (s : ℕ → ℕ → K) (A₁ A₂ B₁ B₂ : List ℕ)
    (h : ¬ (B₁++B₂).Perm (A₁++A₂)) :
    (phi s A₁ B₁).1*(phi s A₂ B₂).1=0 := by
  by_cases h₁ : B₁.Perm A₁
  · have h₂ : ¬ B₂.Perm A₂ := fun h₂ => h (h₁.append h₂)
    rw [phi_zero_of_not_perm s h₂]
    simp
  · rw [phi_zero_of_not_perm s h₁]
    simp

theorem numer_fst_zero_not_perm (s : ℕ → ℕ → K) (A B : List ℕ) (h : ¬ B.Perm A) :
    (numer s A B).1=0 := by
  simp only [numer,numerAux,quadPart,fst_list_sum,List.map_map,Function.comp_def]
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  have heA := (decomp2_spec _ _ ha).2.2
  have heB := (decomp2_spec _ _ hb).2.2
  have hn : ¬ (b.1++b.2).Perm (a.1++a.2) := by rwa [heA,heB]
  have hn' : ¬ (b.2++b.1).Perm (a.1++a.2) := fun hp => hn (List.perm_append_comm.trans hp)
  rw [product_zero_not_perm s _ _ _ _ hn,product_zero_not_perm s _ _ _ _ hn',sub_self]

theorem phi_fst_recursion (s : ℕ → ℕ → K) (A B : List ℕ) (hA : 2 ≤ A.length) :
    (phi s A B).1=(numer s A B).1 / sA s A := by
  by_cases hp : B.Perm A
  · rw [phi_val s hA hp]
  · rw [phi_zero_of_not_perm s hp,numer_fst_zero_not_perm s A B hp,zero_div]

theorem numer_fst_commutators (s : ℕ → ℕ → K) (A B : List ℕ) :
    (numer s A B).1 = ((decomp2 A).map fun a =>
      DiskWordConvolution.commutator (fun w => (phi s a.1 w).1)
        (fun w => (phi s a.2 w).1) B).sum := by
  simp only [numer,numerAux,quadPart,fst_list_sum,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  exact decomp_commutator (fun w => (phi s a.1 w).1) (fun w => (phi s a.2 w).1)
    (phiFuel_leading_primitive s a.1.length a.1).1
    (phiFuel_leading_primitive s a.2.length a.2).1 B

theorem weighted_list_sum {I : Type*} (wt : ℕ → K) (x : ℕ)
    (L : List I) (f : I → List ℕ → K) (B : List ℕ) :
    weighted wt x (fun w => (L.map fun i => f i w).sum) B =
      (L.map fun i => weighted wt x (f i) B).sum := by
  induction L with
  | nil =>
    have h := weighted_mul wt x (0:K) (fun _ => (0:K)) B
    simpa using h
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,weighted_add,ih]

theorem weighted_numer_recursion (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    weighted (sp s x) x (fun w => (numer s A w).1) B =
      ((decomp2 A).map fun a =>
        DiskWordConvolution.commutator
          (weighted (sp s x) x (fun w => (phi s a.1 w).1))
          (fun w => (phi s a.2 w).1) B+
        DiskWordConvolution.commutator (fun w => (phi s a.1 w).1)
          (weighted (sp s x) x (fun w => (phi s a.2 w).1)) B+
        gradient (sp s x) (fun w => (phi s a.1 w).1) B*(phi s a.2 [x]).1-
        gradient (sp s x) (fun w => (phi s a.2 w).1) B*(phi s a.1 [x]).1).sum := by
  have he : (fun w => (numer s A w).1) =
      (fun w => ((decomp2 A).map fun a =>
        DiskWordConvolution.commutator (fun u => (phi s a.1 u).1)
          (fun u => (phi s a.2 u).1) w).sum) :=
    funext (numer_fst_commutators s A)
  rw [he,weighted_list_sum]
  congr 1
  apply List.map_congr_left
  intro a _
  exact weighted_commutator (sp s x) x _ _
    (phiFuel_leading_primitive s a.1.length a.1)
    (phiFuel_leading_primitive s a.2.length a.2) B

end YMEYM.DiskLeadingEquation
