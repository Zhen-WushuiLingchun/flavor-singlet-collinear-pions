import YMEYM.DiskPionWeightedLimit

/-! Collect the actual row-oriented period contraction by its lower-numerator column. -/
set_option autoImplicit false
namespace YMEYM.DiskPionReorder
noncomputable section
open DiskKernelRows DiskPionWeightedLimit

theorem sum_swap {K α β : Type*} [AddCommMonoid K] (u : List α) (v : List β) (f : α → β → K) :
    (u.map fun a => (v.map fun b => f a b).sum).sum =
      (v.map fun b => (u.map fun a => f a b).sum).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

def effectiveWeight {K : Type*} [Field K] [CharZero K] (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (t : List ℕ) : K :=
  K3row n s t + (1/6 : K) * ((columns n).map fun r => K1row n s r * P2 r t).sum

theorem collect_columns {K : Type*} [Field K] [CharZero K] (n : ℕ) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (N : List ℕ → K) :
    weightedLower n s P2 N = ((columns n).map fun t => effectiveWeight n s P2 t * N t).sum := by
  unfold weightedLower effectiveWeight
  simp_rw [add_mul,List.sum_map_add,← List.sum_map_mul_left,← List.sum_map_mul_right,mul_assoc]
  congr 1
  rw [sum_swap]

theorem actual_source_zero_iff (L : ℕ) (hL : 3≤L) (ho : L%2=1)
    (i j : Fin L) (hij : i≠j)
    (hP2 : ∀ r ∈ columns (L+3), ∀ t ∈ columns (L+3),
      CayleySoftRegular.Specializes
        (DiskPeriodBG.P2BG (L+3) (sPath L i j) r t)
        (DiskPeriodBG.P2BG (L+3) (sEndpoint L i j) r t)) :
    CayleySoftRegular.Specializes
      (DiskSource.diskSource (CayleyConservingPath.metric i j) (DiskPionCommonPath.path L)
        CayleyConservingPath.parent (L+3) (DiskPeriodBG.P2BG (L+3) (sPath L i j))) 0 ↔
      ((columns (L+3)).map fun t =>
        effectiveWeight (L+3) (sEndpoint L i j) (DiskPeriodBG.P2BG (L+3) (sEndpoint L i j)) t *
          lower L i j t).sum = 0 := by
  have hh := actual_source_limit L hL ho i j hij hP2
  rw [collect_columns] at hh
  constructor
  · intro hz
    exact CayleyPairingSpecialization.specializes_unique hh hz
  · intro hz
    rw [hz] at hh
    exact hh

end
end YMEYM.DiskPionReorder
