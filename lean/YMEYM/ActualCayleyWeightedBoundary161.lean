import YMEYM.ActualCayleyBAS156
import YMEYM.ActualPeriodSecondCut155
import YMEYM.PhysicalMassDictionary160

set_option autoImplicit false
namespace YMEYM.ActualCayleyWeightedBoundary161
noncomputable section
open DiskKernelRows DiskPionWeightedLimit DiskActualPeriodSpecialization
open DiskPeriodBG DiskAmputatedSine085 ActualCayleyBAS156
variable {K : Type*} [Field K] [CharZero K]

theorem weighted_add (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (N M : List ℕ → K) :
    weightedLower n s P (fun r => N r + M r) =
      weightedLower n s P N + weightedLower n s P M := by
  unfold weightedLower
  simp_rw [mul_add,List.sum_map_add]
  simp_rw [mul_add,List.sum_map_add]
  ring

theorem weighted_sum {α : Type*} (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (L : List α) (N : α → List ℕ → K) :
    weightedLower n s P (fun r => (L.map fun i => N i r).sum) =
      (L.map fun i => weightedLower n s P (N i)).sum := by
  induction L with
  | nil => simp [weightedLower]
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,weighted_add,ih]

theorem weighted_congr (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (N M : List ℕ → K)
    (h : ∀ r ∈ columns n, N r = M r) : weightedLower n s P N = weightedLower n s P M := by
  have hh (f : List ℕ → K) :
      ((columns n).map fun r => f r * N r).sum =
      ((columns n).map fun r => f r * M r).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    rw [h r hr]
  unfold weightedLower
  rw [hh]
  congr 1
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [hh]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The actual Cayley lower vector is annihilated by the actual canonical
period row on the explicit non-cut regular two-root endpoint domain. -/
theorem actual_cayley_weighted_zero_regular
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (n : ℕ) (hn : Even n) (hn6 : 6 ≤ n)
    (hs : ∀ v w, B v w = B w v)
    (hnull : ∀ i ∈ hardLabels n, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B ((hardLabels n).map k) = 0)
    (hodd : ∀ T : List V, T.Subperm ((hardLabels n).map k) →
      3 ≤ T.length → T.length < (hardLabels n).length → T.length % 2 = 1 →
      CayleyTrees.prop B T ≠ 0)
    (hfull : sA (DiskSource.mandelstam B k P n) (1 :: hardLabels n ++ [n-1]) = 0)
    (hright : sA (DiskSource.mandelstam B k P n) (hardLabels n ++ [n-1]) = 0)
    (hother : ∀ r ∈ columns n, ∀ T, T.Sublist (r++[n-1]) →
      2 ≤ T.length → T.length < (r++[n-1]).length →
      ¬T.Perm r → sA (DiskSource.mandelstam B k P n) T ≠ 0) :
    weightedLower n (DiskSource.mandelstam B k P n)
      (actualPeriod K n (DiskSource.mandelstam B k P n))
      (fun r => CayleyTrees.numer B (r.map k)) = 0 := by
  let H := hardLabels n
  let s := DiskSource.mandelstam B k P n
  have hH : H ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  have hnd : H.Nodup := DiskActualPeriodRepresentative.column_nodup n H hH
  have hlen : H.length = n-3 := by simp [H,hardLabels]
  have h3 : 3 ≤ H.length := by omega
  have ho : H.length % 2 = 1 := by
    have he := Nat.even_iff.mp hn
    omega
  have h2m : 2 ∈ H := by simp only [H,hardLabels,List.mem_range'_1]; omega
  have h3m : 3 ∈ H := by simp only [H,hardLabels,List.mem_range'_1]; omega
  have hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2 := by
    intro i hi
    have hh := List.mem_range'_1.mp hi
    omega
  have hroot : sA s H = 0 := by
    rw [PhysicalMassDictionary160.mass_mandelstam_hard B k P hs n H hhard hnull]
    exact hprop
  have hreg : ProperRegular s H := by
    intro U hU hlenU T hT hT2
    have hTH := hT.trans hU
    have hlt : T.length < H.length := lt_of_le_of_lt hT.length_le hlenU
    exact hother H hH T (hTH.trans (List.sublist_append_left H [n-1])) hT2
      (by simp only [List.length_append,List.length_singleton]; omega)
      (fun hp => by have := hp.length_eq; omega)
  have hex : ∀ r ∈ columns n, CayleyTrees.numer B (r.map k) =
      bgCombination B k s H 2 3 r := by
    intro r hr
    exact actual_cayley_BG_expansion B k P n H 2 3 hs hnd h3 ho h2m h3m (by omega)
      hhard hnull hprop hodd hreg hroot r (List.mem_permutations'.mp hr)
  rw [weighted_congr n s (actualPeriod K n s) _ _ hex]
  unfold bgCombination
  rw [weighted_sum]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨γ,hγ,rfl⟩ := List.mem_map.mp hz
  rw [ActualPeriodSecondCut155.weighted_scale]
  have hpγ := List.mem_permutations'.mp hγ
  have h3e : 3 ∈ H.erase 2 := (hnd.mem_erase_iff).mpr ⟨by omega,h3m⟩
  have hbase : (2::3::γ).Perm H :=
    ((hpγ.cons 3).cons 2).trans (((List.perm_cons_erase h3e).symm.cons 2).trans
      (List.perm_cons_erase h2m).symm)
  have hcol : (3::γ++[2]).Perm H := by
    have hh : (3::γ++[2]).Perm (2::3::γ) := by
      simpa only [List.cons_append,List.singleton_append,List.nil_append] using
        (List.perm_append_comm (l₁ := 3::γ) (l₂ := [2]))
    exact hh.trans hbase
  rw [ActualPeriodSecondCut155.actual_weighted_lower_zero_of_endpoint n hn (by omega)
    s (3::γ++[2]) hcol hfull hright hroot hother,mul_zero]

end
end YMEYM.ActualCayleyWeightedBoundary161
