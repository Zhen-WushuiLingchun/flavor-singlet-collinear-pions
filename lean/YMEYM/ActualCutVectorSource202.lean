import YMEYM.ActualCayleyCutContraction198
import YMEYM.SuffixColumnSum178

/-!
The explicit suffix-supported right-Cayley times left-Cayley cut vector is
annihilated by the actual canonical disk source row.  The proof reindexes all
permutation columns, then invokes the actual right-numerator contraction 198.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.ActualCutVectorSource202

open DiskKernelRows DiskPeriodBG DiskActualPeriodSpecialization
open DiskPionWeightedLimit PhysicalMassDictionary160
open ActualCayleyCutContraction198 SuffixColumnSum178

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Actual lower Cayley numerator on the marked right word. -/
def rightNumer (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (τ : List ℕ) : K :=
  CayleyTrees.numer B ((τ ++ [n - 1]).map k)

/-- Actual lower Cayley numerator on the exterior left word, with the
right-word sum as its final parent momentum. -/
def leftNumer (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (I eta : List ℕ) : K :=
  CayleyTrees.numer B
    (k 1 :: eta.map k ++ [CayleyTrees.total ((I ++ [n - 1]).map k)])

/-- The actual suffix-supported cut vector, with no assumed relation to the
Laurent residue of the physical `Cvec`. -/
def actualCutVector (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (I : List ℕ) (β : List ℕ) : K :=
  if (β.drop (β.length - I.length)).Perm I then
    -(rightNumer B k n (β.drop (β.length - I.length))) *
      leftNumer B k n I (β.take (β.length - I.length))
  else 0

omit [CharZero K] in
private theorem supported_column_sum (n : ℕ) (I : List ℕ)
    (hsub : I.Subperm (hardLabels n)) (w : List ℕ → K)
    (R L : List ℕ → K) :
    ((columns n).map fun β => w β *
      (if (β.drop (β.length - I.length)).Perm I then
        -(R (β.drop (β.length - I.length))) *
          L (β.take (β.length - I.length)) else 0)).sum =
    ((((hardLabels n).diff I).permutations').map fun eta =>
      ((I.permutations').map fun τ =>
        w (eta ++ τ) * (-R τ * L eta)).sum).sum := by
  have hbase := SuffixColumnSum178.suffix_column_sum
    (hardLabels n) I List.nodup_range' hsub
    (fun eta τ => w (eta ++ τ) * (-R τ * L eta))
  calc
    _ = ((columns n).map fun β =>
          if (β.drop (β.length - I.length)).Perm I then
            w β * (-(R (β.drop (β.length - I.length))) *
              L (β.take (β.length - I.length))) else 0).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro β _
          split_ifs <;> simp
    _ = ((hardLabels n).permutations'.map fun β =>
          if (β.drop (β.length - I.length)).Perm I then
            w (β.take (β.length - I.length) ++
              β.drop (β.length - I.length)) *
              (-R (β.drop (β.length - I.length)) *
                L (β.take (β.length - I.length))) else 0).sum := by
          simp only [columns, List.take_append_drop]
    _ = _ := hbase

private def canonicalWeight (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (δ : List ℕ) : K :=
  K3row n s δ + (1 / 6 : K) *
    ((columns n).map fun β => K1row n s β * P β δ).sum

private theorem weighted_as_single_sum (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (N : List ℕ → K) :
    weightedLower n s P N =
      ((columns n).map fun δ => canonicalWeight n s P δ * N δ).sum := by
  unfold weightedLower canonicalWeight
  simp only [add_mul, List.sum_map_add]
  congr 1
  calc
    (1 / 6 : K) * ((columns n).map fun β =>
        K1row n s β * ((columns n).map fun δ => P β δ * N δ).sum).sum =
      (1 / 6 : K) * ((columns n).map fun β =>
        ((columns n).map fun δ => K1row n s β * P β δ * N δ).sum).sum := by
          congr 1
          apply congrArg List.sum
          apply List.map_congr_left
          intro β _
          rw [← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro δ _
          ring
    _ = (1 / 6 : K) * ((columns n).map fun δ =>
        ((columns n).map fun β => K1row n s β * P β δ * N δ).sum).sum := by
          rw [DeformedKLT107.list_sum_comm]
    _ = ((columns n).map fun δ =>
        ((1 / 6 : K) * ((columns n).map fun β =>
          K1row n s β * P β δ).sum) * N δ).sum := by
          have hinner (δ : List ℕ) :
              ((columns n).map fun β => K1row n s β * P β δ * N δ).sum =
              ((columns n).map fun β => K1row n s β * P β δ).sum * N δ := by
            rw [← List.sum_map_mul_right]
          simp_rw [hinner]
          rw [← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro δ _
          ring

private theorem canonicalWeight_slice (n : ℕ) (s : ℕ → ℕ → K)
    (P : List ℕ → List ℕ → K) (I eta : List ℕ)
    (R : List ℕ → K) :
    ((I.permutations').map fun τ =>
      canonicalWeight n s P (eta ++ τ) * R τ).sum =
    ((I.permutations').map fun τ => K3row n s (eta ++ τ) * R τ).sum +
      (1 / 6 : K) * ((columns n).map fun β => K1row n s β *
        ((I.permutations').map fun τ => P β (eta ++ τ) * R τ).sum).sum := by
  unfold canonicalWeight
  simp only [add_mul, List.sum_map_add]
  congr 1
  calc
    ((I.permutations').map fun τ =>
      ((1 / 6 : K) * ((columns n).map fun β =>
        K1row n s β * P β (eta ++ τ)).sum) * R τ).sum =
      (1 / 6 : K) * ((I.permutations').map fun τ =>
        ((columns n).map fun β =>
          K1row n s β * P β (eta ++ τ)).sum * R τ).sum := by
          rw [← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro τ _
          ring
    _ = (1 / 6 : K) * ((I.permutations').map fun τ =>
        ((columns n).map fun β =>
          K1row n s β * P β (eta ++ τ) * R τ).sum).sum := by
          congr 1
          apply congrArg List.sum
          apply List.map_congr_left
          intro τ _
          rw [← List.sum_map_mul_right]
    _ = (1 / 6 : K) * ((columns n).map fun β =>
        ((I.permutations').map fun τ =>
          K1row n s β * P β (eta ++ τ) * R τ).sum).sum := by
          rw [DeformedKLT107.list_sum_comm]
    _ = (1 / 6 : K) * ((columns n).map fun β =>
        K1row n s β * ((I.permutations').map fun τ =>
          P β (eta ++ τ) * R τ).sum).sum := by
          congr 1
          apply congrArg List.sum
          apply List.map_congr_left
          intro β _
          rw [← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro τ _
          ring

/-- The literal canonical disk source annihilates the explicitly defined
suffix-supported product of the actual right and left Cayley numerators. -/
theorem actual_cut_vector_source_zero
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (I : List ℕ) (hI2 : 2 ≤ I.length)
    (hsub : I.Subperm (hardLabels n))
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : (I ++ [n - 1]).Nodup)
    (ho : (I ++ [n - 1]).length % 2 = 1)
    (hnull : ∀ i ∈ I ++ [n - 1], B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B ((I ++ [n - 1]).map k) = 0)
    (hodd : ∀ T : List V, T.Subperm ((I ++ [n - 1]).map k) →
      3 ≤ T.length → T.length < (I ++ [n - 1]).length →
      T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular
      (pairTable B k) (I ++ [n - 1]))
    (hfull : sA (pairTable B k) (1 :: hardLabels n ++ [n - 1]) = 0) :
    diskSourceCanonical n (pairTable B k)
      (actualPeriod K n (pairTable B k))
      (actualCutVector B k n I) = 0 := by
  let s := pairTable B k
  let P := actualPeriod K n s
  let R := rightNumer B k n
  let L := leftNumer B k n I
  have hweighted : weightedLower n s P (actualCutVector B k n I) = 0 := by
    rw [weighted_as_single_sum]
    change ((columns n).map fun β => canonicalWeight n s P β *
      (if (β.drop (β.length - I.length)).Perm I then
        -(R (β.drop (β.length - I.length))) *
          L (β.take (β.length - I.length)) else 0)).sum = 0
    rw [supported_column_sum n I hsub (canonicalWeight n s P) R L]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨eta, heta, rfl⟩ := List.mem_map.mp hz
    have hfactor :
        ((I.permutations').map fun τ =>
          canonicalWeight n s P (eta ++ τ) * (-R τ * L eta)).sum =
        -(L eta) * ((I.permutations').map fun τ =>
          canonicalWeight n s P (eta ++ τ) * R τ).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro τ _
      ring
    rw [hfactor, canonicalWeight_slice]
    have hslice := ActualCayleyCutContraction198.actual_cayley_cut_contraction
      B k n hn hn4 I eta hI2 hsub (List.mem_permutations'.mp heta)
      hsymm hnd ho hnull hprop hodd hregular hfull
    change ((I.permutations').map fun τ => K3row n s (eta ++ τ) * R τ).sum +
      (1 / 6 : K) * ((columns n).map fun β => K1row n s β *
        ((I.permutations').map fun τ => P β (eta ++ τ) * R τ).sum).sum = 0 at hslice
    rw [hslice]
    simp
  change 2 * weightedLower n s P (actualCutVector B k n I) = 0
  rw [hweighted]
  ring

end
end YMEYM.ActualCutVectorSource202
