import YMEYM.CayleyLaurentResidue
import YMEYM.DiskSource

/-!
# The root-last suffix cut of the actual equal-split Cayley vector

The word identity below expands `DiskSource.Cvec`, including its final
amputated half-parent. The specialization and Laurent coefficient statements
then apply the actual Cayley interval-cut theorem of continuation 026.
-/

set_option autoImplicit false

namespace YMEYM.ActualCvecSuffixResidue200

noncomputable section

open CayleyTrees ChiralSoftRegular CayleySoftRegular CayleyPoleFactorization

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def halfParent (P : ι → PowerSeries K) : ι → PowerSeries K :=
  (1 / 2 : K) • P

/-- The actual source vector drops its last half-parent and has exactly this
root-last Cayley word, for every row split. -/
theorem cvec_root_last_word
    (B : LinearMap.BilinForm (LaurentSeries K) (ι → LaurentSeries K))
    (k : ℕ → ι → LaurentSeries K) (P : ι → LaurentSeries K)
    (n : ℕ) (eta tau : List ℕ) :
    DiskSource.Cvec B k P n (eta ++ tau) =
      numer B (k 1 :: eta.map k ++ (tau.map k ++ [(1 / 2 : LaurentSeries K) • P])) := by
  simp only [DiskSource.Cvec, CayleyTrees.amplitude, List.map_append]
  simpa [List.append_assoc] using
    congrArg (numer B)
      (List.dropLast_concat
        (l₁ := k 1 :: eta.map k ++ tau.map k ++ [(1 / 2 : LaurentSeries K) • P])
        (b := (1 / 2 : LaurentSeries K) • P))

/-- The half-parent operation commutes with the power-series-to-Laurent lift. -/
theorem lift_halfParent (P : ι → PowerSeries K) :
    (1 / 2 : LaurentSeries K) • lift P = lift (halfParent P) := by
  funext i
  change (1 / 2 : LaurentSeries K) * inclusion (P i) =
    inclusion ((1 / 2 : K) • P i)
  rw [PowerSeries.smul_eq_C_mul, map_mul]
  congr 1
  change (1 / 2 : LaurentSeries K) =
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (1 / 2 : K))
  rw [HahnSeries.ofPowerSeries_C]
  simp only [one_div, map_inv₀, map_ofNat]

/-- Power-series form of the actual `Cvec` word, with the suffix interval
displayed for the cut theorem. -/
theorem cvec_lift_word (G : Matrix ι ι K)
    (k : ℕ → ι → PowerSeries K) (P : ι → PowerSeries K)
    (n : ℕ) (eta tau : List ℕ) :
    DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift P) n (eta ++ tau) =
      numer (metric G)
        ((k 1 :: eta.map k ++ (tau.map k ++ [halfParent P])).map lift) := by
  rw [cvec_root_last_word]
  simp only [List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  rw [lift_halfParent]
  simp [Function.comp_def]

/-- The actual equal-split source vector has the suffix-channel residue of
the root-last Cayley numerator. `PosGood` excludes precisely the other proper
odd positional channels of the rotated word; no root norm is assumed. -/
theorem cvec_suffix_cut_specializes (G : Matrix ι ι K)
    (k : ℕ → ι → PowerSeries K) (P : ι → PowerSeries K)
    (n : ℕ) (eta tau : List ℕ)
    (hI : (tau.map k ++ [halfParent P]).length % 2 = 1)
    (hI3 : 3 ≤ (tau.map k ++ [halfParent P]).length)
    (hw : (k 1 :: eta.map k ++ (tau.map k ++ [halfParent P])).length % 2 = 1)
    (hpos : PosGood G (tau.map k ++ [halfParent P])
      (rotated (k 1) (eta.map k) (tau.map k ++ [halfParent P]) []))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (tau.map k ++ [halfParent P]).sum
      (tau.map k ++ [halfParent P]).sum = PowerSeries.X * U) :
    Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift P) n (eta ++ tau))
      (-numer (Matrix.toBilin' G) ((tau.map k ++ [halfParent P]).map atZero) *
        numer (Matrix.toBilin' G)
          ((k 1 :: eta.map k ++ [(tau.map k ++ [halfParent P]).sum]).map atZero)) := by
  have h := cut_specializes_interval G (k 1) (eta.map k)
    (tau.map k ++ [halfParent P]) [] hI hI3 (by simpa using hw)
    hpos U hU hcut
  rw [prop_lift, hcut] at h
  simpa [cvec_lift_word] using h

/-- The Laurent `X⁻¹` coefficient of the actual `Cvec`; all coefficients
below `X⁻¹` vanish on this cut path. -/
theorem cvec_suffix_cut_coeff (G : Matrix ι ι K)
    (k : ℕ → ι → PowerSeries K) (P : ι → PowerSeries K)
    (n : ℕ) (eta tau : List ℕ)
    (hI : (tau.map k ++ [halfParent P]).length % 2 = 1)
    (hI3 : 3 ≤ (tau.map k ++ [halfParent P]).length)
    (hw : (k 1 :: eta.map k ++ (tau.map k ++ [halfParent P])).length % 2 = 1)
    (hpos : PosGood G (tau.map k ++ [halfParent P])
      (rotated (k 1) (eta.map k) (tau.map k ++ [halfParent P]) []))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (tau.map k ++ [halfParent P]).sum
      (tau.map k ++ [halfParent P]).sum = PowerSeries.X * U) :
    (DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift P) n (eta ++ tau)).coeff (-1) =
        (-numer (Matrix.toBilin' G) ((tau.map k ++ [halfParent P]).map atZero) *
          numer (Matrix.toBilin' G)
            ((k 1 :: eta.map k ++ [(tau.map k ++ [halfParent P]).sum]).map atZero)) /
          PowerSeries.constantCoeff U ∧
      ∀ z : ℤ, z < -1 →
        (DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift P) n (eta ++ tau)).coeff z = 0 := by
  exact (CayleyLaurentResidue.residue_of_specializes
    (DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift P) n (eta ++ tau))
    U _ hU (cvec_suffix_cut_specializes G k P n eta tau hI hI3 hw hpos U hU hcut)).2

end

end YMEYM.ActualCvecSuffixResidue200
