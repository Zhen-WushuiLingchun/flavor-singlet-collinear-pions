/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-interior-simple-path-20261003/InteriorEdgeSimplePath20261003.lean`.
Original SHA-256 `aa859f797e37fba76c080b30edaf29a8454249a344a469349294eaf5513a8741`. -/
import YMEYM.FiniteEdgeGram20261003
import YMEYM.ActualGapWordSets20261003

/-! An explicit two-edge direction preserves C and gives D_I unit slope.
Actual hard labels 1,2,L+1 correspond to Fin labels 0,1,L. -/
set_option autoImplicit false
namespace YMEYM.InteriorEdgeSimplePath20261003
open FiniteEdgeGram20261003 ActualGapWordSets20261003
open scoped BigOperators
noncomputable section
variable {h L : ℕ} {K F : Type*} [Field K] [Field F]

def internalPivot (hL : 2 ≤ L) (hJ : L+2 ≤ h) : Edge h :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩

def crossingPivot (hL : 2 ≤ L) (hJ : L+2 ≤ h) : Edge h :=
  ⟨(⟨0, by omega⟩, ⟨L, by omega⟩), by simpa using (by omega : 0 < L)⟩

def direction (hL : 2 ≤ L) (hJ : L+2 ≤ h) : Edge h → K :=
  fun e => (if e = internalPivot hL hJ then 2 else 0) -
    (if e = crossingPivot hL hJ then 2 else 0)

theorem direction_total (hL : 2 ≤ L) (hJ : L+2 ≤ h) :
    totalMass (direction (K := K) hL hJ) = 0 := by
  simp [totalMass, direction, Finset.sum_sub_distrib]

theorem internalPivot_crossCoeff (hL : 2 ≤ L) (hJ : L+2 ≤ h) :
    crossCoeff (K := K) (cutHardSet h L) (internalPivot hL hJ) = 0 := by
  have h01 : 0 < L ∧ 1 < L := by omega
  simp [crossCoeff, crossPair, edgeCross, internalPivot, mem_cutHardSet, h01.1, h01.2]

theorem crossingPivot_crossCoeff (hL : 2 ≤ L) (hJ : L+2 ≤ h) :
    crossCoeff (K := K) (cutHardSet h L) (crossingPivot hL hJ) = 1 := by
  have h0 : 0 < L := by omega
  simp [crossCoeff, crossPair, edgeCross, crossingPivot, mem_cutHardSet, h0]

theorem direction_cross (hL : 2 ≤ L) (hJ : L+2 ≤ h) :
    crossMass (cutHardSet h L) (direction (K := K) hL hJ) = -2 := by
  simp only [crossMass, direction, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  simp [internalPivot_crossCoeff hL hJ, crossingPivot_crossCoeff hL hJ]

def affineEdges (f : K →+* F) (z : F) (x d : Edge h → K) : Edge h → F :=
  fun e => f (x e) + z * f (d e)

theorem totalMass_affine (f : K →+* F) (z : F) (x d : Edge h → K) :
    totalMass (affineEdges f z x d) = f (totalMass x) + z * f (totalMass d) := by
  simp [totalMass, affineEdges, Finset.sum_add_distrib, Finset.mul_sum, map_sum]

theorem crossCoeff_map (f : K →+* F) (I : Finset (Fin h)) (e : Edge h) :
    crossCoeff (K := F) I e = f (crossCoeff (K := K) I e) := by
  classical
  by_cases hc : edgeCross I e.1.1 e.1.2 <;> simp [crossCoeff, crossPair, hc]

theorem crossMass_affine (f : K →+* F) (z : F) (I : Finset (Fin h)) (x d : Edge h → K) :
    crossMass I (affineEdges f z x d) = f (crossMass I x) + z * f (crossMass I d) := by
  simp only [crossMass, affineEdges, crossCoeff_map f, mul_add, Finset.sum_add_distrib,
    map_sum, map_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

variable [CharZero F]

/-- The slope is derived from two explicit finite edges, not an input. -/
theorem affine_cut_mass (f : K →+* F) (z : F) (x : Edge h → K)
    (hL : 2 ≤ L) (hJ : L+2 ≤ h) (hC : totalMass x = 0)
    (hB : crossMass (cutHardSet h L) x = 0) :
    totalMass (affineEdges f z x (direction hL hJ)) = 0 ∧
      halfMass (cutHardSet h L) (affineEdges f z x (direction hL hJ)) = z := by
  have htotal : totalMass (affineEdges f z x (direction hL hJ)) = 0 := by
    rw [totalMass_affine, hC, direction_total]
    simp
  refine ⟨htotal, ?_⟩
  have htwo : f (2 : K) = (2 : F) := by
    rw [show (2 : K) = 1 + 1 by ring, map_add, map_one]
    ring
  rw [halfMass, htotal, crossMass_affine, hB, direction_cross]
  norm_num [htwo]
  ring

end
end YMEYM.InteriorEdgeSimplePath20261003
