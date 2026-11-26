import YMEYM.DiskPionPeriodLimit

/-! A sharp distinction between totalized endpoint BG values and regular representatives. -/
set_option autoImplicit false
namespace YMEYM.DiskPionPeriodBoundary
noncomputable section
open DiskKernelRows DiskPeriodBG

theorem matrix_soft_entry {K : Type*} [Field K] (s : ℕ → ℕ → K) (h14 : s 1 4 = 0) :
    DiskPeriodRegular.matrixPoly s 0 1 = s 2 4 * s 3 5 := by
  simp [DiskPeriodRegular.matrixPoly,h14]

theorem Smat_six_soft_zero {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (hx : ∀ j, s 1 j = 0) (i j : Fin 6) : Smat 6 s (colSix i) (colSix j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Smat,Srec,SrecAux,colSix,sp,hx]

theorem P2BG_six_soft_zero {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (hx : ∀ j, s 1 j = 0) (β : List ℕ) (j : Fin 6) : P2BG 6 s β (colSix j) = 0 := by
  have h0 := Smat_six_soft_zero s hx 0 j
  have h1 := Smat_six_soft_zero s hx 1 j
  have h2 := Smat_six_soft_zero s hx 2 j
  have h3 := Smat_six_soft_zero s hx 3 j
  have h4 := Smat_six_soft_zero s hx 4 j
  have h5 := Smat_six_soft_zero s hx 5 j
  change Smat 6 s [2,3,4] (colSix j) = 0 at h0
  change Smat 6 s [2,4,3] (colSix j) = 0 at h1
  change Smat 6 s [3,2,4] (colSix j) = 0 at h2
  change Smat 6 s [3,4,2] (colSix j) = 0 at h3
  change Smat 6 s [4,2,3] (colSix j) = 0 at h4
  change Smat 6 s [4,3,2] (colSix j) = 0 at h5
  simp [P2BG,columns_six,h0,h1,h2,h3,h4,h5]

theorem endpoint_values_differ {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (hx : ∀ j, s 1 j = 0) (hne : s 2 4 * s 3 5 ≠ 0) :
    P2BG 6 s (colSix 0) (colSix 1) ≠ DiskPeriodRegular.matrixPoly s 0 1 := by
  rw [P2BG_six_soft_zero s hx,matrix_soft_entry s (hx 4)]
  exact Ne.symm hne

end
end YMEYM.DiskPionPeriodBoundary
