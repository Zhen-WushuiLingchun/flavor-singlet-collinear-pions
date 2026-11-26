import YMEYM.KLTRegularDomain20261008
import YMEYM.ActualBGContactClosure20261008
import YMEYM.DiskKernelInverse

/-! The actual original chamber coefficients contracted in arbitrary legal
basis rows. The table is pulled back by that row and the PT word by its inverse;
the literal raw directed phase also occurs in the dual kernel. -/
noncomputable section
namespace YMEYM.ActualRegularKLT20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.FinitePairQuotient20261008
open YMEYM.KLTFiniteWords20261008 YMEYM.KLTRegularDomain20261008
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGActualReference20261008
open YMEYM.BGRawPhase20261008 YMEYM.DiskPeriodBG YMEYM.DiskKernelRows
open YMEYM.ActualPeriodPoleRemoval20261008

def rowPTOrder {m : ℕ} (β γ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hγ : γ ∈ columns (m+3)) :
    Equiv.Perm (CommonPoint m) := (basisPTOrder γ hγ).trans (basisRowOrder β hβ).symm

theorem rowPTOrder_trans {m : ℕ} (β γ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hγ : γ ∈ columns (m+3)) :
    (rowPTOrder β γ hβ hγ).trans (basisRowOrder β hβ) = basisPTOrder γ hγ := by
  ext a
  simp [rowPTOrder]

theorem basis_row_raw_pair {m : ℕ} (q : CommonParameter m) (β γ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hγ : γ ∈ columns (m+3)) :
    rawBGPair (relabelTable (basisRowOrder β hβ) q) (rowPTOrder β γ hβ hγ) =
      (rawPhase m * Z0 (m+3) (bgTable q) β γ,
       rawPhase m * Z2 (m+3) (bgTable q) β γ) := by
  rw [rawBGPair_relabel, rowPTOrder_trans, basisRowOrder_word, basisPTOrder_word]
  simp only [Z0, Z2, show m+3-1=m+2 by omega]

theorem actual_basis_coefficient {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β γ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hγ : γ ∈ columns (m+3)) (w : Fin 3) :
    actualCoefficient w (relabelTable (basisRowOrder β hβ) (totalZeroTableMap m q))
        (rowPTOrder β γ hβ hγ) =
      if w.val=0 then rawPhase m * Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ
      else if w.val=1 then 0
      else rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable (totalZeroTableMap m q)) β γ := by
  rw [YMEYM.ActualBGContactClosure20261008.actual_BG_regular_original,
    rawBGCoefficient, basis_row_raw_pair]
  · fin_cases w <;> simp [mul_assoc,mul_left_comm]
  · exact regularDomain_relabel_total_zero q _
  · exact regularDomain_relabel_denominator q hq _

def actualKLT {m : ℕ} (w : Fin 3) (q : CommonParameter m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) : ℂ :=
  ((columns (m+3)).attach.map fun γ =>
    actualCoefficient w (relabelTable (basisRowOrder β hβ) q)
      (rowPTOrder β γ.val hβ γ.property) * rawBasisKernel q γ.val δ).sum

theorem actualKLT_reference_sum {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β δ : List ℕ) (hβ : β ∈ columns (m+3)) (w : Fin 3) :
    actualKLT w (totalZeroTableMap m q) β δ hβ =
      ((columns (m+3)).map fun γ =>
        (if w.val=0 then rawPhase m * Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ
         else if w.val=1 then 0
         else rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable (totalZeroTableMap m q)) β γ) *
          rawBasisKernel (totalZeroTableMap m q) γ δ).sum := by
  unfold actualKLT
  calc
    _ = ((columns (m+3)).attach.map fun γ =>
        (if w.val=0 then rawPhase m * Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ.val
         else if w.val=1 then 0
         else rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable (totalZeroTableMap m q)) β γ.val) *
          rawBasisKernel (totalZeroTableMap m q) γ.val δ).sum := by
      congr 1
      apply List.map_congr_left
      intro γ _
      rw [actual_basis_coefficient q hq β γ.val hβ γ.property w]
    _ = _ := congrArg List.sum (List.attach_map_val
      (l := columns (m+3)) (f := fun γ : List ℕ =>
        (if w.val=0 then rawPhase m * Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ
         else if w.val=1 then 0
         else rawPhase m * riemannZeta 2 * Z2 (m+3) (bgTable (totalZeroTableMap m q)) β γ) *
          rawBasisKernel (totalZeroTableMap m q) γ δ))

theorem actualKLT_weight_two {m : ℕ} (hm : 0 < m) (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    actualKLT 2 (totalZeroTableMap m q) β δ hβ = riemannZeta 2 *
      YMEYM.DiskActualPeriodSpecialization.actualPeriod ℂ (m+3)
        (bgTable (totalZeroTableMap m q)) β δ := by
  rw [actualKLT_reference_sum q hq]
  exact reference_KLT_eq_actual083 hm _ β δ hβ hδ
    (regularDomain_BG_basis_regular q hq β hβ)

theorem actualKLT_weight_one {m : ℕ} (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β δ : List ℕ) (hβ : β ∈ columns (m+3)) :
    actualKLT 1 (totalZeroTableMap m q) β δ hβ = 0 := by
  rw [actualKLT_reference_sum q hq]
  simp

theorem actualKLT_weight_zero {m : ℕ} (hm : 0 < m) (q : FreeParameter m)
    (hq : q ∈ regularDomain m) (β δ : List ℕ)
    (hβ : β ∈ columns (m+3)) (hδ : δ ∈ columns (m+3)) :
    actualKLT 0 (totalZeroTableMap m q) β δ hβ = if β=δ then 1 else 0 := by
  rw [actualKLT_reference_sum q hq]
  simp only [Fin.val_zero, ite_true]
  have he : ((columns (m+3)).map fun γ =>
      (rawPhase m * Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ) *
        rawBasisKernel (totalZeroTableMap m q) γ δ).sum =
      ZS (m+3) (bgTable (totalZeroTableMap m q)) β δ := by
    unfold ZS
    congr 1
    apply List.map_congr_left
    intro γ _
    unfold rawBasisKernel
    calc
      _ = (rawPhase m * rawPhase m) *
          (Z0 (m+3) (bgTable (totalZeroTableMap m q)) β γ *
            Smat (m+3) (bgTable (totalZeroTableMap m q)) γ δ) := by ring
      _ = _ := by rw [rawPhase_square,one_mul]
  rw [he]
  exact YMEYM.DiskKernelInverse.ZS_identity _ (m+3) (by omega) β δ hβ hδ
    (regularDomain_BG_basis_regular q hq β hβ)

end YMEYM.ActualRegularKLT20261008
