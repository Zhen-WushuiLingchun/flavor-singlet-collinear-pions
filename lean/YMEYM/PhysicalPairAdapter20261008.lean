import YMEYM.BGCommonPairDictionary20261008
import YMEYM.BGRightCutGeneral140

/-! Literal momentum entries in the accepted CommonPair coordinates.
The only kinematic equations used here are null external legs and total
momentum conservation. The half-pair table is q=B, and full Mandelstam is 2q.
No Gram realization, regularity, integral convergence or amplitude identity
is inferred from these algebraic dictionaries. -/
noncomputable section
namespace YMEYM.PhysicalPairAdapter20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.DiskPeriodBG

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The original strictly sorted finite pair, with no enumeration change. -/
def finiteMomentumParameter {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (p : CommonPoint m → V) : CommonParameter m :=
  fun ab => B (p ab.val.1) (p ab.val.2)

/-- The finite points are the first m+2 of the actual m+3 momenta. -/
def momentumParameter {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (k : Fin (m+3) → V) : CommonParameter m :=
  finiteMomentumParameter B (fun a => k a.castSucc)

theorem momentumParameter_pair {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (k : Fin (m+3) → V) (ab : CommonPair m) :
    momentumParameter B k ab = B (k ab.val.1.castSucc) (k ab.val.2.castSucc) := rfl

theorem commonPair_sum_upperTriangle {m : ℕ} (b : CommonPoint m → CommonPoint m → ℂ) :
    (∑ ab : CommonPair m, b ab.val.1 ab.val.2) =
      ∑ i, ∑ j, if i < j then b i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then b i j else 0)]
  have hf := Finset.sum_subtype (p := fun ab : CommonPoint m × CommonPoint m => ab.1 < ab.2)
    (F := inferInstance) (Finset.univ.filter (fun ab : CommonPoint m × CommonPoint m => ab.1 < ab.2))
    (fun ab => by simp) (fun ab => b ab.1 ab.2)
  rw [Finset.sum_filter] at hf
  exact hf.symm

/-- The existing symmetric double-sum argument, on the actual CommonPoint type. -/
theorem commonPoint_symmetric_double_sum {m : ℕ}
    (b : CommonPoint m → CommonPoint m → ℂ) (hb : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, b i j) = (∑ i, b i i) + 2 * ∑ ab : CommonPair m, b ab.val.1 ab.val.2 := by
  rw [commonPair_sum_upperTriangle]
  have he (i j : CommonPoint m) :
      b i j = (if i = j then b i j else 0) +
        (if i < j then b i j else 0) + (if j < i then b i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, (ne_of_lt h).symm, not_lt_of_ge h.le]
  have hg : (∑ i, ∑ j, if j < i then b i j else 0) =
      ∑ i, ∑ j, if i < j then b i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j i]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
  simp only [Finset.sum_add_distrib]
  rw [hg]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
  ring

theorem finiteMomentumParameter_total_squared {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (p : CommonPoint m → V) :
    B (∑ i, p i) (∑ i, p i) = (∑ i, B (p i) (p i)) +
      2 * ∑ ab, finiteMomentumParameter B p ab := by
  rw [LinearMap.map_sum₂]
  simp_rw [map_sum]
  exact commonPoint_symmetric_double_sum _ (fun i j => hB (p i) (p j))

theorem finiteMomentumParameter_total_zero {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (p : CommonPoint m → V) (pInfinity : V)
    (hfinite : ∀ i, B (p i) (p i) = 0) (hinfty : B pInfinity pInfinity = 0)
    (hconservation : (∑ i, p i) + pInfinity = 0) :
    (∑ ab, finiteMomentumParameter B p ab) = 0 := by
  have hs : (∑ i, p i) = -pInfinity := eq_neg_of_add_eq_zero_left hconservation
  have he := finiteMomentumParameter_total_squared B hB p
  rw [hs] at he
  simp only [map_neg, LinearMap.neg_apply, neg_neg, hinfty, hfinite,
    Finset.sum_const_zero, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem momentumParameter_total_zero {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V)
    (hnull : ∀ i, B (k i) (k i) = 0) (hconservation : ∑ i, k i = 0) :
    (∑ ab, momentumParameter B k ab) = 0 := by
  apply finiteMomentumParameter_total_zero B hB (fun a => k a.castSucc) (k (Fin.last (m+2)))
    (fun a => hnull a.castSucc) (hnull (Fin.last (m+2)))
  simpa only [Fin.sum_univ_castSucc] using hconservation

theorem finiteMomentumParameter_commonCoupling {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (p : CommonPoint m → V)
    (hnull : ∀ i, B (p i) (p i) = 0) (a b : CommonPoint m) :
    commonCoupling (finiteMomentumParameter B p) a b = B (p a) (p b) := by
  by_cases hab : a < b
  · simp [commonCoupling, hab, finiteMomentumParameter]
  · by_cases hba : b < a
    · simp [commonCoupling, hab, hba, finiteMomentumParameter, hB (p b) (p a)]
    · have he : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
      subst b
      simp [commonCoupling, hnull]

/-- Natural label i=1,...,m+3 is the actual Fin momentum at position i-1. -/
def naturalMomentum {m : ℕ} (k : Fin (m+3) → V) (i : ℕ) : V :=
  if h : 1 ≤ i ∧ i ≤ m+3 then k ⟨i-1, by omega⟩ else 0

omit [Module ℂ V] in
theorem naturalMomentum_label {m : ℕ} (k : Fin (m+3) → V) (a : Fin (m+3)) :
    naturalMomentum k (a.val+1) = k a := by
  rw [naturalMomentum, dite_eq_left (show 1 ≤ a.val+1 ∧ a.val+1 ≤ m+3 by have ha:=a.isLt; omega)]
  rfl

def halfPhysicalTable {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (k : Fin (m+3) → V) : ℕ → ℕ → ℂ :=
  fun i j => B (naturalMomentum k i) (naturalMomentum k j)

def physicalMandelstamTable {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (k : Fin (m+3) → V) : ℕ → ℕ → ℂ :=
  fun i j => 2 * halfPhysicalTable B k i j

theorem halfPhysicalTable_points {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (k : Fin (m+3) → V) (a b : CommonPoint m) :
    halfPhysicalTable B k (finiteLabel a) (finiteLabel b) = B (k a.castSucc) (k b.castSucc) := by
  change B (naturalMomentum k (a.castSucc.val+1)) (naturalMomentum k (b.castSucc.val+1)) = _
  rw [naturalMomentum_label, naturalMomentum_label]

theorem halfPhysicalTable_sp {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V) (i j : ℕ) :
    sp (halfPhysicalTable B k) i j = halfPhysicalTable B k i j := by
  unfold sp
  split
  · rfl
  · exact hB _ _

theorem bgTable_halfPhysical_points {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V)
    (hnull : ∀ i, B (k i) (k i) = 0) (a b : CommonPoint m) :
    sp (bgTable (momentumParameter B k)) (finiteLabel a) (finiteLabel b) =
      sp (halfPhysicalTable B k) (finiteLabel a) (finiteLabel b) := by
  rw [bgTable_sp_points, momentumParameter,
    finiteMomentumParameter_commonCoupling B hB _ (fun i => hnull i.castSucc),
    halfPhysicalTable_sp B hB]
  exact (halfPhysicalTable_points B k a b).symm

theorem domainWord_label {m : ℕ} (i : ℕ) (hi : i ∈ domainWord m) :
    ∃ a : CommonPoint m, finiteLabel a = i := by
  have h := List.mem_range'.mp hi
  refine ⟨⟨i-1, by omega⟩, ?_⟩
  simp only [finiteLabel]
  omega

/-- Finite agreement includes diagonal entries, using actual leg nullness. -/
theorem bgTable_halfPhysical_agreeOn {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V)
    (hnull : ∀ i, B (k i) (k i) = 0) :
    YMEYM.BGRightCut140.AgreeOn (bgTable (momentumParameter B k))
      (halfPhysicalTable B k) (domainWord m) := by
  intro i hi j hj
  obtain ⟨a,rfl⟩ := domainWord_label i hi
  obtain ⟨b,rfl⟩ := domainWord_label j hj
  exact bgTable_halfPhysical_points B hB k hnull a b

theorem physicalMandelstamTable_pair {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V) (ab : CommonPair m) :
    sp (physicalMandelstamTable B k) (finiteLabel ab.val.1) (finiteLabel ab.val.2) =
      2 * momentumParameter B k ab := by
  have hs : sp (physicalMandelstamTable B k) = fun i j => 2 * sp (halfPhysicalTable B k) i j := by
    funext i j
    unfold sp physicalMandelstamTable
    split <;> rfl
  rw [hs]
  dsimp only
  rw [halfPhysicalTable_sp B hB]
  rw [halfPhysicalTable_points]
  rfl

theorem fullMandelstam_physical_agreeOn {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (k : Fin (m+3) → V)
    (hnull : ∀ i, B (k i) (k i) = 0) :
    YMEYM.BGRightCut140.AgreeOn (fullMandelstamTable (momentumParameter B k))
      (physicalMandelstamTable B k) (domainWord m) := by
  intro i hi j hj
  have h := bgTable_halfPhysical_agreeOn B hB k hnull i hi j hj
  have hs : sp (physicalMandelstamTable B k) i j = 2 * sp (halfPhysicalTable B k) i j := by
    unfold sp physicalMandelstamTable
    split <;> rfl
  rw [hs]
  unfold fullMandelstamTable
  rw [bgTable_smul]
  change sp (YMEYM.DiskPeriodHomogeneity.scaleTable (2:ℂ) (bgTable (momentumParameter B k))) i j = _
  unfold sp YMEYM.DiskPeriodHomogeneity.scaleTable
  split <;> simpa only [sp, *, ite_true, ite_false] using congrArg (fun z : ℂ => 2*z) h

end YMEYM.PhysicalPairAdapter20261008
end
