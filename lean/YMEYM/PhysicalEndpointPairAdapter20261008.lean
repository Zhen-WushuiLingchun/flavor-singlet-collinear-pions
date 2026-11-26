import YMEYM.PhysicalPairAdapter20261008
import YMEYM.DiskSource

/-! The actual equal-split DiskSource endpoint: hard labels 1,...,m+1
and two copies of P/2 at labels m+2,m+3. Both finite and omitted legs
are null under the stated hard/P nullness. The finite half table q=B
agrees with half of the frozen DiskSource Mandelstam table, and 2q
agrees with its full table, including diagonal entries. -/
noncomputable section
namespace YMEYM.PhysicalEndpointPairAdapter20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped BigOperators
open YMEYM.ActualPeriodTransport20261007 YMEYM.BGCommonPairDictionary20261008
open YMEYM.PhysicalPairAdapter20261008 YMEYM.DiskPeriodBG

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def endpointMomentum {m : ℕ} (hard : ℕ → V) (P : V) : Fin (m+3) → V :=
  fun a => YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) (a.val+1)

def endpointParameter {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hard : ℕ → V) (P : V) : CommonParameter m :=
  momentumParameter B (endpointMomentum hard P)

theorem endpointParameter_pair {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hard : ℕ → V) (P : V) (ab : CommonPair m) :
    endpointParameter B hard P ab =
      B (YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) (finiteLabel ab.val.1))
        (YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) (finiteLabel ab.val.2)) := rfl

theorem endpointMomentum_hard {m : ℕ} (hard : ℕ → V) (P : V) (a : Fin (m+1)) :
    endpointMomentum hard P a.castSucc.castSucc = hard (a.val+1) := by
  have ha : 1 ≤ a.val+1 ∧ a.val+1 ≤ m+3-2 := by have h:=a.isLt; omega
  change YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) (a.val+1) = _
  rw [YMEYM.DiskSource.endpointLegN, ite_eq_left ha]

theorem endpointMomentum_finite_last {m : ℕ} (hard : ℕ → V) (P : V) :
    endpointMomentum hard P (Fin.last (m+1)).castSucc = (1/2 : ℂ) • P := by
  have hhard : ¬ (1 ≤ m+1+1 ∧ m+1+1 ≤ m+3-2) := by omega
  have hhalf : m+1+1=m+3-1 ∨ m+1+1=m+3 := Or.inl (by omega)
  simp only [endpointMomentum, Fin.val_castSucc, Fin.val_last,
    YMEYM.DiskSource.endpointLegN, hhard, ite_false, hhalf, ite_true]

theorem endpointMomentum_last {m : ℕ} (hard : ℕ → V) (P : V) :
    endpointMomentum hard P (Fin.last (m+2)) = (1/2 : ℂ) • P := by
  have hhard : ¬ (1 ≤ m+2+1 ∧ m+2+1 ≤ m+3-2) := by omega
  have hhalf : m+2+1=m+3-1 ∨ m+2+1=m+3 := Or.inr (by omega)
  change YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) (m+2+1) = _
  rw [YMEYM.DiskSource.endpointLegN, ite_eq_right hhard, ite_eq_left hhalf]

omit [Module ℂ V] in
theorem hard_sum_finite_eq_Icc (m : ℕ) (hard : ℕ → V) :
    (∑ a : Fin (m+1), hard (a.val+1)) = ∑ i ∈ Finset.Icc 1 (m+1), hard i := by
  apply Finset.sum_bij (fun a _ => a.val+1)
  · intro a _
    simp only [Finset.mem_Icc]
    have h:=a.isLt
    omega
  · intro a _ b _ hab
    apply Fin.ext
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ⟨⟨i-1,by omega⟩,Finset.mem_univ _,?_⟩
    dsimp
    omega
  · intro a _
    rfl

theorem endpointMomentum_sum {m : ℕ} (hard : ℕ → V) (P : V) :
    (∑ a : Fin (m+3), endpointMomentum hard P a) =
      (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P := by
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc (fun a : Fin (m+2) => endpointMomentum hard P a.castSucc)]
  simp_rw [endpointMomentum_hard]
  rw [endpointMomentum_finite_last, endpointMomentum_last, hard_sum_finite_eq_Icc,
    add_assoc, ← add_smul]
  norm_num

theorem endpointMomentum_null {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) :
    ∀ a : Fin (m+3), B (endpointMomentum hard P a) (endpointMomentum hard P a) = 0 := by
  intro a
  unfold endpointMomentum YMEYM.DiskSource.endpointLegN
  split_ifs with hh hp
  · exact hHard _ hh.1 (by omega)
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  · simp

theorem endpointParameter_total_zero {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0) :
    (∑ ab : CommonPair m, endpointParameter B hard P ab) = 0 := by
  apply momentumParameter_total_zero B hB (endpointMomentum hard P)
    (endpointMomentum_null B hard P hHard hP)
  rw [endpointMomentum_sum, hconservation]

theorem naturalMomentum_endpoint {m : ℕ} (hard : ℕ → V) (P : V) (i : ℕ) :
    naturalMomentum (endpointMomentum (m:=m) hard P) i =
      YMEYM.DiskSource.endpointLegN ℂ hard P (m+3) i := by
  by_cases hi : 1 ≤ i ∧ i ≤ m+3
  · rw [naturalMomentum, dite_eq_left hi]
    simp only [endpointMomentum, Nat.sub_add_cancel hi.1]
  · rw [naturalMomentum, dite_eq_right hi]
    have hh : ¬ (1 ≤ i ∧ i ≤ m+3-2) := by omega
    have hp : ¬ (i=m+3-1 ∨ i=m+3) := by omega
    simp only [YMEYM.DiskSource.endpointLegN, hh, ite_false, hp]

theorem halfPhysical_endpoint_table {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hard : ℕ → V) (P : V) :
    halfPhysicalTable B (endpointMomentum (m:=m) hard P) =
      fun i j => (1/2 : ℂ) * YMEYM.DiskSource.mandelstam B hard P (m+3) i j := by
  funext i j
  rw [halfPhysicalTable, naturalMomentum_endpoint, naturalMomentum_endpoint]
  unfold YMEYM.DiskSource.mandelstam
  ring

theorem physicalMandelstam_endpoint_table {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hard : ℕ → V) (P : V) :
    physicalMandelstamTable B (endpointMomentum (m:=m) hard P) =
      YMEYM.DiskSource.mandelstam B hard P (m+3) := by
  funext i j
  rw [physicalMandelstamTable, halfPhysicalTable, naturalMomentum_endpoint, naturalMomentum_endpoint]
  rfl

theorem bgTable_halfEndpoint_agreeOn {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) :
    YMEYM.BGRightCut140.AgreeOn (bgTable (endpointParameter (m:=m) B hard P))
      (fun i j => (1/2 : ℂ) * YMEYM.DiskSource.mandelstam B hard P (m+3) i j) (domainWord m) := by
  have h := bgTable_halfPhysical_agreeOn B hB (endpointMomentum (m:=m) hard P)
    (endpointMomentum_null B hard P hHard hP)
  rw [halfPhysical_endpoint_table] at h
  exact h

theorem fullMandelstam_endpoint_agreeOn {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) :
    YMEYM.BGRightCut140.AgreeOn (bgTable ((2:ℂ) • endpointParameter (m:=m) B hard P))
      (YMEYM.DiskSource.mandelstam B hard P (m+3)) (domainWord m) := by
  have h := fullMandelstam_physical_agreeOn B hB (endpointMomentum (m:=m) hard P)
    (endpointMomentum_null B hard P hHard hP)
  rw [physicalMandelstam_endpoint_table] at h
  exact h

theorem fullEndpointParameter_total_zero {m : ℕ} (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ x y, B x y = B y x) (hard : ℕ → V) (P : V)
    (hHard : ∀ i, 1 ≤ i → i ≤ m+1 → B (hard i) (hard i) = 0)
    (hP : B P P = 0) (hconservation : (∑ i ∈ Finset.Icc 1 (m+1), hard i) + P = 0) :
    (∑ ab : CommonPair m, ((2:ℂ) • endpointParameter B hard P) ab) = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    endpointParameter_total_zero B hB hard P hHard hP hconservation, mul_zero]

end YMEYM.PhysicalEndpointPairAdapter20261008
end
