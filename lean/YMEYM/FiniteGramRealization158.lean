import YMEYM.ActualCayleyKK148
import YMEYM.BGRightCut140

set_option autoImplicit false
namespace YMEYM.FiniteGramRealization158
noncomputable section
open CayleyTrees DiskPeriodBG
open scoped BigOperators
variable {K : Type*} [Field K]

abbrev Label (H : List ℕ) := {i : ℕ // i ∈ H.toFinset}

def gramMatrix (H : List ℕ) (s : ℕ → ℕ → K) : Matrix (Label H) (Label H) K :=
  fun i j => if i = j then 0 else sp s i.val j.val / 2

def metric (H : List ℕ) (s : ℕ → ℕ → K) :
    (Label H → K) →ₗ[K] (Label H → K) →ₗ[K] K :=
  Matrix.toBilin' (gramMatrix H s)

def letter (H : List ℕ) (i : ℕ) : Label H → K :=
  if hi : i ∈ H.toFinset then Pi.single ⟨i,hi⟩ 1 else 0

theorem metric_letter (H : List ℕ) (s : ℕ → ℕ → K) (i j : ℕ)
    (hi : i ∈ H) (hj : j ∈ H) :
    metric H s (letter H i) (letter H j) = if i = j then 0 else sp s i j / 2 := by
  simp only [letter, List.mem_toFinset.mpr hi, List.mem_toFinset.mpr hj, dite_true,
    metric, Matrix.toBilin'_single, gramMatrix]
  simp only [Subtype.mk.injEq]

theorem letter_null (H : List ℕ) (s : ℕ → ℕ → K) (i : ℕ) :
    metric H s (letter H i) (letter H i) = 0 := by
  by_cases hi : i ∈ H
  · simp [metric_letter H s i i hi hi]
  · simp [letter, hi]

theorem metric_symmetric (H : List ℕ) (s : ℕ → ℕ → K)
    (v w : Label H → K) : metric H s v w = metric H s w v := by
  simp only [metric, Matrix.toBilin'_apply, gramMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), sp_comm s j.val i.val]
    ring

variable [CharZero K]

theorem prop_eq_mass (H : List ℕ) (s : ℕ → ℕ → K) (A : List ℕ)
    (hA : A.Nodup) (hAH : ∀ i ∈ A, i ∈ H) :
    CayleyTrees.prop (metric H s) (A.map (letter H)) = sA s A := by
  induction A with
  | nil => simp [CayleyTrees.prop,total,sA]
  | cons i A ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hA
    have hiH := hAH i List.mem_cons_self
    have hAH' : ∀ j ∈ A, j ∈ H := fun j hj => hAH j (List.mem_cons_of_mem i hj)
    have hc : 2 * metric H s (letter H i) (total (A.map (letter H))) =
        (A.map (sp s i)).sum := by
      simp only [total, map_list_sum, List.map_map, Function.comp_def]
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      rw [metric_letter H s i j hiH (hAH' j hj), ite_eq_right (fun (he : i = j) => hnot (he ▸ hj))]
      field_simp
    have hh := ih hnd hAH'
    unfold CayleyTrees.prop at hh ⊢
    simp only [total, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [letter_null, metric_symmetric H s ((A.map (letter H)).sum) (letter H i)]
    change 0 + metric H s (letter H i) (total (A.map (letter H))) +
      (metric H s (letter H i) (total (A.map (letter H))) +
        metric H s (total (A.map (letter H))) (total (A.map (letter H)))) = _
    rw [hh,sA]
    linear_combination hc

variable {V : Type*} [AddCommGroup V] [Module K V]

def supportedLeg (H : List ℕ) (k : ℕ → V) (i : ℕ) : V :=
  if i ∈ H then k i else 0

theorem supportedLeg_map (H A : List ℕ) (k : ℕ → V)
    (hA : ∀ i ∈ A, i ∈ H) : A.map (supportedLeg H k) = A.map k := by
  apply List.map_congr_left
  intro i hi
  simp [supportedLeg, hA i hi]

theorem pair_specializes (H : List ℕ) (p : ℕ → ℕ → PowerSeries K)
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hp : ∀ i ∈ H, ∀ j ∈ H, sp (BGRightCut140.endpointTable p) i j = 2 * B (k i) (k j))
    (i j : ℕ) : CayleySoftRegular.Specializes
      (metric H (BGRightCut140.laurentTable p) (letter H i) (letter H j))
      (B (supportedLeg H k i) (supportedLeg H k j)) := by
  by_cases hi : i ∈ H
  · by_cases hj : j ∈ H
    · simp only [supportedLeg, hi, hj, ite_true]
      rw [metric_letter H _ i j hi hj]
      by_cases hij : i = j
      · subst j
        simp only [ite_true, hn i hi]
        exact CayleySoftRegular.specializes_zero
      · rw [ite_eq_right hij]
        have htwo : CayleySoftRegular.Specializes (2 : LaurentSeries K) (2 : K) :=
          ⟨(2 : PowerSeries K), map_ofNat _ 2, map_ofNat _ 2⟩
        have hh := CayleySoftRegular.specializes_mul (BGRightCut140.sp_specializes p i j)
          (CayleySoftRegular.specializes_inv htwo (by norm_num))
        rw [hp i hi j hj] at hh
        convert hh using 1 <;> field_simp
    · simp only [letter, List.mem_toFinset, dite_false, map_zero,
        supportedLeg, hj, ite_false]
      exact CayleySoftRegular.specializes_zero
  · simp only [letter, List.mem_toFinset, dite_false, map_zero,
      LinearMap.zero_apply, supportedLeg, hi, ite_false]
    exact CayleySoftRegular.specializes_zero

theorem numerator_specializes (H : List ℕ) (p : ℕ → ℕ → PowerSeries K)
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hp : ∀ i ∈ H, ∀ j ∈ H, sp (BGRightCut140.endpointTable p) i j = 2 * B (k i) (k j))
    (A : List ℕ) (hA : ∀ i ∈ A, i ∈ H)
    (hr : ∀ T : List ℕ, T.Subperm A → 3 ≤ T.length → T.length < A.length →
      T.length % 2 = 1 → CayleyTrees.prop B (T.map k) ≠ 0) :
    CayleySoftRegular.Specializes
      (CayleyTrees.numer (metric H (BGRightCut140.laurentTable p)) (A.map (letter H)))
      (CayleyTrees.numer B (A.map k)) := by
  have hr' : ActualCayleyKK148.ProperOddSubwords B (supportedLeg H k) A := by
    intro T hT h3 hlen ho
    rw [supportedLeg_map H T k (fun i hi => hA i (hT.subset hi))]
    exact hr T hT h3 hlen ho
  have hh := ActualCayleyKK148.numerator_specializes_proper B
    (metric H (BGRightCut140.laurentTable p)) (supportedLeg H k) (letter H)
    (pair_specializes H p B k hn hp) A hr'
  simpa only [supportedLeg_map H A k hA] using hh

end
end YMEYM.FiniteGramRealization158

