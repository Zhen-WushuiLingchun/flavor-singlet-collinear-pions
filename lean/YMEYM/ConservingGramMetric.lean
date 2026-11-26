import YMEYM.ConservingGramPerturbation

namespace YMEYM.ConservingGramMetric
noncomputable section
open YMEYM.CayleyTrees YMEYM.CayleySoftRegular YMEYM.ChiralSoftRegular
open YMEYM.CayleyPairingSpecialization YMEYM.ConservingGramPerturbation

variable {K α V : Type*} [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (p : α → V) (u v : α)

def gram (i j : α) : PowerSeries K :=
  PowerSeries.C (B (p i) (p j)) + PowerSeries.C (coefficient u v i j) * PowerSeries.X

def gramMatrix : Matrix α α (LaurentSeries K) := fun i j => inclusion (gram B p u v i j)

def metric : (α → LaurentSeries K) →ₗ[LaurentSeries K]
    (α → LaurentSeries K) →ₗ[LaurentSeries K] LaurentSeries K :=
  Matrix.toBilin' (gramMatrix B p u v)

def letter (i : α) : α → LaurentSeries K := Pi.single i 1

theorem metric_letter (i j : α) :
    metric B p u v (letter i) (letter j) = inclusion (gram B p u v i j) :=
  Matrix.toBilin'_single _ i j

theorem pair_specializes (i j : α) :
    Specializes (metric B p u v (letter i) (letter j)) (B (p i) (p j)) := by
  refine ⟨gram B p u v i j, (metric_letter B p u v i j).symm, ?_⟩
  simp [gram]

theorem letter_null (huv : u ≠ v) (i : α) (hi : B (p i) (p i) = 0) :
    metric B p u v (letter i) (letter i) = 0 := by
  simp [metric_letter, gram, hi, coefficient_diagonal u v huv]

theorem metric_symmetric (hB : ∀ x y, B x y = B y x)
    (x y : α → LaurentSeries K) : metric B p u v x y = metric B p u v y x := by
  have hs : ∀ i j, gram B p u v i j = gram B p u v j i := by
    intro i j; simp only [gram, hB, coefficient_symmetric u v i j]
  simp only [metric, Matrix.toBilin'_apply, gramMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs]
  ring

def normSeries (s : Finset α) : PowerSeries K :=
  ∑ i ∈ s, ∑ j ∈ s, gram B p u v i j

theorem normSeries_eq (s : Finset α) :
    normSeries B p u v s =
      PowerSeries.C (B (∑ i ∈ s, p i) (∑ i ∈ s, p i)) +
        PowerSeries.C (subsetCoefficient u v s) * PowerSeries.X := by
  simp [normSeries, gram, subsetCoefficient, map_sum, LinearMap.sum_apply,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem metric_sum (s : Finset α) :
    metric B p u v (∑ i ∈ s, letter i) (∑ i ∈ s, letter i) =
      inclusion (normSeries B p u v s) := by
  simp [normSeries, map_sum, LinearMap.sum_apply, metric_letter]
  rw [Finset.sum_comm]

theorem sum_norm_ne_zero (s : Finset α) (h2 : 2 ≤ s.card)
    (hp : s.card < Fintype.card α) :
    metric B p u v (∑ i ∈ s, letter i) (∑ i ∈ s, letter i) ≠ 0 := by
  rw [metric_sum]
  intro hz
  have hi : Function.Injective (inclusion : PowerSeries K →+* LaurentSeries K) :=
    HahnSeries.ofPowerSeries_injective
  have hn : normSeries B p u v s = 0 := hi (by simpa using hz)
  have hc := congrArg (PowerSeries.coeff 1) hn
  rw [normSeries_eq] at hc
  have he : subsetCoefficient (K := K) u v s = 0 := by simpa using hc
  exact subsetCoefficient_ne_zero u v s h2 hp he

def parent : α → LaurentSeries K := -(∑ i : α, letter i)

theorem conservation : (∑ i : α, letter (K := K) i) + parent (K := K) = 0 := by
  simp [parent]

theorem parent_null (h : B (∑ i, p i) (∑ i, p i) = 0) :
    metric B p u v (parent (K := K)) parent = 0 := by
  simp only [parent, map_neg, LinearMap.neg_apply, neg_neg]
  rw [metric_sum, normSeries_eq, subsetCoefficient_univ]
  rw [h]
  simp only [map_zero, zero_mul, add_zero]

theorem subset_parent_eq_compl (s : Finset α) :
    (∑ i ∈ s, letter (K := K) i) + parent = -(∑ i ∈ sᶜ, letter i) := by
  have h := Finset.sum_add_sum_compl s (letter (K := K))
  unfold parent
  rw [← h]
  abel

theorem subset_parent_norm_ne_zero (s : Finset α) (h2 : 2 ≤ sᶜ.card)
    (hp : sᶜ.card < Fintype.card α) :
    metric B p u v ((∑ i ∈ s, letter i) + parent) ((∑ i ∈ s, letter i) + parent) ≠ 0 := by
  rw [subset_parent_eq_compl]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact sum_norm_ne_zero B p u v sᶜ h2 hp

end
end YMEYM.ConservingGramMetric
