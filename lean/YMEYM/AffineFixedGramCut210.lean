import YMEYM.FixedMetricSeriesGram208

/-!
# Affine Gram paths in one fixed hyperbolic metric

This file turns two finite scalar Gram matrices into an explicit power-series
momentum path in the constant metric of continuation 208. The marked quadratic
form is computed without assuming a vector-space Gram realization.
-/

set_option autoImplicit false

namespace YMEYM.AffineFixedGramCut210

noncomputable section

open ChiralSoftRegular FixedMetricSeriesGram208
open scoped BigOperators

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

def affineGram (g₀ t : Matrix ι ι K) : Matrix ι ι (PowerSeries K) :=
  fun i j => PowerSeries.C (g₀ i j) + PowerSeries.X * PowerSeries.C (t i j)

def leg (g₀ t : Matrix ι ι K) (i : ι) : Sum ι ι → PowerSeries K :=
  seriesLeg (affineGram g₀ t) i

def parent (g₀ t : Matrix ι ι K) : Sum ι ι → PowerSeries K :=
  -(∑ i : ι, leg g₀ t i)

def weight (I : Finset ι) (i : ι) : K :=
  (if i ∈ I then 1 else 0) - 1 / 2

def marked (g₀ t : Matrix ι ι K) (I : Finset ι) : Sum ι ι → PowerSeries K :=
  (∑ i ∈ I, leg g₀ t i) + (1 / 2 : K) • parent g₀ t

theorem affineGram_symmetric (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i) (i j : ι) :
    affineGram g₀ t i j = affineGram g₀ t j i := by
  simp [affineGram, hg₀ i j, ht i j]

theorem affineGram_diag_zero (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i, g₀ i i = 0) (ht : ∀ i, t i i = 0) (i : ι) :
    affineGram g₀ t i i = 0 := by
  simp [affineGram, hg₀ i, ht i]

theorem leg_null (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i, g₀ i i = 0) (ht : ∀ i, t i i = 0) (i : ι) :
    seriesMetric (fixedMetric (K := K)) (leg g₀ t i) (leg g₀ t i) = 0 := by
  exact seriesLeg_null (affineGram g₀ t) (affineGram_diag_zero g₀ t hg₀ ht) i

theorem parent_conserved (g₀ t : Matrix ι ι K) :
    (∑ i : ι, leg g₀ t i) + parent g₀ t = 0 := by
  simp [parent]

theorem pair_sum (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i)
    (S T : Finset ι) :
    seriesMetric (fixedMetric (K := K))
      (∑ i ∈ S, leg g₀ t i) (∑ j ∈ T, leg g₀ t j) =
        ∑ i ∈ S, ∑ j ∈ T, affineGram g₀ t i j := by
  simp [leg, map_sum, seriesMetric_eq_gram (affineGram g₀ t)
    (affineGram_symmetric g₀ t hg₀ ht)]
  rw [Finset.sum_comm]

theorem affineGram_total (g₀ t : Matrix ι ι K) :
    (∑ i : ι, ∑ j : ι, affineGram g₀ t i j) =
      PowerSeries.C (∑ i : ι, ∑ j : ι, g₀ i j) +
        PowerSeries.X * PowerSeries.C (∑ i : ι, ∑ j : ι, t i j) := by
  simp [affineGram, Finset.sum_add_distrib, Finset.mul_sum, map_sum]

theorem parent_null (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i)
    (hzero₀ : (∑ i : ι, ∑ j : ι, g₀ i j) = 0)
    (hzerot : (∑ i : ι, ∑ j : ι, t i j) = 0) :
    seriesMetric (fixedMetric (K := K)) (parent g₀ t) (parent g₀ t) = 0 := by
  have hmass : seriesMetric (fixedMetric (K := K))
      (∑ i : ι, leg g₀ t i) (∑ j : ι, leg g₀ t j) = 0 := by
    rw [pair_sum g₀ t hg₀ ht Finset.univ Finset.univ,
      affineGram_total, hzero₀, hzerot]
    simp
  simpa only [parent, map_neg, LinearMap.neg_apply, neg_neg] using hmass

theorem marked_eq_weighted (g₀ t : Matrix ι ι K) (I : Finset ι) :
    marked g₀ t I = ∑ i : ι, weight (K := K) I i • leg g₀ t i := by
  simp [marked, parent, weight, sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum]
  rw [sub_eq_add_neg]

theorem marked_pair (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i) (I : Finset ι) :
    seriesMetric (fixedMetric (K := K)) (marked g₀ t I) (marked g₀ t I) =
      ∑ i : ι, ∑ j : ι,
        (weight (K := K) I i * weight (K := K) I j) • affineGram g₀ t i j := by
  rw [marked_eq_weighted]
  simp [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [leg]
  rw [smul_smul, seriesMetric_eq_gram (affineGram g₀ t)
    (affineGram_symmetric g₀ t hg₀ ht) i j]
  rw [affineGram_symmetric g₀ t hg₀ ht i j]

theorem scalar_affine (c a b : K) :
    c • (PowerSeries.C a + PowerSeries.X * PowerSeries.C b) =
      PowerSeries.C (c * a) + PowerSeries.X * PowerSeries.C (c * b) := by
  simp only [smul_add, PowerSeries.smul_eq_C_mul, map_mul]
  ring

/-- The actual marked momentum has an affine quadratic mass in the fixed
metric, with the exact finite weight dictionary required for the cut. -/
theorem marked_mass_affine (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i) (I : Finset ι) :
    seriesMetric (fixedMetric (K := K)) (marked g₀ t I) (marked g₀ t I) =
      PowerSeries.C (∑ i : ι, ∑ j : ι,
        weight (K := K) I i * weight (K := K) I j * g₀ i j) +
      PowerSeries.X * PowerSeries.C (∑ i : ι, ∑ j : ι,
        weight (K := K) I i * weight (K := K) I j * t i j) := by
  rw [marked_pair g₀ t hg₀ ht I]
  simp only [affineGram]
  simp_rw [scalar_affine]
  simp [Finset.sum_add_distrib, Finset.mul_sum, map_sum]

/-- The endpoint pairing of the explicit legs is the prescribed constant
Gram matrix, independent of the deformation direction. -/
theorem endpoint_pair (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i) (i j : ι) :
    Matrix.toBilin' (fixedMetric (K := K))
      (atZero (leg g₀ t i)) (atZero (leg g₀ t j)) = g₀ i j := by
  rw [leg, leg, endpoint_pairing (affineGram g₀ t)
    (affineGram_symmetric g₀ t hg₀ ht) i j]
  simp [affineGram]

/-- At a marked endpoint zero and a nonzero explicit direction, the physical
marked norm is exactly linear in `X`, with a unit power-series slope. -/
theorem marked_simple_cut (g₀ t : Matrix ι ι K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i)
    (ht : ∀ i j, t i j = t j i) (I : Finset ι)
    (hendpoint : (∑ i : ι, ∑ j : ι,
      weight (K := K) I i * weight (K := K) I j * g₀ i j) = 0)
    (hdirection : (∑ i : ι, ∑ j : ι,
      weight (K := K) I i * weight (K := K) I j * t i j) ≠ 0) :
    seriesMetric (fixedMetric (K := K)) (marked g₀ t I) (marked g₀ t I) =
      PowerSeries.X * PowerSeries.C (∑ i : ι, ∑ j : ι,
        weight (K := K) I i * weight (K := K) I j * t i j) ∧
      PowerSeries.constantCoeff (PowerSeries.C (∑ i : ι, ∑ j : ι,
        weight (K := K) I i * weight (K := K) I j * t i j)) ≠ 0 := by
  constructor
  · rw [marked_mass_affine g₀ t hg₀ ht I, hendpoint]
    simp
  · simpa using hdirection

end

end YMEYM.AffineFixedGramCut210
