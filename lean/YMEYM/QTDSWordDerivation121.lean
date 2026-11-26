import YMEYM.QTDSFormalSeries120
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Finsupp.Weight

/-!
An ordered-word coefficient algebra for the QTDS directional derivative.
The word alphabet is arbitrary and `K[FreeMonoid ι]` is a free associative algebra:
concatenation, rather than a commutative monomial product, is its multiplication.
The central `PowerSeries` parameter records field degree. This file does not
identify a formal field with a physical perturbiner.
-/

set_option autoImplicit false

namespace YMEYM.QTDSWordDerivation121

open YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSFormalSeries120

variable {K ι : Type*} [CommRing K]

abbrev WordPoly (K ι : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid ι)
abbrev WordSeries (K ι : Type*) [CommRing K] := PowerSeries (WordPoly K ι)

/-- The sum of the source-momentum tags on the letters of an ordered word. -/
def wordWeight (t : ι → K) (w : FreeMonoid ι) : K := (w.toList.map t).sum

theorem wordWeight_nil (t : ι → K) : wordWeight t [] = 0 := rfl

theorem wordWeight_mul (t : ι → K) (u v : FreeMonoid ι) :
    wordWeight t (u * v) = wordWeight t u + wordWeight t v := by
  simp [wordWeight]

/-- Forget order only to record how often each external letter occurs. -/
noncomputable def wordCount (w : FreeMonoid ι) : ι →₀ ℕ :=
  (w.toList.map fun a => Finsupp.single a 1).sum

theorem wordCount_mul (u v : FreeMonoid ι) :
    wordCount (u * v) = wordCount u + wordCount v := by
  simp [wordCount]

theorem weight_wordCount (t : ι → K) (w : FreeMonoid ι) :
    Finsupp.weight t (wordCount w) = wordWeight t w := by
  change Finsupp.weight t ((w.toList.map fun a => Finsupp.single a 1).sum) =
    (w.toList.map t).sum
  have h : ∀ l : List ι,
      Finsupp.weight t ((l.map fun a => Finsupp.single a 1).sum) = (l.map t).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [Finsupp.weight_single, ih]
  exact h w.toList

/-- The coefficientwise weight map on finite ordered-word polynomials. -/
noncomputable def polyWeightMap (t : ι → K) :
    WordPoly K ι →ₗ[K] WordPoly K ι :=
  (Finsupp.linearCombination K
    (fun w : FreeMonoid ι => wordWeight t w • MonoidAlgebra.single w (1 : K))).comp
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem polyWeightMap_single (t : ι → K) (w : FreeMonoid ι) (c : K) :
    polyWeightMap t (MonoidAlgebra.single w c) =
      MonoidAlgebra.single w (wordWeight t w * c) := by
  simp [polyWeightMap, Finsupp.linearCombination_single,
    MonoidAlgebra.smul_single, mul_comm]

theorem polyWeightMap_mul (t : ι → K) (f g : WordPoly K ι) :
    polyWeightMap t (f * g) = polyWeightMap t f * g + f * polyWeightMap t g := by
  induction f using MonoidAlgebra.induction_linear generalizing g with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
      simp [add_mul, map_add, hf₁, hf₂, add_add_add_comm]
  | single u a =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ =>
          simp [mul_add, map_add, hg₁, hg₂, add_add_add_comm]
      | single v b =>
          simp only [MonoidAlgebra.single_mul_single, polyWeightMap_single]
          rw [wordWeight_mul]
          rw [← MonoidAlgebra.single_add]
          congr 1
          ring

/-- The actual additive ordered-word derivation; no commuting-word quotient is used. -/
noncomputable def polyDeriv (t : ι → K) : NCDerivation (WordPoly K ι) where
  toAdd := (polyWeightMap t).toAddMonoidHom
  leibniz := polyWeightMap_mul t

theorem polyDeriv_single (t : ι → K) (w : FreeMonoid ι) (c : K) :
    (polyDeriv t).apply (MonoidAlgebra.single w c) =
      MonoidAlgebra.single w (wordWeight t w * c) :=
  polyWeightMap_single t w c

/-- The ordered coefficient formula for finite polynomial multiplication. -/
theorem coeff_poly_mul [DecidableEq (FreeMonoid ι)]
    (f g : WordPoly K ι) (w : FreeMonoid ι) :
    (f * g).coeff w =
      f.coeff.sum (fun u a =>
        g.coeff.sum (fun v b => if u * v = w then a * b else 0)) := by
  classical
  exact MonoidAlgebra.coeff_mul f g w

/-- The two-stage Cauchy formula keeps both central degree and word order. -/
theorem coeff_series_mul_words [DecidableEq (FreeMonoid ι)]
    (f g : WordSeries K ι) (n : ℕ) (w : FreeMonoid ι) :
    (PowerSeries.coeff n (f * g)).coeff w =
      ∑ p ∈ Finset.antidiagonal n,
        (PowerSeries.coeff p.1 f).coeff.sum (fun u a =>
          (PowerSeries.coeff p.2 g).coeff.sum (fun v b =>
            if u * v = w then a * b else 0)) := by
  classical
  rw [PowerSeries.coeff_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_poly_mul]

/-- Apply the word derivation separately to each central degree coefficient. -/
noncomputable def seriesWeightFun (t : ι → K) (f : WordSeries K ι) :
    WordSeries K ι :=
  PowerSeries.mk fun n => (polyDeriv t).apply (PowerSeries.coeff n f)

theorem coeff_seriesWeightFun (t : ι → K) (f : WordSeries K ι) (n : ℕ) :
    PowerSeries.coeff n (seriesWeightFun t f) =
      (polyDeriv t).apply (PowerSeries.coeff n f) := by
  simp [seriesWeightFun]

/-- Momentum weighting respects the ordered Cauchy product in the completion. -/
noncomputable def seriesDeriv (t : ι → K) : NCDerivation (WordSeries K ι) where
  toAdd :=
    { toFun := seriesWeightFun t
      map_zero' := by ext n; simp [coeff_seriesWeightFun, NCDerivation.apply]
      map_add' := by
        intro f g
        ext n
        simp [coeff_seriesWeightFun, NCDerivation.map_add] }
  leibniz := by
    intro f g
    change seriesWeightFun t (f * g) =
      seriesWeightFun t f * g + f * seriesWeightFun t g
    apply PowerSeries.ext
    intro n
    simp only [coeff_seriesWeightFun, PowerSeries.coeff_mul, map_add]
    change (polyDeriv t).toAdd
        (∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) = _
    rw [map_sum]
    calc
      (∑ p ∈ Finset.antidiagonal n,
        (polyDeriv t).toAdd (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)) =
          ∑ p ∈ Finset.antidiagonal n,
            ((polyDeriv t).toAdd (PowerSeries.coeff p.1 f) * PowerSeries.coeff p.2 g +
              PowerSeries.coeff p.1 f * (polyDeriv t).toAdd (PowerSeries.coeff p.2 g)) := by
                apply Finset.sum_congr rfl
                intro p _
                exact (polyDeriv t).map_mul _ _
      _ = _ := Finset.sum_add_distrib

theorem coeff_seriesDeriv (t : ι → K) (f : WordSeries K ι) (n : ℕ) :
    PowerSeries.coeff n ((seriesDeriv t).apply f) =
      (polyDeriv t).apply (PowerSeries.coeff n f) :=
  coeff_seriesWeightFun t f n

/-- Actual word coefficient of the momentum derivative at any central degree. -/
theorem coeff_word_seriesDeriv (t : ι → K) (f : WordSeries K ι)
    (n : ℕ) (w : FreeMonoid ι) :
    (PowerSeries.coeff n ((seriesDeriv t).apply f)).coeff w =
      wordWeight t w * (PowerSeries.coeff n f).coeff w := by
  rw [coeff_seriesDeriv]
  induction PowerSeries.coeff n f using MonoidAlgebra.induction_linear with
  | zero => change ((polyWeightMap t) 0).coeff w = _; simp
  | add f g hf hg =>
      simp only [NCDerivation.map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hf, hg]
      ring
  | single u c =>
      rw [polyDeriv_single]
      by_cases h : u = w
      · subst h; simp
      · simp [h]

/-- A free ordered external wave occupies exactly one central degree. -/
noncomputable def letterField (a : ι) : WordSeries K ι :=
  PowerSeries.mk fun n => if n = 1 then MonoidAlgebra.single (FreeMonoid.of a) (1 : K) else 0

theorem letterField_constant (a : ι) :
    PowerSeries.constantCoeff (letterField (K := K) a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [letterField]

theorem letterField_coeff_one (a : ι) :
    PowerSeries.coeff 1 (letterField (K := K) a) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : K) := by
  simp [letterField]

theorem wordWeight_of (t : ι → K) (a : ι) :
    wordWeight t (FreeMonoid.of a) = t a := by
  simp [wordWeight]

theorem derivative_letterField_coeff_one (t : ι → K) (a : ι) :
    PowerSeries.coeff 1 ((seriesDeriv t).apply (letterField (K := K) a)) =
      MonoidAlgebra.single (FreeMonoid.of a) (t a) := by
  rw [coeff_seriesDeriv, letterField_coeff_one, polyDeriv_single, wordWeight_of]
  simp

/-- The 120 local map with ordered-word coefficients has its concrete momentum derivation. -/
theorem mapped_field_derivative (t : ι → K) (X Y : WordSeries K ι)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    let m := seriesLocalMap X Y hX hY
    (seriesDeriv t).apply m.B =
      m.RY * (seriesDeriv t).apply Y * m.RX -
        m.B * (seriesDeriv t).apply X * m.B := by
  dsimp
  simpa only [seriesLocalMap_X, seriesLocalMap_Y] using
    (seriesLocalMap X Y hX hY).deriv_B (seriesDeriv t)

/-- Concrete two-wave instance of 120: the denominator unit and all ordered
derivatives are constructed from the word-series algebra itself. -/
noncomputable def letterLocalMap (a b : ι) : LocalMap (WordSeries K ι) :=
  seriesLocalMap (letterField a) (letterField b)
    (letterField_constant a) (letterField_constant b)

theorem letterLocalMap_derivative (t : ι → K) (a b : ι) :
    (seriesDeriv t).apply (letterLocalMap (K := K) a b).B =
      (letterLocalMap (K := K) a b).RY *
          (seriesDeriv t).apply (letterField b) *
          (letterLocalMap (K := K) a b).RX -
        (letterLocalMap (K := K) a b).B *
          (seriesDeriv t).apply (letterField a) *
          (letterLocalMap (K := K) a b).B := by
  exact mapped_field_derivative t (letterField a) (letterField b)
    (letterField_constant a) (letterField_constant b)

theorem letterLocalMap_derivative_coeff_one (t : ι → K) (a b : ι) :
    PowerSeries.coeff 1 ((seriesDeriv t).apply (letterLocalMap (K := K) a b).B) =
      MonoidAlgebra.single (FreeMonoid.of b) (t b) := by
  rw [coeff_seriesDeriv]
  change (polyDeriv t).apply
      (PowerSeries.coeff 1
        (seriesLocalMap (letterField a) (letterField b)
          (letterField_constant a) (letterField_constant b)).B) = _
  rw [coeff_one_B, letterField_coeff_one, polyDeriv_single, wordWeight_of]
  simp

end YMEYM.QTDSWordDerivation121
