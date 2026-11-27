import YMEYM.Round8PfaffianMinorContraction
import YMEYM.Round8ReducedPfaffian

/-! The frozen Pfaffian minor identity and the consequent equality of reduced
Pfaffians on the scattering equations. -/
set_option autoImplicit false

namespace PionProjection.TracePair

open PfaffianOrder
open scoped BigOperators

universe u

private theorem cofactor_wedge {K : Type*} [Field K] [CharZero K] (M : ℕ → ℕ → K) (n : ℕ)
    (hM : ∀ a b, M a b = -M b a) (x : ℕ → K)
    (hker : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, M a b * x b = 0)
    (he : n % 2 = 0) (a b c : ℕ)
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n) :
    x a * cofactor M n b c - x b * cofactor M n a c + x c * cofactor M n a b = 0 := by
  let W (a b c : ℕ) := x a * cofactor M n b c - x b * cofactor M n a c + x c * cofactor M n a b
  change W a b c = 0
  have swapFirst (a b c : ℕ) : W a b c = -W b a c := by
    dsimp [W]
    rw [cofactor_skew M n a b]
    ring
  have swapLast (a b c : ℕ) : W a b c = -W a c b := by
    dsimp [W]
    rw [cofactor_skew M n b c]
    ring
  have sorted (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ n) :
      W a b c = 0 := cofactor_wedge_of_lt M n hM x hker he a b c ha hab hbc hc
  by_cases hab : a = b
  · subst b
    simp [W]
  by_cases hbc : b = c
  · subst c
    simp [W]
  by_cases hac : a = c
  · subst c
    simp only [W, cofactor_self, mul_zero, sub_zero]
    rw [cofactor_skew M n b a]
    ring
  rcases lt_or_gt_of_ne hab with hab' | hab'
  · rcases lt_or_gt_of_ne hbc with hbc' | hbc'
    · exact sorted a b c ha.1 hab' hbc' hc.2
    · rcases lt_or_gt_of_ne hac with hac' | hac'
      · rw [swapLast a b c, sorted a c b ha.1 hac' hbc' hb.2, neg_zero]
      · rw [swapLast a b c, swapFirst a c b, sorted c a b hc.1 hac' hab' hb.2, neg_zero, neg_zero]
  · rcases lt_or_gt_of_ne hac with hac' | hac'
    · rw [swapFirst a b c, sorted b a c hb.1 hab' hac' hc.2, neg_zero]
    · rcases lt_or_gt_of_ne hbc with hbc' | hbc'
      · rw [swapFirst a b c, swapLast b a c, sorted b c a hb.1 hbc' hac' ha.2, neg_zero, neg_zero]
      · rw [swapFirst a b c, swapLast b a c, swapFirst b c a,
          sorted c b a hc.1 hbc' hab' ha.2, neg_zero, neg_zero, neg_zero]

/-- Two simultaneous exterior kernel equations give the desired pairwise
proportionality. The pivot is used only when its exterior coordinate is nonzero. -/
private theorem proportional_from_wedges {K ι : Type*} [Field K]
    (valid : ι → Prop) (P : ι → ι → K) (x y : ι → K)
    (hx : ∀ a b c, valid a → valid b → valid c →
      x a * P b c - x b * P a c + x c * P a b = 0)
    (hy : ∀ a b c, valid a → valid b → valid c →
      y a * P b c - y b * P a c + y c * P a b = 0)
    (i j p q : ι) (hi : valid i) (hj : valid j) (hp : valid p) (hq : valid q) :
    P i j * (x p * y q - x q * y p) = P p q * (x i * y j - x j * y i) := by
  let D (a b : ι) := x a * y b - x b * y a
  change P i j * D p q = P p q * D i j
  have pivot (i j p q : ι) (hi : valid i) (hj : valid j) (hp : valid p) (hq : valid q)
      (hpq : D p q ≠ 0) : P i j * D p q = P p q * D i j := by
    have onRow (k : ι) (hk : valid k) : D p q * P p k - P p q * D p k = 0 := by
      dsimp only [D]
      linear_combination y p * hx p q k hp hq hk - x p * hy p q k hp hq hk
    have hix := onRow i hi
    have hjx := onRow j hj
    have recover (v : ι → K)
        (h : v p * P i j - v i * P p j + v j * P p i = 0)
        (hv : v p * D i j = v i * D p j - v j * D p i) :
        v p * (P i j * D p q - P p q * D i j) = 0 := by
      linear_combination D p q * h + v i * hjx - v j * hix - P p q * hv
    have ex := recover x (hx p i j hp hi hj) (by dsimp only [D]; ring)
    have ey := recover y (hy p i j hp hi hj) (by dsimp only [D]; ring)
    apply sub_eq_zero.mp
    by_cases hxp : x p = 0
    · have hyp : y p ≠ 0 := fun h => hpq (by simp [D, hxp, h])
      exact (mul_eq_zero.mp ey).resolve_left hyp
    · exact (mul_eq_zero.mp ex).resolve_left hxp
  by_cases hpq : D p q = 0
  · by_cases hij : D i j = 0
    · rw [hpq, hij, mul_zero, mul_zero]
    · exact (pivot p q i j hp hq hi hj hij).symm
  · exact pivot i j p q hi hj hp hq hpq

theorem minorIdentityContract : MinorIdentityContract.{u} := by
  intro K _ _ n M x y i j p q he hi hij hj hp hpq hq hM _ hx hy
  change signedMinor M n i j * (x p * y q - x q * y p) =
    signedMinor M n p q * (x i * y j - x j * y i)
  simpa only [cofactor_of_lt M n hij, cofactor_of_lt M n hpq] using
    proportional_from_wedges (fun a : ℕ => 1 ≤ a ∧ a ≤ n) (cofactor M n) x y
      (cofactor_wedge M n hM x hx he) (cofactor_wedge M n hM y hy he)
      i j p q ⟨hi, by omega⟩ ⟨by omega, hj⟩ ⟨hp, by omega⟩ ⟨by omega, hq⟩

theorem reducedPfaffianContract : ReducedPfaffianContract.{u} :=
  reducedPfaffian_of_minor minorIdentityContract

end PionProjection.TracePair
