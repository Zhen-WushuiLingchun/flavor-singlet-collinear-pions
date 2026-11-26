import YMEYM.HardAdlerJetProlongation20261016
import YMEYM.JetFourierEvaluation20261014

/-! H, module 4 (cc-physics-20261016). Plane-wave evaluation tools for a leg of exactly zero momentum.

For the actual Fourier evaluation `JetFourierEvaluation20261014.evaluateJet q x` and a position `i` with
`q mu i = 0` for every `mu`, we PROVE:
* `freeAt i` (set `z_i = 0`) commutes with every `multiFourier`, and `pderiv i` commutes with every
  `multiFourier` (this is where `q mu i = 0` enters);
* the chain rule `freeAt i (pderiv i (ev_x G)) = ev_(freeAt ∘ x) (prolong η G)` whenever
  `ev_(freeAt ∘ x) (η b) = freeAt i (pderiv i (x b))`;
* coefficient extraction `P.coeff (d + e_i) = (freeAt i (pderiv i P)).coeff d` for `d i = 0`;
* down-set congruence, field-factor transfer, and the strict top-coefficient congruence for
  polynomials with at least two field factors.
Nothing about the physical field or any Euler/Ward identity is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
open MvPolynomial

namespace YMEYM.ActionHardAdler20261016
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.JetFourierEvaluation20261014
open YMEYM.CyclicColorEvaluation20261014 (Variables)
open YMEYM.CyclicPositionDerivation20261014

/-! ## Setting one plane-wave variable to zero -/

section Free
variable {K : Type*} [CommRing K] {n : ℕ}

/-- `z_i ↦ 0`. -/
def freeAt (i : Fin n) : Variables K n →ₐ[K] Variables K n := aeval (fun j => if j = i then 0 else X j)

theorem freeAt_monomial (i : Fin n) (e : Fin n →₀ ℕ) (c : K) :
    freeAt i (monomial e c) = if e i = 0 then monomial e c else 0 := by
  unfold freeAt
  rw [aeval_monomial]
  split_ifs with he
  · rw [monomial_eq, algebraMap_eq]
    refine congrArg (C c * ·) ?_
    apply Finsupp.prod_congr
    intro j hj
    rw [if_neg]
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) he
  · rw [Finsupp.prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.mpr he)
      (by rw [if_pos rfl, zero_pow he]), mul_zero]

theorem coeff_freeAt (i : Fin n) (f : Variables K n) (d : Fin n →₀ ℕ) :
    (freeAt i f).coeff d = if d i = 0 then f.coeff d else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [freeAt_monomial]
    by_cases hed : e = d
    · rw [← hed]
      by_cases he : e i = 0 <;> simp [he]
    · rw [coeff_monomial, if_neg hed]
      split_ifs <;> simp [coeff_monomial, hed]
  | add f g hf hg =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hf, hg]
    split_ifs <;> simp

theorem freeAt_idem (i : Fin n) (f : Variables K n) : freeAt i (freeAt i f) = freeAt i f := by
  apply MvPolynomial.ext; intro d
  rw [coeff_freeAt, coeff_freeAt]
  split_ifs <;> simp

theorem freeAt_X_self (i : Fin n) : freeAt i (X i : Variables K n) = 0 := by
  simp [freeAt]

theorem pderiv_freeAt (i : Fin n) (f : Variables K n) : pderiv i (freeAt i f) = 0 := by
  apply MvPolynomial.ext; intro d
  rw [coeff_pderiv, coeff_freeAt, if_neg (by simp), zero_mul]
  simp

theorem freeAt_multiFourier {ι : Type*} [Fintype ι] (i : Fin n) (qv : ι → Fin n → K) (I : ι →₀ ℕ)
    (f : Variables K n) : freeAt i (multiFourier qv I f) = multiFourier qv I (freeAt i f) := by
  apply MvPolynomial.ext; intro d
  rw [coeff_freeAt, coefficient_multiFourier, coefficient_multiFourier, coeff_freeAt]
  split_ifs <;> simp

theorem positionWeight_add_single (s : Fin n → K) (d : Fin n →₀ ℕ) (i : Fin n) (hs : s i = 0) :
    positionWeight s (d + Finsupp.single i 1) = positionWeight s d := by
  unfold positionWeight
  simp only [Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  simp [Finsupp.single_apply, hs]

theorem jetMultiplier_add_single {ι : Type*} [Fintype ι] (qv : ι → Fin n → K) (I : ι →₀ ℕ)
    (d : Fin n →₀ ℕ) (i : Fin n) (hq : ∀ mu, qv mu i = 0) :
    jetMultiplier qv I (d + Finsupp.single i 1) = jetMultiplier qv I d := by
  unfold jetMultiplier
  simp only [positionWeight_add_single _ _ _ (hq _)]

/-- `d/dz_i` commutes with every Fourier multiplier when leg `i` carries zero momentum. -/
theorem pderiv_multiFourier {ι : Type*} [Fintype ι] (qv : ι → Fin n → K) (I : ι →₀ ℕ) (i : Fin n)
    (hq : ∀ mu, qv mu i = 0) (f : Variables K n) :
    pderiv i (multiFourier qv I f) = multiFourier qv I (pderiv i f) := by
  apply MvPolynomial.ext; intro d
  rw [coeff_pderiv, coefficient_multiFourier, coefficient_multiFourier, coeff_pderiv,
    jetMultiplier_add_single qv I d i hq]
  ring

/-- Coefficient extraction along the zero leg. -/
theorem coeff_add_single_eq (P : Variables K n) (i : Fin n) (d : Fin n →₀ ℕ) (hd : d i = 0) :
    P.coeff (d + Finsupp.single i 1) = (freeAt i (pderiv i P)).coeff d := by
  rw [coeff_freeAt, if_pos hd, coeff_pderiv, hd, Nat.cast_zero, zero_add, mul_one]

end Free

/-! ## Evaluation -/

section Eval
variable {K : Type*} [CommRing K] {n : ℕ} {A ι : Type*} [Fintype ι]
local notation "J" => Jet (R := K) (A := A) (ι := ι)

theorem freeAt_evaluateJet (qv : ι → Fin n → K) (x : A → Variables K n) (i : Fin n) (G : J) :
    freeAt i (evaluateJet qv x G) = evaluateJet qv (fun b => freeAt i (x b)) G := by
  have h : (freeAt i).comp (evaluateJet qv x) = evaluateJet qv (fun b => freeAt i (x b)) := by
    apply MvPolynomial.algHom_ext; rintro ⟨b, I⟩
    rw [AlgHom.comp_apply, evaluateJet_X, evaluateJet_X, freeAt_multiFourier]
  exact AlgHom.congr_fun h G

theorem evaluateJet_totalIdx (qv : ι → Fin n → K) (x : A → Variables K n) (I : ι →₀ ℕ) (G : J) :
    evaluateJet qv x (totalIdx I G) = multiFourier qv I (evaluateJet qv x G) := by
  induction I using totalIdx_induction with
  | h0 => rw [totalIdx_zero, multiFourier_zero]
  | hs I mu ih => rw [totalIdx_add_single, evaluateJet_total, ih, multiFourier_successor]

/-- Chain rule along the zero leg: the `z_i`-linear part of an evaluated jet polynomial is the
evaluated jet prolongation along the `z_i`-linear part of the field. -/
theorem chain_free (qv : ι → Fin n → K) (i : Fin n) (hq : ∀ mu, qv mu i = 0) (x : A → Variables K n)
    (η : A → J) (hη : ∀ b, evaluateJet qv (fun b => freeAt i (x b)) (η b) = freeAt i (pderiv i (x b)))
    (G : J) :
    freeAt i (pderiv i (evaluateJet qv x G)) = evaluateJet qv (fun b => freeAt i (x b)) (prolong η G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f z hf =>
    rcases z with ⟨b, I⟩
    simp only [map_mul, evaluateJet_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_multiFourier qv I i hq,
      freeAt_multiFourier, hf, freeAt_evaluateJet, prolong_X, evaluateJet_totalIdx, hη]

/-! ### Down-set congruence and vanishing -/

/-- Coefficient agreement on the down-set of `d`. -/
def AgreeBelow (d : Fin n →₀ ℕ) (f g : Variables K n) : Prop := ∀ e ≤ d, f.coeff e = g.coeff e
/-- Coefficient vanishing on the down-set of `d`. -/
def VanishBelow (d : Fin n →₀ ℕ) (f : Variables K n) : Prop := ∀ e ≤ d, f.coeff e = 0

theorem agreeBelow_mul {d : Fin n →₀ ℕ} {f f' g g' : Variables K n} (hf : AgreeBelow d f f')
    (hg : AgreeBelow d g g') : AgreeBelow d (f * g) (f' * g') := by
  intro e he
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl; intro uv huv
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [hf uv.1 (le_trans (by rw [← h]; exact le_self_add) he), hg uv.2 (le_trans (by rw [← h]; exact le_add_self) he)]

theorem agreeBelow_multiFourier {d : Fin n →₀ ℕ} (qv : ι → Fin n → K) (I : ι →₀ ℕ) {f g : Variables K n}
    (h : AgreeBelow d f g) : AgreeBelow d (multiFourier qv I f) (multiFourier qv I g) := by
  intro e he; rw [coefficient_multiFourier, coefficient_multiFourier, h e he]

theorem evaluateJet_agreeBelow (qv : ι → Fin n → K) {d : Fin n →₀ ℕ} (x y : A → Variables K n)
    (hxy : ∀ b, AgreeBelow d (x b) (y b)) (G : J) : AgreeBelow d (evaluateJet qv x G) (evaluateJet qv y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => intro e _; simp
  | add f g hf hg => intro e he; rw [map_add, map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hf e he, hg e he]
  | mul_X f z hf =>
    rcases z with ⟨b, I⟩
    rw [map_mul, map_mul, evaluateJet_X, evaluateJet_X]
    exact agreeBelow_mul hf (agreeBelow_multiFourier qv I (hxy b))

theorem vanishBelow_mul_left {d : Fin n →₀ ℕ} (g : Variables K n) {f : Variables K n} (hf : VanishBelow d f) :
    VanishBelow d (g * f) := by
  intro e he
  rw [coeff_mul]
  apply Finset.sum_eq_zero; intro uv huv
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [hf uv.2 (le_trans (by rw [← h]; exact le_add_self) he), mul_zero]

/-! ### Field-factor transfer -/

theorem multiFourier_atLeast (qv : ι → Fin n → K) (I : ι →₀ ℕ) {k : ℕ} {f : Variables K n}
    (hf : AtLeast k f) : AtLeast k (multiFourier qv I f) := by
  intro d hd; rw [coefficient_multiFourier, hf d hd, mul_zero]

theorem atLeast_C_transfer {k : ℕ} (a : K) (h : AtLeast k (C a : J)) : AtLeast k (C a : Variables K n) := by
  intro d hd
  rw [coeff_C]
  split_ifs with h0
  · subst h0
    rw [YMEYM.PolynomialProperOrder20261014.degree_zero] at hd
    have := h 0 (by rw [YMEYM.PolynomialProperOrder20261014.degree_zero]; exact hd)
    rwa [coeff_C, if_pos rfl] at this
  · rfl

/-- Evaluation at fields without constant term preserves the field-factor count. -/
theorem evaluateJet_atLeast (qv : ι → Fin n → K) (x : A → Variables K n) (hx : ∀ b, AtLeast 1 (x b))
    {k : ℕ} (G : J) (hG : AtLeast k G) : AtLeast k (evaluateJet qv x G) := by
  have hmono : ∀ (m : JetVar A ι →₀ ℕ) (c : K), ∀ j, AtLeast j (monomial m c : J) →
      AtLeast j (evaluateJet qv x (monomial m c)) := by
    intro m c
    refine MvPolynomial.induction_on_monomial
      (motive := fun p => ∀ j, AtLeast j p → AtLeast j (evaluateJet qv x p)) ?_ ?_ m c
    · intro a j hj
      rw [evaluateJet_C]
      exact atLeast_C_transfer a hj
    · intro p v hp j hj
      rcases v with ⟨b, I⟩
      rw [map_mul, evaluateJet_X]
      have h1 := hp (j - 1) (atLeast_of_mul_X _ hj)
      exact atLeast_mono (k := j) (m := j - 1 + 1) (by omega)
        (atLeast_mul h1 (multiFourier_atLeast qv I (hx b)))
  exact atLeast_of_monomials (evaluateJet qv x).toRingHom.toAddMonoidHom
    (fun m c hm => hmono m c k (atLeast_monomial m c hm)) G hG

/-! ### Strict top-coefficient congruence -/

/-- Truncation to the down-set of `d`. -/
def restrictBelow (d : Fin n →₀ ℕ) (f : Variables K n) : Variables K n :=
  ∑ e ∈ f.support.filter (· ≤ d), monomial e (f.coeff e)

theorem coeff_restrictBelow (d : Fin n →₀ ℕ) (f : Variables K n) (e : Fin n →₀ ℕ) :
    (restrictBelow d f).coeff e = if e ≤ d then f.coeff e else 0 := by
  unfold restrictBelow
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases he : e ∈ f.support
  · simp [he]
  · simp [he, MvPolynomial.notMem_support_iff.mp he]

theorem restrictBelow_agree (d : Fin n →₀ ℕ) (f : Variables K n) : AgreeBelow d f (restrictBelow d f) := by
  intro e he; rw [coeff_restrictBelow, if_pos he]

theorem evaluateJet_eq_eval₂Hom (qv : ι → Fin n → K) (x : A → Variables K n) (G : J) :
    evaluateJet qv x G = eval₂Hom C (jetValue qv x) G := by
  simp only [evaluateJet, aeval_def, algebraMap_eq]
  rfl

/-- The top coefficient of an evaluated polynomial with at least two field factors only sees field
coefficients strictly below the top. -/
theorem top_congr (qv : ι → Fin n → K) (x y : A → Variables K n) (d : Fin n →₀ ℕ)
    (hxy : ∀ b, ∀ e ≤ d, e ≠ d → (x b).coeff e = (y b).coeff e)
    (hx0 : ∀ b, (x b).coeff 0 = 0) (hy0 : ∀ b, (y b).coeff 0 = 0) (G : J) (hG : AtLeast 2 G) :
    (evaluateJet qv x G).coeff d = (evaluateJet qv y G).coeff d := by
  rw [evaluateJet_agreeBelow qv x (fun b => restrictBelow d (x b)) (fun b => restrictBelow_agree d (x b)) G d le_rfl,
    evaluateJet_agreeBelow qv y (fun b => restrictBelow d (y b)) (fun b => restrictBelow_agree d (y b)) G d le_rfl,
    evaluateJet_eq_eval₂Hom, evaluateJet_eq_eval₂Hom]
  refine YMEYM.PolynomialProperOrder20261014.actual_nonlinear_coefficient_strict
    (r := YMEYM.PolynomialProperOrder20261014.degree d) _ _ ?_ ?_ ?_ G
    ((atLeast_iff_support 2 G).mp hG) d le_rfl
  · rintro ⟨b, I⟩ e he
    show (multiFourier qv I (restrictBelow d (x b))).coeff e = (multiFourier qv I (restrictBelow d (y b))).coeff e
    rw [coefficient_multiFourier, coefficient_multiFourier, coeff_restrictBelow, coeff_restrictBelow]
    split_ifs with hed
    · rw [hxy b e hed (by rintro rfl; omega)]
    · rfl
  · rintro ⟨b, I⟩
    show (multiFourier qv I (restrictBelow d (x b))).coeff 0 = 0
    rw [coefficient_multiFourier, coeff_restrictBelow]
    split_ifs <;> simp [hx0 b]
  · rintro ⟨b, I⟩
    show (multiFourier qv I (restrictBelow d (y b))).coeff 0 = 0
    rw [coefficient_multiFourier, coeff_restrictBelow]
    split_ifs <;> simp [hy0 b]

end Eval
end
end YMEYM.ActionHardAdler20261016
