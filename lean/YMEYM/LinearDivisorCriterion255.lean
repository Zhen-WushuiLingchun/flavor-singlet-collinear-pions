import YMEYM.AffineFixedGramCut210
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharZero.Infinite

/-!
# Component 255: the linear-divisor criterion, the division step and the line realization

Pure algebra in `MvPolynomial σ K` (`K` a field; `CharZero K` only through `CharZero.infinite`):

* **BE1** (`pow_dvd_of_line_orders`): a non-zero linear form `ℓ` (total degree at most one, no
  constant term) divides `N` to the power `m` as soon as, through every point `x` of the hyperplane
  `ℓ = 0` outside the zero set of some `g` with `¬ ℓ ∣ g`, one transverse line `x + X d`
  (`ℓ d ≠ 0`) carries `N` to a univariate polynomial divisible by `X ^ m`.
* **BE2** (`prod_pow_dvd`): pairwise non-proportional non-zero linear forms whose powers divide `N`
  have their product of powers dividing `N`; linear forms are associated iff proportional.
* **BE3**: the power-series line bridge, the Laurent pole-order bridge, and the realization of every
  conserved affine line of Mandelstam tables (strict pairs of `Option (Fin h)`, `none` = the
  eliminated parent leg; local literal copies of the 009 `ConstrainedGramActual` index type and row
  relations) by the explicit null conserved momenta of continuation 210; the channel masses along
  these lines (the `hcut` inputs of 204/223/254).
* Relative versions on a linear subspace (sections G, H): the criterion and the division modulo the
  row ideal, with the line hypothesis stated along the actual 210 paths
  (`criterion_mod_rowIdeal`, `prod_criterion_mod_rowIdeal`, `pole_order_mod_rowIdeal`), through an
  explicit linear retraction onto the conserved tables; as by-products the row ideal is the vanishing
  ideal of the conserved tables and is prime (section J), it descends along field embeddings and
  its elements vanish at the table of every null conserved configuration (section K).

No physics statement is proved. Theorem 1 of the paper is OPEN.
-/

set_option autoImplicit false

namespace YMEYM.LinearDivisorCriterion255

noncomputable section

open MvPolynomial
open scoped BigOperators

/-! ## A. Linear forms and the hyperplane retraction -/

section

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- The linear form with coefficient vector `c`: `∑ v, c v X v`. -/
def linForm (c : σ → K) : MvPolynomial σ K := ∑ v, C (c v) * X v

omit [DecidableEq σ] in
theorem aeval_linForm {A : Type*} [CommRing A] [Algebra K A] (c : σ → K) (y : σ → A) :
    aeval y (linForm c) = ∑ v, algebraMap K A (c v) * y v := by
  simp [linForm, map_sum]

omit [DecidableEq σ] in
theorem eval_linForm (c : σ → K) (x : σ → K) : eval x (linForm c) = ∑ v, c v * x v := by
  simp [linForm, map_sum]

theorem coeff_linForm (c : σ → K) (w : σ) :
    (linForm c).coeff (Finsupp.single w 1) = c w := by
  simp only [linForm, coeff_sum, coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    have : Finsupp.single v 1 ≠ Finsupp.single w (1 : ℕ) := by
      intro heq
      exact hv ((Finsupp.single_left_inj one_ne_zero).mp heq)
    simp [this]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

theorem eval_linForm_single (c : σ → K) (w : σ) :
    eval (Pi.single w 1) (linForm c) = c w := by
  rw [eval_linForm]
  simp [Pi.single_apply]

/-- The retraction onto the hyperplane `linForm c = 0` along the `v0` axis, on generators. -/
def retr (c : σ → K) (v0 : σ) (v : σ) : MvPolynomial σ K :=
  X v - if v = v0 then C (c v0)⁻¹ * linForm c else 0

/-- The substitution endomorphism of the retraction. -/
def psi (c : σ → K) (v0 : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  bind₁ (retr c v0)

theorem psi_X (c : σ → K) (v0 v : σ) : psi c v0 (X v) = retr c v0 v :=
  bind₁_X_right _ _

theorem psi_linForm_general (c e : σ → K) (v0 : σ) :
    psi c v0 (linForm e) = linForm e - C (e v0) * (C (c v0)⁻¹ * linForm c) := by
  simp only [linForm, map_sum, map_mul, psi, bind₁_C_right, bind₁_X_right, retr, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem psi_linForm (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0) : psi c v0 (linForm c) = 0 := by
  rw [psi_linForm_general, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_self]

theorem sub_psi_mem (c : σ → K) (v0 : σ) (P : MvPolynomial σ K) :
    P - psi c v0 P ∈ Ideal.span {linForm c} := by
  have hcomp : (Ideal.Quotient.mkₐ K (Ideal.span {linForm c})).comp (psi c v0) =
      Ideal.Quotient.mkₐ K (Ideal.span {linForm c}) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, psi_X, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    simp only [retr, sub_sub_cancel_left]
    split_ifs
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · simp
  have h := congrArg (fun φ => φ P) hcomp
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  exact Ideal.Quotient.eq.mp h.symm

theorem dvd_iff_psi_eq_zero (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0) (P : MvPolynomial σ K) :
    linForm c ∣ P ↔ psi c v0 P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_mul, psi_linForm c v0 hc, zero_mul]
  · intro h
    have hm := sub_psi_mem c v0 P
    rw [h, sub_zero] at hm
    exact Ideal.mem_span_singleton.mp hm

/-- The retraction on points. -/
def retrPt (c : σ → K) (v0 : σ) (x : σ → K) : σ → K := fun v => eval x (retr c v0 v)

theorem eval_psi (c : σ → K) (v0 : σ) (x : σ → K) (P : MvPolynomial σ K) :
    eval x (psi c v0 P) = eval (retrPt c v0 x) P :=
  eval₂Hom_bind₁ _ _ _ _

theorem eval_retrPt_linForm (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0) (x : σ → K) :
    eval (retrPt c v0 x) (linForm c) = 0 := by
  rw [← eval_psi, psi_linForm c v0 hc, map_zero]

theorem linForm_ne_zero (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0) : linForm c ≠ 0 := by
  intro h
  have := eval_linForm_single c v0
  rw [h, map_zero] at this
  exact hc this.symm

/-- A non-zero linear form is prime. -/
theorem linForm_prime (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0) : Prime (linForm c) := by
  refine ⟨linForm_ne_zero c v0 hc, ?_, ?_⟩
  · intro hu
    have h1 := (dvd_iff_psi_eq_zero c v0 hc 1).mp hu.dvd
    rw [map_one] at h1
    exact one_ne_zero h1
  · intro a b hab
    rw [dvd_iff_psi_eq_zero c v0 hc, map_mul] at hab
    rw [dvd_iff_psi_eq_zero c v0 hc, dvd_iff_psi_eq_zero c v0 hc]
    exact mul_eq_zero.mp hab

/-- Over an infinite field, a polynomial vanishing on the hyperplane is divisible by the form. -/
theorem linForm_dvd_of_vanish [Infinite K] (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0)
    (P : MvPolynomial σ K) (h : ∀ x : σ → K, eval x (linForm c) = 0 → eval x P = 0) :
    linForm c ∣ P := by
  rw [dvd_iff_psi_eq_zero c v0 hc]
  apply MvPolynomial.funext
  intro x
  rw [eval_psi, map_zero]
  exact h _ (eval_retrPt_linForm c v0 hc x)

omit [DecidableEq σ] in
/-- The line map sends a linear form to an affine polynomial. -/
theorem line_linForm (c : σ → K) (x d : σ → K) :
    aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) (linForm c) =
      Polynomial.C (eval x (linForm c)) + Polynomial.X * Polynomial.C (eval d (linForm c)) := by
  rw [aeval_linForm, eval_linForm, eval_linForm]
  simp only [Polynomial.algebraMap_eq, mul_add, Finset.sum_add_distrib, map_sum, map_mul,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [Fintype σ] [DecidableEq σ] in
/-- The constant term of a line value is the value at the base point. -/
theorem line_eval_zero (x d : σ → K) (P : MvPolynomial σ K) :
    Polynomial.eval 0
        (aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) P) =
      eval x P := by
  have h := MvPolynomial.comp_aeval_apply
    (f := fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v))
    (Polynomial.aeval (R := K) (0 : K)) P
  rw [Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  simp

/-- **Criterion in coefficient form.** -/
theorem linForm_pow_dvd [Infinite K] (c : σ → K) (v0 : σ) (hc : c v0 ≠ 0)
    (N g : MvPolynomial σ K) (m : ℕ) (hg : ¬ linForm c ∣ g)
    (hyp : ∀ x : σ → K, eval x (linForm c) = 0 → eval x g ≠ 0 →
      ∃ d : σ → K, eval d (linForm c) ≠ 0 ∧
        Polynomial.X ^ m ∣
          aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N) :
    linForm c ^ m ∣ N := by
  have hp := linForm_prime c v0 hc
  suffices hall : ∀ j, j ≤ m → linForm c ^ j ∣ N from hall m le_rfl
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨N', hN'⟩ := ih (by omega)
    by_cases hdiv : linForm c ∣ N'
    · obtain ⟨N'', hN''⟩ := hdiv
      exact ⟨N'', by rw [hN', hN'', pow_succ, mul_assoc]⟩
    · exfalso
      have hng : ¬ linForm c ∣ N' * g := fun h => (hp.dvd_or_dvd h).elim hdiv hg
      have hpt : ∃ x : σ → K, eval x (linForm c) = 0 ∧ eval x (N' * g) ≠ 0 := by
        by_contra hne
        apply hng
        apply linForm_dvd_of_vanish c v0 hc
        intro x hx
        by_contra hx2
        exact hne ⟨x, hx, hx2⟩
      obtain ⟨x, hx, hxN⟩ := hpt
      rw [map_mul] at hxN
      have hN'x : eval x N' ≠ 0 := left_ne_zero_of_mul hxN
      have hgx : eval x g ≠ 0 := right_ne_zero_of_mul hxN
      obtain ⟨d, hd, hdvd⟩ := hyp x hx hgx
      have hL : aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N =
          Polynomial.X ^ j * (Polynomial.C (eval d (linForm c)) ^ j *
            aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N') := by
        rw [hN', map_mul, map_pow, line_linForm, hx, Polynomial.C_0, zero_add, mul_pow,
          mul_assoc]
      have h1 : Polynomial.X ^ (j + 1) ∣
          aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N :=
        (pow_dvd_pow _ hj).trans hdvd
      rw [hL, pow_succ] at h1
      have h2 := (mul_dvd_mul_iff_left (pow_ne_zero j (Polynomial.X_ne_zero (R := K)))).mp h1
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, line_eval_zero] at h2
      exact mul_ne_zero (pow_ne_zero _ hd) hN'x h2

end


/-! ## B. Arbitrary linear forms (`totalDegree ≤ 1`, no constant term): BE1 -/

section

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem exists_single_of_degree_one (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = 1) :
    ∃ w, m = Finsupp.single w 1 := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset m) = 1 := by
    rw [Finsupp.card_toMultiset]
    exact hm
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard
  refine ⟨w, ?_⟩
  have h := Multiset.toFinsupp_eq_iff.mpr hw.symm
  rw [Multiset.toFinsupp_singleton] at h
  exact h.symm

omit [Fintype σ] [DecidableEq σ] in
theorem eq_zero_of_degree_zero (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = 0) : m = 0 := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset m) = 0 := by
    rw [Finsupp.card_toMultiset]
    exact hm
  have h := Multiset.toFinsupp_eq_iff.mpr (Multiset.card_eq_zero.mp hcard).symm
  rw [Multiset.toFinsupp_zero] at h
  exact h.symm

/-- A polynomial of total degree at most one without constant term is the linear form of its
degree-one coefficients. -/
theorem eq_linForm_of_linear (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0) :
    ℓ = linForm (fun v => ℓ.coeff (Finsupp.single v 1)) := by
  ext m
  by_cases hm : ∃ w, m = Finsupp.single w 1
  · obtain ⟨w, rfl⟩ := hm
    rw [coeff_linForm]
  · have hne : ∀ v, Finsupp.single v 1 ≠ m := fun v h => hm ⟨v, h.symm⟩
    have hR : (linForm (fun v => ℓ.coeff (Finsupp.single v 1))).coeff m = 0 := by
      simp [linForm, coeff_C_mul, coeff_X, hne]
    rw [hR]
    by_contra h0
    have hle := le_totalDegree (mem_support_iff.mpr h0)
    have hs : (m.sum fun _ e => e) = 0 ∨ (m.sum fun _ e => e) = 1 := by omega
    rcases hs with hs | hs
    · have hm0 := eq_zero_of_degree_zero m hs
      subst hm0
      exact h0 (by rw [← constantCoeff_eq]; exact hconst)
    · exact hm (exists_single_of_degree_one m hs)

omit [DecidableEq σ] in
theorem totalDegree_linForm_le (c : σ → K) : (linForm c).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro v _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

omit [DecidableEq σ] in
theorem constantCoeff_linForm (c : σ → K) : constantCoeff (linForm c) = 0 := by
  simp [linForm, map_sum]

/-- A non-zero linear form has a non-zero coefficient. -/
theorem exists_linForm (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0) :
    ∃ (c : σ → K) (v0 : σ), c v0 ≠ 0 ∧ ℓ = linForm c := by
  refine ⟨fun v => ℓ.coeff (Finsupp.single v 1), ?_⟩
  by_contra hall
  apply hℓ
  rw [eq_linForm_of_linear ℓ hdeg hconst]
  have hz : ∀ v, ℓ.coeff (Finsupp.single v 1) = 0 := by
    intro v
    by_contra hv
    exact hall ⟨v, hv, eq_linForm_of_linear ℓ hdeg hconst⟩
  simp [linForm, hz]

/-- A non-zero linear form is prime. -/
theorem prime_of_linear (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0) : Prime ℓ := by
  obtain ⟨c, v0, hc, rfl⟩ := exists_linForm ℓ hdeg hconst hℓ
  exact linForm_prime c v0 hc

/-- Over a field of characteristic zero, a polynomial vanishing on the hyperplane of a non-zero
linear form is divisible by it. -/
theorem dvd_of_vanish_on_hyperplane [CharZero K] (ℓ P : MvPolynomial σ K)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0)
    (h : ∀ x : σ → K, aeval x ℓ = 0 → aeval x P = 0) : ℓ ∣ P := by
  obtain ⟨c, v0, hc, rfl⟩ := exists_linForm ℓ hdeg hconst hℓ
  exact linForm_dvd_of_vanish c v0 hc P h

/-- The genericity hypothesis `¬ ℓ ∣ g` is exactly the existence of one point of the hyperplane
where `g` does not vanish. -/
theorem not_dvd_iff_exists_point [CharZero K] (ℓ g : MvPolynomial σ K)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0) :
    ¬ ℓ ∣ g ↔ ∃ x : σ → K, aeval x ℓ = 0 ∧ aeval x g ≠ 0 := by
  constructor
  · intro hnd
    by_contra hne
    apply hnd
    apply dvd_of_vanish_on_hyperplane ℓ g hdeg hconst hℓ
    intro x hx
    by_contra hx2
    exact hne ⟨x, hx, hx2⟩
  · rintro ⟨x, hx, hgx⟩ ⟨Q, rfl⟩
    rw [map_mul, hx, zero_mul] at hgx
    exact hgx rfl

/-- **BE1, the linear-divisor criterion.** Order at least `m` of `N` along one transverse line
through every point of the hyperplane `ℓ = 0` off the zero set of `g` (`¬ ℓ ∣ g`) implies
`ℓ ^ m ∣ N`. -/
theorem pow_dvd_of_line_orders [CharZero K] (ℓ N g : MvPolynomial σ K) (m : ℕ)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0)
    (hg : ¬ ℓ ∣ g)
    (hyp : ∀ x : σ → K, aeval x ℓ = 0 → aeval x g ≠ 0 →
      ∃ d : σ → K, aeval d ℓ ≠ 0 ∧
        Polynomial.X ^ m ∣
          aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N) :
    ℓ ^ m ∣ N := by
  obtain ⟨c, v0, hc, rfl⟩ := exists_linForm ℓ hdeg hconst hℓ
  exact linForm_pow_dvd c v0 hc N g m hg hyp

/-- BE1, the "every direction" variant. -/
theorem pow_dvd_of_all_directions [CharZero K] (ℓ N g : MvPolynomial σ K) (m : ℕ)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0)
    (hg : ¬ ℓ ∣ g)
    (hyp : ∀ x : σ → K, aeval x ℓ = 0 → aeval x g ≠ 0 →
      ∀ d : σ → K, aeval d ℓ ≠ 0 →
        Polynomial.X ^ m ∣
          aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N) :
    ℓ ^ m ∣ N := by
  obtain ⟨c, v0, hc, hℓc⟩ := exists_linForm ℓ hdeg hconst hℓ
  have hdir : aeval (Pi.single v0 1 : σ → K) ℓ ≠ 0 := by
    rw [hℓc]
    change eval (Pi.single v0 1) (linForm c) ≠ 0
    rw [eval_linForm_single]
    exact hc
  apply pow_dvd_of_line_orders ℓ N g m hdeg hconst hℓ hg
  intro x hx hgx
  exact ⟨Pi.single v0 1, hdir, hyp x hx hgx _ hdir⟩

/-- BE1 with the line hypothesis only on a set `S ⊇ {ℓ = 0} ∩ {g ≠ 0}`. -/
theorem pow_dvd_of_lines_on_set [CharZero K] (ℓ N g : MvPolynomial σ K) (m : ℕ)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hℓ : ℓ ≠ 0)
    (hg : ¬ ℓ ∣ g) (S : Set (σ → K))
    (hS : ∀ x : σ → K, aeval x ℓ = 0 → aeval x g ≠ 0 → x ∈ S)
    (hyp : ∀ x ∈ S, ∃ d : σ → K, aeval d ℓ ≠ 0 ∧
        Polynomial.X ^ m ∣
          aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N) :
    ℓ ^ m ∣ N :=
  pow_dvd_of_line_orders ℓ N g m hdeg hconst hℓ hg fun x hx hgx => hyp x (hS x hx hgx)

omit [DecidableEq σ] in
/-- The line map sends a linear form vanishing at the base point to `X` times its value at the
direction. -/
theorem line_linear (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0) (x d : σ → K) (hx : aeval x ℓ = 0) :
    aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) ℓ =
      Polynomial.X * Polynomial.C (aeval d ℓ) := by
  classical
  have hlin := eq_linForm_of_linear ℓ hdeg hconst
  rw [hlin, line_linForm]
  rw [hlin] at hx
  change eval x _ = 0 at hx
  rw [hx, Polynomial.C_0, zero_add]
  rfl

omit [DecidableEq σ] in
/-- The converse of BE1 (the criterion is sharp): `ℓ ^ m ∣ N` gives order at least `m` along
every line through every point of the hyperplane. -/
theorem line_orders_of_pow_dvd (ℓ N : MvPolynomial σ K) (m : ℕ)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) (hdvd : ℓ ^ m ∣ N)
    (x : σ → K) (hx : aeval x ℓ = 0) (d : σ → K) :
    Polynomial.X ^ m ∣
      aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) N := by
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul, map_pow, line_linear ℓ hdeg hconst x d hx, mul_pow, mul_assoc]
  exact dvd_mul_right _ _

end

/-! ## C. The division step (BE2) -/

section

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

theorem linForm_dvd_linForm_iff (c e : σ → K) (v0 : σ) (hc : c v0 ≠ 0) :
    linForm c ∣ linForm e ↔ ∃ a : K, linForm e = a • linForm c := by
  constructor
  · intro h
    rw [dvd_iff_psi_eq_zero c v0 hc, psi_linForm_general, sub_eq_zero] at h
    refine ⟨e v0 * (c v0)⁻¹, ?_⟩
    rw [h, smul_eq_C_mul, C_mul, mul_assoc]
  · rintro ⟨a, ha⟩
    exact ⟨C a, by rw [ha, smul_eq_C_mul, mul_comm]⟩

/-- Divisibility between linear forms is proportionality. -/
theorem dvd_iff_proportional (ℓ₁ ℓ₂ : MvPolynomial σ K)
    (hdeg₁ : ℓ₁.totalDegree ≤ 1) (hconst₁ : constantCoeff ℓ₁ = 0) (hℓ₁ : ℓ₁ ≠ 0)
    (hdeg₂ : ℓ₂.totalDegree ≤ 1) (hconst₂ : constantCoeff ℓ₂ = 0) :
    ℓ₁ ∣ ℓ₂ ↔ ∃ a : K, ℓ₂ = a • ℓ₁ := by
  obtain ⟨c, v0, hc, rfl⟩ := exists_linForm ℓ₁ hdeg₁ hconst₁ hℓ₁
  rw [eq_linForm_of_linear ℓ₂ hdeg₂ hconst₂]
  exact linForm_dvd_linForm_iff c _ v0 hc

/-- **BE2 (a).** Two linear forms (the first non-zero) are associated iff proportional. -/
theorem associated_iff_proportional (ℓ₁ ℓ₂ : MvPolynomial σ K)
    (hdeg₁ : ℓ₁.totalDegree ≤ 1) (hconst₁ : constantCoeff ℓ₁ = 0) (hℓ₁ : ℓ₁ ≠ 0)
    (hdeg₂ : ℓ₂.totalDegree ≤ 1) (hconst₂ : constantCoeff ℓ₂ = 0) :
    Associated ℓ₁ ℓ₂ ↔ ∃ a : K, a ≠ 0 ∧ ℓ₂ = a • ℓ₁ := by
  constructor
  · intro hA
    obtain ⟨a, ha⟩ :=
      (dvd_iff_proportional ℓ₁ ℓ₂ hdeg₁ hconst₁ hℓ₁ hdeg₂ hconst₂).mp hA.dvd
    refine ⟨a, ?_, ha⟩
    rintro rfl
    rw [zero_smul] at ha
    exact hℓ₁ (hA.eq_zero_iff.mpr ha)
  · rintro ⟨a, ha, rfl⟩
    rw [smul_eq_C_mul]
    exact (associated_unit_mul_left ℓ₁ (C a) ((Ne.isUnit ha).map C)).symm

/-- **BE2 (b), the division step.** Pairwise non-proportional non-zero linear forms whose powers
divide `N`: the product of the powers divides `N`. -/
theorem prod_pow_dvd {ι : Type*} (s : Finset ι) (ℓ : ι → MvPolynomial σ K) (mult : ι → ℕ)
    (N : MvPolynomial σ K)
    (hdeg : ∀ i ∈ s, (ℓ i).totalDegree ≤ 1) (hconst : ∀ i ∈ s, constantCoeff (ℓ i) = 0)
    (hne : ∀ i ∈ s, ℓ i ≠ 0)
    (hprop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : K, ℓ i ≠ a • ℓ j)
    (hdvd : ∀ i ∈ s, ℓ i ^ mult i ∣ N) :
    ∏ i ∈ s, ℓ i ^ mult i ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hjs : j ∈ insert j s := Finset.mem_insert_self j s
    have hsub : ∀ i ∈ s, i ∈ insert j s := fun i hi => Finset.mem_insert_of_mem hi
    obtain ⟨N', hN'⟩ := ih (fun i hi => hdeg i (hsub i hi)) (fun i hi => hconst i (hsub i hi))
      (fun i hi => hne i (hsub i hi))
      (fun i hi k hk hik => hprop i (hsub i hi) k (hsub k hk) hik)
      (fun i hi => hdvd i (hsub i hi))
    have hpj : Prime (ℓ j) := prime_of_linear (ℓ j) (hdeg j hjs) (hconst j hjs) (hne j hjs)
    have hnd : ¬ ℓ j ∣ ∏ i ∈ s, ℓ i ^ mult i := by
      apply hpj.not_dvd_finsetProd
      intro i hi hdi
      have hdi' := hpj.dvd_of_dvd_pow hdi
      obtain ⟨a, ha⟩ := (dvd_iff_proportional (ℓ j) (ℓ i) (hdeg j hjs) (hconst j hjs)
        (hne j hjs) (hdeg i (hsub i hi)) (hconst i (hsub i hi))).mp hdi'
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact hprop i (hsub i hi) j hjs hij a ha
    have hjN := hdvd j hjs
    rw [hN'] at hjN ⊢
    have := hpj.pow_dvd_of_dvd_mul_left (mult j) hnd hjN
    rw [mul_comm]
    exact mul_dvd_mul_left _ this

/-- BE1 and BE2 together: the line hypothesis for each form of the family gives divisibility by
the product of the powers. -/
theorem prod_pow_dvd_of_line_orders [CharZero K] {ι : Type*} (s : Finset ι)
    (ℓ g : ι → MvPolynomial σ K) (mult : ι → ℕ) (N : MvPolynomial σ K)
    (hdeg : ∀ i ∈ s, (ℓ i).totalDegree ≤ 1) (hconst : ∀ i ∈ s, constantCoeff (ℓ i) = 0)
    (hne : ∀ i ∈ s, ℓ i ≠ 0)
    (hprop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : K, ℓ i ≠ a • ℓ j)
    (hg : ∀ i ∈ s, ¬ ℓ i ∣ g i)
    (hyp : ∀ i ∈ s, ∀ x : σ → K, aeval x (ℓ i) = 0 → aeval x (g i) ≠ 0 →
      ∃ d : σ → K, aeval d (ℓ i) ≠ 0 ∧
        Polynomial.X ^ mult i ∣
          aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) N) :
    ∏ i ∈ s, ℓ i ^ mult i ∣ N :=
  prod_pow_dvd s ℓ mult N hdeg hconst hne hprop fun i hi =>
    pow_dvd_of_line_orders (ℓ i) N (g i) (mult i) (hdeg i hi) (hconst i hi) (hne i hi)
      (hg i hi) (hyp i hi)

end




/-! ## G. The criterion on a linear subspace, modulo a linear ideal (relative BE1/BE2)

A linear retraction `f` (each `f v` linear, `X v − f v ∈ I`, point map into `W`, identity on `W`)
transports BE1/BE2 from the whole space to the subspace `W`, with conclusions modulo `I`. -/

section

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem lin_X (v : σ) :
    (X v : MvPolynomial σ K).totalDegree ≤ 1 ∧ constantCoeff (X v : MvPolynomial σ K) = 0 :=
  ⟨(totalDegree_X v).le, by simp⟩

omit [Fintype σ] [DecidableEq σ] in
theorem lin_zero :
    (0 : MvPolynomial σ K).totalDegree ≤ 1 ∧ constantCoeff (0 : MvPolynomial σ K) = 0 :=
  ⟨by simp, by simp⟩

omit [Fintype σ] [DecidableEq σ] in
theorem lin_sub {P Q : MvPolynomial σ K} (hP : P.totalDegree ≤ 1 ∧ constantCoeff P = 0)
    (hQ : Q.totalDegree ≤ 1 ∧ constantCoeff Q = 0) :
    (P - Q).totalDegree ≤ 1 ∧ constantCoeff (P - Q) = 0 :=
  ⟨(totalDegree_sub P Q).trans (max_le hP.1 hQ.1), by rw [map_sub, hP.2, hQ.2, sub_zero]⟩

omit [Fintype σ] [DecidableEq σ] in
theorem lin_C_mul (a : K) {P : MvPolynomial σ K} (hP : P.totalDegree ≤ 1 ∧ constantCoeff P = 0) :
    (C a * P).totalDegree ≤ 1 ∧ constantCoeff (C a * P) = 0 :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1),
    by rw [map_mul, hP.2, mul_zero]⟩

omit [Fintype σ] [DecidableEq σ] in
theorem lin_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ K)
    (hP : ∀ i ∈ s, (P i).totalDegree ≤ 1 ∧ constantCoeff (P i) = 0) :
    (∑ i ∈ s, P i).totalDegree ≤ 1 ∧ constantCoeff (∑ i ∈ s, P i) = 0 :=
  ⟨totalDegree_finsetSum_le fun i hi => (hP i hi).1,
    by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (hP i hi).2⟩

omit [DecidableEq σ] in
/-- The line map on an arbitrary linear form. -/
theorem line_affine (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0) (x d : σ → K) :
    aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) ℓ =
      Polynomial.C (aeval x ℓ) + Polynomial.X * Polynomial.C (aeval d ℓ) := by
  classical
  have hlin := eq_linForm_of_linear ℓ hdeg hconst
  rw [hlin, line_linForm]
  rfl

omit [DecidableEq σ] in
/-- Evaluation of a linear form is linear in the point. -/
theorem eval_lin_point (P : MvPolynomial σ K) (hP : P.totalDegree ≤ 1 ∧ constantCoeff P = 0)
    {ι : Type*} (s : Finset ι) (y : σ → K) (r : ι → K) (T : ι → σ → K) :
    eval (fun v => y v - ∑ o ∈ s, r o * T o v) P = eval y P - ∑ o ∈ s, r o * eval (T o) P := by
  classical
  rw [eq_linForm_of_linear P hP.1 hP.2]
  simp only [eval_linForm, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [DecidableEq σ] in
theorem lin_bind (f : σ → MvPolynomial σ K)
    (hf : ∀ v, (f v).totalDegree ≤ 1 ∧ constantCoeff (f v) = 0)
    (ℓ : MvPolynomial σ K) (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0) :
    (bind₁ f ℓ).totalDegree ≤ 1 ∧ constantCoeff (bind₁ f ℓ) = 0 := by
  classical
  have hb : bind₁ f ℓ = ∑ v, C (ℓ.coeff (Finsupp.single v 1)) * f v := by
    conv_lhs => rw [eq_linForm_of_linear ℓ hdeg hconst]
    simp only [linForm, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
  rw [hb]
  exact lin_sum _ _ fun v _ => lin_C_mul _ (hf v)

omit [Fintype σ] [DecidableEq σ] in
theorem eval_bind (f : σ → MvPolynomial σ K) (y : σ → K) (P : MvPolynomial σ K) :
    eval y (bind₁ f P) = eval (fun v => eval y (f v)) P :=
  eval₂Hom_bind₁ _ _ _ _

omit [DecidableEq σ] in
theorem line_bind (f : σ → MvPolynomial σ K)
    (hf : ∀ v, (f v).totalDegree ≤ 1 ∧ constantCoeff (f v) = 0)
    (x d x' d' : σ → K) (hx : ∀ v, eval x (f v) = x' v) (hd : ∀ v, eval d (f v) = d' v)
    (P : MvPolynomial σ K) :
    aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) (bind₁ f P) =
      aeval (fun v => Polynomial.C (x' v) + Polynomial.X * Polynomial.C (d' v)) P := by
  rw [aeval_bind₁]
  have hfun : (fun v => aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i))
      (f v)) = fun v => Polynomial.C (x' v) + Polynomial.X * Polynomial.C (d' v) := by
    funext v
    rw [line_affine (f v) (hf v).1 (hf v).2 x d]
    exact congrArg₂ (fun a b => Polynomial.C a + Polynomial.X * Polynomial.C b) (hx v) (hd v)
  rw [hfun]

omit [Fintype σ] [DecidableEq σ] in
theorem mk_bind (f : σ → MvPolynomial σ K) (I : Ideal (MvPolynomial σ K))
    (hI : ∀ v, X v - f v ∈ I) (P : MvPolynomial σ K) :
    Ideal.Quotient.mk I (bind₁ f P) = Ideal.Quotient.mk I P := by
  have hcomp : (Ideal.Quotient.mkₐ K I).comp (bind₁ f) = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, ← neg_sub]
    exact neg_mem (hI v)
  have h := congrArg (fun φ => φ P) hcomp
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using h

/-- **Relative BE1.** The criterion on a subspace `W` with a linear retraction `f`, conclusion
modulo the ideal `I`. The side conditions are two witness points of `W`: a transverse direction and
a point of the hyperplane off `g = 0`. -/
theorem rel_pow_dvd [CharZero K] (f : σ → MvPolynomial σ K)
    (hf : ∀ v, (f v).totalDegree ≤ 1 ∧ constantCoeff (f v) = 0)
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ v, X v - f v ∈ I) (W : Set (σ → K))
    (hW : ∀ y : σ → K, (fun v => eval y (f v)) ∈ W)
    (hfix : ∀ y ∈ W, (fun v => eval y (f v)) = y)
    (ℓ N g : MvPolynomial σ K) (m : ℕ) (hdeg : ℓ.totalDegree ≤ 1)
    (hconst : constantCoeff ℓ = 0)
    (hℓW : ∃ d₀ ∈ W, aeval d₀ ℓ ≠ 0) (hgW : ∃ x₀ ∈ W, aeval x₀ ℓ = 0 ∧ aeval x₀ g ≠ 0)
    (hyp : ∀ x ∈ W, aeval x ℓ = 0 → aeval x g ≠ 0 →
      ∃ d ∈ W, aeval d ℓ ≠ 0 ∧
        Polynomial.X ^ m ∣
          aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) N) :
    bind₁ f ℓ ^ m ∣ bind₁ f N ∧ ∃ Q : MvPolynomial σ K, N - ℓ ^ m * Q ∈ I := by
  have hlin := lin_bind f hf ℓ hdeg hconst
  have hev : ∀ (y : σ → K) (P : MvPolynomial σ K),
      aeval y (bind₁ f P) = aeval (fun v => eval y (f v)) P := fun y P => eval_bind f y P
  obtain ⟨d₀, hd₀W, hd₀⟩ := hℓW
  obtain ⟨x₀, hx₀W, hx₀ℓ, hx₀g⟩ := hgW
  have hne : bind₁ f ℓ ≠ 0 := by
    intro h0
    apply hd₀
    have h1 := hev d₀ ℓ
    rw [h0, map_zero, hfix d₀ hd₀W] at h1
    exact h1.symm
  have hg' : ¬ bind₁ f ℓ ∣ bind₁ f g := by
    rw [not_dvd_iff_exists_point _ _ hlin.1 hlin.2 hne]
    refine ⟨x₀, ?_, ?_⟩
    · rw [hev, hfix x₀ hx₀W]
      exact hx₀ℓ
    · rw [hev, hfix x₀ hx₀W]
      exact hx₀g
  have hdvd : bind₁ f ℓ ^ m ∣ bind₁ f N := by
    apply pow_dvd_of_line_orders _ _ _ m hlin.1 hlin.2 hne hg'
    intro y hy hgy
    rw [hev] at hy hgy
    obtain ⟨d, hdW, hd, hdiv⟩ := hyp _ (hW y) hy hgy
    refine ⟨d, ?_, ?_⟩
    · rw [hev, hfix d hdW]
      exact hd
    · rw [line_bind f hf y d _ d (fun v => rfl) (fun v => congrFun (hfix d hdW) v)]
      exact hdiv
  refine ⟨hdvd, ?_⟩
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Q, Ideal.Quotient.eq.mp ?_⟩
  rw [← mk_bind f I hI N, hQ, map_mul, map_mul, map_pow, map_pow, mk_bind f I hI ℓ]

/-- **Relative BE2.** Division modulo `I` by the product of the powers of a family of linear forms,
pairwise non-proportional on `W`. -/
theorem rel_prod_pow_dvd [CharZero K] (f : σ → MvPolynomial σ K)
    (hf : ∀ v, (f v).totalDegree ≤ 1 ∧ constantCoeff (f v) = 0)
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ v, X v - f v ∈ I) (W : Set (σ → K))
    (hW : ∀ y : σ → K, (fun v => eval y (f v)) ∈ W)
    (hfix : ∀ y ∈ W, (fun v => eval y (f v)) = y)
    {ι : Type*} (s : Finset ι) (ℓ g : ι → MvPolynomial σ K) (mult : ι → ℕ)
    (N : MvPolynomial σ K)
    (hdeg : ∀ i ∈ s, (ℓ i).totalDegree ≤ 1) (hconst : ∀ i ∈ s, constantCoeff (ℓ i) = 0)
    (hℓW : ∀ i ∈ s, ∃ d₀ ∈ W, aeval d₀ (ℓ i) ≠ 0)
    (hprop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : K, ∃ y ∈ W, aeval y (ℓ i) ≠ a * aeval y (ℓ j))
    (hgW : ∀ i ∈ s, ∃ x₀ ∈ W, aeval x₀ (ℓ i) = 0 ∧ aeval x₀ (g i) ≠ 0)
    (hyp : ∀ i ∈ s, ∀ x ∈ W, aeval x (ℓ i) = 0 → aeval x (g i) ≠ 0 →
      ∃ d ∈ W, aeval d (ℓ i) ≠ 0 ∧
        Polynomial.X ^ mult i ∣
          aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) N) :
    ∃ Q : MvPolynomial σ K, N - (∏ i ∈ s, ℓ i ^ mult i) * Q ∈ I := by
  have hev : ∀ (y : σ → K) (P : MvPolynomial σ K),
      aeval y (bind₁ f P) = aeval (fun v => eval y (f v)) P := fun y P => eval_bind f y P
  have hlin : ∀ i ∈ s, (bind₁ f (ℓ i)).totalDegree ≤ 1 ∧ constantCoeff (bind₁ f (ℓ i)) = 0 :=
    fun i hi => lin_bind f hf (ℓ i) (hdeg i hi) (hconst i hi)
  have hne : ∀ i ∈ s, bind₁ f (ℓ i) ≠ 0 := by
    intro i hi h0
    obtain ⟨d₀, hd₀W, hd₀⟩ := hℓW i hi
    apply hd₀
    have h1 := hev d₀ (ℓ i)
    rw [h0, map_zero, hfix d₀ hd₀W] at h1
    exact h1.symm
  have hprop' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : K, bind₁ f (ℓ i) ≠ a • bind₁ f (ℓ j) := by
    intro i hi j hj hij a heq
    obtain ⟨y, hyW, hy⟩ := hprop i hi j hj hij a
    apply hy
    have h1 := hev y (ℓ i)
    have h2 := hev y (ℓ j)
    rw [hfix y hyW] at h1 h2
    rw [← h1, ← h2, heq, smul_eq_C_mul, map_mul, aeval_C]
    rfl
  have hdvd : ∀ i ∈ s, bind₁ f (ℓ i) ^ mult i ∣ bind₁ f N := fun i hi =>
    (rel_pow_dvd f hf I hI W hW hfix (ℓ i) N (g i) (mult i) (hdeg i hi) (hconst i hi)
      (hℓW i hi) (hgW i hi) (hyp i hi)).1
  obtain ⟨Q, hQ⟩ := prod_pow_dvd s (fun i => bind₁ f (ℓ i)) mult (bind₁ f N)
    (fun i hi => (hlin i hi).1) (fun i hi => (hlin i hi).2) hne hprop' hdvd
  refine ⟨Q, Ideal.Quotient.eq.mp ?_⟩
  rw [← mk_bind f I hI N, hQ, map_mul, map_mul, map_prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, map_pow, mk_bind f I hI]

end

/-! ## D. The power-series line bridge and the Laurent pole-order bridge (BE3, part 1) -/

section

variable {K σ : Type*} [Field K]

/-- The power-series line evaluation is the polynomial line evaluation, coerced. -/
theorem coe_line_aeval (x d : σ → K) (N : MvPolynomial σ K) :
    aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) N =
      ((aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) N :
        Polynomial K) : PowerSeries K) := by
  have hc : ∀ p : Polynomial K,
      Polynomial.coeToPowerSeries.algHom (R := K) K p = (p : PowerSeries K) := by
    intro p
    rw [Polynomial.coeToPowerSeries.algHom_apply]
    simp
  have h := MvPolynomial.comp_aeval_apply
    (f := fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v))
    (Polynomial.coeToPowerSeries.algHom (R := K) K) N
  rw [hc] at h
  rw [h]
  have hf : (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) =
      fun i => Polynomial.coeToPowerSeries.algHom (R := K) K
        (Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i)) := by
    funext v
    rw [hc]
    simp [Polynomial.coe_C, Polynomial.coe_X]
    ring
  rw [hf]

/-- **BE3, the line bridge.** Divisibility by `X ^ m` along the power-series line through `x` in
direction `d` is divisibility of the univariate polynomial line value. -/
theorem line_bridge (N : MvPolynomial σ K) (x d : σ → K) (m : ℕ) :
    PowerSeries.X ^ m ∣
        aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) N ↔
      Polynomial.X ^ m ∣
        aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) N := by
  rw [coe_line_aeval, PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h k hk
    simpa [Polynomial.coeff_coe] using h k hk
  · intro h k hk
    simpa [Polynomial.coeff_coe] using h k hk

/-- **BE3, the Laurent pole-order bridge.** If `D = ℓ ^ m * D'` and along the line through a point
of the hyperplane `ℓ = 0` the value of `Nd` is `D` times a Laurent series `F` of pole order at most
`r` (the shape of 223: `r = 1`; of 204/254: `r = 0`), then the line value of `Nd` is divisible by
`X ^ (m - r)`. -/
theorem laurent_bridge [Fintype σ] [DecidableEq σ] (ℓ Nd D' : MvPolynomial σ K) (m r : ℕ)
    (hrm : r ≤ m) (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0)
    (x d : σ → K) (hx : aeval x ℓ = 0) (F : LaurentSeries K)
    (hN : ChiralSoftRegular.inclusion
        (aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) Nd) =
      ChiralSoftRegular.inclusion
        (aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v))
          (ℓ ^ m * D')) * F)
    (hF : ∃ A : PowerSeries K,
      ChiralSoftRegular.inclusion (PowerSeries.X ^ r) * F = ChiralSoftRegular.inclusion A) :
    Polynomial.X ^ (m - r) ∣
      aeval (fun v => Polynomial.C (x v) + Polynomial.X * Polynomial.C (d v)) Nd := by
  obtain ⟨A, hA⟩ := hF
  rw [← line_bridge]
  have hℓ : aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) ℓ =
      PowerSeries.X * PowerSeries.C (aeval d ℓ) := by
    rw [coe_line_aeval, line_linear ℓ hdeg hconst x d hx]
    simp [Polynomial.coe_C, Polynomial.coe_X]
    ring
  set L : MvPolynomial σ K →ₐ[K] PowerSeries K :=
    aeval (fun v => PowerSeries.C (x v) + PowerSeries.X * PowerSeries.C (d v)) with hLdef
  have key : PowerSeries.X ^ r * L Nd =
      PowerSeries.X ^ r * (PowerSeries.X ^ (m - r) *
        (PowerSeries.C (aeval d ℓ) ^ m * L D' * A)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    change ChiralSoftRegular.inclusion _ = ChiralSoftRegular.inclusion _
    have e1 : PowerSeries.X ^ r * (PowerSeries.X ^ (m - r) *
        (PowerSeries.C (aeval d ℓ) ^ m * L D' * A)) = L (ℓ ^ m * D') * A := by
      rw [map_mul, map_pow, hℓ, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrm]
      ring
    rw [e1, map_mul, map_mul, hN, ← hA]
    ring
  exact ⟨_, mul_left_cancel₀ (pow_ne_zero r PowerSeries.X_ne_zero) key⟩

omit [Field K] in
/-- The 223 pole-order shape `inclusion (X ^ r * U) * F = inclusion A` with a unit `U` gives the
unit-free shape used by `laurent_bridge`. -/
theorem pole_order_unit {L : Type*} [Field L] (F : LaurentSeries L) (r : ℕ) (U : PowerSeries L)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (hF : ∃ A : PowerSeries L,
      ChiralSoftRegular.inclusion (PowerSeries.X ^ r * U) * F = ChiralSoftRegular.inclusion A) :
    ∃ A : PowerSeries L,
      ChiralSoftRegular.inclusion (PowerSeries.X ^ r) * F = ChiralSoftRegular.inclusion A := by
  obtain ⟨A, hA⟩ := hF
  refine ⟨A * U⁻¹, ?_⟩
  have hUU : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hU
  calc ChiralSoftRegular.inclusion (PowerSeries.X ^ r) * F =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ r) * F *
          ChiralSoftRegular.inclusion (U * U⁻¹) := by rw [hUU, map_one, mul_one]
    _ = ChiralSoftRegular.inclusion (PowerSeries.X ^ r * U) * F *
          ChiralSoftRegular.inclusion U⁻¹ := by rw [map_mul, map_mul]; ring
    _ = ChiralSoftRegular.inclusion (A * U⁻¹) := by rw [hA, map_mul]

end

/-! ## E. Mandelstam tables on strict pairs of `Option (Fin h)` and the 210 realization (BE3)

The index objects below are local literal copies of 009 `ConstrainedGramActual` (`StrictPair`,
`offEntry`, `row`, `rowIdeal`, the `WithBot` order on `Option ι`), generic in the ordered leg type as
in 009; 009 is not compiled in this build root. -/

/-- Local literal copy of 009 `ConstrainedGramActual.StrictPair`. -/
abbrev StrictPair (ν : Type*) [LinearOrder ν] := { p : ν × ν // p.1 < p.2 }

section

variable {K ν : Type*} [Field K] [LinearOrder ν]

/-- Local literal copy of 009 `ConstrainedGramActual.offEntry`. -/
def offEntry (i j : ν) : MvPolynomial (StrictPair ν) K :=
  if hij : i < j then X ⟨(i, j), hij⟩ else if hji : j < i then X ⟨(j, i), hji⟩ else 0

theorem offEntry_self (i : ν) : offEntry (K := K) i i = 0 := by
  simp [offEntry]

theorem offEntry_comm (i j : ν) : offEntry (K := K) i j = offEntry (K := K) j i := by
  unfold offEntry
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [dite_eq_left hij, dite_eq_right (not_lt_of_gt hij), dite_eq_left hij]
  · rfl
  · rw [dite_eq_right (not_lt_of_gt hji), dite_eq_left hji, dite_eq_left hji]

variable [Fintype ν]

/-- Local literal copy of 009 `ConstrainedGramActual.row`: the row sum of leg `i`. -/
def row (i : ν) : MvPolynomial (StrictPair ν) K := ∑ j, offEntry (K := K) i j

/-- Local literal copy of 009 `ConstrainedGramActual.rowIdeal`. -/
def rowIdeal : Ideal (MvPolynomial (StrictPair ν) K) :=
  Ideal.span (Set.range (row (K := K) (ν := ν)))

end

/-- Local literal copy of 009 `ConstrainedGramActual.optionLinearOrder` at `ι = Fin h`
(`none`, the eliminated parent leg, is the bottom). -/
@[instance_reducible]
def optionOrder (h : ℕ) : LinearOrder (Option (Fin h)) :=
  inferInstanceAs (LinearOrder (WithBot (Fin h)))

attribute [local instance] optionOrder

/-- The Mandelstam variables: strict pairs of `Option (Fin h)` (009 `StrictPair (Option (Fin h))`). -/
abbrev OPair (h : ℕ) := StrictPair (Option (Fin h))

theorem snd_ne_none {h : ℕ} (e : OPair h) : e.1.2 ≠ none := by
  intro hn
  have h2 := e.2
  rw [hn] at h2
  exact WithBot.not_lt_bot _ h2

section

variable {K : Type*} [Field K]

/-- Extension of a hard Gram matrix to `Option (Fin h)`: the parent row is minus the column sums. -/
def gExt {R : Type*} [CommRing R] {h : ℕ} (g : Matrix (Fin h) (Fin h) R) :
    Option (Fin h) → Option (Fin h) → R
  | some i, some j => g i j
  | none, some j => -∑ i, g i j
  | some i, none => -∑ j, g i j
  | none, none => ∑ i, ∑ j, g i j

/-- The Mandelstam table `s = 2 ⟨k, k'⟩` of a hard Gram matrix, on strict pairs. -/
def tabOf {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (e : OPair h) : K :=
  2 * gExt g e.1.1 e.1.2

/-- The hard Gram matrix read off a table: half the symmetric off-diagonal value. -/
def gOf {h : ℕ} (x : OPair h → K) : Matrix (Fin h) (Fin h) K :=
  fun i j => eval x (offEntry (K := K) (some i) (some j)) / 2

theorem gExt_comm {R : Type*} [CommRing R] {h : ℕ} (g : Matrix (Fin h) (Fin h) R)
    (hg : ∀ i j, g i j = g j i) (o o' : Option (Fin h)) : gExt g o o' = gExt g o' o := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j =>
      simp only [gExt, neg_inj]
      exact Finset.sum_congr rfl fun i _ => hg _ _
  | some i =>
    cases o' with
    | none =>
      simp only [gExt, neg_inj]
      exact Finset.sum_congr rfl fun j _ => hg _ _
    | some j => exact hg _ _

theorem gExt_row_sum {R : Type*} [CommRing R] {h : ℕ} (g : Matrix (Fin h) (Fin h) R)
    (o : Option (Fin h)) : ∑ o', gExt g o o' = 0 := by
  rw [Fintype.sum_option]
  cases o with
  | none =>
    simp only [gExt]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    ring
  | some i =>
    simp only [gExt]
    ring

theorem eval_offEntry_tabOf {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (hg : ∀ i j, g i j = g j i)
    (o o' : Option (Fin h)) :
    eval (tabOf g) (offEntry (K := K) o o') = if o = o' then 0 else 2 * gExt g o o' := by
  unfold offEntry
  rcases lt_trichotomy o o' with hlt | rfl | hgt
  · rw [dite_eq_left hlt, ite_eq_right (ne_of_lt hlt), eval_X]
    rfl
  · simp
  · rw [dite_eq_right (not_lt_of_gt hgt), dite_eq_left hgt, ite_eq_right (ne_of_gt hgt), eval_X,
      gExt_comm g hg o o']
    rfl

/-- The row relations evaluated at the table of a symmetric Gram matrix: `row o ↦ −2 gExt g o o`
(the 009 `offEval_row` identity for this table). -/
theorem eval_tabOf_row {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (hg : ∀ i j, g i j = g j i)
    (o : Option (Fin h)) : eval (tabOf g) (row (K := K) o) = -2 * gExt g o o := by
  have hsplit : ∀ o', (if o = o' then (0 : K) else 2 * gExt g o o') =
      2 * gExt g o o' - if o = o' then 2 * gExt g o o' else 0 := by
    intro o'
    split_ifs <;> ring
  have hsum : ∑ o', 2 * gExt g o o' = 0 := by
    rw [← Finset.mul_sum, gExt_row_sum, mul_zero]
  simp only [row, map_sum, eval_offEntry_tabOf g hg, hsplit, Finset.sum_sub_distrib, hsum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Hard rows of a table vanish exactly when the Gram matrix has zero diagonal. -/
theorem tabOf_row_some {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (hg : ∀ i j, g i j = g j i)
    (i : Fin h) : eval (tabOf g) (row (K := K) (some i)) = -2 * g i i :=
  eval_tabOf_row g hg (some i)

/-- The parent row of a table is `−2` times the total sum: it vanishes iff the parent is null. -/
theorem tabOf_row_none {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (hg : ∀ i j, g i j = g j i) :
    eval (tabOf g) (row (K := K) (none : Option (Fin h))) = -2 * ∑ i, ∑ j, g i j :=
  eval_tabOf_row g hg none

theorem gOf_symm {h : ℕ} (x : OPair h → K) (i j : Fin h) : gOf x i j = gOf x j i := by
  simp only [gOf, offEntry_comm (K := K) (some i) (some j)]

theorem gOf_diag {h : ℕ} (x : OPair h → K) (i : Fin h) : gOf x i i = 0 := by
  simp [gOf, offEntry_self]

/-- A table satisfying the hard row relations is the table of its own Gram matrix. -/
theorem tabOf_gOf [CharZero K] {h : ℕ} (x : OPair h → K)
    (hx : ∀ j : Fin h, eval x (row (K := K) (some j)) = 0) : tabOf (gOf x) = x := by
  funext e
  obtain ⟨⟨o, o'⟩, hlt⟩ := e
  cases o' with
  | none => exact absurd rfl (snd_ne_none ⟨(o, none), hlt⟩)
  | some j =>
    cases o with
    | some i =>
      simp only [tabOf, gExt, gOf, offEntry]
      rw [dite_eq_left hlt, eval_X]
      ring
    | none =>
      have hr := hx j
      simp only [row, Fintype.sum_option, map_add, map_sum] at hr
      have hn : eval x (offEntry (K := K) (some j) (none : Option (Fin h))) =
          x ⟨(none, some j), hlt⟩ := by
        unfold offEntry
        rw [dite_eq_right (fun h2 => snd_ne_none ⟨(some j, none), h2⟩ rfl), dite_eq_left hlt,
          eval_X]
      rw [hn] at hr
      simp only [tabOf, gExt, gOf]
      have hs : ∑ i : Fin h, eval x (offEntry (K := K) (some i) (some j)) / 2 =
          (∑ i : Fin h, eval x (offEntry (K := K) (some j) (some i))) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [offEntry_comm (K := K) (some i) (some j)]
      rw [hs]
      linear_combination -hr

/-- The Gram matrix of a conserved table has zero total sum (the parent is null). -/
theorem gOf_total [CharZero K] {h : ℕ} (x : OPair h → K)
    (hx : ∀ o : Option (Fin h), eval x (row (K := K) o) = 0) : ∑ i, ∑ j, gOf x i j = 0 := by
  have h1 := tabOf_row_none (gOf x) (gOf_symm x)
  rw [tabOf_gOf x (fun j => hx (some j)), hx none] at h1
  have h3 : -2 * ∑ i, ∑ j, gOf x i j = 0 := h1.symm
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd (neg_eq_zero.mp h4) two_ne_zero
  · exact h4

open AffineFixedGramCut210 in
theorem gExt_affine {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K) (o o' : Option (Fin h)) :
    gExt (affineGram g₀ t) o o' =
      PowerSeries.C (gExt g₀ o o') + PowerSeries.X * PowerSeries.C (gExt t o o') := by
  cases o <;> cases o' <;>
    simp [gExt, affineGram, map_sum, map_neg, Finset.sum_add_distrib, Finset.mul_sum] <;> ring

variable [CharZero K]

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
/-- The 210 momenta indexed by `Option (Fin h)`: `none` is the 210 parent, `some i` the 210 leg. -/
def legO {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K) :
    Option (Fin h) → Sum (Fin h) (Fin h) → PowerSeries K
  | none => parent g₀ t
  | some i => leg g₀ t i

open FixedMetricSeriesGram208 in
/-- The Mandelstam table of the 210 path, `s = 2 ⟨k, k'⟩` in the fixed metric of 208. -/
def pathTable {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K) (e : OPair h) : PowerSeries K :=
  2 * ChiralSoftRegular.seriesMetric (fixedMetric (K := K)) (legO g₀ t e.1.1) (legO g₀ t e.1.2)

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
theorem legO_pair {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i) (ht : ∀ i j, t i j = t j i) (o o' : Option (Fin h)) :
    ChiralSoftRegular.seriesMetric (fixedMetric (K := K)) (legO g₀ t o) (legO g₀ t o') =
      gExt (affineGram g₀ t) o o' := by
  have hps := pair_sum g₀ t hg₀ ht
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [legO, gExt, parent, map_neg, LinearMap.neg_apply, neg_neg]
      simpa using hps Finset.univ Finset.univ
    | some j =>
      simp only [legO, gExt, parent, map_neg, LinearMap.neg_apply]
      simpa using congrArg Neg.neg (hps Finset.univ {j})
  | some i =>
    cases o' with
    | none =>
      simp only [legO, gExt, parent, map_neg]
      simpa using congrArg Neg.neg (hps {i} Finset.univ)
    | some j =>
      simp only [legO, gExt]
      simpa using hps {i} {j}

/-- The table of the 210 path is exactly affine: `C (tabOf g₀) + X * C (tabOf t)`. -/
theorem pathTable_eq {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i) (ht : ∀ i j, t i j = t j i) (e : OPair h) :
    pathTable g₀ t e = PowerSeries.C (tabOf g₀ e) + PowerSeries.X * PowerSeries.C (tabOf t e) := by
  simp only [pathTable, legO_pair g₀ t hg₀ ht, gExt_affine, tabOf, map_mul, map_ofNat]
  ring

end

/-! ## F. Which lines 210 realizes, and the Mandelstam bridge (BE3 headlines) -/

section

variable {K : Type*} [Field K] [CharZero K]

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
/-- **BE3, realization.** Every affine line `x + X d` of conserved Mandelstam tables (all `h + 1`
row relations of 009 hold at `x` and at `d`) is the table of the explicit 210 path with
`g₀ = gOf x`, `t = gOf d`: null legs and a null conserved parent for all `X` (parent `= −∑ legs`,
the `none` leg). -/
theorem realize {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o : Option (Fin h), eval x (row (K := K) o) = 0)
    (hd : ∀ o : Option (Fin h), eval d (row (K := K) o) = 0) :
    (∀ i, ChiralSoftRegular.seriesMetric (fixedMetric (K := K))
        (leg (gOf x) (gOf d) i) (leg (gOf x) (gOf d) i) = 0) ∧
      (∑ i, leg (gOf x) (gOf d) i) + parent (gOf x) (gOf d) = 0 ∧
      ChiralSoftRegular.seriesMetric (fixedMetric (K := K))
        (parent (gOf x) (gOf d)) (parent (gOf x) (gOf d)) = 0 ∧
      ∀ e : OPair h, pathTable (gOf x) (gOf d) e =
        PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e) := by
  refine ⟨fun i => leg_null _ _ (gOf_diag x) (gOf_diag d) i, parent_conserved _ _,
    parent_null _ _ (gOf_symm x) (gOf_symm d) (gOf_total x hx) (gOf_total d hd), fun e => ?_⟩
  rw [pathTable_eq _ _ (gOf_symm x) (gOf_symm d), tabOf_gOf x (fun j => hx (some j)),
    tabOf_gOf d (fun j => hd (some j))]

/-- **BE3, converse (the realized class is exactly the conserved lines).** Whenever the 210 data
are symmetric with zero diagonal and zero total sums (the hypotheses of 210 `leg_null` and
`parent_null`), the path table is the affine line through the conserved tables `tabOf g₀`,
`tabOf t`. -/
theorem realized_line_conserved {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K)
    (hg₀ : ∀ i j, g₀ i j = g₀ j i) (ht : ∀ i j, t i j = t j i)
    (hd₀ : ∀ i, g₀ i i = 0) (hdt : ∀ i, t i i = 0)
    (hz₀ : ∑ i, ∑ j, g₀ i j = 0) (hzt : ∑ i, ∑ j, t i j = 0) :
    (∀ o : Option (Fin h), eval (tabOf g₀) (row (K := K) o) = 0) ∧
      (∀ o : Option (Fin h), eval (tabOf t) (row (K := K) o) = 0) ∧
      ∀ e : OPair h, pathTable g₀ t e =
        PowerSeries.C (tabOf g₀ e) + PowerSeries.X * PowerSeries.C (tabOf t e) := by
  refine ⟨fun o => ?_, fun o => ?_, pathTable_eq g₀ t hg₀ ht⟩
  · cases o with
    | none => rw [tabOf_row_none g₀ hg₀, hz₀, mul_zero]
    | some i => rw [tabOf_row_some g₀ hg₀, hd₀, mul_zero]
  · cases o with
    | none => rw [tabOf_row_none t ht, hzt, mul_zero]
    | some i => rw [tabOf_row_some t ht, hdt, mul_zero]

/-- **BE3, the Mandelstam bridge.** For a polynomial `N` in the Mandelstam variables and conserved
`x`, `d`: divisibility by `X ^ m` of `N` evaluated on the 210 path table through `(x, d)` is
divisibility of the univariate line value `N (x + X d)`. -/
theorem mandelstam_bridge {h : ℕ} (N : MvPolynomial (OPair h) K) (x d : OPair h → K)
    (hx : ∀ o : Option (Fin h), eval x (row (K := K) o) = 0)
    (hd : ∀ o : Option (Fin h), eval d (row (K := K) o) = 0) (m : ℕ) :
    PowerSeries.X ^ m ∣ aeval (pathTable (gOf x) (gOf d)) N ↔
      Polynomial.X ^ m ∣
        aeval (fun e => Polynomial.C (x e) + Polynomial.X * Polynomial.C (d e)) N := by
  have htab : pathTable (gOf x) (gOf d) =
      fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e) :=
    funext (realize x d hx hd).2.2.2
  rw [htab]
  exact line_bridge N x d m

end


/-! ## H. The Mandelstam retraction and C3.3 modulo the row ideal (BE1 + BE2 + BE3 composite)

`retrRow e = X e − ∑_o C (tabOf (dualGram o) e) * row o`, where the tables of the Gram matrices
`dualGram o` are dual to the `h + 1` row relations (`eval (tabOf (dualGram o)) (row o') = δ`).
Needs `2 ≤ h` (division by `h (h − 1)`). -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- `κ = 1 / (h (h − 1))`. -/
def kappa (h : ℕ) : K := ((h : K) * ((h : K) - 1))⁻¹

theorem kappa_mul {h : ℕ} (hh : 2 ≤ h) : kappa (K := K) h * ((h : K) * ((h : K) - 1)) = 1 := by
  apply inv_mul_cancel₀
  have h1 : (h : K) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have h2 : (h : K) - 1 ≠ 0 := by
    have h3 : ((h - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (show h - 1 ≠ 0 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h3
  exact mul_ne_zero h1 h2

/-- Gram matrices whose tables are dual to the row relations. -/
def dualGram {h : ℕ} : Option (Fin h) → Matrix (Fin h) (Fin h) K
  | none => fun i j => if i = j then 0 else -(kappa h / 2)
  | some k => fun i j => if i = j then (if i = k then -(1 / 2) else 0) else kappa h / 2

omit [CharZero K] in
theorem dualGram_symm {h : ℕ} (o : Option (Fin h)) (i j : Fin h) :
    dualGram (K := K) o i j = dualGram o j i := by
  by_cases hij : i = j
  · subst hij
    rfl
  · cases o <;> simp [dualGram, hij, Ne.symm hij]

omit [CharZero K] in
theorem sum_offdiag {h : ℕ} (a : Fin h → K) (b : K) :
    ∑ i : Fin h, ∑ j : Fin h, (if i = j then a i else b) =
      ∑ i, a i + b * ((h : K) * ((h : K) - 1)) := by
  have hrow : ∀ i : Fin h, ∑ j : Fin h, (if i = j then a i else b) = a i + b * ((h : K) - 1) := by
    intro i
    have hsplit : ∀ j : Fin h, (if i = j then a i else b) = b + (if i = j then a i - b else 0) := by
      intro j
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Duality of the `dualGram` tables and the row relations. -/
theorem eval_dual_row {h : ℕ} (hh : 2 ≤ h) (o o' : Option (Fin h)) :
    eval (tabOf (dualGram (K := K) o)) (row (K := K) o') = if o' = o then 1 else 0 := by
  rw [eval_tabOf_row _ (dualGram_symm o)]
  have hk := kappa_mul (K := K) hh
  cases o' with
  | none =>
    cases o with
    | none =>
      have hs := sum_offdiag (K := K) (h := h) (fun _ => 0) (-(kappa h / 2))
      simp only [Finset.sum_const_zero, zero_add] at hs
      have e1 : gExt (dualGram (K := K) (none : Option (Fin h))) none none =
          -(kappa h / 2) * ((h : K) * ((h : K) - 1)) := hs
      have hc : (if (none : Option (Fin h)) = none then (1 : K) else 0) = 1 := by simp
      rw [e1, hc]
      linear_combination hk
    | some k =>
      have hs := sum_offdiag (K := K) (h := h) (fun i => if i = k then -(1 / 2) else 0)
        (kappa h / 2)
      have hsum : ∑ i : Fin h, (if i = k then -(1 / 2 : K) else 0) = -(1 / 2) := by simp
      rw [hsum] at hs
      have e1 : gExt (dualGram (K := K) (some k)) none none =
          -(1 / 2) + kappa h / 2 * ((h : K) * ((h : K) - 1)) := hs
      have hc : (if (none : Option (Fin h)) = some k then (1 : K) else 0) = 0 := by simp
      rw [e1, hc]
      linear_combination -hk
  | some k' =>
    cases o with
    | none =>
      have e1 : gExt (dualGram (K := K) (none : Option (Fin h))) (some k') (some k') = 0 := by
        simp [gExt, dualGram]
      have hc : (if (some k' : Option (Fin h)) = none then (1 : K) else 0) = 0 := by simp
      rw [e1, hc]
      ring
    | some k =>
      by_cases hkk : k' = k
      · subst hkk
        have e1 : gExt (dualGram (K := K) (some k')) (some k') (some k') = -(1 / 2) := by
          simp [gExt, dualGram]
        have hc : (if (some k' : Option (Fin h)) = some k' then (1 : K) else 0) = 1 := by simp
        rw [e1, hc]
        ring
      · have e1 : gExt (dualGram (K := K) (some k)) (some k') (some k') = 0 := by
          simp [gExt, dualGram, hkk]
        have hc : (if (some k' : Option (Fin h)) = some k then (1 : K) else 0) = 0 := by
          simp [hkk]
        rw [e1, hc]
        ring

/-- The Mandelstam retraction onto the conserved tables. -/
def retrRow {h : ℕ} (e : OPair h) : MvPolynomial (OPair h) K :=
  X e - ∑ o : Option (Fin h), C (tabOf (dualGram (K := K) o) e) * row (K := K) o

omit [CharZero K] in
theorem lin_offEntry {h : ℕ} (i j : Option (Fin h)) :
    (offEntry (K := K) i j).totalDegree ≤ 1 ∧ constantCoeff (offEntry (K := K) i j) = 0 := by
  unfold offEntry
  split_ifs
  · exact lin_X _
  · exact lin_X _
  · exact lin_zero

omit [CharZero K] in
theorem lin_row {h : ℕ} (o : Option (Fin h)) :
    (row (K := K) o).totalDegree ≤ 1 ∧ constantCoeff (row (K := K) o) = 0 :=
  lin_sum _ _ fun j _ => lin_offEntry o j

omit [CharZero K] in
theorem lin_retrRow {h : ℕ} (e : OPair h) :
    (retrRow (K := K) e).totalDegree ≤ 1 ∧ constantCoeff (retrRow (K := K) e) = 0 :=
  lin_sub (lin_X e) (lin_sum _ _ fun o _ => lin_C_mul _ (lin_row o))

omit [CharZero K] in
theorem retrRow_mem {h : ℕ} (e : OPair h) :
    X e - retrRow (K := K) e ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  rw [retrRow, sub_sub_cancel]
  exact Ideal.sum_mem _ fun o _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨o, rfl⟩)

omit [CharZero K] in
theorem eval_retrRow {h : ℕ} (y : OPair h → K) (e : OPair h) :
    eval y (retrRow (K := K) e) =
      y e - ∑ o : Option (Fin h), eval y (row (K := K) o) * tabOf (dualGram (K := K) o) e := by
  simp only [retrRow, map_sub, eval_X, map_sum, map_mul, eval_C]
  congr 1
  exact Finset.sum_congr rfl fun o _ => mul_comm _ _

/-- The retraction lands in the conserved tables. -/
theorem retrRow_conserved {h : ℕ} (hh : 2 ≤ h) (y : OPair h → K) (o' : Option (Fin h)) :
    eval (fun e => eval y (retrRow (K := K) e)) (row (K := K) o') = 0 := by
  have hfun : (fun e => eval y (retrRow (K := K) e)) = fun e => y e -
      ∑ o ∈ Finset.univ, eval y (row (K := K) o) * tabOf (dualGram (K := K) o) e :=
    funext fun e => eval_retrRow y e
  rw [hfun, eval_lin_point _ (lin_row o') Finset.univ y (fun o => eval y (row (K := K) o))
    (fun o => tabOf (dualGram (K := K) o))]
  simp only [eval_dual_row hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sub_self]

omit [CharZero K] in
/-- The retraction is the identity on conserved tables. -/
theorem retrRow_fix {h : ℕ} (y : OPair h → K) (hy : ∀ o, eval y (row (K := K) o) = 0) :
    (fun e => eval y (retrRow (K := K) e)) = y := by
  funext e
  rw [eval_retrRow]
  simp [hy]

/-- **C3.3 in the Mandelstam ring modulo the row ideal (BE1 + BE3 composite).** Hypotheses: the
line hypothesis along the actual 210 paths through conserved points of the hyperplane `ℓ = 0` off
`g = 0`, one conserved transverse direction and one conserved point of the hyperplane off `g = 0`.
Conclusion: `ℓ ^ m ∣ N` in `MQ h ⧸ rowIdeal`. -/
theorem criterion_mod_rowIdeal {h : ℕ} (hh : 2 ≤ h) (ℓ N g : MvPolynomial (OPair h) K) (m : ℕ)
    (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0)
    (hℓW : ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ ℓ ≠ 0)
    (hgW : ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ ℓ = 0 ∧
      aeval x₀ g ≠ 0)
    (hyp : ∀ x : OPair h → K, (∀ o, eval x (row (K := K) o) = 0) → aeval x ℓ = 0 →
      aeval x g ≠ 0 →
      ∃ d : OPair h → K, (∀ o, eval d (row (K := K) o) = 0) ∧ aeval d ℓ ≠ 0 ∧
        PowerSeries.X ^ m ∣ aeval (pathTable (gOf x) (gOf d)) N) :
    ∃ Q : MvPolynomial (OPair h) K, N - ℓ ^ m * Q ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  obtain ⟨d₀, hd₀W, hd₀⟩ := hℓW
  obtain ⟨x₀, hx₀W, hx₀ℓ, hx₀g⟩ := hgW
  refine (rel_pow_dvd (retrRow (K := K)) lin_retrRow _ retrRow_mem
    {y | ∀ o, eval y (row (K := K) o) = 0} (fun y o => retrRow_conserved hh y o)
    (fun y hy => retrRow_fix y hy) ℓ N g m hdeg hconst ⟨d₀, hd₀W, hd₀⟩ ⟨x₀, hx₀W, hx₀ℓ, hx₀g⟩
    ?_).2
  intro x hxW hx hgx
  obtain ⟨d, hdW, hd, hdiv⟩ := hyp x hxW hx hgx
  exact ⟨d, hdW, hd, (mandelstam_bridge N x d hxW hdW m).mp hdiv⟩

/-- **C3.3 + C3.5 modulo the row ideal.** A family of linear forms, pairwise non-proportional on the
conserved tables, each with the 210-path line hypothesis at its multiplicity: the product of the
powers divides `N` in `MQ h ⧸ rowIdeal`. -/
theorem prod_criterion_mod_rowIdeal {h : ℕ} (hh : 2 ≤ h) {ι : Type*} (s : Finset ι)
    (ℓ g : ι → MvPolynomial (OPair h) K) (mult : ι → ℕ) (N : MvPolynomial (OPair h) K)
    (hdeg : ∀ i ∈ s, (ℓ i).totalDegree ≤ 1) (hconst : ∀ i ∈ s, constantCoeff (ℓ i) = 0)
    (hℓW : ∀ i ∈ s, ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧
      aeval d₀ (ℓ i) ≠ 0)
    (hprop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : K, ∃ y : OPair h → K,
      (∀ o, eval y (row (K := K) o) = 0) ∧ aeval y (ℓ i) ≠ a * aeval y (ℓ j))
    (hgW : ∀ i ∈ s, ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧
      aeval x₀ (ℓ i) = 0 ∧ aeval x₀ (g i) ≠ 0)
    (hyp : ∀ i ∈ s, ∀ x : OPair h → K, (∀ o, eval x (row (K := K) o) = 0) →
      aeval x (ℓ i) = 0 → aeval x (g i) ≠ 0 →
      ∃ d : OPair h → K, (∀ o, eval d (row (K := K) o) = 0) ∧ aeval d (ℓ i) ≠ 0 ∧
        PowerSeries.X ^ mult i ∣ aeval (pathTable (gOf x) (gOf d)) N) :
    ∃ Q : MvPolynomial (OPair h) K,
      N - (∏ i ∈ s, ℓ i ^ mult i) * Q ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  refine rel_prod_pow_dvd (retrRow (K := K)) lin_retrRow _ retrRow_mem
    {y | ∀ o, eval y (row (K := K) o) = 0} (fun y o => retrRow_conserved hh y o)
    (fun y hy => retrRow_fix y hy) s ℓ g mult N hdeg hconst hℓW ?_ hgW ?_
  · intro i hi j hj hij a
    obtain ⟨y, hyW, hy⟩ := hprop i hi j hj hij a
    exact ⟨y, hyW, hy⟩
  · intro i hi x hxW hx hgx
    obtain ⟨d, hdW, hd, hdiv⟩ := hyp i hi x hxW hx hgx
    exact ⟨d, hdW, hd, (mandelstam_bridge N x d hxW hdW (mult i)).mp hdiv⟩

/-- **C3.3 in pole-order form along the 210 paths.** If `D = ℓ ^ m * D'` and, along the 210 path
through every conserved point of `ℓ = 0` off `g = 0` in some conserved transverse direction, the
path value of `N` is `D` times a Laurent series of pole order at most `r`, then `ℓ ^ (m − r)`
divides `N` modulo the row ideal. -/
theorem pole_order_mod_rowIdeal {h : ℕ} (hh : 2 ≤ h) (ℓ N D' g : MvPolynomial (OPair h) K)
    (m r : ℕ) (hrm : r ≤ m) (hdeg : ℓ.totalDegree ≤ 1) (hconst : constantCoeff ℓ = 0)
    (hℓW : ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ ℓ ≠ 0)
    (hgW : ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ ℓ = 0 ∧
      aeval x₀ g ≠ 0)
    (hyp : ∀ x : OPair h → K, (∀ o, eval x (row (K := K) o) = 0) → aeval x ℓ = 0 →
      aeval x g ≠ 0 →
      ∃ d : OPair h → K, (∀ o, eval d (row (K := K) o) = 0) ∧ aeval d ℓ ≠ 0 ∧
        ∃ F : LaurentSeries K,
          ChiralSoftRegular.inclusion (aeval (pathTable (gOf x) (gOf d)) N) =
            ChiralSoftRegular.inclusion (aeval (pathTable (gOf x) (gOf d)) (ℓ ^ m * D')) * F ∧
          ∃ A : PowerSeries K,
            ChiralSoftRegular.inclusion (PowerSeries.X ^ r) * F = ChiralSoftRegular.inclusion A) :
    ∃ Q : MvPolynomial (OPair h) K,
      N - ℓ ^ (m - r) * Q ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  apply criterion_mod_rowIdeal hh ℓ N g (m - r) hdeg hconst hℓW hgW
  intro x hxW hx hgx
  obtain ⟨d, hdW, hd, F, hF, hreg⟩ := hyp x hxW hx hgx
  refine ⟨d, hdW, hd, ?_⟩
  have htab : pathTable (gOf x) (gOf d) =
      fun e => PowerSeries.C (x e) + PowerSeries.X * PowerSeries.C (d e) :=
    funext (realize x d hxW hdW).2.2.2
  rw [htab] at hF ⊢
  rw [line_bridge]
  exact laurent_bridge ℓ N D' m r hrm hdeg hconst x d hx F hF hreg

end


/-! ## I. The channel masses along the realized line (the `hcut` inputs of 204/223/254)

Along the 210 path through `(x, d)`, the hard mass `B(k_T, k_T)` and the half-parent (mixed) mass
`B(k_J + ½P, k_J + ½P)` are exactly affine with the values of the Mandelstam channel forms
`s_T = ∑_{i<j ∈ T} s_ij` and `½ (s_J + s_{Jᶜ})` at `x` and `d`: the path hypotheses
`B(…) = X * U`, `constantCoeff U ≠ 0` of 223/254 (hard) and 204 (mixed) are exactly
`ℓ(x) = 0`, `ℓ(d) ≠ 0` for the corresponding channel form `ℓ`. -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- The hard channel form `s_T = ∑_{i<j ∈ T} s_ij`, written symmetrically. -/
def hardForm {h : ℕ} (T : Finset (Fin h)) : MvPolynomial (OPair h) K :=
  ∑ i ∈ T, ∑ j ∈ T, C (1 / 2 : K) * offEntry (K := K) (some i) (some j)

/-- The half-parent (mixed) channel form `½ (s_J + s_{Jᶜ})`. -/
def mixedForm {h : ℕ} (J : Finset (Fin h)) : MvPolynomial (OPair h) K :=
  C (1 / 2 : K) * (hardForm J + hardForm Jᶜ)

omit [CharZero K] in
theorem eval_hardForm {h : ℕ} (T : Finset (Fin h)) (x : OPair h → K) :
    eval x (hardForm (K := K) T) = ∑ i ∈ T, ∑ j ∈ T, gOf x i j := by
  simp only [hardForm, map_sum, map_mul, eval_C, gOf]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharZero K] in
theorem lin_hardForm {h : ℕ} (T : Finset (Fin h)) :
    (hardForm (K := K) T).totalDegree ≤ 1 ∧ constantCoeff (hardForm (K := K) T) = 0 :=
  lin_sum _ _ fun _ _ => lin_sum _ _ fun _ _ => lin_C_mul _ (lin_offEntry _ _)

omit [CharZero K] in
theorem lin_mixedForm {h : ℕ} (J : Finset (Fin h)) :
    (mixedForm (K := K) J).totalDegree ≤ 1 ∧ constantCoeff (mixedForm (K := K) J) = 0 := by
  have hadd : (hardForm (K := K) J + hardForm Jᶜ).totalDegree ≤ 1 ∧
      constantCoeff (hardForm (K := K) J + hardForm Jᶜ) = 0 := by
    rw [← sub_neg_eq_add]
    refine lin_sub (lin_hardForm J) ?_
    rw [← neg_one_mul, ← C_1, ← C_neg]
    exact lin_C_mul _ (lin_hardForm Jᶜ)
  exact lin_C_mul _ hadd

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
/-- **Hard mass along the realized line** (any `x`, `d`). -/
theorem hardMass_path {h : ℕ} (x d : OPair h → K) (T : Finset (Fin h)) :
    ChiralSoftRegular.seriesMetric (fixedMetric (K := K))
        (∑ i ∈ T, leg (gOf x) (gOf d) i) (∑ i ∈ T, leg (gOf x) (gOf d) i) =
      PowerSeries.C (eval x (hardForm (K := K) T)) +
        PowerSeries.X * PowerSeries.C (eval d (hardForm (K := K) T)) := by
  rw [pair_sum _ _ (gOf_symm x) (gOf_symm d), eval_hardForm, eval_hardForm]
  simp only [affineGram, Finset.sum_add_distrib, map_sum, Finset.mul_sum]

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
/-- The 223/254 `hcut` shape from the line data of the hard channel form. -/
theorem hardMass_cut {h : ℕ} (x d : OPair h → K) (T : Finset (Fin h))
    (hx : eval x (hardForm (K := K) T) = 0) (hd : eval d (hardForm (K := K) T) ≠ 0) :
    ChiralSoftRegular.seriesMetric (fixedMetric (K := K))
        (∑ i ∈ T, leg (gOf x) (gOf d) i) (∑ i ∈ T, leg (gOf x) (gOf d) i) =
      PowerSeries.X * PowerSeries.C (eval d (hardForm (K := K) T)) ∧
      PowerSeries.constantCoeff (PowerSeries.C (eval d (hardForm (K := K) T))) ≠ 0 := by
  refine ⟨?_, by simpa using hd⟩
  rw [hardMass_path, hx, map_zero, zero_add]

omit [CharZero K] in
theorem sum_indicator_sq {h : ℕ} (J : Finset (Fin h)) (F : Fin h → Fin h → K) :
    ∑ i, ∑ j, (if i ∈ J then (1 : K) else 0) * (if j ∈ J then (1 : K) else 0) * F i j =
      ∑ i ∈ J, ∑ j ∈ J, F i j := by
  simp [ite_mul]

/-- The weighted Gram form of 210 `marked_mass_affine`, for a symmetric Gram matrix with zero total
sum, is the value of the mixed channel form. -/
theorem weighted_eq_mixed {h : ℕ} (G : Matrix (Fin h) (Fin h) K) (J : Finset (Fin h))
    (hz : ∑ i, ∑ j, G i j = 0) :
    ∑ i, ∑ j, AffineFixedGramCut210.weight (K := K) J i *
        AffineFixedGramCut210.weight (K := K) J j * G i j =
      (1 / 2 : K) * ((∑ i ∈ J, ∑ j ∈ J, G i j) + ∑ i ∈ Jᶜ, ∑ j ∈ Jᶜ, G i j) := by
  have hc : ∀ i : Fin h, (if i ∈ Jᶜ then (1 : K) else 0) = 1 - (if i ∈ J then 1 else 0) := by
    intro i
    by_cases hi : i ∈ J <;> simp [hi]
  have hpt : ∀ i j, AffineFixedGramCut210.weight (K := K) J i *
      AffineFixedGramCut210.weight (K := K) J j * G i j =
      (1 / 2 : K) * ((if i ∈ J then (1 : K) else 0) * (if j ∈ J then (1 : K) else 0) * G i j +
        (if i ∈ Jᶜ then (1 : K) else 0) * (if j ∈ Jᶜ then (1 : K) else 0) * G i j) -
        (1 / 4 : K) * G i j := by
    intro i j
    rw [hc i, hc j]
    simp only [AffineFixedGramCut210.weight]
    ring
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hz, mul_zero,
    sub_zero]
  rw [sum_indicator_sq J G, sum_indicator_sq Jᶜ G]

open FixedMetricSeriesGram208 AffineFixedGramCut210 in
/-- **Mixed (half-parent) mass along the realized line** (conserved `x`, `d`): the literal 210
`marked` momentum `k_J + ½ P` has mass `C (½ (s_J + s_{Jᶜ}) (x)) + X * C (½ (s_J + s_{Jᶜ}) (d))`. -/
theorem mixedMass_path {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o : Option (Fin h), eval x (row (K := K) o) = 0)
    (hd : ∀ o : Option (Fin h), eval d (row (K := K) o) = 0) (J : Finset (Fin h)) :
    ChiralSoftRegular.seriesMetric (fixedMetric (K := K))
        (marked (gOf x) (gOf d) J) (marked (gOf x) (gOf d) J) =
      PowerSeries.C (eval x (mixedForm (K := K) J)) +
        PowerSeries.X * PowerSeries.C (eval d (mixedForm (K := K) J)) := by
  rw [marked_mass_affine _ _ (gOf_symm x) (gOf_symm d), weighted_eq_mixed _ J (gOf_total x hx),
    weighted_eq_mixed _ J (gOf_total d hd)]
  simp only [mixedForm, map_mul, map_add, eval_C, eval_hardForm]

end


/-! ## J. The row ideal is the vanishing ideal of the conserved tables, and it is prime

By-products of the retraction of section H (for `2 ≤ h`, char 0): the kernel of `bind₁ retrRow`
is the (local copy of the 009) row ideal, so the row ideal is prime (`MQ h ⧸ rowIdeal` is a
domain) and a polynomial lies in it iff it vanishes on every conserved table. -/

section

variable {K : Type*} [Field K] [CharZero K]

theorem bind_retrRow_row {h : ℕ} (hh : 2 ≤ h) (o : Option (Fin h)) :
    bind₁ (retrRow (K := K) (h := h)) (row (K := K) o) = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [eval_bind, map_zero]
  exact retrRow_conserved hh y o

theorem ker_bind_retrRow {h : ℕ} (hh : 2 ≤ h) :
    RingHom.ker (bind₁ (retrRow (K := K) (h := h))) =
      rowIdeal (K := K) (ν := Option (Fin h)) := by
  apply le_antisymm
  · intro P hP
    rw [RingHom.mem_ker] at hP
    have h1 := Ideal.Quotient.eq.mp (mk_bind (retrRow (K := K) (h := h)) _ retrRow_mem P).symm
    rw [hP, sub_zero] at h1
    exact h1
  · rw [rowIdeal, Ideal.span_le]
    rintro _ ⟨o, rfl⟩
    exact RingHom.mem_ker.mpr (bind_retrRow_row hh o)

/-- The row ideal is prime. -/
theorem rowIdeal_isPrime {h : ℕ} (hh : 2 ≤ h) :
    (rowIdeal (K := K) (ν := Option (Fin h))).IsPrime := by
  rw [← ker_bind_retrRow hh]
  exact RingHom.ker_isPrime _

/-- `MQ h ⧸ rowIdeal` is a domain (the input `IsDomain (RQ h)` of the end-game chain, for the local
copy of the 009 objects). -/
theorem quotient_isDomain {h : ℕ} (hh : 2 ≤ h) :
    IsDomain (MvPolynomial (OPair h) K ⧸ rowIdeal (K := K) (ν := Option (Fin h))) := by
  have := rowIdeal_isPrime (K := K) hh
  infer_instance

/-- The row ideal is the vanishing ideal of the conserved tables. -/
theorem mem_rowIdeal_iff {h : ℕ} (hh : 2 ≤ h) (P : MvPolynomial (OPair h) K) :
    P ∈ rowIdeal (K := K) (ν := Option (Fin h)) ↔
      ∀ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) → eval y P = 0 := by
  constructor
  · intro hP y hy
    rw [← ker_bind_retrRow hh, RingHom.mem_ker] at hP
    have h1 := eval_bind (retrRow (K := K) (h := h)) y P
    rw [hP, map_zero, retrRow_fix y hy] at h1
    exact h1.symm
  · intro hP
    rw [← ker_bind_retrRow hh, RingHom.mem_ker]
    apply MvPolynomial.funext
    intro y
    rw [eval_bind, map_zero]
    exact hP _ (retrRow_conserved hh y)

end


/-! ## K. By-products for the end-game step C6 (local copies): descent of the row ideal along a
field embedding, and vanishing of row-ideal elements at the table of a null conserved configuration
(`physTable B leg e = 2 B(leg e.1, leg e.2)`, `none` = the parent). -/

section

variable {K : Type*} [Field K]

theorem map_offEntry {L : Type*} [Field L] (f : K →+* L) {h : ℕ} (i j : Option (Fin h)) :
    MvPolynomial.map f (offEntry (K := K) i j) = offEntry (K := L) i j := by
  unfold offEntry
  split_ifs <;> simp

theorem map_row {L : Type*} [Field L] (f : K →+* L) {h : ℕ} (o : Option (Fin h)) :
    MvPolynomial.map f (row (K := K) o) = row (K := L) o := by
  simp only [row, map_sum, map_offEntry]

theorem map_mem_rowIdeal {L : Type*} [Field L] (f : K →+* L) {h : ℕ}
    (P : MvPolynomial (OPair h) K) (hP : P ∈ rowIdeal (K := K) (ν := Option (Fin h))) :
    MvPolynomial.map f P ∈ rowIdeal (K := L) (ν := Option (Fin h)) := by
  have h1 := Ideal.mem_map_of_mem (MvPolynomial.map f) hP
  rw [rowIdeal, Ideal.map_span, ← Set.range_comp] at h1
  have h2 : (MvPolynomial.map f) ∘ (row (K := K) (ν := Option (Fin h))) = row (K := L) :=
    funext (map_row f)
  rw [h2] at h1
  exact h1

/-- The table of a configuration of legs indexed by `Option (Fin h)` (`none` = parent),
normalization `s = 2 B(k, k')` as 009 `physicalMatrix`. -/
def physTable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (B : LinearMap.BilinForm L V) {h : ℕ} (leg : Option (Fin h) → V) : OPair h → L :=
  fun e => 2 * B (leg e.1.1) (leg e.1.2)

theorem eval_offEntry_physTable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (B : LinearMap.BilinForm L V) {h : ℕ} (leg : Option (Fin h) → V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ o, B (leg o) (leg o) = 0)
    (o o' : Option (Fin h)) :
    eval (physTable B leg) (offEntry (K := L) o o') = 2 * B (leg o) (leg o') := by
  unfold offEntry
  rcases lt_trichotomy o o' with hlt | rfl | hgt
  · rw [dite_eq_left hlt, eval_X]
    rfl
  · simp [hnull]
  · rw [dite_eq_right (not_lt_of_gt hgt), dite_eq_left hgt, eval_X, hsymm]
    rfl

/-- The table of a null conserved configuration satisfies all row relations. -/
theorem physTable_conserved {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (B : LinearMap.BilinForm L V) {h : ℕ} (leg : Option (Fin h) → V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ o, B (leg o) (leg o) = 0)
    (hcons : ∑ o, leg o = 0) (o : Option (Fin h)) :
    eval (physTable B leg) (row (K := L) o) = 0 := by
  have hs : ∑ o', B (leg o) (leg o') = 0 := by
    rw [← map_sum, hcons, map_zero]
  simp only [row, map_sum, eval_offEntry_physTable B leg hsymm hnull, ← Finset.mul_sum, hs,
    mul_zero]

variable [CharZero K]

/-- **Descent of the row ideal** (the first statement of the scout's C6, local copy). -/
theorem rowIdeal_descent {h : ℕ} (hh : 2 ≤ h) {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (P : MvPolynomial (OPair h) K)
    (hP : MvPolynomial.map f P ∈ rowIdeal (K := L) (ν := Option (Fin h))) :
    P ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  rw [mem_rowIdeal_iff hh] at hP ⊢
  intro y hy
  have hz : ∀ o, eval (f ∘ y) (row (K := L) o) = 0 := by
    intro o
    rw [← map_row f o, eval_map, ← eval₂_comp, hy o, map_zero]
  have h1 := hP (f ∘ y) hz
  rw [eval_map, ← eval₂_comp] at h1
  exact (map_eq_zero_iff f f.injective).mp h1

omit [CharZero K] in
/-- **Row-ideal elements vanish at physical tables** (the second statement of the scout's C6,
local copy). -/
theorem aeval_physTable_eq_zero_of_row {h : ℕ} (hh : 2 ≤ h) {L V : Type*} [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup V] [Module L V] (P : MvPolynomial (OPair h) K)
    (hP : P ∈ rowIdeal (K := K) (ν := Option (Fin h))) (B : LinearMap.BilinForm L V)
    (leg : Option (Fin h) → V) (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ o, B (leg o) (leg o) = 0) (hcons : ∑ o, leg o = 0) :
    aeval (physTable B leg) P = 0 := by
  rw [aeval_def, ← eval_map]
  exact (mem_rowIdeal_iff hh _).mp (map_mem_rowIdeal (algebraMap K L) P hP) _
    (physTable_conserved B leg hsymm hnull hcons)

end

end

end YMEYM.LinearDivisorCriterion255
