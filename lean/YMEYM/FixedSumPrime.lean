import YMEYM.FixedSumPrimeIrreducible

/-!
# Primeness of the actual fixed-sum mass-shell ideal

For the two-Witt-plane metric `FixedSumMetricBridge.metric` on `Coord δ = Fin 4 ⊕ δ`
(`D = 4 + |δ|`), independent hard momenta indexed by `ι` (`a = |ι| + 1` momenta in total), and an
arbitrary total momentum `k`, the actual ideal `FixedSumJacobian.ideal metric k` is prime whenever
`δ` is nonempty (`D ≥ 5`) and `ι` has two distinct elements (`a ≥ 3`), over any field of
characteristic zero (algebraic closure is not needed).

The proof: `t = ∏ r_i` is a nonzero divisor modulo the ideal (Gröbner data), the ideal becomes
the principal ideal of the explicit polynomial `hpp k` after inverting `t` and eliminating the
`s_i` (`WittLocalization.isPrime_of_elimination`), and `hpp k` is an irreducible, hence prime,
polynomial (`FixedSumPrimeIrreducible.hpp_prime`, a linear-in-`u_{i₁}` coprimality argument that
uses exactly one transverse coordinate and a second index). The excluded case `(D, a) = (4, 3)`
is exactly where the coprimality argument has no transverse coordinate.
-/

set_option autoImplicit false

namespace YMEYM.FixedSumPrime

noncomputable section

open MvPolynomial YMEYM.FixedSumGroebner YMEYM.FixedSumMetricBridge YMEYM.FixedSumPrimeSetup
  YMEYM.FixedSumPrimeIrreducible

variable {K ι δ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

/-- **Primeness of the Gröbner-form ideal** `shellIdeal k` for `i₀ ≠ i₁` and a transverse
coordinate `α`. -/
theorem shellIdeal_isPrime (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    (shellIdeal (ι := ι) k).IsPrime :=
  shellIdeal_isPrime_of_prime i₀ i₁ hne k (hpp_prime i₀ i₁ hne α k) (hpp_not_dvd_r i₀ i₁ hne k)

/-- **Primeness of the actual fixed-sum mass-shell ideal** (`FixedSumJacobian.ideal` for the
two-Witt-plane metric), for every total momentum `k`, `D = 4 + |δ| ≥ 5` and `a = |ι| + 1 ≥ 3`. -/
theorem actual_ideal_isPrime [Nonempty δ] (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    (FixedSumJacobian.ideal (ι := ι) (metric (K := K) (δ := δ)) k).IsPrime := by
  rw [original_ideal_eq]
  exact shellIdeal_isPrime i₀ i₁ hne (Classical.arbitrary δ) k

/-- The same statement with the size hypotheses in numerical form: `5 ≤ D = 4 + card δ` and
`3 ≤ a = card ι + 1`. -/
theorem actual_ideal_isPrime_of_card (hD : 5 ≤ 4 + Fintype.card δ) (ha : 3 ≤ Fintype.card ι + 1)
    (k : Coord δ → K) :
    (FixedSumJacobian.ideal (ι := ι) (metric (K := K) (δ := δ)) k).IsPrime := by
  have hδ : Nonempty δ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  exact actual_ideal_isPrime i₀ i₁ hne k

/-- The quotient by the actual ideal is a domain. -/
theorem actual_quotient_isDomain [Nonempty δ] (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    IsDomain (MvPolynomial (Var ι δ) K ⧸ FixedSumJacobian.ideal (ι := ι) (metric (K := K) (δ := δ)) k) :=
  haveI := actual_ideal_isPrime i₀ i₁ hne k
  Ideal.Quotient.isDomain _

end

end YMEYM.FixedSumPrime
