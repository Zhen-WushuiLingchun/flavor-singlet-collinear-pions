/-
# From vanishing on the regular part of a prime cut to ideal membership and cancellation

Formalisation of the algebraic passage used in paper v1.14, Appendix D
(`lem:first-contact`, text around `eq:contact-rational-form`, and the remark after
`lem:polarized-cut`): a numerator that vanishes on the dense part of a prime cut
`f_1 = 0` avoiding the other channels lies in `(f_1)`, so that channel factor cancels.

## Main theorem (`mem_of_forall_aeval_eq_zero_on_regularLocus`)
`K` algebraically closed, `σ` finite, `I` a **prime** ideal of `MvPolynomial σ K`
(primeness is an explicit hypothesis, not proved here), `g ∉ I`, and `P` a polynomial with
`aeval x P = 0` for every `K`-point `x ∈ zeroLocus K I` with `aeval x g ≠ 0`.  Then `P ∈ I`.
Proof: `g * P` vanishes on all of `zeroLocus K I` (trivially where `g` vanishes, by
hypothesis elsewhere); the strong Nullstellensatz
(`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`, i.e. `vanishingIdeal (zeroLocus I) = I`
for prime `I`) gives `g * P ∈ I`, and primeness with `g ∉ I` gives `P ∈ I`.
`zeroLocus`, `vanishingIdeal` and `aeval` are Mathlib's own definitions.

## Denominator cancellation (`prod_dvd_of_forall_regular_vanishing`)
For a finite family `f i` of nonzero polynomials, each generating a prime ideal, pairwise
non-associate (`¬ f i ∣ f j` for `i ≠ j`), and an optional extra multiplier `g` not divisible
by any `f i`: if for every `i` the numerator `P` vanishes at every point of `f i = 0` where
all the *other* factors and `g` are nonzero, then `∏ i, f i ∣ P`.  The regular-locus
multiplier for the cut `i` is `g * ∏_{j ≠ i} f j`; its non-membership in `(f i)` is *derived*
from primeness and non-association.  The polynomial quotient identity at points where the
denominator is nonzero is `aeval_div_eq_of_forall_regular_vanishing`.

## Constrained-coordinate form
`mem_sup_span_singleton_iff_dvd_mk`: `P ∈ J ⊔ (f) ↔ mk J f ∣ mk J P`, and
`mk_dvd_of_forall_aeval_eq_zero_on_regularLocus` combines it with the main theorem when
`J ⊔ (f)` is prime: vanishing on the regular part of the cut gives divisibility by the
class of `f` in `MvPolynomial σ K ⧸ J` (the constrained ring).

## Not proved here
That the physical momentum/polarization cut ideals are prime, that physical residues are
the algebraic evaluations used here, and the identification of the constrained invariant
ring are outside this module (see REPORT-004.md).
-/
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Associated

open MvPolynomial

namespace YMEYM.GenericCutCancellation

section Main

variable {K : Type*} [Field K] [IsAlgClosed K] {σ : Type*} [Finite σ]

/-- The regular part of the cut `zeroLocus K I` where the multiplier `g` does not vanish. -/
def regularLocus (I : Ideal (MvPolynomial σ K)) (g : MvPolynomial σ K) : Set (σ → K) :=
  {x | x ∈ zeroLocus K I ∧ aeval x g ≠ 0}

omit [IsAlgClosed K] [Finite σ] in
theorem mem_regularLocus_iff {I : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ K} {x : σ → K} :
    x ∈ regularLocus I g ↔ x ∈ zeroLocus K I ∧ aeval x g ≠ 0 :=
  Iff.rfl

/-- **Main theorem.**  Let `I` be a prime ideal, `g ∉ I`.  If `P` vanishes at every `K`-point
of `zeroLocus K I` at which `g` does not vanish, then `P ∈ I`. -/
theorem mem_of_forall_aeval_eq_zero_on_regularLocus (I : Ideal (MvPolynomial σ K)) [hI : I.IsPrime]
    {g P : MvPolynomial σ K} (hg : g ∉ I)
    (hP : ∀ x : σ → K, x ∈ zeroLocus K I → aeval x g ≠ 0 → aeval x P = 0) : P ∈ I := by
  -- `g * P` vanishes on the whole zero locus of `I`
  have hgP : g * P ∈ vanishingIdeal K (zeroLocus K I) := by
    intro x hx
    rw [map_mul]
    by_cases h : aeval x g = 0
    · rw [h, zero_mul]
    · rw [hP x hx h, mul_zero]
  -- strong Nullstellensatz for a prime ideal: `vanishingIdeal (zeroLocus I) = I`
  rw [IsPrime.vanishingIdeal_zeroLocus] at hgP
  exact (hI.mem_or_mem hgP).resolve_left hg

/-- The same statement with the hypothesis phrased through Mathlib's `vanishingIdeal` of the
regular locus. -/
theorem mem_of_mem_vanishingIdeal_regularLocus (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    {g P : MvPolynomial σ K} (hg : g ∉ I) (hP : P ∈ vanishingIdeal K (regularLocus I g)) :
    P ∈ I :=
  mem_of_forall_aeval_eq_zero_on_regularLocus I hg fun x hx hgx => hP x ⟨hx, hgx⟩

/-- The same statement using `MvPolynomial.eval` instead of `aeval` (they agree over `K`). -/
theorem mem_of_forall_eval_eq_zero_on_regularLocus (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    {g P : MvPolynomial σ K} (hg : g ∉ I)
    (hP : ∀ x : σ → K, (∀ q ∈ I, eval x q = 0) → eval x g ≠ 0 → eval x P = 0) : P ∈ I :=
  mem_of_forall_aeval_eq_zero_on_regularLocus I hg fun x hx hgx => hP x hx hgx

end Main

section Cancellation

/-- Pairwise non-associate primes dividing `P` have product dividing `P`.
(Induction on the finset; the non-association hypothesis is what rules out `f a ∣ ∏_{s} f`.) -/
theorem prod_dvd_of_forall_dvd {R : Type*} [CommMonoidWithZero R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (hp : ∀ i ∈ s, Prime (f i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j) {P : R} (h : ∀ i ∈ s, f i ∣ P) :
    ∏ i ∈ s, f i ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpa : Prime (f a) := hp a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ∣ P :=
      ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdist i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨Q, hQ⟩ := hs
    have haP : f a ∣ (∏ i ∈ s, f i) * Q := hQ ▸ h a (Finset.mem_insert_self a s)
    rcases hpa.dvd_or_dvd haP with hdiv | hdiv
    · exfalso
      obtain ⟨j, hj, hj'⟩ := (hpa.dvd_finsetProd_iff f).mp hdiv
      have haj : a ≠ j := fun h => ha (h ▸ hj)
      exact hdist a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) haj hj'
    · obtain ⟨Q', hQ'⟩ := hdiv
      rw [Finset.prod_insert ha]
      exact ⟨Q', by rw [hQ, hQ', mul_left_comm, mul_assoc]⟩

variable {K : Type*} [Field K] [IsAlgClosed K] {σ : Type*} [Finite σ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed K] [Finite σ] in
/-- Each factor is a prime element: `f i ≠ 0` and `(f i)` prime. -/
theorem prime_of_span_singleton_isPrime {f : MvPolynomial σ K} (hf0 : f ≠ 0)
    (hprime : (Ideal.span {f}).IsPrime) : Prime f :=
  (Ideal.span_singleton_prime hf0).mp hprime

omit [IsAlgClosed K] [Finite σ] in
/-- The regular-locus multiplier `g * ∏_{j ≠ i} f j` does not lie in `(f i)`: derived from
primeness of `f i`, non-association of the factors, and `¬ f i ∣ g`. -/
theorem mul_prod_erase_notMem_span (f : ι → MvPolynomial σ K) (hf0 : ∀ i, f i ≠ 0)
    (hprime : ∀ i, (Ideal.span {f i}).IsPrime) (hdist : ∀ i j, i ≠ j → ¬ f i ∣ f j)
    {g : MvPolynomial σ K} (hg : ∀ i, ¬ f i ∣ g) (i : ι) :
    g * ∏ j ∈ Finset.univ.erase i, f j ∉ Ideal.span {f i} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  have hp : Prime (f i) := prime_of_span_singleton_isPrime (hf0 i) (hprime i)
  rcases hp.dvd_or_dvd hmem with h | h
  · exact hg i h
  · obtain ⟨j, hj, hj'⟩ := (hp.dvd_finsetProd_iff f).mp h
    exact hdist i j (Finset.ne_of_mem_erase hj).symm hj'

omit [IsAlgClosed K] [Finite σ] in
/-- Points of the cut `f i = 0` are exactly the zero locus of `(f i)`. -/
theorem mem_zeroLocus_span_singleton_iff {f : MvPolynomial σ K} {x : σ → K} :
    x ∈ zeroLocus K (Ideal.span {f}) ↔ aeval x f = 0 := by
  rw [zeroLocus_span]
  simp

/-- **Denominator cancellation.**  Let `f i` (`i` in a finite type) be nonzero polynomials,
each generating a prime ideal, pairwise non-associate, and let `g` be a further polynomial not
divisible by any `f i` (take `g = 1` if no extra genericity is needed).  If for every `i` the
numerator `P` vanishes at every point of the cut `f i = 0` where all other factors and `g`
are nonzero, then `∏ i, f i ∣ P`. -/
theorem prod_dvd_of_forall_regular_vanishing (f : ι → MvPolynomial σ K) (hf0 : ∀ i, f i ≠ 0)
    (hprime : ∀ i, (Ideal.span {f i}).IsPrime) (hdist : ∀ i j, i ≠ j → ¬ f i ∣ f j)
    {g : MvPolynomial σ K} (hg : ∀ i, ¬ f i ∣ g) {P : MvPolynomial σ K}
    (hres : ∀ i, ∀ x : σ → K, aeval x (f i) = 0 →
      aeval x (∏ j ∈ Finset.univ.erase i, f j) ≠ 0 → aeval x g ≠ 0 → aeval x P = 0) :
    ∏ i, f i ∣ P := by
  refine prod_dvd_of_forall_dvd Finset.univ f
    (fun i _ => prime_of_span_singleton_isPrime (hf0 i) (hprime i))
    (fun i _ j _ hij => hdist i j hij) fun i _ => ?_
  rw [← Ideal.mem_span_singleton]
  have := hprime i
  refine mem_of_forall_aeval_eq_zero_on_regularLocus (Ideal.span {f i})
    (mul_prod_erase_notMem_span f hf0 hprime hdist hg i) fun x hx hgx => ?_
  rw [map_mul, mul_ne_zero_iff] at hgx
  exact hres i x (mem_zeroLocus_span_singleton_iff.mp hx) hgx.2 hgx.1

/-- The polynomial quotient: `P = (∏ i, f i) * Q`, and at every point where the denominator
is nonzero, `aeval x P / aeval x (∏ i, f i) = aeval x Q`. -/
theorem aeval_div_eq_of_forall_regular_vanishing (f : ι → MvPolynomial σ K) (hf0 : ∀ i, f i ≠ 0)
    (hprime : ∀ i, (Ideal.span {f i}).IsPrime) (hdist : ∀ i j, i ≠ j → ¬ f i ∣ f j)
    {g : MvPolynomial σ K} (hg : ∀ i, ¬ f i ∣ g) {P : MvPolynomial σ K}
    (hres : ∀ i, ∀ x : σ → K, aeval x (f i) = 0 →
      aeval x (∏ j ∈ Finset.univ.erase i, f j) ≠ 0 → aeval x g ≠ 0 → aeval x P = 0) :
    ∃ Q : MvPolynomial σ K, P = (∏ i, f i) * Q ∧
      ∀ x : σ → K, aeval x (∏ i, f i) ≠ 0 → aeval x P / aeval x (∏ i, f i) = aeval x Q := by
  obtain ⟨Q, hQ⟩ := prod_dvd_of_forall_regular_vanishing f hf0 hprime hdist hg hres
  refine ⟨Q, hQ, fun x hx => ?_⟩
  rw [hQ, map_mul, mul_div_cancel_left₀ _ hx]

end Cancellation

section Constrained

variable {K : Type*} [Field K] [IsAlgClosed K] {σ : Type*} [Finite σ]

/-- Membership in `J ⊔ (f)` is divisibility by the class of `f` in the quotient by `J`. -/
theorem mem_sup_span_singleton_iff_dvd_mk {A : Type*} [CommRing A] (J : Ideal A) (f P : A) :
    P ∈ J ⊔ Ideal.span {f} ↔ Ideal.Quotient.mk J f ∣ Ideal.Quotient.mk J P := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.mem_quotient_iff_mem_sup, sup_comm]

/-- **Constrained-coordinate form.**  If `J ⊔ (f)` is prime, `g ∉ J ⊔ (f)`, and `P` vanishes
at every point of the cut `zeroLocus K (J ⊔ (f))` where `g ≠ 0`, then the class of `f`
divides the class of `P` in `MvPolynomial σ K ⧸ J`. -/
theorem mk_dvd_of_forall_aeval_eq_zero_on_regularLocus (J : Ideal (MvPolynomial σ K))
    (f : MvPolynomial σ K) [hI : (J ⊔ Ideal.span {f}).IsPrime] {g P : MvPolynomial σ K}
    (hg : g ∉ J ⊔ Ideal.span {f})
    (hP : ∀ x : σ → K, x ∈ zeroLocus K (J ⊔ Ideal.span {f}) → aeval x g ≠ 0 → aeval x P = 0) :
    Ideal.Quotient.mk J f ∣ Ideal.Quotient.mk J P :=
  (mem_sup_span_singleton_iff_dvd_mk J f P).mp
    (mem_of_forall_aeval_eq_zero_on_regularLocus (J ⊔ Ideal.span {f}) hg hP)

end Constrained

end YMEYM.GenericCutCancellation
