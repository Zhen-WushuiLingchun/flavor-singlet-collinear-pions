import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Order.Minimal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
The product criterion for a finite family with disjoint leading monomials.
The ideal and leading-divisibility conclusion are constructed here; no
Groebner-basis or initial-ideal premise is accepted.
-/

namespace YMEYM.CoprimeLeading
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped MonomialOrder BigOperators

variable {K σ ι : Type*} [Field K]

def DisjointExponents (a b : σ →₀ ℕ) : Prop :=
  ∀ s, a s = 0 ∨ b s = 0

theorem disjoint_add_le {a b c : σ →₀ ℕ}
    (h : DisjointExponents a b) (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ c := by
  intro s
  change a s + b s ≤ c s
  rcases h s with hs | hs
  · simpa [hs] using hb s
  · simpa [hs] using ha s

theorem degree_sub_lt_of_equal (m : MonomialOrder σ)
    {p q : MvPolynomial σ K}
    (hd : m.degree p = m.degree q)
    (hc : m.leadingCoeff p = m.leadingCoeff q)
    (hpos : m.degree p ≠ 0) :
    m.degree (p-q) ≺[m] m.degree p := by
  have hle : m.degree (p-q) ≼[m] m.degree p := by
    simpa [hd] using (m.degree_sub_le (f := p) (g := q))
  apply lt_of_le_of_ne hle
  intro heq
  have he : m.degree (p-q) = m.degree p := m.toSyn.injective heq
  have hz : m.leadingCoeff (p-q) = 0 := by
    simp only [MonomialOrder.leadingCoeff, he, coeff_sub]
    simpa only [MonomialOrder.leadingCoeff, ← hd] using sub_eq_zero.mpr hc
  have hpq : p-q = 0 := m.leadingCoeff_eq_zero_iff.mp hz
  exact hpos (he.symm.trans (by simp [hpq]))

theorem product_cancel (m : MonomialOrder σ)
    {a b g h : MvPolynomial σ K}
    (hg : m.Monic g) (hh : m.Monic h)
    (hdis : DisjointExponents (m.degree g) (m.degree h))
    (heq : m.degree (a*g) = m.degree (b*h))
    (hpos : m.degree (a*g) ≠ 0) :
    ∃ q : MvPolynomial σ K,
      m.degree ((a-q*h)*g) ≺[m] m.degree (a*g) ∧
      m.degree ((b+q*g)*h) ≼[m] m.degree (b*h) := by
  classical
  have ha : a ≠ 0 := by intro ha; apply hpos; simp [ha]
  have hb : b ≠ 0 := by intro hb; apply hpos; rw [heq]; simp [hb]
  have hda : m.degree (a*g) = m.degree a + m.degree g := m.degree_mul ha hg.ne_zero
  have hdb : m.degree (b*h) = m.degree b + m.degree h := m.degree_mul hb hh.ne_zero
  let d := m.degree (a*g)
  have hgd : m.degree g ≤ d := by rw [show d = _ from hda]; exact le_add_left le_rfl
  have hhd : m.degree h ≤ d := by rw [show d = _ from heq.trans hdb]; exact le_add_left le_rfl
  have hsum : m.degree g + m.degree h ≤ d := disjoint_add_le hdis hgd hhd
  let e := d - (m.degree g + m.degree h)
  have he : e + (m.degree g + m.degree h) = d := tsub_add_cancel_of_le hsum
  let q : MvPolynomial σ K := monomial e (m.leadingCoeff a)
  have hca : m.leadingCoeff a ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr ha
  have hq : q ≠ 0 := by simp [q, hca]
  have hdq : m.degree q = e := by simp [q, hca, m.degree_monomial]
  have hdqhg : m.degree (q*h*g) = d := by
    rw [m.degree_mul (mul_ne_zero hq hh.ne_zero) hg.ne_zero,
      m.degree_mul hq hh.ne_zero, hdq]
    simpa [add_assoc, add_comm, add_left_comm] using he
  have hcqhg : m.leadingCoeff (q*h*g) = m.leadingCoeff (a*g) := by
    simp [q, m.leadingCoeff_mul, m.leadingCoeff_monomial,
      hg.leadingCoeff_eq_one, hh.leadingCoeff_eq_one]
  refine ⟨q, ?_, ?_⟩
  · have hi := degree_sub_lt_of_equal m hdqhg.symm hcqhg.symm hpos
    simpa only [sub_mul, mul_assoc] using hi
  · have ht : (b+q*g)*h = b*h+q*h*g := by ring
    rw [ht]
    exact (m.degree_add_le).trans (by simp [hdqhg, d, heq])

variable [Fintype ι]

/-- A minimum-total-degree representation has no repeated positive top term.
The minimization is over actual ideal representations, not over an assumed
standard representation. -/
theorem minimal_representation_no_tie (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    (f : MvPolynomial σ K) (c : ι → MvPolynomial σ K)
    (hmin : MinimalFor (fun c => ∑ i, c i*g i = f)
      (fun c => ∑ i, m.toSyn (m.degree (c i*g i))) c)
    {i j : ι} (hij : i ≠ j) (hpos : m.degree (c i*g i) ≠ 0) :
    m.degree (c i*g i) ≠ m.degree (c j*g j) := by
  classical
  intro heq
  obtain ⟨q, hi, hj⟩ := product_cancel m (hg i) (hg j) (hdis i j hij) heq hpos
  let d : ι → MvPolynomial σ K := fun k =>
    c k + (if k=j then q*g i else 0) - (if k=i then q*g j else 0)
  have di : d i = c i-q*g j := by simp [d, hij]
  have dj : d j = c j+q*g i := by simp [d, hij.symm]
  have dk : ∀ k, k ≠ i → k ≠ j → d k = c k := by
    intro k hki hkj; simp [d, hki, hkj]
  have hd : ∑ k, d k*g k = f := by
    calc
      _ = ∑ k, c k*g k := by
        simp [d, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      _ = f := hmin.prop
  have hlt : (∑ k, m.toSyn (m.degree (d k*g k))) <
      ∑ k, m.toSyn (m.degree (c k*g k)) := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hki : k=i
      · subst k; simpa [di] using hi.le
      by_cases hkj : k=j
      · subst k; simpa [dj] using hj
      · rw [dk k hki hkj]
    · exact ⟨i, Finset.mem_univ i, by simpa [di] using hi⟩
  exact (not_lt_of_ge (hmin.2 hd hlt.le)) hlt

/-- Buchberger's product criterion, stated directly as leading divisibility
for every nonzero member of the generated ideal. -/
theorem leading_divides_of_mem (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    {f : MvPolynomial σ K} (hf : f ∈ Ideal.span (Set.range g)) (hf0 : f ≠ 0) :
    ∃ i, m.degree (g i) ≤ m.degree f := by
  classical
  obtain ⟨c, hc⟩ := exists_minimalFor_of_wellFoundedLT
    (fun c : ι → MvPolynomial σ K => ∑ i, c i*g i=f)
    (fun c => ∑ i, m.toSyn (m.degree (c i*g i)))
    (Ideal.mem_span_range_iff_exists_fun.mp hf)
  have hnonempty : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    have he : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact hf0 (hc.prop.symm.trans (by rw [he]; simp))
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => m.toSyn (m.degree (c k*g k))) hnonempty
  have htop : m.degree f = m.degree (c i*g i) := by
    have hle : m.degree f ≼[m] m.degree (c i*g i) := by
      rw [← hc.prop]
      exact m.degree_sum_le.trans (Finset.sup_le (fun k hk => hmax k hk))
    apply m.toSyn.injective
    apply le_antisymm hle
    by_contra hnot
    have hlt : m.degree f ≺[m] m.degree (c i*g i) := lt_of_not_ge hnot
    have hpos : m.degree (c i*g i) ≠ 0 := by
      intro he
      exact (not_lt_of_ge (show (0:m.syn) ≤ m.toSyn (m.degree f) from bot_le))
        (by simpa [he] using hlt)
    have hci : c i*g i ≠ 0 := by intro he; apply hpos; simp [he]
    have hcoeff : f.coeff (m.degree (c i*g i)) =
        m.leadingCoeff (c i*g i) := by
      rw [← hc.prop, coeff_sum]
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hdne := minimal_representation_no_tie m g hg hdis f c hc hji.symm hpos
        exact m.coeff_eq_zero_of_lt
          (lt_of_le_of_ne (hmax j (Finset.mem_univ j))
            (fun he => hdne (m.toSyn.injective he).symm))
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hz := m.coeff_eq_zero_of_lt hlt
    exact m.leadingCoeff_ne_zero_iff.mpr hci (hcoeff.symm.trans hz)
  by_cases hci : c i = 0
  · have hdf : m.degree f = 0 := by simpa [hci] using htop
    have hgc : ∀ k, m.degree (c k*g k) = 0 := by
      intro k
      apply m.toSyn.injective
      apply le_antisymm
      · simpa [hci] using hmax k (Finset.mem_univ k)
      · simp
    have hs : ∃ k, c k*g k ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hf0 (hc.prop.symm.trans (by simp [hh]))
    obtain ⟨k, hk⟩ := hs
    have hck : c k ≠ 0 := left_ne_zero_of_mul hk
    have hsum := (m.degree_mul hck (hg k).ne_zero).symm.trans (hgc k)
    have hdeg : m.degree (g k) = 0 := (add_eq_zero.mp hsum).2
    exact ⟨k, by simp [hdeg]⟩
  · refine ⟨i, ?_⟩
    rw [htop, m.degree_mul hci (hg i).ne_zero]
    exact le_add_left le_rfl

omit [Fintype ι] in
/-- The linear combination returned by polynomial division belongs to the
actual ideal generated by the divisors. -/
theorem linearCombination_mem (g : ι → MvPolynomial σ K)
    (c : ι →₀ MvPolynomial σ K) :
    Finsupp.linearCombination _ g c ∈ Ideal.span (Set.range g) := by
  apply Finsupp.mem_ideal_span_range_iff_exists_finsupp.mpr
  exact ⟨c, by simp [Finsupp.linearCombination_apply, smul_eq_mul]⟩

/-- A monomial with exponents zero or one divides a power only if it divides
the original monomial. No positivity assumption on the power is needed. -/
theorem squarefree_exponent_le {a b : σ →₀ ℕ} {n : ℕ}
    (hsf : ∀ s, a s ≤ 1) (h : a ≤ n • b) : a ≤ b := by
  intro s
  have hh : a s ≤ n * b s := by simpa [Finsupp.smul_apply, nsmul_eq_mul] using h s
  have hs := hsf s
  by_cases hb : b s = 0
  · simp [hb] at hh ⊢; exact hh
  · omega

/-- Pairwise disjoint squarefree leading monomials make the generated ideal
radical. This proves the ideal property, rather than testing radicality on
individual polynomials or inserting it as an interface assumption. -/
theorem span_isRadical (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    (hsf : ∀ i s, (m.degree (g i)) s ≤ 1) :
    (Ideal.span (Set.range g)).IsRadical := by
  classical
  intro f hf
  obtain ⟨n, hfn⟩ := hf
  obtain ⟨c, r, hrepr, _, hr⟩ := m.div
    (fun i => (hg i).leadingCoeff_eq_one ▸ isUnit_one) f
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range g)
  have hc : Finsupp.linearCombination _ g c ∈ I := linearCombination_mem g c
  have hfr : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r := by
    rw [hrepr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, zero_add]
  have hrn : r^n ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ← hfr, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfn
  have hr0 : r = 0 := by
    by_contra hr0
    obtain ⟨i, hi⟩ := leading_divides_of_mem m g hg hdis hrn (pow_ne_zero n hr0)
    rw [m.degree_pow] at hi
    exact hr (m.degree r) (m.degree_mem_support hr0) i
      (squarefree_exponent_le (hsf i) hi)
  simpa [hrepr, hr0] using hc

/-- Disjointness prevents a new leading monomial from supplying a missing
factor of an earlier leading monomial. -/
theorem disjoint_le_add {a b c : σ →₀ ℕ}
    (hdis : DisjointExponents a c) (h : a ≤ b+c) : a ≤ b := by
  intro s
  have hh : a s ≤ b s+c s := h s
  rcases hdis s with ha | hc
  · simp [ha]
  · simpa [hc] using hh

/-- Multiplication by an additional divisor with disjoint leading monomial
is injective modulo the earlier ideal. This is the regular-sequence step. -/
theorem mul_mem_iff (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    (p : MvPolynomial σ K) (hp : m.Monic p)
    (hgp : ∀ i, DisjointExponents (m.degree (g i)) (m.degree p))
    (f : MvPolynomial σ K) :
    f*p ∈ Ideal.span (Set.range g) ↔ f ∈ Ideal.span (Set.range g) := by
  classical
  constructor
  · intro hfp
    obtain ⟨c, r, hrepr, _, hr⟩ := m.div
      (fun i => (hg i).leadingCoeff_eq_one ▸ isUnit_one) f
    let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range g)
    have hc : Finsupp.linearCombination _ g c ∈ I := linearCombination_mem g c
    have hrp : r*p ∈ I := by
      have hs : r*p = f*p-Finsupp.linearCombination _ g c*p := by rw [hrepr]; ring
      rw [hs]
      exact I.sub_mem hfp (I.mul_mem_right p hc)
    have hr0 : r=0 := by
      by_contra hr0
      obtain ⟨i, hi⟩ := leading_divides_of_mem m g hg hdis hrp (mul_ne_zero hr0 hp.ne_zero)
      rw [m.degree_mul hr0 hp.ne_zero] at hi
      exact hr (m.degree r) (m.degree_mem_support hr0) i (disjoint_le_add (hgp i) hi)
    simpa [hrepr, hr0] using hc
  · intro hf; exact Ideal.mul_mem_right _ _ hf

theorem span_ne_top (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    (hnc : ∀ i, m.degree (g i) ≠ 0) :
    Ideal.span (Set.range g) ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range g) := by rw [htop]; trivial
  obtain ⟨i, hi⟩ := leading_divides_of_mem m g hg hdis h1 one_ne_zero
  have hz : m.degree (g i) = 0 := by simpa using hi
  exact hnc i hz

/-- There are no nontrivial idempotents in the quotient by a proper ideal
with disjoint squarefree leading monomials. This is the algebraic
connectedness statement needed after normality has been established. -/
theorem idempotent_mem_or_sub_one_mem (m : MonomialOrder σ)
    (g : ι → MvPolynomial σ K) (hg : ∀ i, m.Monic (g i))
    (hdis : ∀ i j, i ≠ j → DisjointExponents (m.degree (g i)) (m.degree (g j)))
    (hsf : ∀ i s, (m.degree (g i)) s ≤ 1)
    (hnc : ∀ i, m.degree (g i) ≠ 0)
    (f : MvPolynomial σ K) (hf : f^2-f ∈ Ideal.span (Set.range g)) :
    f ∈ Ideal.span (Set.range g) ∨ f-1 ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨c, r, hrepr, _, hr⟩ := m.div
    (fun i => (hg i).leadingCoeff_eq_one ▸ isUnit_one) f
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range g)
  have hc : Finsupp.linearCombination _ g c ∈ I := linearCombination_mem g c
  have hfr : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r := by
    rw [hrepr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, zero_add]
  have hrp : r^2-r ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_pow, ← hfr, ← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hd0 : m.degree r = 0 := by
    by_contra hd0
    have hr0 : r ≠ 0 := by intro h; apply hd0; simp [h]
    have hpos : (0:m.syn) < m.toSyn (m.degree r) := by
      apply lt_of_le_of_ne bot_le
      intro he
      apply hd0
      exact m.toSyn.injective (by simpa using he.symm)
    have hlt : m.degree r ≺[m] m.degree (r^2) := by
      rw [m.degree_pow, two_nsmul, map_add]
      simpa using add_lt_add_left hpos (m.toSyn (m.degree r))
    have hpoly0 : r^2-r ≠ 0 := by
      intro hz
      have hz' : r*(r-1)=0 := by linear_combination hz
      rcases mul_eq_zero.mp hz' with hz' | hz'
      · exact hr0 hz'
      · have hr1 : r=1 := sub_eq_zero.mp hz'
        apply hd0; simp [hr1]
    obtain ⟨i, hi⟩ := leading_divides_of_mem m g hg hdis hrp hpoly0
    rw [m.degree_sub_of_lt hlt, m.degree_pow] at hi
    exact hr (m.degree r) (m.degree_mem_support hr0) i
      (squarefree_exponent_le (hsf i) hi)
  let a : K := m.leadingCoeff r
  have hrC : r = C a := m.eq_C_of_degree_eq_zero hd0
  have ha : a^2-a = 0 := by
    by_contra ha
    have hC : C (a^2-a) ∈ I := by simpa [hrC] using hrp
    have hC0 : (C (a^2-a) : MvPolynomial σ K) ≠ 0 := by
      intro h
      apply ha
      apply MvPolynomial.C_injective
      simpa only [map_zero] using h
    obtain ⟨i, hi⟩ := leading_divides_of_mem m g hg hdis hC hC0
    exact hnc i (by simpa only [m.degree_C, le_zero_iff] using hi)
  have ha' : a*(a-1)=0 := by linear_combination ha
  rcases mul_eq_zero.mp ha' with ha0 | ha1
  · left
    simpa [hrepr, hrC, ha0] using hc
  · right
    have ha1' : a=1 := sub_eq_zero.mp ha1
    simpa [hrepr, hrC, ha1'] using hc

end
end YMEYM.CoprimeLeading
