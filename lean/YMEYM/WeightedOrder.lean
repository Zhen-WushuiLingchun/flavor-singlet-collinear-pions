import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic

namespace YMEYM.WeightedOrder
set_option autoImplicit false
noncomputable section
open scoped MonomialOrder

variable {σ τ : Type*}

/-- Pull a monomial order back along an injective monotone additive map.
The range inherits both its order and its well-foundedness from the target. -/
def pullback (m : MonomialOrder τ) (φ : (σ →₀ ℕ) →+ (τ →₀ ℕ))
    (hφ : Function.Injective φ) (hmono : Monotone φ) : MonomialOrder σ where
  syn := AddMonoidHom.mrange (m.toSyn.toAddMonoidHom.comp φ)
  toSyn := {
    Equiv.ofBijective (m.toSyn.toAddMonoidHom.comp φ).mrangeRestrict
      ⟨fun a b h => hφ (m.toSyn.injective (congrArg Subtype.val h)),
        AddMonoidHom.mrangeRestrict_surjective _⟩ with
    map_add' := fun a b => Subtype.ext (by
      change m.toSyn (φ (a+b)) = m.toSyn (φ a)+m.toSyn (φ b)
      simp) }
  toSyn_monotone := fun a b h => m.toSyn_monotone (hmono h)

theorem pullback_lt_iff (m : MonomialOrder τ) (φ : (σ →₀ ℕ) →+ (τ →₀ ℕ))
    (hφ : Function.Injective φ) (hmono : Monotone φ) (a b : σ →₀ ℕ) :
    a ≺[pullback m φ hφ hmono] b ↔ φ a ≺[m] φ b := Iff.rfl

variable [Fintype σ]

def scale (w : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm (fun s => w s*d s)
  map_zero' := by ext s; simp
  map_add' a b := by ext s; simp [mul_add]

@[simp] theorem scale_apply (w : σ → ℕ) (d : σ →₀ ℕ) (s : σ) :
    scale w d s = w s*d s := by simp [scale]

theorem scale_injective (w : σ → ℕ) (hw : ∀ s, w s ≠ 0) :
    Function.Injective (scale w) := by
  intro a b h
  ext s
  have hh := congrArg (fun d : σ →₀ ℕ => d s) h
  simpa [mul_right_inj' (hw s)] using hh

theorem scale_monotone (w : σ → ℕ) : Monotone (scale w) := by
  intro a b h s
  simpa using Nat.mul_le_mul_left (w s) (h s)

variable [LinearOrder σ]

/-- Weighted degree followed by lexicographic tie-breaking, obtained by
scaling exponents and pulling back the ordinary graded lexicographic order. -/
def weightedDegLex (w : σ → ℕ) (hw : ∀ s, w s ≠ 0) : MonomialOrder σ :=
  pullback MonomialOrder.degLex (scale w) (scale_injective w hw) (scale_monotone w)

omit [LinearOrder σ] in
theorem scale_degree (w : σ → ℕ) (d : σ →₀ ℕ) :
    (scale w d).degree = Finsupp.weight w d := by
  simp [Finsupp.degree_eq_sum, Finsupp.weight_eq_sum, mul_comm]

theorem lt_of_weight_lt (w : σ → ℕ) (hw : ∀ s, w s ≠ 0)
    {a b : σ →₀ ℕ} (h : Finsupp.weight w a < Finsupp.weight w b) :
    a ≺[weightedDegLex w hw] b := by
  rw [weightedDegLex, pullback_lt_iff, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  exact Or.inl (by simpa only [ofDegLex_toDegLex, scale_degree] using h)

variable {K : Type*} [Field K]
open MvPolynomial
section Bounds
omit [Fintype σ] [LinearOrder σ]

/-- An upper bound on every monomial weight, including the zero polynomial. -/
def Bound (w : σ → ℕ) (b : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ e ∈ p.support, Finsupp.weight w e ≤ b

theorem Bound.mono {w : σ → ℕ} {a b : ℕ} {p : MvPolynomial σ K}
    (hp : Bound w a p) (hab : a ≤ b) : Bound w b p :=
  fun e he => (hp e he).trans hab

theorem bound_zero (w : σ → ℕ) (b : ℕ) : Bound w b (0 : MvPolynomial σ K) := by
  simp [Bound]

theorem bound_C (w : σ → ℕ) (c : K) : Bound w 0 (C c) := by
  classical
  intro e he
  have : e=0 := Finset.mem_singleton.mp (support_monomial_subset he)
  simp [this]

theorem bound_X (w : σ → ℕ) (s : σ) : Bound w (w s) (X s : MvPolynomial σ K) := by
  classical
  intro e he
  have : e=Finsupp.single s 1 := by simpa only [support_X, Finset.mem_singleton] using he
  simp [this, Finsupp.weight_single]

theorem Bound.add {w : σ → ℕ} {b : ℕ} {p q : MvPolynomial σ K}
    (hp : Bound w b p) (hq : Bound w b q) : Bound w b (p+q) := by
  classical
  intro e he
  rcases Finset.mem_union.mp (support_add he) with h | h
  · exact hp e h
  · exact hq e h

theorem Bound.neg {w : σ → ℕ} {b : ℕ} {p : MvPolynomial σ K}
    (hp : Bound w b p) : Bound w b (-p) := by
  intro e he
  exact hp e (by simpa using he)

theorem Bound.sub {w : σ → ℕ} {b : ℕ} {p q : MvPolynomial σ K}
    (hp : Bound w b p) (hq : Bound w b q) : Bound w b (p-q) := by
  simpa [sub_eq_add_neg] using hp.add hq.neg

theorem Bound.mul {w : σ → ℕ} {a b : ℕ} {p q : MvPolynomial σ K}
    (hp : Bound w a p) (hq : Bound w b q) : Bound w (a+b) (p*q) := by
  classical
  intro e he
  obtain ⟨d, hd, d', hd', heq⟩ := Finset.mem_add.mp (support_mul p q he)
  rw [← heq, map_add]
  exact Nat.add_le_add (hp d hd) (hq d' hd')

theorem bound_sum {κ : Type*} (s : Finset κ) {w : σ → ℕ} {b : ℕ}
    {p : κ → MvPolynomial σ K} (hp : ∀ k ∈ s, Bound w b (p k)) :
    Bound w b (∑ k∈s, p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_zero w b
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hp k (Finset.mem_insert_self k s)).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

end Bounds
theorem degree_lt_of_bound (w : σ → ℕ) (hw : ∀ s, w s ≠ 0)
    {b : ℕ} {p : MvPolynomial σ K} {e : σ →₀ ℕ}
    (hp : Bound w b p) (he : b < Finsupp.weight w e) :
    (weightedDegLex w hw).degree p ≺[weightedDegLex w hw] e := by
  apply ((weightedDegLex w hw).degree_lt_iff
    (lt_of_weight_lt w hw (by simpa using (Nat.zero_le b).trans_lt he))).mpr
  intro d hd
  exact lt_of_weight_lt w hw ((hp d hd).trans_lt he)

/-- A displayed monomial of coefficient one is the true leading monomial
when the remaining polynomial has a strictly smaller weight bound. -/
theorem monic_add_tail (w : σ → ℕ) (hw : ∀ s, w s ≠ 0)
    {b : ℕ} {p : MvPolynomial σ K} {e : σ →₀ ℕ}
    (hp : Bound w b p) (he : b < Finsupp.weight w e) :
    (weightedDegLex w hw).Monic (monomial e 1+p) ∧
    (weightedDegLex w hw).degree (monomial e 1+p) = e := by
  classical
  let m := weightedDegLex w hw
  have hl : m.degree p ≺[m] m.degree (monomial e (1:K)) := by
    simpa [m.degree_monomial] using degree_lt_of_bound w hw hp he
  refine ⟨m.monic_monomial_one.add_of_lt hl, ?_⟩
  rw [m.degree_add_of_lt hl]
  simp [m.degree_monomial]

end
end YMEYM.WeightedOrder
