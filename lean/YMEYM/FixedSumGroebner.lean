import Mathlib.Tactic
import Mathlib.Data.Sum.Order
import YMEYM.CoprimeLeading
import YMEYM.WeightedOrder

/-!
Actual fixed-sum mass-shell polynomials in two Witt planes and an arbitrary
finite transverse space. The generators and the monomial weights are explicit.
-/

namespace YMEYM.FixedSumGroebner
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped BigOperators MonomialOrder
open YMEYM.WeightedOrder YMEYM.CoprimeLeading

abbrev Coord (δ : Type*) := Fin 4 ⊕ δ
abbrev Var (ι δ : Type*) := ι × Coord δ

variable {K ι δ : Type*} [Field K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

local instance coordLinearOrder : LinearOrder (Coord δ) :=
  LinearOrder.lift' (toLex : Coord δ → Lex (Coord δ)) toLex.injective
local instance varLinearOrder : LinearOrder (Var ι δ) :=
  LinearOrder.lift' (toLex : Var ι δ → Lex (Var ι δ)) toLex.injective

def u (i : ι) : MvPolynomial (Var ι δ) K := X (i,Sum.inl 0)
def v (i : ι) : MvPolynomial (Var ι δ) K := X (i,Sum.inl 1)
def r (i : ι) : MvPolynomial (Var ι δ) K := X (i,Sum.inl 2)
def s (i : ι) : MvPolynomial (Var ι δ) K := X (i,Sum.inl 3)
def z (i : ι) (a : δ) : MvPolynomial (Var ι δ) K := X (i,Sum.inr a)

def weight (i₀ i₁ : ι) (x : Var ι δ) : ℕ :=
  match x.2 with
  | Sum.inl a => if a=0 ∨ a=1 then 4 else
      if a=2 then (if x.1=i₀ then 6 else if x.1=i₁ then 1 else 3)
      else (if x.1=i₁ then 6 else if x.1=i₀ then 1 else 3)
  | Sum.inr _ => 3

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem weight_ne_zero (i₀ i₁ : ι) (x : Var ι δ) : weight i₀ i₁ x ≠ 0 := by
  rcases x with ⟨i, a | a⟩
  · fin_cases a <;> simp [weight] <;> split_ifs <;> decide
  · simp [weight]

def order (i₀ i₁ : ι) : MonomialOrder (Var ι δ) :=
  weightedDegLex (weight i₀ i₁) (weight_ne_zero i₀ i₁)

def shell (i : ι) : MvPolynomial (Var ι δ) K :=
  u i*v i+r i*s i+C (1/2:K)*(∑ a:δ, z i a*z i a)

def hardExponent (i : ι) : Var ι δ →₀ ℕ :=
  Finsupp.single (i,Sum.inl 0) 1+Finsupp.single (i,Sum.inl 1) 1

def crossExponent (i₀ i₁ : ι) : Var ι δ →₀ ℕ :=
  Finsupp.single (i₀,Sum.inl 2) 1+Finsupp.single (i₁,Sum.inl 3) 1

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem weight_hard (i₀ i₁ i : ι) :
    Finsupp.weight (weight i₀ i₁) (hardExponent (δ:=δ) i) = 8 := by
  simp [hardExponent, map_add, Finsupp.weight_single, weight]

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem weight_cross (i₀ i₁ : ι) :
    Finsupp.weight (weight i₀ i₁) (crossExponent (δ:=δ) i₀ i₁) = 12 := by
  simp [crossExponent, map_add, Finsupp.weight_single, weight]

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem rs_weight_le (i₀ i₁ i : ι) (hne : i₀ ≠ i₁) :
    weight i₀ i₁ ((i,Sum.inl (2:Fin 4)) : Var ι δ)+
      weight i₀ i₁ ((i,Sum.inl (3:Fin 4)) : Var ι δ) ≤ 7 := by
  by_cases h0 : i=i₀
  · subst i; simp [weight, hne]
  by_cases h1 : i=i₁
  · subst i; simp [weight, hne.symm]
  · simp [weight, h0, h1]

theorem shell_monic_degree (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (i : ι) :
    (order (δ:=δ) i₀ i₁).Monic (shell (K:=K) i) ∧
    (order (δ:=δ) i₀ i₁).degree (shell (K:=K) i) = hardExponent i := by
  classical
  have hrs : Bound (weight i₀ i₁) 7 (r i*s i : MvPolynomial (Var ι δ) K) := by
    exact ((bound_X _ (i,Sum.inl 2)).mul (bound_X _ (i,Sum.inl 3))).mono
      (rs_weight_le i₀ i₁ i hne)
  have hz : Bound (weight i₀ i₁) 7 (∑ a:δ, z (K:=K) i a*z i a) := by
    apply bound_sum
    intro a _
    exact ((bound_X _ (i,Sum.inr a)).mul (bound_X _ (i,Sum.inr a))).mono
      (by norm_num [weight])
  have htail := monic_add_tail (weight i₀ i₁) (weight_ne_zero i₀ i₁)
    (hrs.add (show Bound (weight i₀ i₁) 7 (C (1/2:K)*(∑ a:δ,z i a*z i a)) from
      by simpa using (bound_C _ (1/2:K)).mul hz))
    (show 7 < Finsupp.weight (weight i₀ i₁) (hardExponent i) by
      rw [weight_hard]; decide)
  have hm : (monomial (hardExponent i) (1:K)) = u (δ:=δ) i*v i := by
    simp [hardExponent, u, v, X, monomial_mul]
  simpa only [hm, shell, order, add_assoc] using htail

def crossPairs : Finset (ι × ι) := Finset.univ.offDiag

def quadratic {R : Type*} [CommRing R] (c : R) (k : Coord δ → R) : R :=
  k (Sum.inl 0)*k (Sum.inl 1)+k (Sum.inl 2)*k (Sum.inl 3)+c*(∑ a:δ,k (Sum.inr a)^2)

def q (k : Coord δ → K) : K := quadratic (1/2:K) k

def linearTerm (k : Coord δ → K) (i : ι) : MvPolynomial (Var ι δ) K :=
  C (k (Sum.inl 0))*v i+C (k (Sum.inl 1))*u i+
  C (k (Sum.inl 2))*s i+C (k (Sum.inl 3))*r i+
  ∑ a:δ, C (k (Sum.inr a))*z i a

def crossTail (i₀ i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  C (q k) - ∑ i:ι, linearTerm k i +
    ∑ t ∈ (crossPairs : Finset (ι×ι)), u t.1*v t.2 +
    ∑ t ∈ (crossPairs : Finset (ι×ι)).erase (i₀,i₁), r t.1*s t.2 +
    C (1/2:K)*(∑ t ∈ (crossPairs : Finset (ι×ι)), ∑ a:δ, z t.1 a*z t.2 a)

def cross (i₀ i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  r i₀*s i₁+crossTail i₀ i₁ k

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem weight_le_six (i₀ i₁ : ι) (x : Var ι δ) : weight i₀ i₁ x ≤ 6 := by
  rcases x with ⟨i,a|a⟩
  · fin_cases a <;> simp [weight] <;> split_ifs <;> decide
  · simp [weight]

omit [Fintype ι] [LinearOrder δ] in
theorem linearTerm_bound (i₀ i₁ : ι) (k : Coord δ → K) (i : ι) :
    Bound (weight i₀ i₁) 6 (linearTerm (ι:=ι) k i) := by
  have hcx : ∀ c:K, ∀ x:Var ι δ,
      Bound (weight i₀ i₁) 6 (C c*X x) := by
    intro c x
    exact ((bound_C _ c).mul (bound_X _ x)).mono (by simpa using weight_le_six i₀ i₁ x)
  unfold linearTerm
  exact ((((hcx _ _).add (hcx _ _)).add (hcx _ _)).add (hcx _ _)).add
    (bound_sum _ (fun a _ => hcx _ _))

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem cross_rs_weight_le (i₀ i₁ i j : ι)
    (hp : (i,j) ≠ (i₀,i₁)) :
    weight i₀ i₁ ((i,Sum.inl (2:Fin 4)) : Var ι δ)+
      weight i₀ i₁ ((j,Sum.inl (3:Fin 4)) : Var ι δ) ≤ 9 := by
  by_cases hi : i=i₀
  · subst i
    have hj : j ≠ i₁ := by intro hj; apply hp; simp [hj]
    simp [weight, hj]
    split_ifs <;> decide
  · simp [weight, hi]
    split_ifs <;> decide

omit [LinearOrder δ] in
theorem crossTail_bound (i₀ i₁ : ι) (k : Coord δ → K) :
    Bound (weight i₀ i₁) 9 (crossTail (ι:=ι) i₀ i₁ k) := by
  classical
  have hc : Bound (weight (δ:=δ) i₀ i₁) 9 (C (q k)) := (bound_C _ _).mono (by decide)
  have hl : Bound (weight i₀ i₁) 9 (∑ i:ι,linearTerm k i) :=
    bound_sum _ (fun i _ => (linearTerm_bound i₀ i₁ k i).mono (by decide))
  have huv : Bound (weight i₀ i₁) 9
      (∑ t ∈ (crossPairs : Finset (ι×ι)), u (K:=K) (δ:=δ) t.1*v t.2) := by
    apply bound_sum
    intro t _
    exact ((bound_X _ (t.1,Sum.inl 0)).mul (bound_X _ (t.2,Sum.inl 1))).mono
      (by norm_num [weight])
  have hrs : Bound (weight i₀ i₁) 9
      (∑ t ∈ (crossPairs : Finset (ι×ι)).erase (i₀,i₁), r (K:=K) (δ:=δ) t.1*s t.2) := by
    apply bound_sum
    intro t ht
    exact ((bound_X _ (t.1,Sum.inl 2)).mul (bound_X _ (t.2,Sum.inl 3))).mono
      (cross_rs_weight_le i₀ i₁ t.1 t.2 (Finset.mem_erase.mp ht).1)
  have hz : Bound (weight i₀ i₁) 9
      (∑ t ∈ (crossPairs : Finset (ι×ι)), ∑ a:δ, z (K:=K) t.1 a*z t.2 a) := by
    apply bound_sum
    intro t _
    apply bound_sum
    intro a _
    exact ((bound_X _ (t.1,Sum.inr a)).mul (bound_X _ (t.2,Sum.inr a))).mono
      (by norm_num [weight])
  exact (((hc.sub hl).add huv).add hrs).add
    (show Bound (weight i₀ i₁) 9
      (C (1/2:K)*(∑ t ∈ (crossPairs : Finset (ι×ι)), ∑ a:δ,z t.1 a*z t.2 a)) from
        by simpa using (bound_C _ (1/2:K)).mul hz)

theorem cross_monic_degree (i₀ i₁ : ι) (k : Coord δ → K) :
    (order (δ:=δ) i₀ i₁).Monic (cross (ι:=ι) i₀ i₁ k) ∧
    (order (δ:=δ) i₀ i₁).degree (cross (ι:=ι) i₀ i₁ k) = crossExponent i₀ i₁ := by
  classical
  have ht := monic_add_tail (weight i₀ i₁) (weight_ne_zero i₀ i₁)
    (crossTail_bound i₀ i₁ k)
    (show 9 < Finsupp.weight (weight i₀ i₁) (crossExponent i₀ i₁) by
      rw [weight_cross i₀ i₁]; decide)
  have hm : monomial (crossExponent i₀ i₁) (1:K) = r (δ:=δ) i₀*s i₁ := by
    simp [crossExponent, r, s, X, monomial_mul]
  simpa only [hm, cross, order] using ht

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem hard_disjoint {i j : ι} (hij : i ≠ j) :
    DisjointExponents (hardExponent (δ:=δ) i) (hardExponent j) := by
  classical
  intro ⟨k,a⟩
  by_cases hik : i=k
  · subst k
    right
    simp [hardExponent, hij.symm]
  · left
    simp [hardExponent, hik]

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem hard_cross_disjoint (i i₀ i₁ : ι) :
    DisjointExponents (hardExponent (δ:=δ) i) (crossExponent i₀ i₁) := by
  classical
  rintro ⟨j,a|a⟩
  · fin_cases a <;> simp [hardExponent, crossExponent, Finsupp.single_apply]
  · simp [hardExponent, crossExponent]

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem hard_squarefree (i : ι) (x : Var ι δ) : hardExponent i x ≤ 1 := by
  classical
  rcases x with ⟨j,a|a⟩
  · fin_cases a <;> simp [hardExponent, Finsupp.single_apply] <;> split_ifs <;> decide
  · simp [hardExponent]

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem cross_squarefree (i₀ i₁ : ι) (x : Var ι δ) : crossExponent i₀ i₁ x ≤ 1 := by
  classical
  rcases x with ⟨j,a|a⟩
  · fin_cases a <;> simp [crossExponent, Finsupp.single_apply] <;> split_ifs <;> decide
  · simp [crossExponent]

omit [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem hard_ne_zero (i : ι) : hardExponent (δ:=δ) i ≠ 0 := by
  intro h
  have hh := congrArg (fun d : Var ι δ →₀ ℕ => d (i,Sum.inl 0)) h
  simp [hardExponent] at hh

omit [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem cross_ne_zero (i₀ i₁ : ι) : crossExponent (δ:=δ) i₀ i₁ ≠ 0 := by
  intro h
  have hh := congrArg (fun d : Var ι δ →₀ ℕ => d (i₀,Sum.inl 2)) h
  simp [crossExponent] at hh

def generator (i₀ i₁ : ι) (k : Coord δ → K) : Option ι → MvPolynomial (Var ι δ) K
  | none => cross i₀ i₁ k
  | some i => shell i

def exponent (i₀ i₁ : ι) : Option ι → Var ι δ →₀ ℕ
  | none => crossExponent i₀ i₁
  | some i => hardExponent i

def ideal (i₀ i₁ : ι) (k : Coord δ → K) : Ideal (MvPolynomial (Var ι δ) K) :=
  Ideal.span (Set.range (generator i₀ i₁ k))

theorem generator_monic (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (j : Option ι) :
    (order i₀ i₁).Monic (generator i₀ i₁ k j) := by
  cases j with
  | none => exact (cross_monic_degree i₀ i₁ k).1
  | some i => exact (shell_monic_degree i₀ i₁ hne i).1

theorem generator_degree (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (j : Option ι) :
    (order i₀ i₁).degree (generator i₀ i₁ k j) = exponent i₀ i₁ j := by
  cases j with
  | none => exact (cross_monic_degree i₀ i₁ k).2
  | some i => exact (shell_monic_degree i₀ i₁ hne i).2

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem exponent_disjoint (i₀ i₁ : ι) (a b : Option ι) (hne : a ≠ b) :
    DisjointExponents (exponent (δ:=δ) i₀ i₁ a) (exponent i₀ i₁ b) := by
  cases a with
  | none =>
    cases b with
    | none => exact (hne rfl).elim
    | some j => exact fun x => (hard_cross_disjoint j i₀ i₁ x).symm
  | some i =>
    cases b with
    | none => exact hard_cross_disjoint i i₀ i₁
    | some j => exact hard_disjoint (fun h => hne (congrArg some h))

omit [Fintype ι] [Fintype δ] [LinearOrder δ] in
theorem exponent_squarefree (i₀ i₁ : ι) (j : Option ι) (x : Var ι δ) :
    exponent i₀ i₁ j x ≤ 1 := by
  cases j with
  | none => exact cross_squarefree i₀ i₁ x
  | some i => exact hard_squarefree i x

omit [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem exponent_ne_zero (i₀ i₁ : ι) (j : Option ι) : exponent (δ:=δ) i₀ i₁ j ≠ 0 := by
  cases j with
  | none => exact cross_ne_zero i₀ i₁
  | some i => exact hard_ne_zero i

theorem leading_divisor (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K)
    {f : MvPolynomial (Var ι δ) K} (hf : f ∈ ideal i₀ i₁ k) (hf0 : f ≠ 0) :
    ∃ j : Option ι, exponent i₀ i₁ j ≤ (order i₀ i₁).degree f := by
  have hg := generator_monic i₀ i₁ hne k
  have hd : ∀ a b, a ≠ b → DisjointExponents
      ((order i₀ i₁).degree (generator i₀ i₁ k a))
      ((order i₀ i₁).degree (generator i₀ i₁ k b)) := by
    intro a b hab
    simpa only [generator_degree i₀ i₁ hne k] using exponent_disjoint i₀ i₁ a b hab
  obtain ⟨j,hj⟩ := leading_divides_of_mem (order i₀ i₁) _ hg hd hf hf0
  exact ⟨j, by simpa only [generator_degree i₀ i₁ hne k] using hj⟩

/-- The explicitly constructed fixed-sum ideal is radical for every number
of independent momenta at least two and any finite transverse dimension. -/
theorem ideal_isRadical (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    (ideal i₀ i₁ k).IsRadical := by
  apply span_isRadical (order i₀ i₁) _ (generator_monic i₀ i₁ hne k)
  · intro a b hab
    simpa only [generator_degree i₀ i₁ hne k] using exponent_disjoint i₀ i₁ a b hab
  · intro j x
    simpa only [generator_degree i₀ i₁ hne k] using exponent_squarefree i₀ i₁ j x

theorem ideal_ne_top (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    ideal i₀ i₁ k ≠ ⊤ := by
  apply span_ne_top (order i₀ i₁) _ (generator_monic i₀ i₁ hne k)
  · intro a b hab
    simpa only [generator_degree i₀ i₁ hne k] using exponent_disjoint i₀ i₁ a b hab
  · intro j
    simpa only [generator_degree i₀ i₁ hne k] using exponent_ne_zero (δ:=δ) i₀ i₁ j

theorem no_nontrivial_idempotents (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K)
    (f : MvPolynomial (Var ι δ) K) (hf : f^2-f ∈ ideal i₀ i₁ k) :
    f ∈ ideal i₀ i₁ k ∨ f-1 ∈ ideal i₀ i₁ k := by
  apply idempotent_mem_or_sub_one_mem (order i₀ i₁) _ (generator_monic i₀ i₁ hne k)
      _ _ _ f hf
  · intro a b hab
    simpa only [generator_degree i₀ i₁ hne k] using exponent_disjoint i₀ i₁ a b hab
  · intro j x
    simpa only [generator_degree i₀ i₁ hne k] using exponent_squarefree i₀ i₁ j x
  · intro j
    simpa only [generator_degree i₀ i₁ hne k] using exponent_ne_zero (δ:=δ) i₀ i₁ j

/-- Every new generator is a nonzero divisor modulo any subset of the other
generators. In particular every ordering has the regular-sequence property. -/
theorem multiply_mod_subset (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K)
    (S : Finset (Option ι)) (j : Option ι) (hj : j ∉ S)
    (f : MvPolynomial (Var ι δ) K) :
    f*generator i₀ i₁ k j ∈ Ideal.span (Set.range (fun a:S => generator i₀ i₁ k a)) ↔
      f ∈ Ideal.span (Set.range (fun a:S => generator i₀ i₁ k a)) := by
  apply mul_mem_iff (order i₀ i₁) (fun a:S => generator i₀ i₁ k a)
    (fun a:S => generator_monic i₀ i₁ hne k a)
    _ _ (generator_monic i₀ i₁ hne k j) _
  · intro a b hab
    simpa only [generator_degree i₀ i₁ hne k] using
      exponent_disjoint (δ:=δ) i₀ i₁ a b (fun h => hab (Subtype.ext h))
  · intro a
    simpa only [generator_degree i₀ i₁ hne k] using
      exponent_disjoint (δ:=δ) i₀ i₁ a j (fun h => hj (h ▸ a.property))

/-- The final mass shell, before replacing it by its difference from the
hard mass shells. This is the fixed-total-momentum definition. -/
def finalShell (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  quadratic (C (1/2:K)) (fun a => C (k a)-∑ i:ι, X (i,a))

def fullCross (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  C (q k) - ∑ i:ι, linearTerm k i +
    ∑ t ∈ (crossPairs : Finset (ι×ι)), u t.1*v t.2 +
    ∑ t ∈ (crossPairs : Finset (ι×ι)), r t.1*s t.2 +
    C (1/2:K)*(∑ t ∈ (crossPairs : Finset (ι×ι)), ∑ a:δ, z t.1 a*z t.2 a)

omit [LinearOrder δ] in
theorem cross_eq_fullCross (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    cross i₀ i₁ k = fullCross (ι:=ι) k := by
  classical
  have hp : (i₀,i₁) ∈ (crossPairs : Finset (ι×ι)) := by simp [crossPairs, hne]
  have hs := Finset.sum_erase_add (crossPairs : Finset (ι×ι))
    (fun t => r (K:=K) (δ:=δ) t.1*s t.2) hp
  unfold cross crossTail fullCross
  linear_combination hs

omit [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem product_sum_split {R : Type*} [CommRing R] (a b : ι → R) :
    (∑ i,a i)*(∑ j,b j) = (∑ i,a i*b i)+
      ∑ t ∈ (Finset.univ : Finset ι).offDiag, a t.1*b t.2 := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]

omit [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem bilinear_sum_expansion {R : Type*} [CommRing R] (x y : R) (a b : ι → R) :
    (x-∑ i,a i)*(y-∑ j,b j) = x*y-(∑ i,(x*b i+y*a i))+
      (∑ i,a i*b i)+(∑ t ∈ (Finset.univ : Finset ι).offDiag,a t.1*b t.2) := by
  classical
  have h := product_sum_split a b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination h

omit [LinearOrder ι] [LinearOrder δ] in
theorem finalShell_expansion [CharZero K] (k : Coord δ → K) :
    finalShell (ι:=ι) k = (∑ i:ι, shell i)+fullCross k := by
  classical
  simp only [finalShell, quadratic, fullCross, q, linearTerm, shell, u, v, r, s, z, crossPairs,
    map_add, map_mul, map_sum, map_pow]
  simp_rw [pow_two, bilinear_sum_expansion, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 (F : δ → ι → MvPolynomial (Var ι δ) K) :
      (∑ a:δ,∑ i:ι,F a i) = ∑ i:ι,∑ a:δ,F a i := Finset.sum_comm
  have hs2 (F : δ → (ι×ι) → MvPolynomial (Var ι δ) K) :
      (∑ a:δ,∑ t ∈ (Finset.univ : Finset ι).offDiag,F a t) =
        ∑ t ∈ (Finset.univ : Finset ι).offDiag,∑ a:δ,F a t := Finset.sum_comm
  simp_rw [hs1, hs2]
  have hhalf : (2 : MvPolynomial (Var ι δ) K)*C (1/2:K)=1 := by
    have h := congrArg (C : K →+* MvPolynomial (Var ι δ) K)
      (show (2:K)*(1/2)=1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using h
  have hscale (a b : MvPolynomial (Var ι δ) K) : C (1/2:K)*a*b*2=a*b := by
    linear_combination a*b*hhalf
  ring_nf
  simp only [Finset.sum_mul, Finset.mul_sum, hs1]
  ring_nf
  simp only [hscale]; ring

def shellGenerator (k : Coord δ → K) : Option ι → MvPolynomial (Var ι δ) K
  | none => finalShell k
  | some i => shell i

def shellIdeal (k : Coord δ → K) : Ideal (MvPolynomial (Var ι δ) K) :=
  Ideal.span (Set.range (shellGenerator k))

omit [LinearOrder δ] in
/-- The displayed Groebner generators generate exactly the original fixed-sum
mass-shell ideal. This identification is proved, not supplied as a premise. -/
theorem ideal_eq_shellIdeal [CharZero K] (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    ideal i₀ i₁ k = shellIdeal k := by
  have he : finalShell (ι:=ι) k = (∑ i:ι,shell i)+cross i₀ i₁ k := by
    rw [finalShell_expansion, cross_eq_fullCross i₀ i₁ hne k]
  have hh : ∀ i:ι, shell i ∈ ideal i₀ i₁ k := by
    intro i; exact Ideal.subset_span ⟨some i, rfl⟩
  have hh' : ∀ i:ι, shell i ∈ shellIdeal (ι:=ι) k := by
    intro i; exact Ideal.subset_span ⟨some i, rfl⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | some i => exact hh' i
    | none =>
      have hfin : finalShell (ι:=ι) k ∈ shellIdeal k := Ideal.subset_span ⟨none,rfl⟩
      have hsum : (∑ i:ι,shell i) ∈ shellIdeal (ι:=ι) k :=
        Ideal.sum_mem _ (fun i _ => hh' i)
      have hc : cross i₀ i₁ k = finalShell k-(∑ i:ι,shell i) := by rw [he]; ring
      change cross i₀ i₁ k ∈ _
      rw [hc]
      exact Ideal.sub_mem _ hfin hsum
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | some i => exact hh i
    | none =>
      have hc : cross i₀ i₁ k ∈ ideal i₀ i₁ k := Ideal.subset_span ⟨none,rfl⟩
      have hsum : (∑ i:ι,shell i) ∈ ideal i₀ i₁ k := Ideal.sum_mem _ (fun i _ => hh i)
      change finalShell k ∈ _
      rw [he]
      exact Ideal.add_mem _ hsum hc

theorem shellIdeal_isRadical [CharZero K] (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    (shellIdeal (ι:=ι) k).IsRadical := by
  rw [← ideal_eq_shellIdeal i₀ i₁ hne k]
  exact ideal_isRadical i₀ i₁ hne k

end
end YMEYM.FixedSumGroebner
