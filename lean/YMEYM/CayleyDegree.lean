import YMEYM.CayleyTrees
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Degree at infinity of the actual Cayley recursion

The scalar variable is the complex shift parameter. The input momenta have
component degree at most one. Every proper odd channel used below must retain
a quadratic leading term. The amputated root is exempt from this condition,
as required for an on-shell amplitude. The proof is by induction on the actual
ordered recursive current, not by assuming a bound for its tree expansion.

Paper v1.14: the NLSM input to the argument before `eq:soft-degree-count`.
`ChiralDegree`, `ChiralShift` and `ChiralSoftRegular` use this recursion for the
local source. The disk-source degree bound and finite channel-root genericity
are separate physical applications.
-/

namespace YMEYM.CayleyDegree

noncomputable section

variable {K : Type*} [Field K]

/-- A nonnegative upper bound accommodates the library convention deg(0)=0. -/
theorem add_degree_le {x y : RatFunc K} {d : ℤ} (hd : 0 ≤ d)
    (hx : x.intDegree ≤ d) (hy : y.intDegree ≤ d) :
    (x+y).intDegree ≤ d := by
  by_cases hz : x+y=0
  · simpa [hz] using hd
  by_cases hy0 : y=0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hz).trans (max_le hx hy)

theorem mul_degree_le {x y : RatFunc K} {a b : ℤ} (hab : 0 ≤ a+b)
    (hx : x.intDegree ≤ a) (hy : y.intDegree ≤ b) :
    (x*y).intDegree ≤ a+b := by
  by_cases hx0 : x=0
  · simpa [hx0] using hab
  by_cases hy0 : y=0
  · simpa [hy0] using hab
  rw [RatFunc.intDegree_mul hx0 hy0]
  omega

theorem sum_degree_le (xs : List (RatFunc K)) {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ x ∈ xs, x.intDegree ≤ d) : xs.sum.intDegree ≤ d := by
  induction xs with
  | nil => simpa using hd
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact add_degree_le hd (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem prod_degree_le_zero (xs : List (RatFunc K))
    (h : ∀ x ∈ xs, x.intDegree ≤ 0) : xs.prod.intDegree ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa using mul_degree_le (by norm_num : (0:ℤ) ≤ 0+0)
      (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem finset_sum_degree_le {α : Type*} (s : Finset α) (f : α → RatFunc K)
    {d : ℤ} (hd : 0 ≤ d) (h : ∀ i ∈ s, (f i).intDegree ≤ d) :
    (∑ i ∈ s, f i).intDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_degree_le hd (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A constant component metric extended to rational functions of the shift. -/
def metric (G : Matrix ι ι K) :
    LinearMap.BilinForm (RatFunc K) (ι → RatFunc K) :=
  Matrix.toBilin' (G.map RatFunc.C)

def LinearMomentum (v : ι → RatFunc K) : Prop := ∀ i, (v i).intDegree ≤ 1

omit [Fintype ι] [DecidableEq ι] in
theorem linear_sum (w : List (ι → RatFunc K))
    (hw : ∀ v ∈ w, LinearMomentum v) : LinearMomentum w.sum := by
  induction w with
  | nil => intro i; simp
  | cons v w ih =>
    intro i
    change ((v i)+(w.sum i)).intDegree ≤ 1
    exact add_degree_le (by norm_num) (hw v (by simp) i)
      (ih (fun x hx => hw x (by simp [hx])) i)

theorem metric_degree (G : Matrix ι ι K) (u v : ι → RatFunc K)
    (hu : LinearMomentum u) (hv : LinearMomentum v) :
    (metric G u v).intDegree ≤ 2 := by
  simp only [metric, Matrix.toBilin'_apply, Matrix.map_apply]
  apply finset_sum_degree_le _ _ (by norm_num)
  intro i _
  apply finset_sum_degree_le _ _ (by norm_num)
  intro j _
  have hp := mul_degree_le (by norm_num : (0:ℤ) ≤ 1+1) (hu i) (hv j)
  have hc : (RatFunc.C (G i j)).intDegree ≤ 0 := by simp
  have hm := mul_degree_le (by norm_num : (0:ℤ) ≤ 0+2) hc hp
  simpa [mul_assoc, mul_comm, mul_left_comm] using hm

open CayleyTrees

theorem block_sublist {α : Type*} {w : List α} {p : List (List α)}
    (hp : p ∈ oddSplits w) {b : List α} (hb : b ∈ p) : b.Sublist w := by
  rw [← flatten_of_mem_oddSplits hp]
  exact (List.infix_of_mem_flatten hb).sublist

theorem mem_alt {α : Type*} {x : α} : ∀ p : List α, x ∈ alt p → x ∈ p
  | [], h => by simp [alt] at h
  | [a], h => by simpa [alt] using h
  | a::b::p, h => by
    simp only [alt, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (mem_alt p h))

theorem vertex_degree (G : Matrix ι ι K) {w : List (ι → RatFunc K)}
    (hw : ∀ v ∈ w, LinearMomentum v) {p : List (List (ι → RatFunc K))}
    (hp : p ∈ oddSplits w) : (vertex (metric G) p).intDegree ≤ 2 := by
  have ho : LinearMomentum (oddSum p) := by
    apply linear_sum
    intro v hv
    obtain ⟨b,hb,hv⟩ := List.mem_flatten.mp hv
    exact hw v ((block_sublist hp (mem_alt p hb)).subset hv)
  have hc : (((-1 : RatFunc K)^((p.length-1)/2))).intDegree ≤ 0 := by
    have he : (-1 : RatFunc K)^((p.length-1)/2) = RatFunc.C ((-1:K)^((p.length-1)/2)) := by simp
    rw [he, RatFunc.intDegree_C]
  exact mul_degree_le (by norm_num : (0:ℤ) ≤ 0+2) hc (metric_degree G _ _ ho ho)

/-- Generic quadratic leading behavior is imposed only for the listed subwords. -/
def LeadingRegular (G : Matrix ι ι K) (w : List (ι → RatFunc K)) (L : ℕ) : Prop :=
  ∀ b, b.Sublist w → 3 ≤ b.length → b.length ≤ L → Odd b.length →
    (prop (metric G) b).intDegree = 2

theorem numer_degree_of_children (G : Matrix ι ι K) (w : List (ι → RatFunc K))
    (hw : ∀ v ∈ w, LinearMomentum v)
    (hc : ∀ p ∈ oddSplits w, ∀ b ∈ p, (curr (metric G) b).intDegree ≤ 0) :
    (numer (metric G) w).intDegree ≤ 2 := by
  rw [numer_eq]
  apply sum_degree_le _ (by norm_num)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hprod : ((p.map (curr (metric G))).prod).intDegree ≤ 0 := by
    apply prod_degree_le_zero
    intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hc p hp b hb
  exact mul_degree_le (by norm_num : (0:ℤ) ≤ 2+0) (vertex_degree G hw hp) hprod

/-- All word lengths: the recursively generated off-shell current is O(1). -/
theorem current_degree (G : Matrix ι ι K) (w : List (ι → RatFunc K))
    (hw : ∀ v ∈ w, LinearMomentum v) (hr : LeadingRegular G w w.length) :
    (curr (metric G) w).intDegree ≤ 0 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length=1
    · rw [curr_eq, if_pos h1]
      simp
    by_cases he : w.length % 2=0
    · rw [curr_of_length_ne_one _ h1, numer_of_even _ he]
      simp
    have hodd : Odd w.length := Nat.odd_iff.mpr (by omega)
    have h3 : 3 ≤ w.length := by omega
    have hn : (numer (metric G) w).intDegree ≤ 2 := by
      apply numer_degree_of_children G w hw
      intro p hp b hb
      apply ih b.length (by have := length_lt_of_mem_oddSplits hp hb; omega) b
      · intro v hv
        exact hw v ((block_sublist hp hb).subset hv)
      · intro c hc hc3 hcl hco
        apply hr c (hc.trans (block_sublist hp hb)) hc3
        · have := length_lt_of_mem_oddSplits hp hb
          omega
        · exact hco
      · rfl
    have hd := hr w (List.Sublist.refl w) h3 le_rfl hodd
    have hd0 : prop (metric G) w ≠ 0 := by
      intro hz
      simp [hz] at hd
    rw [curr_of_length_ne_one _ h1]
    by_cases hn0 : numer (metric G) w=0
    · simp [hn0]
    rw [RatFunc.intDegree_div (neg_ne_zero.mpr hn0) hd0, RatFunc.intDegree_neg, hd]
    omega

/-- The on-shell root need not have a quadratic propagator: it is amputated. -/
theorem numerator_degree (G : Matrix ι ι K) (w : List (ι → RatFunc K))
    (hw : ∀ v ∈ w, LinearMomentum v) (hr : LeadingRegular G w (w.length-2)) :
    (numer (metric G) w).intDegree ≤ 2 := by
  apply numer_degree_of_children G w hw
  intro p hp b hb
  apply current_degree G b
  · intro v hv
    exact hw v ((block_sublist hp hb).subset hv)
  · intro c hc hc3 hcl hco
    apply hr c (hc.trans (block_sublist hp hb)) hc3
    · have := length_add_two_le_of_mem_oddSplits hp hb
      omega
    · exact hco

end

end YMEYM.CayleyDegree
