import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.List.GetD
import Mathlib.Tactic
import YMEYM.CayleyTrees

/-!
# Chiral action → current trace → ordered scalar-source vertices

Formalisation of the bridge `U = (1+X)(1-X)⁻¹ ⟶ L = U⁻¹ D U ⟶ Tr(L⁴) ⟶ ordered vertex
coefficients` (paper v1.14 `eq:cyclic-current-trace`, `eq:odd-gap-vertex`, `eq:chiral-vertex`,
`eq:odd-gap-count`).

* Section A: derivations of an arbitrary (noncommutative) ring and the inverse rule.
* Section B: the Cayley identity `U⁻¹ D U = 2 (1+X)⁻¹ (DX) (1-X)⁻¹` from two-sided inverses, and
  the cyclic-trace identity `τ(L⁴) = 16 τ((Y (1-X²)⁻¹)⁴)`.
* Later sections: the concrete matrix/plane-wave model in which the ordered coefficients of
  `Tr(L⁴)` are extracted, and the odd-gap combinatorics.
-/

namespace YMEYM.ChiralAction

open scoped Fin.NatCast Fin.CommRing

/-! ### A. Derivations of a noncommutative ring -/

/-- A derivation of a (not necessarily commutative) ring: additive and Leibniz. -/
structure Der (A : Type*) [Ring A] where
  toFun : A → A
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  leibniz' : ∀ a b, toFun (a * b) = toFun a * b + a * toFun b

variable {A : Type*} [Ring A]

instance instCoeFunDer : CoeFun (Der A) (fun _ => A → A) := ⟨Der.toFun⟩

namespace Der

variable (D : Der A)

theorem map_add (a b : A) : D (a + b) = D a + D b := D.map_add' a b

theorem leibniz (a b : A) : D (a * b) = D a * b + a * D b := D.leibniz' a b

theorem map_zero : D 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := D 0) (by rw [add_zero]; exact h.symm)

theorem map_one : D 1 = 0 := by
  have h := D.leibniz 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact add_left_cancel (a := D 1) (by rw [add_zero]; exact h.symm)

theorem map_neg (a : A) : D (-a) = -D a := by
  have h := D.map_add a (-a)
  rw [add_neg_cancel, D.map_zero] at h
  exact (eq_neg_of_add_eq_zero_right h.symm)

theorem map_sub (a b : A) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, sub_eq_add_neg]

theorem map_nsmul (k : ℕ) (a : A) : D (k • a) = k • D a := by
  induction k with
  | zero => simp [D.map_zero]
  | succ k ih => rw [succ_nsmul, D.map_add, ih, succ_nsmul]

/-- The inverse rule `D(u⁻¹) = -(u⁻¹ (D u) u⁻¹)` for a unit `u`, from Leibniz on `u u⁻¹ = 1`. -/
theorem map_units_inv (u : Aˣ) : D (↑u⁻¹ : A) = -((↑u⁻¹ : A) * D u * ↑u⁻¹) := by
  have h := D.leibniz (u : A) (↑u⁻¹ : A)
  rw [Units.mul_inv, D.map_one] at h
  -- `0 = D u * u⁻¹ + u * D u⁻¹`
  have h2 : (u : A) * D (↑u⁻¹ : A) = -(D u * ↑u⁻¹) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  calc D (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * D (↑u⁻¹ : A)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = -((↑u⁻¹ : A) * D u * ↑u⁻¹) := by rw [h2, mul_neg, mul_assoc]

theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.map_add, ih]

end Der

/-- Entrywise lift of a derivation of a commutative ring to square matrices. -/
def Der.matrix {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Der S) :
    Der (Matrix ι ι S) where
  toFun M := M.map fun x => D x
  map_add' a b := by ext i j; simp [Matrix.map_apply, D.map_add]
  leibniz' a b := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, D.map_sum, D.leibniz,
      Finset.sum_add_distrib]

theorem Der.matrix_apply {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Der S) (M : Matrix ι ι S) (i j : ι) : D.matrix M i j = D (M i j) := rfl

/-! ### B. The Cayley current and the cyclic trace identity -/

section Cayley

variable (D : Der A)

/-- `1 - X` and `1 + X` commute. -/
theorem commute_one_sub_one_add (X : A) : Commute (1 - X) (1 + X) := by
  unfold Commute SemiconjBy; noncomm_ring

/-- **Cayley current.** For `U = (1+X)(1-X)⁻¹` (two-sided inverses `up`, `um` of `1+X`, `1-X`
supplied as units), `U⁻¹ (D U) = 2 (1+X)⁻¹ (D X) (1-X)⁻¹`. Only Leibniz, the inverse rule and
the commutation of `1-X` with `1+X` (both polynomials in `X`) are used; `D X` is never moved
through `X` or an inverse. -/
theorem cayley_current (X : A) (up um : Aˣ) (hp : (up : A) = 1 + X) (hm : (um : A) = 1 - X) :
    (↑(up * um⁻¹)⁻¹ : A) * D ↑(up * um⁻¹) = 2 * ((↑up⁻¹ : A) * D X * ↑um⁻¹) := by
  have hY : D up = D X := by rw [hp, D.map_add, D.map_one, zero_add]
  have hYm : D um = -D X := by rw [hm, D.map_sub, D.map_one, zero_sub]
  have hinv : D (↑um⁻¹ : A) = (↑um⁻¹ : A) * D X * ↑um⁻¹ := by
    rw [D.map_units_inv, hYm, mul_neg, neg_mul, neg_neg]
  -- `um` commutes with `up`, hence `um` commutes with `up⁻¹`
  have hc : Commute (um : A) (↑up⁻¹ : A) := by
    apply Commute.units_inv_right
    rw [hm, hp]; exact commute_one_sub_one_add X
  have hsum : (um : A) + up = 2 := by rw [hm, hp, sub_add_add_cancel, one_add_one_eq_two]
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, D.leibniz, hY, hinv]
  -- expand the product (a pure noncommutative-ring identity)
  have e1 : (↑um : A) * ↑up⁻¹ * (D X * ↑um⁻¹ + ↑up * (↑um⁻¹ * D X * ↑um⁻¹))
      = (↑um * ↑up⁻¹ : A) * (D X * ↑um⁻¹)
        + (↑um * (↑up⁻¹ * ↑up) * ↑um⁻¹ : A) * (D X * ↑um⁻¹) := by
    noncomm_ring
  have e3 : (↑up⁻¹ : A) * (↑um + ↑up) * (D X * ↑um⁻¹)
      = ↑up⁻¹ * ↑um * (D X * ↑um⁻¹) + D X * ↑um⁻¹ := by
    rw [mul_add, add_mul, Units.inv_mul, one_mul]
  rw [e1, Units.inv_mul, mul_one, Units.mul_inv, one_mul, hc.eq, ← e3, hsum,
    (Commute.ofNat_right (↑up⁻¹ : A) 2).eq]
  simp only [mul_assoc]

/-- The product `(1+X)(1-X)` is `1 - X²`. -/
theorem val_mul_eq_one_sub_sq (X : A) (up um : Aˣ) (hp : (up : A) = 1 + X)
    (hm : (um : A) = 1 - X) : ((up * um : Aˣ) : A) = 1 - X ^ 2 := by
  rw [Units.val_mul, hp, hm]; noncomm_ring

/-- **Cyclic trace identity.** For any additive `τ` with `τ(ab) = τ(ba)` and any `Y`,
`τ((2 (1+X)⁻¹ Y (1-X)⁻¹)⁴) = 16 τ((Y (1-X²)⁻¹)⁴)`, where `(1-X²)⁻¹ = (up um)⁻¹`. -/
theorem trace_cayley_pow_four {M : Type*} [AddCommMonoid M] (τ : A →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Y : A) (up um : Aˣ) :
    τ ((2 * ((↑up⁻¹ : A) * Y * ↑um⁻¹)) ^ 4) = 16 • τ ((Y * ↑(up * um)⁻¹) ^ 4) := by
  set Z : A := (↑up⁻¹ : A) * Y * ↑um⁻¹ with hZ
  have h16 : (2 * Z) ^ 4 = (16 : ℕ) • Z ^ 4 := by
    rw [(Commute.ofNat_left 2 Z).mul_pow, nsmul_eq_mul]; norm_num
  rw [h16, map_nsmul]
  congr 1
  have hZ4 : Z ^ 4 = (↑up⁻¹ : A) * (Y * ↑um⁻¹ * ↑up⁻¹ * Y * ↑um⁻¹ * ↑up⁻¹ * Y * ↑um⁻¹ * ↑up⁻¹
      * Y * ↑um⁻¹) := by
    simp only [hZ, pow_succ, pow_zero, one_mul, mul_assoc]
  have hW : ((Y * ↑(up * um)⁻¹) ^ 4 : A) = Y * ↑um⁻¹ * ↑up⁻¹ * Y * ↑um⁻¹ * ↑up⁻¹ * Y * ↑um⁻¹
      * ↑up⁻¹ * Y * ↑um⁻¹ * ↑up⁻¹ := by
    simp only [mul_inv_rev, Units.val_mul, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hZ4, hτ, hW]

/-- Paper form (`eq:cyclic-current-trace`): with `X = c • P`, `Y = c • Q` for a central scalar
`c` (the paper's `i a`), `τ(L⁴) = (2c)⁴ • τ((Q (1 - c² P²)⁻¹)⁴)`. -/
theorem trace_cayley_pow_four_smul {R M : Type*} [CommSemiring R] [Algebra R A]
    [AddCommMonoid M] [Module R M] (τ : A →ₗ[R] M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : R) (P Q : A) (up um : Aˣ) (hp : (up : A) = 1 + c • P) (hm : (um : A) = 1 - c • P) :
    τ ((2 * ((↑up⁻¹ : A) * (c • Q) * ↑um⁻¹)) ^ 4) = (2 * c) ^ 4 • τ ((Q * ↑(up * um)⁻¹) ^ 4)
    ∧ ((up * um : Aˣ) : A) = 1 - (c ^ 2) • P ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := trace_cayley_pow_four τ.toAddMonoidHom hτ (c • Q) up um
    simp only [LinearMap.toAddMonoidHom_coe] at h
    rw [h, smul_mul_assoc, smul_pow, map_smul, ← smul_assoc, mul_pow]
    congr 1
    rw [nsmul_eq_mul]; norm_num
  · rw [val_mul_eq_one_sub_sq (c • P) up um hp hm, smul_pow]

end Cayley

/-! ### D. Odd-gap combinatorics on the cycle `ℤ/n`

A trace word with four differentiated marks is described by its first mark `j ∈ Fin n` and four
positive odd gaps `gᵢ = 2kᵢ + 1` summing to `n`; equivalently by a cyclically ordered 4-tuple of
positions with all four cyclic gaps odd (`cyc4`). Each *set* of four positions (the paper's
`𝒬_{2m}`, increasing tuples) arises from exactly four such tuples (the choice of the first mark). -/

section OddGap

variable (n : ℕ) [NeZero n]

/-- The cyclic gap from `a` to `b` on `ℤ/n`: the representative of `b - a` in `[0, n)`. -/
def gap (a b : Fin n) : ℕ := (b - a).val

/-- 4-tuples of positions on the cycle. -/
abbrev Tup (n : ℕ) := Fin n × Fin n × Fin n × Fin n

omit [NeZero n] in
theorem gap_lt (a b : Fin n) : gap n a b < n := (b - a).isLt

omit [NeZero n] in
theorem gap_eq (a b : Fin n) :
    gap n a b = if (a : ℕ) ≤ b then (b : ℕ) - a else (b : ℕ) + n - a := by
  have ha := a.isLt
  have hb := b.isLt
  rw [gap, Fin.val_sub]
  split_ifs with h
  · have : n - (a : ℕ) + b = n + ((b : ℕ) - a) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem gap_add (a : Fin n) (g : ℕ) (hg : g < n) : gap n a (a + (g : Fin n)) = g := by
  rw [gap, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hg]

theorem eq_add_gap (a b : Fin n) : b = a + ((gap n a b : ℕ) : Fin n) := by
  rw [gap, Fin.cast_val_eq_self, add_sub_cancel]

theorem gap_eq_of_add (a b : Fin n) (g : ℕ) (hg : g < n) (h : a + (g : Fin n) = b) :
    gap n a b = g := by
  subst h; exact gap_add n a g hg

/-- Cyclically ordered 4-tuples with four odd gaps summing to `n` (trace words with four marks,
read from the first mark). -/
def cyc4 : Finset (Tup n) := Finset.univ.filter fun p =>
  gap n p.1 p.2.1 + gap n p.2.1 p.2.2.1 + gap n p.2.2.1 p.2.2.2 + gap n p.2.2.2 p.1 = n ∧
  Odd (gap n p.1 p.2.1) ∧ Odd (gap n p.2.1 p.2.2.1) ∧ Odd (gap n p.2.2.1 p.2.2.2) ∧
  Odd (gap n p.2.2.2 p.1)

/-- Increasing tuples `i₁ < i₂ < i₃ < i₄`. -/
def inc (p : Tup n) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2

instance instDecidablePredInc : DecidablePred (inc n) := fun p => by unfold inc; infer_instance

/-- The paper's `𝒬_{2m}`: `i₁ < i₂ < i₃ < i₄` with all four cyclic gaps odd. -/
def oddGapSets : Finset (Tup n) := (cyc4 n).filter (inc n)

/-- Cyclic rotation of the four marks (choice of the first mark). -/
def rot (p : Tup n) : Tup n := (p.2.1, p.2.2.1, p.2.2.2, p.1)

omit [NeZero n] in
theorem mem_cyc4_iff (a b c d : Fin n) : (a, b, c, d) ∈ cyc4 n ↔
    gap n a b + gap n b c + gap n c d + gap n d a = n ∧
    Odd (gap n a b) ∧ Odd (gap n b c) ∧ Odd (gap n c d) ∧ Odd (gap n d a) := by
  simp only [cyc4, Finset.mem_filter, Finset.mem_univ, true_and]

omit [NeZero n] in
/-- `𝒬_{2m}` in the paper's terms: increasing, with `i₂-i₁, i₃-i₂, i₄-i₃` and the wrap-around gap
`n + i₁ - i₄` all odd. -/
theorem mem_oddGapSets_iff (p : Tup n) : p ∈ oddGapSets n ↔
    (p.1 : ℕ) < p.2.1 ∧ (p.2.1 : ℕ) < p.2.2.1 ∧ (p.2.2.1 : ℕ) < p.2.2.2 ∧
    Odd ((p.2.1 : ℕ) - p.1) ∧ Odd ((p.2.2.1 : ℕ) - p.2.1) ∧ Odd ((p.2.2.2 : ℕ) - p.2.2.1) ∧
    Odd ((p.1 : ℕ) + n - p.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := p
  simp only [oddGapSets, Finset.mem_filter, mem_cyc4_iff, inc, Fin.lt_def]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  constructor
  · rintro ⟨⟨hs, h1, h2, h3, h4⟩, hab, hbc, hcd⟩
    rw [gap_eq, if_pos hab.le] at h1
    rw [gap_eq, if_pos hbc.le] at h2
    rw [gap_eq, if_pos hcd.le] at h3
    rw [gap_eq, if_neg (by omega)] at h4
    exact ⟨hab, hbc, hcd, h1, h2, h3, h4⟩
  · rintro ⟨hab, hbc, hcd, h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hab, hbc, hcd⟩
    · rw [gap_eq, gap_eq, gap_eq, gap_eq, if_pos hab.le, if_pos hbc.le, if_pos hcd.le,
        if_neg (by omega)]
      omega
    · rwa [gap_eq, if_pos hab.le]
    · rwa [gap_eq, if_pos hbc.le]
    · rwa [gap_eq, if_pos hcd.le]
    · rwa [gap_eq, if_neg (by omega)]

omit [NeZero n] in
theorem rot_mem_cyc4 {p : Tup n} (hp : p ∈ cyc4 n) : rot n p ∈ cyc4 n := by
  obtain ⟨a, b, c, d⟩ := p
  show (b, c, d, a) ∈ cyc4 n
  rw [mem_cyc4_iff] at hp ⊢
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  exact ⟨by omega, h2, h3, h4, h1⟩

omit [NeZero n] in
theorem rot_rot_rot_rot (p : Tup n) : rot n (rot n (rot n (rot n p))) = p := by
  obtain ⟨a, b, c, d⟩ := p; rfl

omit [NeZero n] in
theorem sum_rot {M : Type*} [AddCommMonoid M] (F : Tup n → M) :
    ∑ p ∈ cyc4 n, F (rot n p) = ∑ p ∈ cyc4 n, F p :=
  Finset.sum_nbij' (rot n) (fun p => rot n (rot n (rot n p))) (fun _ hp => rot_mem_cyc4 n hp)
    (fun _ hp => rot_mem_cyc4 n (rot_mem_cyc4 n (rot_mem_cyc4 n hp)))
    (fun p _ => rot_rot_rot_rot n p) (fun p _ => rot_rot_rot_rot n p) (fun _ _ => rfl)

omit [NeZero n] in
/-- Exactly one of the four rotations of a cyclically ordered tuple is increasing. -/
theorem inc_rot_cases {p : Tup n} (hp : p ∈ cyc4 n) :
    (inc n p ∧ ¬ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ ¬ inc n (rot n p) ∧ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ ¬ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        inc n (rot n (rot n (rot n p)))) := by
  obtain ⟨a, b, c, d⟩ := p
  rw [mem_cyc4_iff] at hp
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  have p1 := h1.pos
  have p2 := h2.pos
  have p3 := h3.pos
  have p4 := h4.pos
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [inc, rot, Fin.lt_def]
  simp only [gap_eq] at hs p1 p2 p3 p4
  split_ifs at hs p1 p2 p3 p4 <;> omega

omit [NeZero n] in
/-- **Fourfold multiplicity.** A rotation-invariant weight summed over cyclically ordered
odd-gap tuples equals four times its sum over the increasing representatives `𝒬_{2m}`. -/
theorem sum_cyc4_eq_four_mul {R : Type*} [CommSemiring R] (G : Tup n → R)
    (hG : ∀ p, G (rot n p) = G p) :
    ∑ p ∈ cyc4 n, G p = 4 * ∑ p ∈ oddGapSets n, G p := by
  classical
  have key : ∀ p ∈ cyc4 n, G p =
      (if inc n p then G p else 0) + (if inc n (rot n p) then G (rot n p) else 0) +
      (if inc n (rot n (rot n p)) then G (rot n (rot n p)) else 0) +
      (if inc n (rot n (rot n (rot n p))) then G (rot n (rot n (rot n p))) else 0) := by
    intro p hp
    simp only [hG]
    rcases inc_rot_cases n hp with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ <;> simp [h0, h1, h2, h3]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have e1 := sum_rot n (fun q => if inc n q then G q else 0)
  have e2 := sum_rot n (fun q => if inc n (rot n q) then G (rot n q) else 0)
  have e3 := sum_rot n (fun q => if inc n (rot n (rot n q)) then G (rot n (rot n q)) else 0)
  rw [e3, e2, e1, oddGapSets, Finset.sum_filter]
  ring

/-- The ordered-word data: `(k₁,k₂,k₃,k₄) ∈ [0,n)⁴` with `4 + 2∑kᵢ = n` (gaps `2kᵢ+1`). -/
def Kset : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
    fun k => 4 + 2 * (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) = n

/-- The four marked positions of the word `(k, j)`: `j, j+g₁, j+g₁+g₂, j+g₁+g₂+g₃`. -/
def marks (k : ℕ × ℕ × ℕ × ℕ) (j : Fin n) : Tup n :=
  (j, j + ((2 * k.1 + 1 : ℕ) : Fin n),
    j + ((2 * k.1 + 1 : ℕ) : Fin n) + ((2 * k.2.1 + 1 : ℕ) : Fin n),
    j + ((2 * k.1 + 1 : ℕ) : Fin n) + ((2 * k.2.1 + 1 : ℕ) : Fin n) + ((2 * k.2.2.1 + 1 : ℕ) : Fin n))

/-- The gaps of a tuple, halved: the inverse of `marks`. -/
def unmarks (p : Tup n) : (ℕ × ℕ × ℕ × ℕ) × Fin n :=
  ((gap n p.1 p.2.1 / 2, gap n p.2.1 p.2.2.1 / 2, gap n p.2.2.1 p.2.2.2 / 2, gap n p.2.2.2 p.1 / 2),
    p.1)

omit [NeZero n] in
theorem mem_Kset_iff (k1 k2 k3 k4 : ℕ) : (k1, k2, k3, k4) ∈ Kset n ↔
    k1 < n ∧ k2 < n ∧ k3 < n ∧ k4 < n ∧ 4 + 2 * (k1 + k2 + k3 + k4) = n := by
  simp only [Kset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]

/-- The four gaps of `marks (k, j)` are `2kᵢ + 1`. -/
theorem gaps_marks (k1 k2 k3 k4 : ℕ) (hs : 4 + 2 * (k1 + k2 + k3 + k4) = n) (j : Fin n) :
    gap n j (j + ((2 * k1 + 1 : ℕ) : Fin n)) = 2 * k1 + 1 ∧
    gap n (j + ((2 * k1 + 1 : ℕ) : Fin n))
      (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) = 2 * k2 + 1 ∧
    gap n (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n))
      (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n))
      = 2 * k3 + 1 ∧
    gap n (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n))
      j = 2 * k4 + 1 := by
  have e4 : j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) +
      ((2 * k3 + 1 : ℕ) : Fin n) + ((2 * k4 + 1 : ℕ) : Fin n) = j := by
    have : j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) +
        ((2 * k3 + 1 : ℕ) : Fin n) + ((2 * k4 + 1 : ℕ) : Fin n) =
        j + (((2 * k1 + 1) + (2 * k2 + 1) + (2 * k3 + 1) + (2 * k4 + 1) : ℕ) : Fin n) := by
      push_cast; ring
    rw [this]
    have hsum : (2 * k1 + 1) + (2 * k2 + 1) + (2 * k3 + 1) + (2 * k4 + 1) = n := by omega
    rw [hsum, Fin.natCast_self, add_zero]
  exact ⟨gap_add n _ _ (by omega), gap_add n _ _ (by omega), gap_add n _ _ (by omega),
    gap_eq_of_add n _ _ (2 * k4 + 1) (by omega) e4⟩

theorem marks_mem_cyc4 {k : ℕ × ℕ × ℕ × ℕ} (hk : k ∈ Kset n) (j : Fin n) :
    marks n k j ∈ cyc4 n := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  rw [mem_Kset_iff] at hk
  obtain ⟨-, -, -, -, hs⟩ := hk
  obtain ⟨g1, g2, g3, g4⟩ := gaps_marks n k1 k2 k3 k4 hs j
  show (j, _, _, _) ∈ cyc4 n
  rw [mem_cyc4_iff, g1, g2, g3, g4]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;> exact ⟨_, rfl⟩

omit [NeZero n] in
theorem unmarks_mem {p : Tup n} (hp : p ∈ cyc4 n) :
    (unmarks n p).1 ∈ Kset n := by
  obtain ⟨a, b, c, d⟩ := p
  rw [mem_cyc4_iff] at hp
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  rw [Nat.odd_iff] at h1 h2 h3 h4
  show (gap n a b / 2, gap n b c / 2, gap n c d / 2, gap n d a / 2) ∈ Kset n
  rw [mem_Kset_iff]
  omega

theorem unmarks_marks {k : ℕ × ℕ × ℕ × ℕ} (hk : k ∈ Kset n) (j : Fin n) :
    unmarks n (marks n k j) = (k, j) := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  rw [mem_Kset_iff] at hk
  obtain ⟨-, -, -, -, hs⟩ := hk
  obtain ⟨g1, g2, g3, g4⟩ := gaps_marks n k1 k2 k3 k4 hs j
  simp only [unmarks, marks, g1, g2, g3, g4, Prod.mk.injEq, and_true]
  omega

theorem marks_unmarks {p : Tup n} (hp : p ∈ cyc4 n) :
    marks n (unmarks n p).1 (unmarks n p).2 = p := by
  obtain ⟨a, b, c, d⟩ := p
  rw [mem_cyc4_iff] at hp
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  have o1 : 2 * (gap n a b / 2) + 1 = gap n a b := by rw [Nat.odd_iff] at h1; omega
  have o2 : 2 * (gap n b c / 2) + 1 = gap n b c := by rw [Nat.odd_iff] at h2; omega
  have o3 : 2 * (gap n c d / 2) + 1 = gap n c d := by rw [Nat.odd_iff] at h3; omega
  show (a, a + ((2 * (gap n a b / 2) + 1 : ℕ) : Fin n),
    a + ((2 * (gap n a b / 2) + 1 : ℕ) : Fin n) + ((2 * (gap n b c / 2) + 1 : ℕ) : Fin n),
    a + ((2 * (gap n a b / 2) + 1 : ℕ) : Fin n) + ((2 * (gap n b c / 2) + 1 : ℕ) : Fin n) +
      ((2 * (gap n c d / 2) + 1 : ℕ) : Fin n)) = (a, b, c, d)
  rw [o1, o2, o3, ← eq_add_gap n a b, ← eq_add_gap n b c, ← eq_add_gap n c d]

/-- **Word–tuple bijection.** Summing over words `(k, j)` is summing over cyclically ordered
odd-gap tuples. -/
theorem sum_Kset_eq_sum_cyc4 {M : Type*} [AddCommMonoid M] (F : Tup n → M) :
    ∑ x ∈ Kset n ×ˢ (Finset.univ : Finset (Fin n)), F (marks n x.1 x.2) =
      ∑ p ∈ cyc4 n, F p :=
  Finset.sum_nbij' (fun x => marks n x.1 x.2) (unmarks n)
    (fun x hx => marks_mem_cyc4 n (Finset.mem_product.mp hx).1 x.2)
    (fun _ hp => Finset.mem_product.mpr ⟨unmarks_mem n hp, Finset.mem_univ _⟩)
    (fun x hx => unmarks_marks n (Finset.mem_product.mp hx).1 x.2)
    (fun _ hp => marks_unmarks n hp) (fun _ _ => rfl)

theorem card_cyc4 : (cyc4 n).card = (Kset n).card * n := by
  have h := sum_Kset_eq_sum_cyc4 n (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at h
  exact h.symm

omit [NeZero n] in
theorem card_cyc4_eq_four_mul : (cyc4 n).card = 4 * (oddGapSets n).card := by
  have h := sum_cyc4_eq_four_mul n (fun _ => (1 : ℕ)) (fun _ => rfl)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

/-- The odd-gap sum `∑_{Q ∈ 𝒬} t_{i₁} t_{i₂} t_{i₃} t_{i₄}`. -/
def oddGapSum {K : Type*} [CommSemiring K] (t : Fin n → K) : K :=
  ∑ p ∈ oddGapSets n, t p.1 * t p.2.1 * t p.2.2.1 * t p.2.2.2

theorem oddGapSets_four : oddGapSets 4 = {((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4))} := by
  decide

theorem oddGapSets_six : oddGapSets 6 =
    {((0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6)), (0, 1, 2, 5), (0, 1, 4, 5),
      (0, 3, 4, 5), (1, 2, 3, 4), (2, 3, 4, 5)} := by
  decide

end OddGap

/-! ### C. The plane-wave matrix model

Fields are `n × n` matrices over the power-series ring `K⟦ε₀,…,ε_{n-1}⟧`; `εᵢ` is the plane wave
of pion `i`, and the weight derivation multiplies `εᵢ` by `tᵢ = s_{iP}` (`wD`). The Fourier-stripped
physical derivative `P·∂` instead has weights `tᵢ/2`; `ChiralBridge` proves this dictionary. The pion
field is `π = ∑ᵢ εᵢ E_{i,i+1}` (`shift 1`), so that a trace of a product of `n` such factors
picks out exactly the cyclic words `Tr(π_{j} π_{j+1} ⋯ π_{j+n-1})` of the flavour-ordered
expansion; `Dπ = ∑ᵢ tᵢ εᵢ E_{i,i+1}` (`shift t`). -/

section Model

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- The weight derivation on coefficients: `ε^d ↦ (∑ᵢ dᵢ tᵢ) ε^d`. -/
noncomputable def wDfun (t : Fin n → K) (f : MvPowerSeries (Fin n) K) :
    MvPowerSeries (Fin n) K :=
  fun d => Finsupp.weight t d * MvPowerSeries.coeff d f

omit [NeZero n] in
theorem coeff_wDfun (t : Fin n → K) (f : MvPowerSeries (Fin n) K) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (wDfun t f) = Finsupp.weight t d * MvPowerSeries.coeff d f := rfl

/-- The weight derivation on plane-wave series (a genuine derivation, by Leibniz on
coefficients: the weight is additive on exponents). -/
noncomputable def wD (t : Fin n → K) : Der (MvPowerSeries (Fin n) K) where
  toFun := wDfun t
  map_add' f g := by
    ext d
    simp only [coeff_wDfun, map_add, mul_add]
  leibniz' f g := by
    ext d
    simp only [coeff_wDfun, map_add, MvPowerSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, map_add]
    ring

omit [NeZero n] in
theorem coeff_wD (t : Fin n → K) (f : MvPowerSeries (Fin n) K) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (wD t f) = Finsupp.weight t d * MvPowerSeries.coeff d f := rfl

omit [NeZero n] in
theorem wD_smul (t : Fin n → K) (c : K) (f : MvPowerSeries (Fin n) K) :
    wD t (c • f) = c • wD t f := by
  ext d
  simp only [coeff_wD, MvPowerSeries.coeff_smul]
  ring

omit [NeZero n] in
theorem wD_X (t : Fin n → K) (i : Fin n) : wD t (MvPowerSeries.X i) = t i • MvPowerSeries.X i := by
  ext d
  simp only [coeff_wD, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.weight_single, one_smul]
  · simp

/-- The shift matrix with plane-wave entries: `(shift c) i (i+1) = cᵢ εᵢ`, zero elsewhere. -/
noncomputable def shift (c : Fin n → K) : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  fun i j => if j = i + 1 then c i • MvPowerSeries.X i else 0

/-- Ordered product of shift matrices (a word in the fields). -/
noncomputable def pathProd (cs : List (Fin n → K)) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  (cs.map shift).prod

/-- The path weight: product of the coefficients read along the path `i, i+1, …`. -/
def pw : List (Fin n → K) → Fin n → K
  | [], _ => 1
  | c :: cs, i => c i * pw cs (i + 1)

/-- The monomial `εᵢ ε_{i+1} ⋯ ε_{i+l-1}`. -/
noncomputable def mono : ℕ → Fin n → MvPowerSeries (Fin n) K
  | 0, _ => 1
  | l + 1, i => MvPowerSeries.X i * mono l (i + 1)

theorem pathProd_nil : pathProd ([] : List (Fin n → K)) = 1 := by simp [pathProd]

theorem pathProd_cons (c : Fin n → K) (cs : List (Fin n → K)) :
    pathProd (c :: cs) = shift c * pathProd cs := by simp [pathProd]

theorem pathProd_append (a b : List (Fin n → K)) :
    pathProd (a ++ b) = pathProd a * pathProd b := by
  simp [pathProd, List.prod_append]

theorem pathProd_singleton (c : Fin n → K) : pathProd [c] = shift c := by simp [pathProd]

theorem shift_mul_apply (c : Fin n → K) (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))
    (i j : Fin n) : (shift c * M) i j = (c i • MvPowerSeries.X i) * M (i + 1) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + 1)]
  · simp [shift]
  · intro k _ hk
    simp [shift, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pw_nil (i : Fin n) : pw ([] : List (Fin n → K)) i = 1 := rfl

theorem pw_cons (c : Fin n → K) (cs : List (Fin n → K)) (i : Fin n) :
    pw (c :: cs) i = c i * pw cs (i + 1) := rfl

theorem pw_append (a b : List (Fin n → K)) (i : Fin n) :
    pw (a ++ b) i = pw a i * pw b (i + (a.length : Fin n)) := by
  induction a generalizing i with
  | nil => simp [pw_nil]
  | cons c cs ih =>
    rw [List.cons_append, pw_cons, pw_cons, ih, mul_assoc, List.length_cons]
    congr 3
    push_cast
    ring

theorem pw_replicate_one (l : ℕ) (i : Fin n) :
    pw (List.replicate l (fun _ => (1 : K))) i = 1 := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ, pw_cons, ih, mul_one]

theorem mono_zero (i : Fin n) : mono 0 i = (1 : MvPowerSeries (Fin n) K) := rfl

theorem mono_succ (l : ℕ) (i : Fin n) :
    mono (l + 1) i = MvPowerSeries.X i * (mono l (i + 1) : MvPowerSeries (Fin n) K) := rfl

/-- Closed form of a word: it is supported on the diagonal shifted by the word length, with the
path weight times the monomial of the plane waves along the path. -/
theorem pathProd_apply (cs : List (Fin n → K)) (i j : Fin n) :
    pathProd cs i j =
      if j = i + (cs.length : Fin n) then pw cs i • mono cs.length i else 0 := by
  induction cs generalizing i j with
  | nil =>
    simp only [pathProd_nil, Matrix.one_apply, List.length_nil, Nat.cast_zero, add_zero, pw_nil,
      mono_zero, one_smul]
    exact if_congr eq_comm rfl rfl
  | cons c cs ih =>
    rw [pathProd_cons, shift_mul_apply, ih]
    have hlen : i + ((cs.length + 1 : ℕ) : Fin n) = i + 1 + (cs.length : Fin n) := by
      push_cast; ring
    simp only [List.length_cons, hlen, pw_cons, mono_succ]
    split_ifs
    · rw [smul_mul_smul_comm]
    · rw [mul_zero]

theorem mono_add (a b : ℕ) (i : Fin n) :
    (mono (a + b) i : MvPowerSeries (Fin n) K) = mono a i * mono b (i + (a : Fin n)) := by
  induction a generalizing i with
  | zero => simp [mono_zero]
  | succ a ih =>
    rw [Nat.succ_add, mono_succ, ih, mono_succ, mul_assoc]
    have : i + 1 + (a : Fin n) = i + ((a + 1 : ℕ) : Fin n) := by push_cast; ring
    rw [this]

/-- The squarefree exponent `(1, …, 1)`: the monomial `ε₀ ε₁ ⋯ ε_{n-1}` containing each pion once. -/
noncomputable def sqf (n : ℕ) : Fin n →₀ ℕ := ∑ q : Fin n, Finsupp.single q 1

omit [NeZero n] in
theorem sqf_apply (i : Fin n) : sqf n i = 1 := by
  simp [sqf, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sqf_ne_zero : sqf n ≠ 0 := by
  intro h
  have := sqf_apply (n := n) ⟨0, NeZero.pos n⟩
  rw [h] at this
  simp at this

theorem mono_eq_monomial (l : ℕ) (i : Fin n) :
    (mono l i : MvPowerSeries (Fin n) K) =
      MvPowerSeries.monomial (∑ p ∈ Finset.range l, Finsupp.single (i + (p : Fin n)) (1 : ℕ)) 1 := by
  induction l generalizing i with
  | zero => simp [mono_zero]
  | succ l ih =>
    have hs : (Finsupp.single i (1 : ℕ) +
        ∑ p ∈ Finset.range l, Finsupp.single (i + 1 + (p : Fin n)) (1 : ℕ)) =
        ∑ p ∈ Finset.range (l + 1), Finsupp.single (i + (p : Fin n)) (1 : ℕ) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, add_comm (Finsupp.single i (1 : ℕ))]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      push_cast
      ring
    rw [mono_succ, ih, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul, hs]

theorem mono_n (i : Fin n) :
    (mono n i : MvPowerSeries (Fin n) K) = MvPowerSeries.monomial (sqf n) 1 := by
  rw [mono_eq_monomial]
  have h : (∑ p ∈ Finset.range n, Finsupp.single (i + (p : Fin n)) (1 : ℕ)) = sqf n := by
    rw [sqf, ← Fin.sum_univ_eq_sum_range (fun p => Finsupp.single (i + (p : Fin n)) (1 : ℕ)) n]
    simp only [Fin.cast_val_eq_self]
    exact Fintype.sum_equiv (Equiv.addLeft i) (fun p => Finsupp.single (i + p) (1 : ℕ))
      (fun q => Finsupp.single q (1 : ℕ)) (fun _ => rfl)
  rw [h]

omit [NeZero n] in
theorem coeff_sqf_monomial_mul (φ : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (sqf n) (MvPowerSeries.monomial (sqf n) (1 : K) * φ) =
      MvPowerSeries.coeff 0 φ := by
  rw [MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul]

theorem coeff_sqf_monomial_monomial_mul (φ : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (sqf n)
      (MvPowerSeries.monomial (sqf n) (1 : K) * (MvPowerSeries.monomial (sqf n) 1 * φ)) = 0 := by
  rw [coeff_sqf_monomial_mul, MvPowerSeries.coeff_monomial_mul, if_neg]
  intro h
  exact sqf_ne_zero (nonpos_iff_eq_zero.mp h)

/-- The coefficient of the squarefree monomial in the trace of a word of length `n`: the sum of
the path weights over the `n` cyclic starting points. -/
theorem coeff_sqf_trace_pathProd (cs : List (Fin n → K)) (h : cs.length = n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (pathProd cs)) = ∑ i, pw cs i := by
  simp only [Matrix.trace, Matrix.diag_apply, pathProd_apply, h, Fin.natCast_self, add_zero,
    if_true, mono_n, map_sum, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial_same,
    mul_one]

/-- Words of length `≠ n` do not contribute to the squarefree coefficient. -/
theorem coeff_sqf_trace_pathProd_of_ne (cs : List (Fin n → K)) (h : cs.length ≠ n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (pathProd cs)) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pathProd_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hz : (cs.length : Fin n) = 0
  · rw [hz, add_zero, if_pos rfl, MvPowerSeries.coeff_smul]
    obtain ⟨q, hq⟩ := Fin.natCast_eq_zero.mp hz
    rcases q with _ | _ | q
    · rw [Nat.mul_zero] at hq
      rw [hq, mono_zero, MvPowerSeries.coeff_one, if_neg sqf_ne_zero, mul_zero]
    · exact absurd (by rw [hq]; ring) h
    · have hl : cs.length = n + (n + n * q) := by rw [hq]; ring
      rw [hl, mono_add, mono_add]
      simp only [Fin.natCast_self, add_zero, mono_n]
      rw [coeff_sqf_monomial_monomial_mul, mul_zero]
  · rw [if_neg, map_zero]
    intro h'
    exact hz (add_left_cancel (a := i) (by rw [add_zero]; exact h'.symm))

end Model

/-! ### E. The Maurer–Cartan current in the model and its ordered coefficients -/

section Model2

variable (K : Type*) [CommRing K] (n : ℕ) [NeZero n]

/-- The pion matrix field `π = ∑ᵢ εᵢ E_{i,i+1}`. -/
noncomputable def piM : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) := shift fun _ => 1

variable {K n}

theorem matDer_shift_one (t : Fin n → K) :
    (wD t).matrix (shift fun _ => (1 : K)) = shift t := by
  refine Matrix.ext fun i j => ?_
  simp only [Der.matrix_apply, shift]
  split_ifs
  · rw [one_smul, wD_X]
  · exact (wD t).map_zero

theorem matDer_piM (t : Fin n → K) : (wD t).matrix (piM K n) = shift t := matDer_shift_one t

omit [NeZero n] in
theorem matDer_smul (t : Fin n → K) (c : K) (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) :
    (wD t).matrix (c • M) = c • (wD t).matrix M := by
  refine Matrix.ext fun i j => ?_
  simp only [Der.matrix_apply, Matrix.smul_apply, wD_smul]

theorem piM_pow (k : ℕ) : piM K n ^ k = pathProd (List.replicate k fun _ => (1 : K)) := by
  induction k with
  | zero => rw [pow_zero, List.replicate_zero, pathProd_nil]
  | succ k ih => rw [pow_succ', ih, List.replicate_succ, pathProd_cons]; rfl

/-- `π ^ n = (ε₀ ⋯ ε_{n-1}) • 1`: a full turn around the cycle is the scalar squarefree monomial. -/
theorem piM_pow_n : piM K n ^ n = MvPowerSeries.monomial (sqf n) (1 : K) •
    (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) := by
  refine Matrix.ext fun i j => ?_
  rw [piM_pow, pathProd_apply, List.length_replicate, Fin.natCast_self, add_zero,
    pw_replicate_one, one_smul, mono_n, Matrix.smul_apply, Matrix.one_apply, smul_ite,
    smul_eq_mul, mul_one, smul_zero]
  exact if_congr eq_comm rfl rfl

theorem smul_piM_pow_n (c : K) : (c • piM K n) ^ n =
    (c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) •
      (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) := by
  rw [smul_pow, piM_pow_n, smul_assoc]

theorem constantCoeff_smul_monomial_sqf (c : K) :
    MvPowerSeries.constantCoeff (c • MvPowerSeries.monomial (sqf n) (1 : K)) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_monomial, if_neg (Ne.symm sqf_ne_zero), mul_zero]

omit [NeZero n] in
/-- Explicit two-sided inverse of `1 - y` when `y ^ n = s • 1` with `s` of zero constant term:
`(1 - s)⁻¹ ∑_{k<n} y^k` (finite geometric sum times a scalar power-series unit). -/
theorem one_sub_mul_geom (y : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))
    (s : MvPowerSeries (Fin n) K) (hy : y ^ n = s • (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)))
    (hs : MvPowerSeries.constantCoeff s = 0) :
    (1 - y) * (MvPowerSeries.invOfUnit (1 - s) 1 • ∑ k ∈ Finset.range n, y ^ k) = 1 ∧
    (MvPowerSeries.invOfUnit (1 - s) 1 • ∑ k ∈ Finset.range n, y ^ k) * (1 - y) = 1 := by
  have hc : MvPowerSeries.constantCoeff (1 - s) = ((1 : Kˣ) : K) := by
    rw [map_sub, map_one, hs, sub_zero, Units.val_one]
  have h1 : (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) - s • 1 = (1 - s) • 1 := by
    rw [sub_smul, one_smul]
  constructor
  · rw [Matrix.mul_smul, mul_neg_geom_sum, hy, h1, smul_smul,
      MvPowerSeries.invOfUnit_mul _ _ hc, one_smul]
  · rw [Matrix.smul_mul, geom_sum_mul_neg, hy, h1, smul_smul,
      MvPowerSeries.invOfUnit_mul _ _ hc, one_smul]

/-- The unit `1 - cπ` with its explicit inverse. -/
noncomputable def umU (c : K) : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ :=
  ⟨1 - c • piM K n,
    MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 •
      ∑ k ∈ Finset.range n, (c • piM K n) ^ k,
    (one_sub_mul_geom _ _ (smul_piM_pow_n c) (constantCoeff_smul_monomial_sqf _)).1,
    (one_sub_mul_geom _ _ (smul_piM_pow_n c) (constantCoeff_smul_monomial_sqf _)).2⟩

theorem neg_smul_piM_pow_n (c : K) (hn : Even n) : (-(c • piM K n)) ^ n =
    (c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) •
      (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) := by
  rw [hn.neg_pow, smul_piM_pow_n]

/-- The unit `1 + cπ` (for even `n`) with its explicit inverse. -/
noncomputable def upU (c : K) (hn : Even n) : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ :=
  ⟨1 + c • piM K n,
    MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 •
      ∑ k ∈ Finset.range n, (-(c • piM K n)) ^ k,
    by
      have h := (one_sub_mul_geom (-(c • piM K n)) _ (neg_smul_piM_pow_n c hn)
        (constantCoeff_smul_monomial_sqf _)).1
      rwa [sub_neg_eq_add] at h,
    by
      have h := (one_sub_mul_geom (-(c • piM K n)) _ (neg_smul_piM_pow_n c hn)
        (constantCoeff_smul_monomial_sqf _)).2
      rwa [sub_neg_eq_add] at h⟩

theorem umU_val (c : K) : ((umU c : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ) : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) = 1 - c • piM K n := rfl

theorem upU_val (c : K) (hn : Even n) : ((upU c hn : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ) : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) = 1 + c • piM K n := rfl

/-- The inverse of `(1+cπ)(1-cπ) = 1 - c²π²`: the scalar unit times the even geometric sum. -/
theorem inv_upU_mul_umU (c : K) (hn : Even n) :
    ((upU c hn * umU c)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val =
      MvPowerSeries.invOfUnit (1 - (c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) ^ 2) 1 •
        ∑ k ∈ Finset.range n, ((c • piM K n) ^ 2) ^ k := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [val_mul_eq_one_sub_sq (c • piM K n) _ _ (upU_val c hn) (umU_val c)]
  refine (one_sub_mul_geom ((c • piM K n) ^ 2) _ ?_ ?_).1
  · rw [← pow_mul, mul_comm, pow_mul, smul_piM_pow_n, smul_pow, one_pow]
  · rw [map_pow, constantCoeff_smul_monomial_sqf, zero_pow two_ne_zero]

/-- **The Maurer–Cartan current** `L = U⁻¹ D_t U` of the Cayley field `U = (1 + cπ)(1 - cπ)⁻¹`
in the plane-wave model (`c` is the paper's `i a`). -/
noncomputable def LM (t : Fin n → K) (c : K) (hn : Even n) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  ((upU c hn * (umU c)⁻¹)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val *
    (wD t).matrix (upU c hn * (umU c)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val

/-- `L = 2 (1+cπ)⁻¹ (c D_t π) (1-cπ)⁻¹` in the weight model — instance of `cayley_current`. -/
theorem LM_eq (t : Fin n → K) (c : K) (hn : Even n) :
    LM t c hn = 2 * (((upU c hn)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val *
      (c • shift t) * ((umU c)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val) := by
  rw [LM, cayley_current (wD t).matrix (c • piM K n) (upU c hn) (umU c) (upU_val c hn) (umU_val c),
    matDer_smul, matDer_piM]

/-- The word `Dπ π^{2k}` as a coefficient list. -/
def wordK (t : Fin n → K) (k : ℕ) : List (Fin n → K) := t :: List.replicate (2 * k) (fun _ => (1 : K))

omit [NeZero n] in
theorem wordK_length (t : Fin n → K) (k : ℕ) : (wordK t k).length = 2 * k + 1 := by
  simp [wordK]

theorem pw_wordK (t : Fin n → K) (k : ℕ) (j : Fin n) : pw (wordK t k) j = t j := by
  rw [wordK, pw_cons, pw_replicate_one, mul_one]

theorem pathProd_wordK (t : Fin n → K) (k : ℕ) :
    pathProd (wordK t k) = shift t * piM K n ^ (2 * k) := by
  rw [wordK, pathProd_cons, piM_pow]

/-- The path weight of the four-block word, read from `j`. -/
theorem pw_word4 (t : Fin n → K) (k1 k2 k3 k4 : ℕ) (j : Fin n) :
    pw (wordK t k1 ++ wordK t k2 ++ wordK t k3 ++ wordK t k4) j =
      t j * t (j + ((2 * k1 + 1 : ℕ) : Fin n)) *
        t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) *
        t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n)) := by
  have e2 : j + ((wordK t k1 ++ wordK t k2).length : Fin n) =
      j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) := by
    rw [List.length_append, wordK_length, wordK_length]; push_cast; ring
  have e3 : j + ((wordK t k1 ++ wordK t k2 ++ wordK t k3).length : Fin n) =
      j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n) := by
    rw [List.length_append, List.length_append, wordK_length, wordK_length, wordK_length]
    push_cast; ring
  rw [pw_append, pw_append, pw_append, e3, e2, wordK_length, pw_wordK, pw_wordK, pw_wordK, pw_wordK]

omit [NeZero n] in
theorem word4_length (t : Fin n → K) (k1 k2 k3 k4 : ℕ) :
    (wordK t k1 ++ wordK t k2 ++ wordK t k3 ++ wordK t k4).length =
      4 + 2 * (k1 + k2 + k3 + k4) := by
  simp only [List.length_append, wordK_length]; ring

/-- One block factor `Dπ (c²π²)^k` scaled: `A k = c^{2k+1} • (Dπ π^{2k})`. -/
theorem shift_mul_sq_pow (t : Fin n → K) (c : K) (k : ℕ) :
    c • shift t * ((c • piM K n) ^ 2) ^ k = c ^ (2 * k + 1) • pathProd (wordK t k) := by
  rw [← pow_mul, smul_pow, smul_mul_smul_comm, pathProd_wordK, pow_succ', mul_comm c]

/-- The four-block product. -/
theorem four_block (t : Fin n → K) (c : K) (k1 k2 k3 k4 : ℕ) :
    (c ^ (2 * k1 + 1) • pathProd (wordK t k1)) * (c ^ (2 * k2 + 1) • pathProd (wordK t k2)) *
      (c ^ (2 * k3 + 1) • pathProd (wordK t k3)) * (c ^ (2 * k4 + 1) • pathProd (wordK t k4)) =
      c ^ ((2 * k1 + 1) + (2 * k2 + 1) + (2 * k3 + 1) + (2 * k4 + 1)) •
        pathProd (wordK t k1 ++ wordK t k2 ++ wordK t k3 ++ wordK t k4) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, pathProd_append, pathProd_append,
    pathProd_append]
  congr 1
  ring

/-- The squarefree coefficient of one trace word: nonzero only at total length `n`, where it is
`cⁿ` times the sum over the `n` cyclic starts of the product of the four marked `t`'s. -/
theorem coeff_sqf_trace_four_block (t : Fin n → K) (c : K) (k1 k2 k3 k4 : ℕ) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace
      ((c ^ (2 * k1 + 1) • pathProd (wordK t k1)) * (c ^ (2 * k2 + 1) • pathProd (wordK t k2)) *
        (c ^ (2 * k3 + 1) • pathProd (wordK t k3)) * (c ^ (2 * k4 + 1) • pathProd (wordK t k4)))) =
      if 4 + 2 * (k1 + k2 + k3 + k4) = n then
        c ^ n * ∑ j : Fin n, t j * t (j + ((2 * k1 + 1 : ℕ) : Fin n)) *
          t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) *
          t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n))
      else 0 := by
  rw [four_block, Matrix.trace_smul, MvPowerSeries.coeff_smul]
  split_ifs with h
  · rw [coeff_sqf_trace_pathProd _ (by rw [word4_length]; exact h)]
    have : (2 * k1 + 1) + (2 * k2 + 1) + (2 * k3 + 1) + (2 * k4 + 1) = n := by omega
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => pw_word4 t k1 k2 k3 k4 j
  · rw [coeff_sqf_trace_pathProd_of_ne _ (by rw [word4_length]; exact h), mul_zero]

/-- The scalar unit `ν = (1 - ρ²)⁻¹` (with `ρ = cⁿ ε₀⋯ε_{n-1}`) does not affect the squarefree
coefficient: `ν⁴ = 1 + ρ² G` and `ρ²` has degree `2n > n`. -/
theorem coeff_sqf_nu_pow_four_mul (c : K) (F : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (sqf n)
      (MvPowerSeries.invOfUnit (1 - (c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) ^ 2) 1 ^ 4 * F)
      = MvPowerSeries.coeff (sqf n) F := by
  set ρ : MvPowerSeries (Fin n) K := c ^ n • MvPowerSeries.monomial (sqf n) (1 : K) with hρ
  set ν : MvPowerSeries (Fin n) K := MvPowerSeries.invOfUnit (1 - ρ ^ 2) 1 with hν
  have hc : MvPowerSeries.constantCoeff (1 - ρ ^ 2) = ((1 : Kˣ) : K) := by
    rw [map_sub, map_one, map_pow, hρ, constantCoeff_smul_monomial_sqf, zero_pow two_ne_zero,
      sub_zero, Units.val_one]
  have hν1 : ν * (1 - ρ ^ 2) = 1 := MvPowerSeries.invOfUnit_mul _ _ hc
  have hν2 : ν = 1 + ρ ^ 2 * ν := by linear_combination hν1
  have hν4 : ν ^ 4 = 1 + ρ ^ 2 * (ν * (4 + 6 * (ρ ^ 2 * ν) + 4 * (ρ ^ 2 * ν) ^ 2 + (ρ ^ 2 * ν) ^ 3)) := by
    conv_lhs => rw [hν2]
    ring
  have hz : ∀ G : MvPowerSeries (Fin n) K, MvPowerSeries.coeff (sqf n) (ρ ^ 2 * G) = 0 := by
    intro G
    rw [hρ, smul_pow, smul_mul_assoc, MvPowerSeries.coeff_smul,
      sq (MvPowerSeries.monomial (sqf n) (1 : K)), mul_assoc, coeff_sqf_monomial_monomial_mul,
      mul_zero]
  rw [hν4, add_mul, one_mul, map_add, mul_assoc, hz, add_zero]

omit [NeZero n] in
theorem pow_four_eq {M : Type*} [Monoid M] (Z : M) : Z ^ 4 = Z * Z * Z * Z := by
  rw [pow_succ, pow_succ, pow_succ, pow_one]

omit [NeZero n] in
/-- Expansion of a fourfold product of one sum into a fourfold nested sum (ordered factors). -/
theorem sum_mul_four {M : Type*} [NonUnitalNonAssocSemiring M] {ι : Type*} (s : Finset ι)
    (f : ι → M) :
    (∑ k ∈ s, f k) * (∑ k ∈ s, f k) * (∑ k ∈ s, f k) * (∑ k ∈ s, f k) =
      ∑ k1 ∈ s, ∑ k2 ∈ s, ∑ k3 ∈ s, ∑ k4 ∈ s, f k1 * f k2 * f k3 * f k4 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [Finset.mul_sum s f (f k1 * f k2), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  rw [Finset.mul_sum]

/-- The four-index weight of the paper's `𝒬` (rotation invariant). -/
def quad (t : Fin n → K) (p : Tup n) : K := t p.1 * t p.2.1 * t p.2.2.1 * t p.2.2.2

omit [NeZero n] in
theorem quad_rot (t : Fin n → K) (p : Tup n) : quad t (rot n p) = quad t p := by
  obtain ⟨a, b, c, d⟩ := p
  simp only [quad, rot]
  ring

omit [NeZero n] in
theorem oddGapSum_eq (t : Fin n → K) : oddGapSum n t = ∑ p ∈ oddGapSets n, quad t p := rfl

/-- The combinatorial sum over words equals `4 ∑_{𝒬} ∏ t` (bijection + fourfold multiplicity),
written in the nested form produced by expanding `(∑ₖ Aₖ)⁴`. -/
theorem nested_sum_eq_four_oddGapSum (t : Fin n → K) :
    (∑ k1 ∈ Finset.range n, ∑ k2 ∈ Finset.range n, ∑ k3 ∈ Finset.range n, ∑ k4 ∈ Finset.range n,
      if 4 + 2 * (k1 + k2 + k3 + k4) = n then
        ∑ j : Fin n, t j * t (j + ((2 * k1 + 1 : ℕ) : Fin n)) *
          t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) *
          t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) + ((2 * k3 + 1 : ℕ) : Fin n))
      else 0) = 4 * oddGapSum n t := by
  have h := sum_Kset_eq_sum_cyc4 n (quad t)
  rw [sum_cyc4_eq_four_mul n (quad t) (quad_rot t), ← oddGapSum_eq, Finset.sum_product, Kset,
    Finset.sum_filter] at h
  simp only [Finset.sum_product] at h
  refine Eq.trans ?_ h
  rfl

/-- **Ordered coefficients of `Tr(L⁴)`** (`eq:cyclic-current-trace` ⟶ `eq:odd-gap-vertex`).
For even `n = 2m ≥ 4`, the coefficient of the squarefree monomial `ε₀ ⋯ ε_{n-1}` (one pion of
each label, in the cyclic order `0,1,…,n-1`) in `Tr(L⁴)` is
`64 cⁿ ∑_{(i₁<i₂<i₃<i₄) ∈ 𝒬_{2m}} t_{i₁} t_{i₂} t_{i₃} t_{i₄}`,
where `𝒬_{2m}` is the set of four positions with all cyclic gaps odd. -/
theorem coeff_sqf_trace_LM_pow_four (t : Fin n → K) (c : K) (hn : Even n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn ^ 4)) = 64 * c ^ n * oddGapSum n t := by
  rw [LM_eq]
  have hτ := trace_cayley_pow_four (Matrix.traceAddMonoidHom (Fin n) (MvPowerSeries (Fin n) K))
    (fun a b => Matrix.trace_mul_comm a b) (c • shift t) (upU c hn) (umU c)
  simp only [Matrix.traceAddMonoidHom_apply] at hτ
  rw [hτ, inv_upU_mul_umU, map_nsmul, Matrix.mul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul,
    coeff_sqf_nu_pow_four_mul, nsmul_eq_mul, Nat.cast_ofNat]
  -- expand `(∑ₖ Aₖ)⁴`
  rw [Finset.mul_sum]
  simp only [shift_mul_sq_pow]
  rw [pow_four_eq, sum_mul_four]
  simp only [Matrix.trace_sum, map_sum, coeff_sqf_trace_four_block]
  have h := nested_sum_eq_four_oddGapSum t
  calc 16 * ∑ k1 ∈ Finset.range n, ∑ k2 ∈ Finset.range n, ∑ k3 ∈ Finset.range n,
        ∑ k4 ∈ Finset.range n, (if 4 + 2 * (k1 + k2 + k3 + k4) = n then
          c ^ n * ∑ j : Fin n, t j * t (j + ((2 * k1 + 1 : ℕ) : Fin n)) *
            t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) *
            t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) +
              ((2 * k3 + 1 : ℕ) : Fin n))
          else 0)
      = 16 * (c ^ n * ∑ k1 ∈ Finset.range n, ∑ k2 ∈ Finset.range n, ∑ k3 ∈ Finset.range n,
        ∑ k4 ∈ Finset.range n, (if 4 + 2 * (k1 + k2 + k3 + k4) = n then
          ∑ j : Fin n, t j * t (j + ((2 * k1 + 1 : ℕ) : Fin n)) *
            t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n)) *
            t (j + ((2 * k1 + 1 : ℕ) : Fin n) + ((2 * k2 + 1 : ℕ) : Fin n) +
              ((2 * k3 + 1 : ℕ) : Fin n))
          else 0)) := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ = 64 * c ^ n * oddGapSum n t := by rw [h]; ring

end Model2

/-! ### F. The vertex `V_{φ,2m}`, its normalisation, and the count `|𝒬_{2m}|` -/

section Vertex

variable {K : Type*} [Field K]

/-- `eq:odd-gap-vertex`: `V_{φ,2m}(t) = (-1)^{m-2}/12 ∑_{𝒬_{2m}} t_{i₁} t_{i₂} t_{i₃} t_{i₄}`
(written for `n = 2m`, so `m - 2 = n/2 - 2`). -/
noncomputable def Vphi (n : ℕ) (t : Fin n → K) : K := (-1) ^ (n / 2 - 2) / 12 * oddGapSum n t

/-- Four pions: `V_{φ,4} = t₀ t₁ t₂ t₃ / 12` (the `H₃C₆` normalisation that fixes `λ`). -/
theorem Vphi_four (t : Fin 4 → K) : Vphi 4 t = t 0 * t 1 * t 2 * t 3 / 12 := by
  simp only [Vphi, oddGapSum, oddGapSets_four, Finset.sum_singleton]
  norm_num
  ring

/-- Six pions (`eq:six-pion-contact`): `V_{φ,6} = -(1/12) ∑_{r} t_r t_{r+1} t_{r+2} t_{r+3}`. -/
theorem Vphi_six (t : Fin 6 → K) :
    Vphi 6 t = -(∑ r : Fin 6, t r * t (r + 1) * t (r + 2) * t (r + 3)) / 12 := by
  rw [Fin.sum_univ_six]
  simp only [Vphi, oddGapSum, oddGapSets_six]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.isValue, Fin.reduceAdd]
  norm_num
  ring

/-- **Normalisation of the vertex.** With `c² = -a²` (the paper's `c = i a`) and `n = 2m ≥ 4`,
the ordered coefficient of `Tr(L⁴)` in the `t`-weight model equals
`768 a^{2m} V_{φ,2m}(t)`. Dividing by this common factor implements the seed normalization.
The physical derivative uses half these weights; its coefficient is proved separately in
`ChiralBridge`. The factor `a^{2m}` is stripped, and `(-1)^{m-2} = i^{2m}`. -/
theorem coeff_sqf_trace_LM_pow_four_eq_Vphi [CharZero K] {n : ℕ} [NeZero n] (t : Fin n → K) (c a : K)
    (hca : c ^ 2 = -a ^ 2) (hn : Even n) (h4 : 4 ≤ n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn ^ 4)) = 768 * a ^ n * Vphi n t := by
  rw [coeff_sqf_trace_LM_pow_four, Vphi]
  obtain ⟨m, hm⟩ := id hn
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hc : c ^ n = (-1) ^ k * a ^ n := by
    rw [hm, ← two_mul, pow_mul, hca, neg_pow, pow_add, neg_one_sq, mul_one, ← pow_mul]
  have he : n / 2 - 2 = k := by omega
  rw [hc, he]
  ring

/-- The vertex from the weight-model action: `V_{φ,2m}(t) = [Tr(L⁴)]_{ε₀⋯ε_{n-1}} / (768 a^{2m})`. -/
theorem Vphi_eq_coeff_div [CharZero K] {n : ℕ} [NeZero n] (t : Fin n → K) (c a : K)
    (hca : c ^ 2 = -a ^ 2) (ha : a ≠ 0) (hn : Even n) (h4 : 4 ≤ n) :
    Vphi n t = MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn ^ 4)) / (768 * a ^ n) := by
  rw [coeff_sqf_trace_LM_pow_four_eq_Vphi t c a hca hn h4]
  have h768 : (768 : K) * a ^ n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  field_simp

end Vertex

section Count

/-- `Kset (2m)` ↔ `Fin 4 →₀ ℕ` with sum `m - 2` (stars and bars): `|Kset (2m)| = C(m+1, 3)`. -/
theorem card_Kset (m : ℕ) (hm : 2 ≤ m) : (Kset (2 * m)).card = (m + 1).choose 3 := by
  classical
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin 4))) (m - 2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : (4 + (m - 2) - 1).choose (m - 2) = (m + 1).choose 3 := by
    have : 4 + (m - 2) - 1 = (m - 2) + 3 := by omega
    rw [this, Nat.choose_symm_add]
    congr 1
    omega
  rw [← h2, ← h]
  refine Finset.card_nbij'
    (fun k => Finsupp.equivFunOnFinite.symm ![k.1, k.2.1, k.2.2.1, k.2.2.2])
    (fun f => (f 0, f 1, f 2, f 3)) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨k1, k2, k3, k4⟩ := k
    rw [Finset.mem_coe, mem_Kset_iff] at hk
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [Fin.sum_univ_four]
    simp
    omega
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, Fin.sum_univ_four] at hf
    rw [Finset.mem_coe, mem_Kset_iff]
    omega
  · intro k _
    obtain ⟨k1, k2, k3, k4⟩ := k
    simp
  · intro f _
    ext x
    fin_cases x <;> simp

theorem card_oddGapSets_mul_four (m : ℕ) (hm : 2 ≤ m) :
    4 * (oddGapSets (2 * m)).card = 2 * m * (m + 1).choose 3 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [← card_cyc4_eq_four_mul, card_cyc4, card_Kset m hm, mul_comm]

theorem six_mul_choose_three (m : ℕ) (hm : 2 ≤ m) :
    6 * (m + 1).choose 3 = (m + 1) * m * (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h := Nat.choose_mul_factorial_mul_factorial (n := k + 3) (k := 3) (by omega)
  rw [show k + 3 - 3 = k by omega, show (3 : ℕ).factorial = 6 from rfl] at h
  have hf : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hf] at h
  have hk : 0 < k.factorial := Nat.factorial_pos k
  have := Nat.eq_of_mul_eq_mul_right hk h
  rw [show k + 2 + 1 = k + 3 from rfl, show k + 2 - 1 = k + 1 by omega]
  linarith

/-- **`eq:odd-gap-count`**: `|𝒬_{2m}| = (2m/4) C(m+1,3) = m²(m²-1)/12` for `m ≥ 2`, stated
without division as `12 |𝒬_{2m}| = m²(m² - 1)`. -/
theorem twelve_mul_card_oddGapSets (m : ℕ) (hm : 2 ≤ m) :
    12 * (oddGapSets (2 * m)).card = m ^ 2 * (m ^ 2 - 1) := by
  have h4 := card_oddGapSets_mul_four m hm
  have h6 := six_mul_choose_three m hm
  have hsq : m ^ 2 - 1 = (m + 1) * (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [hsq]
  calc 12 * (oddGapSets (2 * m)).card = 3 * (4 * (oddGapSets (2 * m)).card) := by ring
    _ = 3 * (2 * m * (m + 1).choose 3) := by rw [h4]
    _ = m * (6 * (m + 1).choose 3) := by ring
    _ = m * ((m + 1) * m * (m - 1)) := by rw [h6]
    _ = m ^ 2 * ((m + 1) * (m - 1)) := by ring

theorem card_oddGapSets_four : (oddGapSets 4).card = 1 := by rw [oddGapSets_four]; rfl

theorem card_oddGapSets_six : (oddGapSets 6).card = 6 := by rw [oddGapSets_six]; rfl

end Count

/-! ### G. The single-source tree sum `eq:alln-action` and its momentum homogeneity -/

section TreeSum

open CayleyTrees

/-- Ordered cuts of a word into an even number `r ≥ 4` of odd-length consecutive blocks (the
blocks attached to the unique source vertex). -/
def srcSplits {α : Type*} (w : List α) : List (List (List α)) :=
  (splits w).filter fun p => 4 ≤ p.length && p.length % 2 = 0 && p.all fun b => b.length % 2 = 1

/-- Exact semantics of `srcSplits`. -/
theorem mem_srcSplits_iff {α : Type*} {w : List α} {p : List (List α)} :
    p ∈ srcSplits w ↔
      p.flatten = w ∧ (∀ b ∈ p, b ≠ []) ∧ 4 ≤ p.length ∧ p.length % 2 = 0 ∧
        ∀ b ∈ p, b.length % 2 = 1 := by
  simp only [srcSplits, List.mem_filter, mem_splits_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  tauto

theorem nodup_srcSplits {α : Type*} (w : List α) : (srcSplits w).Nodup :=
  (nodup_splits w).filter _

theorem srcSplits_map {α β : Type*} (f : α → β) (w : List α) :
    srcSplits (w.map f) = (srcSplits w).map (List.map (List.map f)) := by
  rw [srcSplits, srcSplits, splits_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_def, List.length_map, List.all_map]

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- `t_B = s_{BP} = 2 B(P_B, P)` for a block `B` of pion momenta (`s_{ij} = 2B(kᵢ,kⱼ)` as in
`CayleyTrees`). -/
noncomputable def tBlock (P : V) (b : List V) : K := 2 * B (total b) P

/-- `V_{φ,r}` evaluated on a list of `r` block variables. -/
noncomputable def Vlist (ts : List K) : K := Vphi ts.length fun i => ts.getD i 0

/-- **`eq:alln-action`**, implemented literally: for the word `w` of `n` pions and source
momentum `P`,
`A(w;P) = ∑_{j<n} ∑_{w_j = B₁⋯B_r ∈ srcSplits (w.rotate j)} (1/r) V_{φ,r}(t_{B₁},…,t_{B_r}) ∏ⱼ J(Bⱼ)`,
with `J = CayleyTrees.curr` the proved Cayley current. The weight `1/r` compensates the `r`
rotations that place a cut at the start of the word; this overcount statement is *not* proved
here (see the report). -/
noncomputable def treeSum (P : V) (w : List V) : K :=
  ((List.range w.length).map fun j =>
    ((srcSplits (w.rotate j)).map fun p =>
      (1 / (p.length : K)) * Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod).sum).sum

omit [Field K] in
theorem oddGapSum_mul {R : Type*} [CommSemiring R] (n : ℕ) (a : R) (t : Fin n → R) :
    oddGapSum n (fun i => a * t i) = a ^ 4 * oddGapSum n t := by
  simp only [oddGapSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem Vphi_mul (n : ℕ) (a : K) (t : Fin n → K) :
    Vphi n (fun i => a * t i) = a ^ 4 * Vphi n t := by
  unfold Vphi
  rw [oddGapSum_mul]
  ring

theorem Vphi_cast {n n' : ℕ} (h : n = n') (t : Fin n' → K) :
    Vphi n' t = Vphi n fun i => t (Fin.cast h i) := by
  subst h; rfl

theorem Vlist_map_mul {α : Type*} (a : K) (g : α → K) (l : List α) :
    Vlist (l.map fun x => a * g x) = a ^ 4 * Vlist (l.map g) := by
  unfold Vlist
  have h : (l.map g).length = (l.map fun x => a * g x).length := by
    rw [List.length_map, List.length_map]
  rw [Vphi_cast h, ← Vphi_mul]
  congr 1
  funext i
  simp only [Fin.val_cast]
  have hi : (i : ℕ) < (l.map fun x => a * g x).length := by rw [← h]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ i.isLt, List.getElem_map,
    List.getElem_map]

theorem tBlock_scale (a : K) (P : V) (b : List V) :
    tBlock B (a • P) (b.map fun x => a • x) = a ^ 2 * tBlock B P b := by
  unfold tBlock
  rw [show (b.map fun x => a • x) = scale a b from rfl, total_scale]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Momentum homogeneity of degree eight.** Under the simultaneous scaling `P ↦ aP`,
`kᵢ ↦ a kᵢ` (`a ≠ 0`), every block variable `t_B = 2B(P_B,P)` scales by `a²`, the quartic vertex
`V_{φ,r}` by `a⁸`, and every Cayley current `J(B)` is invariant (`CayleyTrees.curr_scale`), so
`A(aw; aP) = a⁸ A(w;P)`. (Scaling `P` alone would count only `a⁴` from the vertex.) -/
theorem treeSum_scale {a : K} (ha : a ≠ 0) (P : V) (w : List V) :
    treeSum B (a • P) (scale a w) = a ^ 8 * treeSum B P w := by
  unfold treeSum
  rw [← List.sum_map_mul_left, scale, List.length_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [← List.map_rotate, srcSplits_map, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hc : ∀ b : List V, curr B (b.map fun x => a • x) = curr B b := fun b => curr_scale B ha b
  simp only [Function.comp_def, List.length_map, List.map_map, tBlock_scale, hc]
  rw [Vlist_map_mul]
  ring

end TreeSum

/-! ### H. The direct ordered expansion (`eq:chiral-vertex`)

Expanding both inverses in `L = 2 (1+cπ)⁻¹ (c Dπ) (1-cπ)⁻¹` as geometric series gives
`L = 2 ∑_{u,v} (-c)^u c^{v+1} π^u (Dπ) π^v`; a trace word in `L⁴` is then an ordered cut of the
pion word into four nonempty blocks, each contributing the alternating sum `∑_j (-1)^{j-1} t_{B_j}`.
We prove the resulting coefficient formula for `Tr(L⁴)` and, comparing with Section E, the
equivalence of the two expansions. -/

section BlockForm

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- The word `π^u (Dπ) π^v` as a coefficient list. -/
def blockWord (t : Fin n → K) (u v : ℕ) : List (Fin n → K) :=
  List.replicate u (fun _ => (1 : K)) ++ t :: List.replicate v (fun _ => (1 : K))

omit [NeZero n] in
theorem blockWord_length (t : Fin n → K) (u v : ℕ) : (blockWord t u v).length = u + v + 1 := by
  simp only [blockWord, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem pw_blockWord (t : Fin n → K) (u v : ℕ) (j : Fin n) :
    pw (blockWord t u v) j = t (j + (u : Fin n)) := by
  rw [blockWord, pw_append, pw_replicate_one, List.length_replicate, pw_cons, pw_replicate_one,
    one_mul, mul_one]

theorem pathProd_blockWord (t : Fin n → K) (u v : ℕ) :
    pathProd (blockWord t u v) = piM K n ^ u * shift t * piM K n ^ v := by
  rw [blockWord, pathProd_append, pathProd_cons, piM_pow, piM_pow, mul_assoc]

/-- One block factor: `(-(cπ))^u (c Dπ) (cπ)^v = ((-c)^u c c^v) • (π^u Dπ π^v)`. -/
theorem block_factor (t : Fin n → K) (c : K) (u v : ℕ) :
    (-(c • piM K n)) ^ u * (c • shift t) * (c • piM K n) ^ v =
      ((-c) ^ u * c * c ^ v) • pathProd (blockWord t u v) := by
  rw [← neg_smul, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, pathProd_blockWord]

theorem inv_upU_val (c : K) (hn : Even n) :
    ((upU c hn)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val =
      MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 •
        ∑ u ∈ Finset.range n, (-(c • piM K n)) ^ u := rfl

theorem inv_umU_val (c : K) :
    ((umU c)⁻¹ : (Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))ˣ).val =
      MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 •
        ∑ v ∈ Finset.range n, (c • piM K n) ^ v := rfl

/-- `L = 2 ν₁² • ((∑ᵤ (-(cπ))^u) (c Dπ) (∑ᵥ (cπ)^v))` with `ν₁ = (1 - cⁿ ε₀⋯ε_{n-1})⁻¹`. -/
theorem LM_eq_block (t : Fin n → K) (c : K) (hn : Even n) :
    LM t c hn = 2 * ((MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 *
      MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1) •
        ((∑ u ∈ Finset.range n, (-(c • piM K n)) ^ u) * (c • shift t) *
          ∑ v ∈ Finset.range n, (c • piM K n) ^ v)) := by
  rw [LM_eq, inv_upU_val, inv_umU_val]
  congr 1
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Matrices all of whose entries have zero constant term. -/
def ZeroConst (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) : Prop :=
  ∀ i j, MvPowerSeries.constantCoeff (M i j) = 0

theorem zeroConst_shift (t : Fin n → K) : ZeroConst (shift t) := by
  intro i j
  simp only [shift]
  split_ifs
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_X, if_neg, mul_zero]
    intro h
    have := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp at this
  · exact map_zero _

omit [NeZero n] in
theorem zeroConst_smul (a : K) {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)}
    (h : ZeroConst M) : ZeroConst (a • M) := by
  intro i j
  rw [Matrix.smul_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h, mul_zero]

omit [NeZero n] in
theorem zeroConst_mul_right {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)}
    (N : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)) (h : ZeroConst M) :
    ZeroConst (M * N) := by
  intro i j
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h, zero_mul]

omit [NeZero n] in
theorem zeroConst_mul_left (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K))
    {N : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)} (h : ZeroConst N) :
    ZeroConst (M * N) := by
  intro i j
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h, mul_zero]

omit [NeZero n] in
theorem zeroConst_pow_succ {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)}
    (h : ZeroConst M) (k : ℕ) : ZeroConst (M ^ (k + 1)) := by
  rw [pow_succ]
  exact zeroConst_mul_left _ h

omit [NeZero n] in
theorem constantCoeff_trace_eq_zero {M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K)}
    (h : ZeroConst M) : MvPowerSeries.constantCoeff (Matrix.trace M) = 0 := by
  rw [Matrix.trace, map_sum]
  exact Finset.sum_eq_zero fun i _ => h i i

/-- The scalar unit `ν₁ = (1 - ρ)⁻¹`, `ρ = cⁿ ε₀⋯ε_{n-1}`, does not affect the squarefree
coefficient of a series with zero constant term: `ν₁^k = 1 + ρ G` and `[ρ G F]_{sqf} = [G F]_0 = 0`. -/
theorem coeff_sqf_nu1_pow_mul (c : K) (k : ℕ) (F : MvPowerSeries (Fin n) K)
    (hF : MvPowerSeries.constantCoeff F = 0) :
    MvPowerSeries.coeff (sqf n)
      (MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 ^ k * F) =
      MvPowerSeries.coeff (sqf n) F := by
  set ρ : MvPowerSeries (Fin n) K := c ^ n • MvPowerSeries.monomial (sqf n) (1 : K) with hρ
  set ν : MvPowerSeries (Fin n) K := MvPowerSeries.invOfUnit (1 - ρ) 1 with hν
  have hc : MvPowerSeries.constantCoeff (1 - ρ) = ((1 : Kˣ) : K) := by
    rw [map_sub, map_one, hρ, constantCoeff_smul_monomial_sqf, sub_zero, Units.val_one]
  have hν1 : ν * (1 - ρ) = 1 := MvPowerSeries.invOfUnit_mul _ _ hc
  obtain ⟨G, hG⟩ := sub_dvd_pow_sub_pow ν 1 k
  rw [one_pow] at hG
  have hν2 : ν - 1 = ρ * ν := by linear_combination hν1
  have hk : ν ^ k = 1 + ρ * (ν * G) := by linear_combination hG + G * hν2
  rw [hk, add_mul, one_mul, map_add, mul_assoc, hρ, smul_mul_assoc, MvPowerSeries.coeff_smul,
    coeff_sqf_monomial_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hF, mul_zero,
    mul_zero, add_zero]

/-- The block length `r = u + v + 1`. -/
def blen (x : ℕ × ℕ) : ℕ := x.1 + x.2 + 1

/-- One scaled block `A x = ((-c)^u c c^v) • (π^u Dπ π^v)`. -/
noncomputable def blockA (t : Fin n → K) (c : K) (x : ℕ × ℕ) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  ((-c) ^ x.1 * c * c ^ x.2) • pathProd (blockWord t x.1 x.2)

theorem block_expand (t : Fin n → K) (c : K) :
    (∑ u ∈ Finset.range n, (-(c • piM K n)) ^ u) * (c • shift t) *
      ∑ v ∈ Finset.range n, (c • piM K n) ^ v =
      ∑ x ∈ Finset.range n ×ˢ Finset.range n, blockA t c x := by
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [blockA, block_factor]

omit [NeZero n] in
/-- Word length of the four-block word. -/
theorem blockWord4_length (t : Fin n → K) (x1 x2 x3 x4 : ℕ × ℕ) :
    (blockWord t x1.1 x1.2 ++ blockWord t x2.1 x2.2 ++ blockWord t x3.1 x3.2 ++
      blockWord t x4.1 x4.2).length = blen x1 + blen x2 + blen x3 + blen x4 := by
  simp only [List.length_append, blockWord_length, blen]

/-- Path weight of the four-block word from `j`: the marked `t`'s sit at `j + u₁`,
`j + r₁ + u₂`, `j + r₁ + r₂ + u₃`, `j + r₁ + r₂ + r₃ + u₄`. -/
theorem pw_blockWord4 (t : Fin n → K) (x1 x2 x3 x4 : ℕ × ℕ) (j : Fin n) :
    pw (blockWord t x1.1 x1.2 ++ blockWord t x2.1 x2.2 ++ blockWord t x3.1 x3.2 ++
      blockWord t x4.1 x4.2) j =
      t (j + ((0 + x1.1 : ℕ) : Fin n)) * t (j + ((blen x1 + x2.1 : ℕ) : Fin n)) *
        t (j + ((blen x1 + blen x2 + x3.1 : ℕ) : Fin n)) *
        t (j + ((blen x1 + blen x2 + blen x3 + x4.1 : ℕ) : Fin n)) := by
  have e1 : j + ((blockWord t x1.1 x1.2).length : Fin n) + (x2.1 : Fin n) =
      j + ((blen x1 + x2.1 : ℕ) : Fin n) := by
    rw [blockWord_length, blen]; push_cast; ring
  have e2 : j + ((blockWord t x1.1 x1.2 ++ blockWord t x2.1 x2.2).length : Fin n) + (x3.1 : Fin n) =
      j + ((blen x1 + blen x2 + x3.1 : ℕ) : Fin n) := by
    rw [List.length_append, blockWord_length, blockWord_length, blen, blen]; push_cast; ring
  have e3 : j + ((blockWord t x1.1 x1.2 ++ blockWord t x2.1 x2.2 ++
      blockWord t x3.1 x3.2).length : Fin n) + (x4.1 : Fin n) =
      j + ((blen x1 + blen x2 + blen x3 + x4.1 : ℕ) : Fin n) := by
    rw [List.length_append, List.length_append, blockWord_length, blockWord_length,
      blockWord_length, blen, blen, blen]; push_cast; ring
  rw [pw_append, pw_append, pw_append, pw_blockWord, pw_blockWord, pw_blockWord, pw_blockWord,
    e1, e2, e3, Nat.zero_add]

/-- The squarefree coefficient of one four-block trace word. -/
theorem coeff_sqf_trace_blockA4 (t : Fin n → K) (c : K) (x1 x2 x3 x4 : ℕ × ℕ) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (blockA t c x1 * blockA t c x2 * blockA t c x3 *
      blockA t c x4)) =
      if blen x1 + blen x2 + blen x3 + blen x4 = n then
        (-1) ^ (x1.1 + x2.1 + x3.1 + x4.1) * c ^ n *
          ∑ j : Fin n, t (j + ((0 + x1.1 : ℕ) : Fin n)) * t (j + ((blen x1 + x2.1 : ℕ) : Fin n)) *
            t (j + ((blen x1 + blen x2 + x3.1 : ℕ) : Fin n)) *
            t (j + ((blen x1 + blen x2 + blen x3 + x4.1 : ℕ) : Fin n))
      else 0 := by
  simp only [blockA]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, ← pathProd_append,
    ← pathProd_append, ← pathProd_append, Matrix.trace_smul, MvPowerSeries.coeff_smul]
  split_ifs with h
  · rw [coeff_sqf_trace_pathProd _ (by rw [blockWord4_length]; exact h)]
    have hs : (-c) ^ x1.1 * c * c ^ x1.2 * ((-c) ^ x2.1 * c * c ^ x2.2) *
        ((-c) ^ x3.1 * c * c ^ x3.2) * ((-c) ^ x4.1 * c * c ^ x4.2) =
        (-1) ^ (x1.1 + x2.1 + x3.1 + x4.1) * c ^ (blen x1 + blen x2 + blen x3 + blen x4) := by
      rw [neg_pow c x1.1, neg_pow c x2.1, neg_pow c x3.1, neg_pow c x4.1]
      simp only [blen]
      ring
    rw [hs, h]
    congr 1
    exact Finset.sum_congr rfl fun j _ => pw_blockWord4 t x1 x2 x3 x4 j
  · rw [coeff_sqf_trace_pathProd_of_ne _ (by rw [blockWord4_length]; exact h), mul_zero]

omit [NeZero n] in
/-- Expansion of a product of four sums into a fourfold nested sum (ordered factors). -/
theorem sum_mul_four' {M : Type*} [NonUnitalNonAssocSemiring M] {ι : Type*}
    (s1 s2 s3 s4 : Finset ι) (f1 f2 f3 f4 : ι → M) :
    (∑ k ∈ s1, f1 k) * (∑ k ∈ s2, f2 k) * (∑ k ∈ s3, f3 k) * (∑ k ∈ s4, f4 k) =
      ∑ k1 ∈ s1, ∑ k2 ∈ s2, ∑ k3 ∈ s3, ∑ k4 ∈ s4, f1 k1 * f2 k2 * f3 k3 * f4 k4 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [Finset.mul_sum s3 f3 (f1 k1 * f2 k2), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  rw [Finset.mul_sum]

/-- Compositions of `n` into four positive parts `r₁ + r₂ + r₃ + r₄ = n`. -/
def comps4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1)).filter fun r =>
      1 ≤ r.1 ∧ 1 ≤ r.2.1 ∧ 1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2 ∧ r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = n

omit [NeZero n] in
theorem mem_comps4_iff (r1 r2 r3 r4 : ℕ) : (r1, r2, r3, r4) ∈ comps4 n ↔
    1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ r4 ∧ r1 + r2 + r3 + r4 = n := by
  simp only [comps4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The alternating block sum `∑_{u<r} (-1)^u t_{j+s+u}` of a block of length `r` starting at
offset `s` from the cyclic start `j` (`∑_{j=1}^{|B|} (-1)^{j-1} t_{B_j}` in the paper). -/
noncomputable def altSum (t : Fin n → K) (j : Fin n) (s r : ℕ) : K :=
  ∑ u ∈ Finset.range r, (-1) ^ u * t (j + ((s + u : ℕ) : Fin n))

/-- **`eq:chiral-vertex` ordered block sum**: `∑_{cyclic starts j} ∑_{r₁+r₂+r₃+r₄=n, rᵢ≥1}
∏_{i=1}^4 (alternating sum of block i)`. -/
noncomputable def blockSum (t : Fin n → K) : K :=
  ∑ j : Fin n, ∑ r ∈ comps4 n,
    altSum t j 0 r.1 * altSum t j r.1 r.2.1 * altSum t j (r.1 + r.2.1) r.2.2.1 *
      altSum t j (r.1 + r.2.1 + r.2.2.1) r.2.2.2

omit [NeZero n] in
/-- The four blocks `(uᵢ, vᵢ)` with total length `n` are exactly the compositions `rᵢ = uᵢ+vᵢ+1`
together with the positions `uᵢ < rᵢ` of the differentiated field. -/
theorem sum_blocks_eq_sum_comps4 {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    (∑ x1 ∈ Finset.range n ×ˢ Finset.range n, ∑ x2 ∈ Finset.range n ×ˢ Finset.range n,
      ∑ x3 ∈ Finset.range n ×ˢ Finset.range n, ∑ x4 ∈ Finset.range n ×ˢ Finset.range n,
        if blen x1 + blen x2 + blen x3 + blen x4 = n then
          G x1.1 x2.1 x3.1 x4.1 (blen x1) (blen x2) (blen x3) (blen x4) else 0) =
      ∑ r ∈ comps4 n, ∑ u1 ∈ Finset.range r.1, ∑ u2 ∈ Finset.range r.2.1,
        ∑ u3 ∈ Finset.range r.2.2.1, ∑ u4 ∈ Finset.range r.2.2.2,
          G u1 u2 u3 u4 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  classical
  set s2 := Finset.range n ×ˢ Finset.range n with hs2
  -- nested sums as one sum over the product, then restrict to the length-`n` words
  have hL : (∑ x1 ∈ s2, ∑ x2 ∈ s2, ∑ x3 ∈ s2, ∑ x4 ∈ s2,
      if blen x1 + blen x2 + blen x3 + blen x4 = n then
        G x1.1 x2.1 x3.1 x4.1 (blen x1) (blen x2) (blen x3) (blen x4) else 0) =
      ∑ x ∈ (s2 ×ˢ s2 ×ˢ s2 ×ˢ s2).filter
        (fun x => blen x.1 + blen x.2.1 + blen x.2.2.1 + blen x.2.2.2 = n),
        G x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1 (blen x.1) (blen x.2.1) (blen x.2.2.1)
          (blen x.2.2.2) := by
    rw [Finset.sum_filter]
    simp only [Finset.sum_product]
  rw [hL]
  -- fibre over the composition `(r₁, r₂, r₃, r₄)`
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (blen x.1, blen x.2.1, blen x.2.2.1,
    blen x.2.2.2)) (t := comps4 n) (fun x hx => by
      obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, ⟨u4, v4⟩⟩ := x
      rw [Finset.mem_filter] at hx
      rw [mem_comps4_iff]
      simp only [blen] at hx ⊢
      omega)]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨r1, r2, r3, r4⟩ := r
  rw [mem_comps4_iff] at hr
  -- the fibre is the product of the ranges of the marks
  have hfib : ∑ x ∈ ((s2 ×ˢ s2 ×ˢ s2 ×ˢ s2).filter
      (fun x => blen x.1 + blen x.2.1 + blen x.2.2.1 + blen x.2.2.2 = n)).filter
        (fun x => (blen x.1, blen x.2.1, blen x.2.2.1, blen x.2.2.2) = (r1, r2, r3, r4)),
        G x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1 (blen x.1) (blen x.2.1) (blen x.2.2.1) (blen x.2.2.2) =
      ∑ u ∈ Finset.range r1 ×ˢ Finset.range r2 ×ˢ Finset.range r3 ×ˢ Finset.range r4,
        G u.1 u.2.1 u.2.2.1 u.2.2.2 r1 r2 r3 r4 := by
    refine Finset.sum_nbij' (fun x => (x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1))
      (fun u => ((u.1, r1 - 1 - u.1), (u.2.1, r2 - 1 - u.2.1), (u.2.2.1, r3 - 1 - u.2.2.1),
        (u.2.2.2, r4 - 1 - u.2.2.2))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, ⟨u4, v4⟩⟩ := x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hs2, blen,
        Prod.mk.injEq] at hx ⊢
      omega
    · intro u hu
      obtain ⟨u1, u2, u3, u4⟩ := u
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hs2, blen,
        Prod.mk.injEq] at hu ⊢
      omega
    · intro x hx
      obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, ⟨u4, v4⟩⟩ := x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hs2, blen,
        Prod.mk.injEq] at hx
      simp only [Prod.mk.injEq, true_and]
      omega
    · intro u hu
      obtain ⟨u1, u2, u3, u4⟩ := u
      rfl
    · intro x hx
      obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, ⟨u4, v4⟩⟩ := x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hs2, blen,
        Prod.mk.injEq] at hx
      obtain ⟨-, h1, h2, h3, h4⟩ := hx
      simp only [blen]
      rw [h1, h2, h3, h4]
  rw [hfib]
  simp only [Finset.sum_product]

/-- **Ordered coefficients of `Tr(L⁴)`, block form (`eq:chiral-vertex`).** The coefficient of the
squarefree monomial in `Tr(L⁴)` is `16 cⁿ` times the sum over cyclic starts and ordered cuts into
four nonempty blocks of the product of the four alternating block sums. -/
theorem coeff_sqf_trace_LM_pow_four_block (t : Fin n → K) (c : K) (hn : Even n) :
    MvPowerSeries.coeff (sqf n) (Matrix.trace (LM t c hn ^ 4)) = 16 * c ^ n * blockSum t := by
  rw [LM_eq_block]
  set ν : MvPowerSeries (Fin n) K :=
    MvPowerSeries.invOfUnit (1 - c ^ n • MvPowerSeries.monomial (sqf n) (1 : K)) 1 with hν
  set Bm := (∑ u ∈ Finset.range n, (-(c • piM K n)) ^ u) * (c • shift t) *
    ∑ v ∈ Finset.range n, (c • piM K n) ^ v with hBm
  have hZ : ZeroConst (Bm ^ 4) := by
    refine zeroConst_pow_succ ?_ 3
    exact zeroConst_mul_right _ (zeroConst_mul_left _ (zeroConst_smul c (zeroConst_shift t)))
  have h16 : (2 * ((ν * ν) • Bm)) ^ 4 = (16 : ℕ) • ((ν * ν) ^ 4 • Bm ^ 4) := by
    rw [(Commute.ofNat_left 2 _).mul_pow, smul_pow, nsmul_eq_mul]; norm_num
  rw [h16, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat, show (ν * ν) ^ 4 = ν ^ 8 by ring, coeff_sqf_nu1_pow_mul c 8 _ (constantCoeff_trace_eq_zero hZ),
    hBm, block_expand, pow_four_eq, sum_mul_four]
  simp only [Matrix.trace_sum, map_sum, coeff_sqf_trace_blockA4]
  rw [sum_blocks_eq_sum_comps4 (fun u1 u2 u3 u4 r1 r2 r3 r4 => (-1) ^ (u1 + u2 + u3 + u4) * c ^ n *
    ∑ j : Fin n, t (j + ((0 + u1 : ℕ) : Fin n)) * t (j + ((r1 + u2 : ℕ) : Fin n)) *
      t (j + ((r1 + r2 + u3 : ℕ) : Fin n)) * t (j + ((r1 + r2 + r3 + u4 : ℕ) : Fin n)))]
  rw [blockSum, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), mul_assoc,
    Finset.mul_sum _ _ (c ^ n)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [altSum]
  simp only [sum_mul_four']
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun u2 _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun u3 _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun u4 _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pow_add]
  ring

/-- **Equivalence of the two expansions** (`eq:odd-gap-vertex` ⇔ `eq:chiral-vertex`), obtained by
computing the same action coefficient twice (`c = 1`): `16 · blockSum = 64 · oddGapSum`. -/
theorem sixteen_mul_blockSum (t : Fin n → K) (hn : Even n) :
    (16 : K) * blockSum t = 64 * oddGapSum n t := by
  have h1 := coeff_sqf_trace_LM_pow_four_block t 1 hn
  have h2 := coeff_sqf_trace_LM_pow_four t 1 hn
  rw [one_pow, mul_one] at h1 h2
  rw [← h1, h2]

theorem blockSum_eq_four_oddGapSum {F : Type*} [Field F] [CharZero F] (t : Fin n → F)
    (hn : Even n) : blockSum t = 4 * oddGapSum n t := by
  have h := sixteen_mul_blockSum t hn
  have h16 : (16 : F) ≠ 0 := by norm_num
  have : (16 : F) * blockSum t = 16 * (4 * oddGapSum n t) := by rw [h]; ring
  exact mul_left_cancel₀ h16 this

/-- **`eq:chiral-vertex`** in the paper's normalisation:
`V_{φ,2m} = (-1)^{m-2}/48 ∑_{cyc} ∑_{r₁+⋯+r₄=2m, rᵢ≥1} ∏_B (∑_j (-1)^{j-1} t_{B_j})`, equivalent to
`eq:odd-gap-vertex` (`Vphi`). -/
theorem Vphi_eq_blockSum {F : Type*} [Field F] [CharZero F] (t : Fin n → F) (hn : Even n) :
    Vphi n t = (-1) ^ (n / 2 - 2) / 48 * blockSum t := by
  rw [Vphi, blockSum_eq_four_oddGapSum t hn]
  ring

end BlockForm

end YMEYM.ChiralAction
