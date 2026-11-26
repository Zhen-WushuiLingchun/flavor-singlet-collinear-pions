import YMEYM.DiskShiftFamily

/-!
# The disk-side degree bound `hdeg` of the shifted disk source

This module is the disk-side mirror of `YMEYM.SourceShiftNumerator.shiftNumer_natDegree_le`.
The scalar variable is the complex shift parameter `z` of the conserved rescaling
`p_i ↦ (1 - a_i z) p_i` carried by the frozen `YMEYM.ChiralShift.shifted`, and the actual object
studied is the frozen `YMEYM.DiskShiftFamily.diskAz`, i.e. the actual general-`n` disk source
`DiskSource.diskSource` (through `DiskSourceRelabel.diskSourceOf`) of the shifted configuration.

## Contents

* `PeriodDegree F d`: every member of the polynomial period family has total degree at most `d`
  in the free Mandelstam indeterminates.
* `DiskLeadingRegular G p a`: leading regularity of every *shifted* amputated disk word, in exactly
  the shape required by the frozen `CayleyDegree.numerator_degree`.
* `P2of_intDegree_le`: the evaluated period family has `intDegree ≤ 2 * d` when the Mandelstam
  table has entries of `intDegree ≤ 2`.
* `mandelstam_intDegree_le`, `q_intDegree_le`, `E_intDegree_le`, `K1row_intDegree_le`,
  `K3row_intDegree_le`: the degree bookkeeping of the frozen master kernel rows.
* `Cvec_intDegree_le`: the actual Cayley vector of a basis column is quadratic at worst.
* `diskSourceCanonical_intDegree_le`, `diskAz_intDegree_le`: the degree-eight bound for the actual
  shifted disk source (paper v1.14, `eq:soft-degree-count`: `K₃` is cubic in `s`, `K₁ P₂` is linear
  times quadratic, `C` is linear in `s`).
* `hdeg_of_hrep`: the obligation field `hdeg` of `DiskShiftFamily.DiskShiftInputs`, derived from its
  field `hrep` together with `PeriodDegree F 2` and `DiskLeadingRegular G p a`.
* `regularRepresentative_totalDegree_le`, `exists_extends6_periodDegree`: consistency of
  `PeriodDegree · 2` with the frozen six-input pin `DiskShiftFamily.Extends6`.

**No hypothesis anywhere in this module asserts a value, a degree, a residue or a regularity of
`diskAz`, of the disk numerator or of the Cayley vectors.**  The hypotheses are: a total-degree
bound on the *polynomial* period family (`hF`), nonvanishing quadratic leading channel norms of the
*shifted momenta* (`hreg`), and the defining equation of the numerator (`hrep`).

Paper v1.14: `eq:soft-degree-count`, disk side.
-/

set_option autoImplicit false

namespace YMEYM.DiskShiftDegree

open scoped Polynomial

noncomputable section

/-! ### A. Elementary `RatFunc.intDegree` bookkeeping -/

section RatFunAux

variable {K : Type*} [Field K]

/-- A constant has degree at most zero. -/
theorem C_degree_le (c : K) : (RatFunc.C c).intDegree ≤ 0 :=
  le_of_eq (RatFunc.intDegree_C c)

theorem two_degree : ((2 : RatFunc K)).intDegree = 0 := by
  have he : (2 : RatFunc K) = RatFunc.C (2 : K) := by simp [map_ofNat]
  rw [he, RatFunc.intDegree_C]

theorem two_degree_le : ((2 : RatFunc K)).intDegree ≤ 0 := le_of_eq two_degree

theorem six_degree : ((6 : RatFunc K)).intDegree = 0 := by
  have he : (6 : RatFunc K) = RatFunc.C (6 : K) := by simp [map_ofNat]
  rw [he, RatFunc.intDegree_C]

theorem six_degree_le : ((6 : RatFunc K)).intDegree ≤ 0 := le_of_eq six_degree

theorem half_degree_le : ((1 / 2 : RatFunc K)).intDegree ≤ 0 := by
  have he : (1 / 2 : RatFunc K) = RatFunc.C (1 / 2 : K) := by simp [map_ofNat]
  rw [he, RatFunc.intDegree_C]

theorem sixth_degree_le : ((1 / 6 : RatFunc K)).intDegree ≤ 0 := by
  have he : (1 / 6 : RatFunc K) = RatFunc.C (1 / 6 : K) := by simp [map_ofNat]
  rw [he, RatFunc.intDegree_C]

theorem intCast_degree_le (z : ℤ) : ((z : RatFunc K)).intDegree ≤ 0 := by
  have he : (z : RatFunc K) = RatFunc.C (z : K) := by simp
  rw [he, RatFunc.intDegree_C]

theorem negOnePow_degree_le (l : ℕ) : (((-1 : RatFunc K)) ^ l).intDegree ≤ 0 := by
  have he : ((-1 : RatFunc K)) ^ l = RatFunc.C ((-1 : K) ^ l) := by simp
  rw [he, RatFunc.intDegree_C]

theorem neg_degree_le {x : RatFunc K} {d : ℤ} (hx : x.intDegree ≤ d) : (-x).intDegree ≤ d := by
  rwa [RatFunc.intDegree_neg]

theorem sub_degree_le {x y : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hx : x.intDegree ≤ d)
    (hy : y.intDegree ≤ d) : (x - y).intDegree ≤ d := by
  rw [sub_eq_add_neg]
  exact CayleyDegree.add_degree_le hd hx (neg_degree_le hy)

/-- Division by an element of degree exactly zero (a nonzero constant in the applications). -/
theorem div_degree_le {x c : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hx : x.intDegree ≤ d)
    (hc : c.intDegree = 0) : (x / c).intDegree ≤ d := by
  have hinv : (c⁻¹).intDegree ≤ 0 := by
    rw [RatFunc.intDegree_inv, hc]
    omega
  have h := CayleyDegree.mul_degree_le (x := x) (y := c⁻¹) (a := d) (b := 0) (by omega) hx hinv
  rw [div_eq_mul_inv]
  simpa using h

theorem pow_degree_le {x : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hx : x.intDegree ≤ d) :
    ∀ n : ℕ, (x ^ n).intDegree ≤ (n : ℤ) * d
  | 0 => by simp
  | (n + 1) => by
    have ih := pow_degree_le hd hx n
    have hn : (0 : ℤ) ≤ (n : ℤ) * d := mul_nonneg (Int.natCast_nonneg n) hd
    have h := CayleyDegree.mul_degree_le (x := x ^ n) (y := x) (a := (n : ℤ) * d) (b := d)
      (by omega) ih hx
    rw [pow_succ]
    refine h.trans (le_of_eq ?_)
    push_cast
    ring

theorem sq_degree_le {x : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hx : x.intDegree ≤ d) :
    (x ^ 2).intDegree ≤ 2 * d := by
  refine (pow_degree_le hd hx 2).trans (le_of_eq ?_)
  norm_num

theorem cube_degree_le {x : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hx : x.intDegree ≤ d) :
    (x ^ 3).intDegree ≤ 3 * d := by
  refine (pow_degree_le hd hx 3).trans (le_of_eq ?_)
  norm_num

/-- A monomial in a table of degree-at-most-two entries has degree at most twice its exponent
sum. -/
theorem monomial_degree_le {s : ℕ → ℕ → RatFunc K} (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (t : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℕ) :
    (∏ i ∈ t, (s i.1 i.2) ^ (e i)).intDegree ≤ 2 * ((∑ i ∈ t, e i : ℕ) : ℤ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : ((s i.1 i.2) ^ (e i)).intDegree ≤ 2 * ((e i : ℕ) : ℤ) := by
      refine (pow_degree_le (by norm_num : (0 : ℤ) ≤ 2) (hs i.1 i.2) (e i)).trans (le_of_eq ?_)
      ring
    have hi1 : (0 : ℤ) ≤ ((e i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hi2 : (0 : ℤ) ≤ ((∑ j ∈ t, e j : ℕ) : ℤ) := Int.natCast_nonneg _
    refine (CayleyDegree.mul_degree_le (by omega) h1 ih).trans (le_of_eq ?_)
    push_cast
    ring

end RatFunAux

/-! ### B. Total-degree bookkeeping for the polynomial period family -/

section MvAux

variable {σ : Type*}

theorem td1_add {p q : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p + q).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

theorem td1_sub {p q : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p - q).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

theorem td1_neg {p : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 1) : (-p).totalDegree ≤ 1 := by
  rwa [MvPolynomial.totalDegree_neg]

theorem td2_add {p q : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
    (p + q).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

theorem td2_sub {p q : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
    (p - q).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

theorem td2_neg {p : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 2) : (-p).totalDegree ≤ 2 := by
  rwa [MvPolynomial.totalDegree_neg]

theorem td2_mul {p q : MvPolynomial σ ℚ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p * q).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul p q).trans (by omega)

theorem td1_X (a : σ) : (MvPolynomial.X a : MvPolynomial σ ℚ).totalDegree ≤ 1 :=
  le_of_eq (MvPolynomial.totalDegree_X a)

end MvAux

/-! ### C. The two hypotheses: period degree and disk leading regularity -/

/-- Every member of the period family is a polynomial of total degree `≤ d` in the Mandelstam
indeterminates. -/
def PeriodDegree (F : DiskShiftFamily.PeriodFamily) (d : ℕ) : Prop :=
  ∀ n β γ, (F n β γ).totalDegree ≤ d

section Regular

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Leading regularity of every shifted disk word (the amputated word of each basis column): the
analogue of `ChiralDegree.CyclicLeadingRegular` for the disk columns, in exactly the shape
`CayleyDegree.numerator_degree` needs. -/
def DiskLeadingRegular (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    Prop :=
  ∀ r ∈ DiskKernelRows.columns (N + 2),
    CayleyDegree.LeadingRegular G
      (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) r).dropLast
      ((DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) r).dropLast.length - 2)

end Regular

/-! ### D. C1.2 — degree of the evaluated period family -/

section PeriodEval

variable {K : Type*} [Field K] [CharZero K]

/-- **C1.2.**  The evaluation of a period family of total degree `≤ d` on a Mandelstam table with
entries of `intDegree ≤ 2` has `intDegree ≤ 2 * d`. -/
theorem P2of_intDegree_le (F : DiskShiftFamily.PeriodFamily) {d : ℕ} (hF : PeriodDegree F d)
    (n : ℕ) (s : ℕ → ℕ → RatFunc K) (hs : ∀ i j, (s i j).intDegree ≤ 2) (β γ : List ℕ) :
    (DiskShiftFamily.P2of F (RatFunc K) n s β γ).intDegree ≤ 2 * (d : ℤ) := by
  classical
  have hd0 : (0 : ℤ) ≤ 2 * (d : ℤ) := by positivity
  simp only [DiskShiftFamily.P2of, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine CayleyDegree.finset_sum_degree_le _ _ hd0 ?_
  intro m hm
  have hc : (algebraMap ℚ (RatFunc K) ((F n β γ).coeff m)).intDegree ≤ 0 := by
    have he : algebraMap ℚ (RatFunc K) ((F n β γ).coeff m)
        = RatFunc.C (((((F n β γ).coeff m) : ℚ) : K)) := by simp
    rw [he, RatFunc.intDegree_C]
  have hmon := monomial_degree_le hs m.support (fun i => m i)
  have hsum : (∑ i ∈ m.support, m i) ≤ (F n β γ).totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    simpa [Finsupp.sum] using h
  have hle : ((∑ i ∈ m.support, m i : ℕ) : ℤ) ≤ (d : ℤ) := by
    have h2 := hF n β γ
    exact_mod_cast hsum.trans h2
  have hnn : (0 : ℤ) ≤ 0 + 2 * ((∑ i ∈ m.support, m i : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((∑ i ∈ m.support, m i : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  refine (CayleyDegree.mul_degree_le hnn hc hmon).trans ?_
  omega

end PeriodEval

/-! ### E. C1.3 — the shifted equal-split Mandelstam table and the kernel rows -/

section Momenta

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

theorem linearMomentum_zero : CayleyDegree.LinearMomentum (0 : ι → RatFunc K) := by
  intro i
  simp

theorem linearMomentum_smul {c : RatFunc K} (hc : c.intDegree ≤ 0) {v : ι → RatFunc K}
    (hv : CayleyDegree.LinearMomentum v) : CayleyDegree.LinearMomentum (c • v) := by
  intro i
  have h := CayleyDegree.mul_degree_le (a := 0) (b := 1) (by norm_num) hc (hv i)
  simpa using h

/-- Every one-based momentum of the shifted configuration is linear in the shift variable. -/
theorem linearMomentum_kOf (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (i : ℕ) :
    CayleyDegree.LinearMomentum (DiskShiftFamily.kOf (ChiralShift.shifted p a) i) := by
  simp only [DiskShiftFamily.kOf]
  split
  · exact SourceShiftNumerator.linearMomentum_shifted p a _
  · exact linearMomentum_zero

/-- Each half-parent leg of the equal split is linear in the shift variable. -/
theorem linearMomentum_halfParent (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    CayleyDegree.LinearMomentum ((1 / 2 : RatFunc K) • ChiralShift.shifted p a none) :=
  linearMomentum_smul half_degree_le (SourceShiftNumerator.linearMomentum_shifted p a none)

/-- **C1.3.**  Every equal-split leg of the shifted configuration is linear in the shift
variable. -/
theorem linearMomentum_endpointLegN (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (i : ℕ) :
    CayleyDegree.LinearMomentum
      (DiskSource.endpointLegN (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) (N + 2) i) := by
  simp only [DiskSource.endpointLegN]
  split
  · exact linearMomentum_kOf p a i
  · split
    · exact linearMomentum_halfParent p a
    · exact linearMomentum_zero

/-- Every letter of the shifted equal-split disk word is linear in the shift variable. -/
theorem linearMomentum_of_mem_diskWord (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (r : List ℕ) :
    ∀ v ∈ DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
      (ChiralShift.shifted p a none) r, CayleyDegree.LinearMomentum v := by
  intro v hv
  simp only [DiskSource.diskWord] at hv
  rcases List.mem_append.mp hv with hv1 | hv2
  · rcases List.mem_append.mp hv1 with hv3 | hv4
    · rw [List.mem_singleton] at hv3
      subst hv3
      exact linearMomentum_kOf p a 1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv4
      exact linearMomentum_kOf p a i
  · have hv5 : v = (1 / 2 : RatFunc K) • ChiralShift.shifted p a none := by
      simpa using hv2
    subst hv5
    exact linearMomentum_halfParent p a

end Momenta

section Mandelstam

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **C1.3.**  Every entry of the shifted equal-split Mandelstam table is quadratic at worst. -/
theorem mandelstam_intDegree_le (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (i j : ℕ) :
    (DiskSource.mandelstam (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2)
      i j).intDegree ≤ 2 := by
  simp only [DiskSource.mandelstam]
  refine (CayleyDegree.mul_degree_le (a := 0) (b := 2) (by norm_num) two_degree_le
    (CayleyDegree.metric_degree G _ _ (linearMomentum_endpointLegN p a i)
      (linearMomentum_endpointLegN p a j))).trans ?_
  norm_num

end Mandelstam

section Rows

variable {K : Type*} [Field K]

theorem q_intDegree_le (n : ℕ) (s : ℕ → ℕ → RatFunc K) (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (l : ℕ) : (DiskKernelRows.q n s l).intDegree ≤ 2 := hs l (n - 1)

theorem E_intDegree_le (n : ℕ) (s : ℕ → ℕ → RatFunc K) (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (l : ℕ) (r : List ℕ) : (DiskKernelRows.E n s l r).intDegree ≤ 2 := by
  simp only [DiskKernelRows.E]
  refine CayleyDegree.add_degree_le (by norm_num) ?_ ?_
  · refine CayleyDegree.add_degree_le (by norm_num) ?_ ?_
    · refine CayleyDegree.add_degree_le (by norm_num) ?_ ?_
      · exact sub_degree_le (by norm_num) (neg_degree_le (hs 1 n)) (hs 2 (n - 1))
      · refine (CayleyDegree.mul_degree_le (a := 0) (b := 2) (by norm_num)
          (negOnePow_degree_le l) (hs l (n - 1))).trans ?_
        norm_num
    · refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      refine (CayleyDegree.mul_degree_le (a := 0) (b := 2) (by norm_num) (intCast_degree_le _)
        (CayleyDegree.add_degree_le (by norm_num) (hs j (n - 1)) (hs (j + 1) (n - 1)))).trans ?_
      norm_num
  · refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    refine (CayleyDegree.mul_degree_le (a := 0) (b := 2) (by norm_num) (intCast_degree_le _)
      (hs t.1 t.2)).trans ?_
    norm_num

theorem K1row_intDegree_le (n : ℕ) (s : ℕ → ℕ → RatFunc K) (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (r : List ℕ) : (DiskKernelRows.K1row n s r).intDegree ≤ 2 := by
  simp only [DiskKernelRows.K1row]
  refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  refine (CayleyDegree.mul_degree_le (a := 0) (b := 2) (by norm_num) (intCast_degree_le _)
    (q_intDegree_le n s hs t.1)).trans ?_
  norm_num

theorem K3row_intDegree_le (n : ℕ) (s : ℕ → ℕ → RatFunc K) (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (r : List ℕ) : (DiskKernelRows.K3row n s r).intDegree ≤ 6 := by
  simp only [DiskKernelRows.K3row]
  refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  have hq := q_intDegree_le n s hs t.1
  have hE := E_intDegree_le n s hs t.1 t.2
  have h1 : ((-(DiskKernelRows.q n s t.1)) * (DiskKernelRows.E n s t.1 t.2) ^ 2 / 2).intDegree
      ≤ 6 := by
    refine div_degree_le (by norm_num) ?_ two_degree
    have h2 : ((DiskKernelRows.E n s t.1 t.2) ^ 2).intDegree ≤ 4 := by
      have h3 := sq_degree_le (by norm_num : (0 : ℤ) ≤ 2) hE
      omega
    refine (CayleyDegree.mul_degree_le (a := 2) (b := 4) (by norm_num)
      (neg_degree_le hq) h2).trans ?_
    norm_num
  have h2 : ((DiskKernelRows.q n s t.1) ^ 3 / 6).intDegree ≤ 6 := by
    refine div_degree_le (by norm_num) ?_ six_degree
    have h3 := cube_degree_le (by norm_num : (0 : ℤ) ≤ 2) hq
    omega
  refine (CayleyDegree.mul_degree_le (a := 0) (b := 6) (by norm_num) (intCast_degree_le _)
    (sub_degree_le (by norm_num) h1 h2)).trans ?_
  norm_num

/-- **C1.4.**  The canonical cubic disk source is of degree eight in the shift variable: `K₃` is
cubic in the Mandelstam entries, `K₁ P₂` is linear times quadratic, and `C` is linear. -/
theorem diskSourceCanonical_intDegree_le (n : ℕ) (s : ℕ → ℕ → RatFunc K)
    (hs : ∀ i j, (s i j).intDegree ≤ 2)
    (P2 : List ℕ → List ℕ → RatFunc K) (hP2 : ∀ r r', (P2 r r').intDegree ≤ 4)
    (C : List ℕ → RatFunc K)
    (hC : ∀ r ∈ DiskKernelRows.columns n, (C r).intDegree ≤ 2) :
    (DiskKernelRows.diskSourceCanonical n s P2 C).intDegree ≤ 8 := by
  simp only [DiskKernelRows.diskSourceCanonical]
  refine (CayleyDegree.mul_degree_le (a := 0) (b := 8) (by norm_num) two_degree_le ?_).trans
    (by norm_num)
  refine CayleyDegree.add_degree_le (by norm_num) ?_ ?_
  · refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine (CayleyDegree.mul_degree_le (a := 6) (b := 2) (by norm_num)
      (K3row_intDegree_le n s hs r) (hC r hr)).trans ?_
    norm_num
  · refine (CayleyDegree.mul_degree_le (a := 0) (b := 8) (by norm_num) sixth_degree_le ?_).trans
      (by norm_num)
    refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    refine (CayleyDegree.mul_degree_le (a := 2) (b := 6) (by norm_num)
      (K1row_intDegree_le n s hs r) ?_).trans (by norm_num)
    refine CayleyDegree.sum_degree_le _ (by norm_num) ?_
    intro y hy
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    refine (CayleyDegree.mul_degree_le (a := 4) (b := 2) (by norm_num)
      (hP2 r r') (hC r' hr')).trans ?_
    norm_num

end Rows

/-! ### F. C1.4 — the actual Cayley vectors and the shifted disk source -/

section DiskDegree

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] in
/-- **C1.4.**  The actual Cayley vector of a basis column of the shifted configuration is
quadratic at worst.  The amputated root carries no propagator; only the proper odd sublists of the
amputated disk word are constrained, by `hreg`. -/
theorem Cvec_intDegree_le (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hreg : DiskLeadingRegular G p a) (r : List ℕ)
    (hr : r ∈ DiskKernelRows.columns (N + 2)) :
    (DiskSource.Cvec (CayleyDegree.metric G) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
      (ChiralShift.shifted p a none) (N + 2) r).intDegree ≤ 2 := by
  have hword : DiskSource.Cvec (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2) r
      = CayleyTrees.numer (CayleyDegree.metric G)
        (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
          (ChiralShift.shifted p a none) r).dropLast := rfl
  rw [hword]
  refine CayleyDegree.numerator_degree G _ ?_ (hreg r hr)
  intro v hv
  exact linearMomentum_of_mem_diskWord p a r v ((List.dropLast_sublist _).subset hv)

/-- **C1.4, main degree theorem.**  The actual shifted disk source has degree at most eight in the
shift variable.  The hypotheses are a total-degree bound on the polynomial period family and the
leading regularity of the shifted disk words; nothing about `diskAz` itself is assumed. -/
theorem diskAz_intDegree_le (F : DiskShiftFamily.PeriodFamily) (hF : PeriodDegree F 2)
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hreg : DiskLeadingRegular G p a) :
    (DiskShiftFamily.diskAz F G p a).intDegree ≤ 8 := by
  have hs := mandelstam_intDegree_le G p a
  have hrw : DiskShiftFamily.diskAz F G p a =
      DiskKernelRows.diskSourceCanonical (N + 2)
        (DiskSource.mandelstam (CayleyDegree.metric G)
          (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2))
        (DiskShiftFamily.P2of F (RatFunc K) (N + 2)
          (DiskSource.mandelstam (CayleyDegree.metric G)
            (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none)
            (N + 2)))
        (DiskSource.Cvec (CayleyDegree.metric G)
          (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none)
          (N + 2)) := rfl
  rw [hrw]
  refine diskSourceCanonical_intDegree_le (N + 2) _ hs _ (fun r r' => ?_) _
    (Cvec_intDegree_le G p a hreg)
  refine (P2of_intDegree_le F hF (N + 2) _ hs r r').trans ?_
  norm_num

/-- **C1.5 — the deliverable.**  The obligation `hdeg` of `DiskShiftFamily.DiskShiftInputs`,
derived from its field `hrep`.  The hypotheses are exactly `hF` (a total-degree bound on the
polynomial period family), `hreg` (nonvanishing quadratic leading channel norms of the shifted disk
words) and `hrep` (the defining equation of `numDisk`): no value, degree, residue or regularity of
`diskAz` or of `numDisk` is assumed. -/
theorem hdeg_of_hrep (F : DiskShiftFamily.PeriodFamily) (hF : PeriodDegree F 2)
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hreg : DiskLeadingRegular G p a) (numDisk : Polynomial K)
    (hrep : algebraMap (Polynomial K) (RatFunc K) numDisk =
      DiskShiftFamily.diskAz F G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))) :
    numDisk.natDegree ≤ 8 + 2 * (SourceDenominator.civs N).card := by
  have hcden := SourceShiftNumerator.cden_intDegree_le G p a (DiskShiftFamily.hardWord N)
  rw [DiskShiftFamily.length_hardWord] at hcden
  have hcard : (0 : ℤ) ≤ ((SourceDenominator.civs N).card : ℤ) := Int.natCast_nonneg _
  have h3 : (DiskShiftFamily.diskAz F G p a *
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))).intDegree
      ≤ 8 + 2 * ((SourceDenominator.civs N).card : ℤ) :=
    CayleyDegree.mul_degree_le (by omega) (diskAz_intDegree_le F hF G p a hreg) hcden
  have h4 : ((numDisk.natDegree : ℤ)) ≤ 8 + 2 * ((SourceDenominator.civs N).card : ℤ) := by
    rw [← RatFunc.intDegree_polynomial (p := numDisk), hrep]
    exact h3
  omega

/-- **`hdeg` for an actual obligation record.**  Applied to the `hrep` field of a
`DiskShiftFamily.DiskShiftInputs` record, `hdeg_of_hrep` discharges its `hdeg` field.  This also
certifies that the `hrep` hypothesis above is *syntactically* the `hrep` field of that frozen
record. -/
theorem hdeg_of_inputs [DecidableEq K] (F : DiskShiftFamily.PeriodFamily) (hF : PeriodDegree F 2)
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hreg : DiskLeadingRegular G p a) (c : K) (chan : Finset K)
    (I : DiskShiftFamily.DiskShiftInputs F G p a c chan) :
    I.numDisk.natDegree ≤ 8 + 2 * (SourceDenominator.civs N).card :=
  hdeg_of_hrep F hF G p a hreg I.numDisk I.hrep

end DiskDegree

/-! ### G. C1.6 — consistency of `PeriodDegree · 2` with the six-input pin -/

section Six

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- Every entry of the frozen six-input period matrix is a sum of products of two Mandelstam
entries, hence of total degree at most two whenever the entries are of total degree at most
one.  The 36 proof terms are fully explicit: each is the literal parse tree of the
corresponding entry of `DiskPeriodRegular.matrixPoly`. -/
theorem matrixPoly_totalDegree_le (s : ℕ → ℕ → DiskPeriodRegular.PeriodRing)
    (hs : ∀ a b, (s a b).totalDegree ≤ 1) (i j : Fin 6) :
    (DiskPeriodRegular.matrixPoly s i j).totalDegree ≤ 2 := by
  fin_cases i <;> fin_cases j <;>
    simp only [DiskPeriodRegular.matrixPoly, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_fin_const, Matrix.cons_val]
  exacts
    [(td2_sub (td2_add (td2_mul (hs 1 2) (td1_sub (td1_sub (td1_neg (hs 2 3)) (hs 2 4)) (hs 2 5))) (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 4)) (hs 2 4)) (hs 3 4)) (hs 4 5))) (td2_mul (td1_add (td1_add (hs 1 2) (hs 1 3)) (hs 2 3)) (td1_add (td1_add (hs 3 4) (hs 3 5)) (hs 4 5)))),
     (td2_neg (td2_mul (td1_sub (td1_neg (hs 1 4)) (hs 2 4)) (hs 3 5))),
     (td2_neg (td2_mul (hs 1 3) (td1_sub (td1_neg (hs 2 4)) (hs 2 5)))),
     (td2_mul (hs 1 3) (hs 2 5)),
     (td2_mul (hs 1 4) (hs 3 5)),
     (td2_neg (td2_mul (hs 1 4) (hs 2 5))),
     (td2_neg (td2_mul (td1_sub (td1_neg (hs 1 3)) (hs 2 3)) (hs 4 5))),
     (td2_sub (td2_add (td2_mul (hs 1 2) (td1_sub (td1_sub (td1_neg (hs 2 3)) (hs 2 4)) (hs 2 5))) (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 3)) (hs 2 3)) (hs 3 4)) (hs 3 5))) (td2_mul (td1_add (td1_add (hs 1 2) (hs 1 4)) (hs 2 4)) (td1_add (td1_add (hs 3 4) (hs 3 5)) (hs 4 5)))),
     (td2_mul (hs 1 3) (hs 4 5)),
     (td2_neg (td2_mul (hs 1 3) (hs 2 5))),
     (td2_neg (td2_mul (hs 1 4) (td1_sub (td1_neg (hs 2 3)) (hs 2 5)))),
     (td2_mul (hs 1 4) (hs 2 5)),
     (td2_neg (td2_mul (hs 1 2) (td1_sub (td1_neg (hs 3 4)) (hs 3 5)))),
     (td2_mul (hs 1 2) (hs 3 5)),
     (td2_sub (td2_add (td2_mul (hs 1 3) (td1_sub (td1_sub (td1_neg (hs 2 3)) (hs 3 4)) (hs 3 5))) (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 4)) (hs 2 4)) (hs 3 4)) (hs 4 5))) (td2_mul (td1_add (td1_add (hs 1 2) (hs 1 3)) (hs 2 3)) (td1_add (td1_add (hs 2 4) (hs 2 5)) (hs 4 5)))),
     (td2_neg (td2_mul (hs 2 5) (td1_sub (td1_neg (hs 1 4)) (hs 3 4)))),
     (td2_neg (td2_mul (hs 1 4) (hs 3 5))),
     (td2_mul (hs 1 4) (hs 2 5)),
     (td2_mul (hs 1 2) (hs 4 5)),
     (td2_neg (td2_mul (hs 1 2) (hs 3 5))),
     (td2_neg (td2_mul (td1_sub (td1_neg (hs 1 2)) (hs 2 3)) (hs 4 5))),
     (td2_sub (td2_add (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 2)) (hs 2 3)) (hs 2 4)) (hs 2 5)) (td2_mul (hs 1 3) (td1_sub (td1_sub (td1_neg (hs 2 3)) (hs 3 4)) (hs 3 5)))) (td2_mul (td1_add (td1_add (hs 1 3) (hs 1 4)) (hs 3 4)) (td1_add (td1_add (hs 2 4) (hs 2 5)) (hs 4 5)))),
     (td2_mul (hs 1 4) (hs 3 5)),
     (td2_neg (td2_mul (hs 1 4) (td1_sub (td1_neg (hs 2 3)) (hs 3 5)))),
     (td2_mul (hs 1 2) (hs 4 5)),
     (td2_neg (td2_mul (hs 1 2) (td1_sub (td1_neg (hs 3 4)) (hs 4 5)))),
     (td2_neg (td2_mul (hs 1 3) (hs 4 5))),
     (td2_mul (hs 1 3) (hs 2 5)),
     (td2_add (td2_sub (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 3)) (hs 2 3)) (hs 3 4)) (hs 3 5)) (td2_mul (td1_add (td1_add (hs 1 2) (hs 1 4)) (hs 2 4)) (td1_add (td1_add (hs 2 3) (hs 2 5)) (hs 3 5)))) (td2_mul (hs 1 4) (td1_sub (td1_sub (td1_neg (hs 2 4)) (hs 3 4)) (hs 4 5)))),
     (td2_neg (td2_mul (hs 2 5) (td1_sub (td1_neg (hs 1 3)) (hs 3 4)))),
     (td2_neg (td2_mul (hs 1 2) (hs 4 5))),
     (td2_mul (hs 1 2) (hs 3 5)),
     (td2_mul (hs 1 3) (hs 4 5)),
     (td2_neg (td2_mul (hs 1 3) (td1_sub (td1_neg (hs 2 4)) (hs 4 5)))),
     (td2_neg (td2_mul (td1_sub (td1_neg (hs 1 2)) (hs 2 4)) (hs 3 5))),
     (td2_add (td2_sub (td2_mul (td1_sub (td1_sub (td1_neg (hs 1 2)) (hs 2 3)) (hs 2 4)) (hs 2 5)) (td2_mul (td1_add (td1_add (hs 1 3) (hs 1 4)) (hs 3 4)) (td1_add (td1_add (hs 2 3) (hs 2 5)) (hs 3 5)))) (td2_mul (hs 1 4) (td1_sub (td1_sub (td1_neg (hs 2 4)) (hs 3 4)) (hs 4 5))))]

/-- **C1.6.**  The frozen regular six-input representative has total degree at most two. -/
theorem regularRepresentative_totalDegree_le (i j : Fin 6) :
    (DiskPeriodRegular.regularRepresentative i j).totalDegree ≤ 2 := by
  rw [DiskPeriodRegular.regularRepresentative_eq_polynomial, DiskPeriodRegular.periodPolynomial]
  refine matrixPoly_totalDegree_le _ ?_ i j
  intro a b
  exact td1_X _

/-- **C1.6.**  The six-input pin of `DiskShiftFamily.Extends6` is satisfiable by a family of total
degree at most two, so the hypothesis `PeriodDegree F 2` of `hdeg_of_hrep` is consistent with it. -/
theorem exists_extends6_periodDegree :
    ∃ F : DiskShiftFamily.PeriodFamily, DiskShiftFamily.Extends6 F ∧ PeriodDegree F 2 := by
  refine ⟨fun n β γ =>
    if n = 6 then
      DiskPeriodRegular.regularRepresentative (DiskKernelRows.idxSix β) (DiskKernelRows.idxSix γ)
    else 0, ?_, ?_⟩
  · intro β γ
    simp
  · intro n β γ
    by_cases h : n = 6
    · simp only [h, if_pos]
      exact regularRepresentative_totalDegree_le _ _
    · simp only [if_neg h, MvPolynomial.totalDegree_zero]
      omega

end Six

/-! ### H. C1.7 — leading regularity of the shifted disk words from channel norms -/

section ChannelPairs

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

/-- A constant multiple of an affine momentum is the affine momentum of the scaled
coefficients. -/
theorem smul_momentum (c : K) (u v : ι → K) :
    (RatFunc.C c) • AffineChannel.momentum u v = AffineChannel.momentum (c • u) (c • v) := by
  funext j
  simp only [AffineChannel.momentum, AffineChannel.constant, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, map_mul, mul_add]
  ring

theorem momentum_zero : AffineChannel.momentum (0 : ι → K) 0 = 0 := by
  funext j
  simp [AffineChannel.momentum, AffineChannel.constant]

/-- The constant and linear coefficients of the shifted momentum of a label:
`ChiralShift.shifted p a o = p o + z * (-(a o • p o))`. -/
def shiftPair (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (o : Option (Fin N)) :
    (ι → K) × (ι → K) := (p o, -(a o • p o))

/-- The one-based coefficient pairs of the shifted configuration, matching
`DiskShiftFamily.kOf`. -/
def kPair (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) : ℕ → (ι → K) × (ι → K) := fun i =>
  if h : 1 ≤ i ∧ i ≤ N then shiftPair p a (some ⟨i - 1, by omega⟩) else (0, 0)

/-- The coefficient pair of each half-parent leg `P/2` of the equal split.  Its shift vector is
`(1/2) • (-(a_none • p_none))`. -/
def halfPair (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) : (ι → K) × (ι → K) :=
  ((1 / 2 : K) • p none, (1 / 2 : K) • (-(a none • p none)))

/-- The coefficient pairs of the equal-split disk word of the basis ordering `r`. -/
def diskPairWord (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (r : List ℕ) :
    List ((ι → K) × (ι → K)) :=
  [kPair p a 1] ++ r.map (kPair p a) ++ [halfPair p a, halfPair p a]

/-- The shift vectors of the letters of the equal-split disk word: `-(a_o • p_o)` for a hard leg,
`(1/2) • (-(a_none • p_none))` for each half-parent, and `0` for an out-of-range label. -/
def diskShiftVectors (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (r : List ℕ) :
    List (ι → K) := (diskPairWord p a r).map Prod.snd

theorem kOf_eq_momentum (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (i : ℕ) :
    DiskShiftFamily.kOf (ChiralShift.shifted p a) i
      = AffineChannel.momentum (kPair p a i).1 (kPair p a i).2 := by
  by_cases h : 1 ≤ i ∧ i ≤ N
  · simp only [DiskShiftFamily.kOf, kPair, dif_pos h]
    rfl
  · simp only [DiskShiftFamily.kOf, kPair, dif_neg h]
    exact momentum_zero.symm

theorem half_eq_momentum (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    (1 / 2 : RatFunc K) • ChiralShift.shifted p a none
      = AffineChannel.momentum (halfPair p a).1 (halfPair p a).2 := by
  have hc : (1 / 2 : RatFunc K) = RatFunc.C (1 / 2 : K) := by simp [map_ofNat]
  rw [hc]
  exact smul_momentum _ _ _

/-- The equal-split disk word of the shifted configuration is the `AffineChannel` word of its
coefficient pairs. -/
theorem word_diskPairWord (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (r : List ℕ) :
    AffineChannel.word (diskPairWord p a r)
      = DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
          (ChiralShift.shifted p a none) r := by
  have h1 : ∀ i, AffineChannel.momentum (kPair p a i).1 (kPair p a i).2
      = DiskShiftFamily.kOf (ChiralShift.shifted p a) i := fun i => (kOf_eq_momentum p a i).symm
  have h2 : AffineChannel.momentum (halfPair p a).1 (halfPair p a).2
      = (1 / 2 : RatFunc K) • ChiralShift.shifted p a none := (half_eq_momentum p a).symm
  simp only [AffineChannel.word, diskPairWord, DiskSource.diskWord, List.map_append,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, h1, h2]

theorem dropLast_diskShiftVectors (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (r : List ℕ) :
    (diskShiftVectors p a r).dropLast = (diskPairWord p a r).dropLast.map Prod.snd := by
  simp [diskShiftVectors]

theorem length_dropLast_diskShiftVectors (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (r : List ℕ) :
    (diskShiftVectors p a r).dropLast.length = (diskPairWord p a r).dropLast.length := by
  rw [dropLast_diskShiftVectors, List.length_map]

end ChannelPairs

section ChannelNorms

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **C1.7, pair form.**  If every proper odd sublist of the amputated disk word of every basis
column has a nonzero leading channel norm — the norm of the sum of the *shift vectors* of its
letters — then the shifted disk words are leading regular.  This is the disk-side analogue of the
frozen `ChiralShift.cyclic_regular_of_channel_norms`, through `AffineChannel.leading_regular`. -/
theorem diskLeadingRegular_of_channel_norms (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K)
    (h : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ b : List ((ι → K) × (ι → K)),
      b.Sublist (diskPairWord p a r).dropLast → 3 ≤ b.length →
      b.length ≤ (diskPairWord p a r).dropLast.length - 2 → Odd b.length →
      Matrix.toBilin' G (b.map Prod.snd).sum (b.map Prod.snd).sum ≠ 0) :
    DiskLeadingRegular G p a := by
  intro r hr
  have hw : (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
      (ChiralShift.shifted p a none) r).dropLast
      = AffineChannel.word ((diskPairWord p a r).dropLast) := by
    rw [← word_diskPairWord p a r]
    simp [AffineChannel.word]
  have hlen : (AffineChannel.word ((diskPairWord p a r).dropLast)).length
      = (diskPairWord p a r).dropLast.length := by
    simp [AffineChannel.word]
  rw [hw, hlen]
  exact AffineChannel.leading_regular G _ _ (h r hr)

/-- **C1.7, shift-vector form.**  The same sufficient condition stated directly on the list of
shift vectors of the amputated disk word of each basis column. -/
theorem diskLeadingRegular_of_shift_norms (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K)
    (h : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ c : List (ι → K),
      c.Sublist (diskShiftVectors p a r).dropLast → 3 ≤ c.length →
      c.length + 2 ≤ (diskShiftVectors p a r).dropLast.length → Odd c.length →
      Matrix.toBilin' G c.sum c.sum ≠ 0) :
    DiskLeadingRegular G p a := by
  refine diskLeadingRegular_of_channel_norms G p a ?_
  intro r hr b hb h3 hb2 hodd
  have hsub : (b.map Prod.snd).Sublist (diskShiftVectors p a r).dropLast := by
    rw [dropLast_diskShiftVectors]
    exact hb.map _
  have hL := length_dropLast_diskShiftVectors p a r
  refine h r hr _ hsub (by simpa using h3) ?_ (by simpa using hodd)
  rw [List.length_map, hL]
  omega

end ChannelNorms


end

end YMEYM.DiskShiftDegree
