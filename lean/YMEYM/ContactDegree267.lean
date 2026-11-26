import YMEYM.O1Bridge
import YMEYM.DiskPeriodHomogeneity
import YMEYM.DiskPeriodPolynomialDegree
import YMEYM.SourceHomogeneous

/-!
# Component 267 (task BJ): homogeneity of `A_disk − A_χ` and the degree-four representative

Author-side development, not accepted; Claude same-family review pending.
**Theorem 1 of the paper is OPEN.  Nothing in this file proves it, nor `OpenPolynomialContact`, nor any paper
statement.**

* **BJ1 (unconditional).**  Scaling of the literal actual objects under `k ↦ fun j => a • k j`, `P ↦ a • P`
  (`a ≠ 0`, the form `B` fixed): the 029 Mandelstam table scales by `a ^ 2`, `Cvec` by `a ^ 2`, the kernel rows
  `K₁, K₂, K₃` by `c, c ^ 2, c ^ 3` on the table `c • s`, the 083 actual period by `c ^ 2` on every legal basis entry
  (homogeneity of the 081 family derived only from the 043 factor-two dilation identity), the 029 disk source by
  `a ^ 8`, the local tree sum by `a ^ 8`, `RegularChannels` is invariant; hence the literal left side of 262
  `ContactRep` scales by `a ^ 8`.
* **BJ2 (unconditional, pure algebra, 255 local copies).**  A polynomial whose evaluation is scaling-covariant of
  weight `a ^ 8` under `y ↦ a ^ 2 • y` on the conserved tables off `D = 0` equals its degree-four homogeneous
  component modulo the row ideal (`D ∉ rowIdeal`).
* **BJ3 (labelled reduction).**  From `ContactRep` of some `Q` in both universe instances, the hypotheses `hD`
  (task BG) and `hreg` (task BI), the degree-four component `homogeneousComponent 4 Q` is a contact representative of
  total degree at most four in both universe instances.  `hD`, `hreg`, `hQ0`, `hQ` occur only in section D.
-/

set_option autoImplicit false

namespace YMEYM.ContactDegree267

open MvPolynomial

noncomputable section

/-! ## A. Generic: evaluation of a homogeneous polynomial at a scaled point -/

section

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S]

/-- Every support monomial of a homogeneous polynomial of degree `d` has total exponent `d`. -/
theorem degree_eq_of_isHomogeneous {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    {m : σ →₀ ℕ} (hm : m ∈ p.support) : ∑ i ∈ m.support, m i = d := by
  have h1 := hp (mem_support_iff.mp hm)
  have h2 : Finsupp.degree m = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact h1
  exact h2

/-- A polynomial all of whose support monomials have total exponent `d` is homogeneous of degree `d`. -/
theorem isHomogeneous_of_degree {p : MvPolynomial σ R} {d : ℕ}
    (h : ∀ m ∈ p.support, ∑ i ∈ m.support, m i = d) : p.IsHomogeneous d := by
  intro m hm
  have h1 := h m (mem_support_iff.mpr hm)
  have h2 : Finsupp.degree m = d := h1
  rw [Finsupp.degree_eq_weight_one] at h2
  exact h2

/-- **Scaled evaluation of a homogeneous polynomial**: `p (c • x) = c ^ d * p x`, for every `c`. -/
theorem evalTwo_mul_of_isHomogeneous (f : R →+* S) {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : S) (x : σ → S) :
    eval₂ f (fun i => c * x i) p = c ^ d * eval₂ f x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [degree_eq_of_isHomogeneous hp hm]
  ring

theorem eval_mul_of_isHomogeneous {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : R) (x : σ → R) : eval (fun i => c * x i) p = c ^ d * eval x p :=
  evalTwo_mul_of_isHomogeneous (RingHom.id R) hp c x

end

/-! ## B. BJ1: scaling of the actual objects -/

section

open DiskPeriodHomogeneity

/-! ### B1. The 081 period family is homogeneous of degree two on the legal entries -/

theorem columns_length {n : ℕ} {β : List ℕ} (hβ : β ∈ DiskKernelRows.columns n) :
    β.length = n - 3 := by
  have hl := (List.mem_permutations'.mp hβ).length_eq
  simp only [DiskKernelRows.hardLabels, List.length_range'] at hl
  exact hl

/-- **Every monomial of the actual period polynomial `family n β δ` has degree exactly two** (legal rows and
columns, `4 ≤ n`).  Derived only from the 043 factor-two dilation identity `dilate 2 p = C (2 ^ 2) * p`
(`representative_dilate_two`, fed by the 083 representation `actual_period_represents`) and the 043 coefficient
formula `coeff_dilate`: on a support monomial `e`, `2 ^ |e| = 2 ^ 2`. -/
theorem family_support_degree (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ DiskKernelRows.columns n) (hδ : δ ∈ DiskKernelRows.columns n) :
    ∀ m ∈ (DiskActualPeriodFamily.family n β δ).support, ∑ i ∈ m.support, m i = 2 := by
  intro m hm
  have hdil := DiskPeriodPolynomialDegree.representative_dilate_two _ n β δ (columns_length hβ)
    (DiskActualPeriodSpecialization.actual_period_represents n hn β δ hβ hδ)
  have hcoeff := congrArg (fun q : MvPolynomial (ℕ × ℕ) ℚ => q.coeff m) hdil
  rw [DiskPeriodPolynomialDegree.coeff_dilate, coeff_C_mul] at hcoeff
  have h0 : (DiskActualPeriodFamily.family n β δ).coeff m ≠ 0 := mem_support_iff.mp hm
  have hpow : (2 : ℚ) ^ m.sum (fun _ k => k) = (2 : ℚ) ^ 2 := mul_right_cancel₀ h0 hcoeff
  exact pow_right_injective₀ (show (0 : ℚ) < 2 by norm_num) (show (2 : ℚ) ≠ 1 by norm_num) hpow

/-- **The actual period polynomial is homogeneous of degree two** on every legal entry (`4 ≤ n`). -/
theorem family_isHomogeneous (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ DiskKernelRows.columns n) (hδ : δ ∈ DiskKernelRows.columns n) :
    (DiskActualPeriodFamily.family n β δ).IsHomogeneous 2 :=
  isHomogeneous_of_degree (family_support_degree n hn β δ hβ hδ)

variable {K : Type*} [Field K] [CharZero K]

/-- **BJ1(a), period.**  The 083 actual period on the table `c • s` is `c ^ 2` times the period on `s`, for every
`c` (zero included), on every legal basis entry, `4 ≤ n`. -/
theorem actualPeriod_scaleTable (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ DiskKernelRows.columns n) (hδ : δ ∈ DiskKernelRows.columns n) (c : K)
    (s : ℕ → ℕ → K) :
    DiskActualPeriodSpecialization.actualPeriod K n (scaleTable c s) β δ =
      c ^ 2 * DiskActualPeriodSpecialization.actualPeriod K n s β δ := by
  simp only [DiskActualPeriodSpecialization.actualPeriod, DiskShiftFamily.P2of, coe_eval₂Hom]
  exact evalTwo_mul_of_isHomogeneous (algebraMap ℚ K) (family_isHomogeneous n hn β δ hβ hδ) c
    (fun ab : ℕ × ℕ => s ab.1 ab.2)

/-! ### B2. The kernel rows -/

omit [CharZero K] in
theorem q_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) (l : ℕ) :
    DiskKernelRows.q n (scaleTable c s) l = c * DiskKernelRows.q n s l := rfl

omit [CharZero K] in
theorem E_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) (l : ℕ) (r : List ℕ) :
    DiskKernelRows.E n (scaleTable c s) l r = c * DiskKernelRows.E n s l r := by
  have h1 : ((DiskKernelRows.oddInner n).map fun j =>
      (DiskKernelRows.sgn ((DiskKernelRows.pos r j : ℤ) - (DiskKernelRows.pos r (j + 1) : ℤ)) : K) *
        (scaleTable c s j (n - 1) + scaleTable c s (j + 1) (n - 1))).sum =
      c * ((DiskKernelRows.oddInner n).map fun j =>
      (DiskKernelRows.sgn ((DiskKernelRows.pos r j : ℤ) - (DiskKernelRows.pos r (j + 1) : ℤ)) : K) *
        (s j (n - 1) + s (j + 1) (n - 1))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    simp only [scaleTable]
    ring
  have h2 : ((DiskKernelRows.hardPairs n).map fun p =>
      (DiskKernelRows.theta ((DiskKernelRows.pos r p.1 : ℤ) - (DiskKernelRows.pos r p.2 : ℤ)) : K) *
        scaleTable c s p.1 p.2).sum =
      c * ((DiskKernelRows.hardPairs n).map fun p =>
      (DiskKernelRows.theta ((DiskKernelRows.pos r p.1 : ℤ) - (DiskKernelRows.pos r p.2 : ℤ)) : K) *
        s p.1 p.2).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [scaleTable]
    ring
  unfold DiskKernelRows.E
  rw [h1, h2]
  simp only [scaleTable]
  ring

omit [CharZero K] in
theorem K1row_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) (r : List ℕ) :
    DiskKernelRows.K1row n (scaleTable c s) r = c * DiskKernelRows.K1row n s r := by
  unfold DiskKernelRows.K1row
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [q_scale]
  ring

omit [CharZero K] in
theorem K2row_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) (r : List ℕ) :
    DiskKernelRows.K2row n (scaleTable c s) r = c ^ 2 * DiskKernelRows.K2row n s r := by
  unfold DiskKernelRows.K2row
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [q_scale, E_scale]
  ring

theorem K3row_scale (n : ℕ) (c : K) (s : ℕ → ℕ → K) (r : List ℕ) :
    DiskKernelRows.K3row n (scaleTable c s) r = c ^ 3 * DiskKernelRows.K3row n s r := by
  unfold DiskKernelRows.K3row
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [q_scale, E_scale]
  ring

/-- **The canonical source is homogeneous of weight four in the table**, given the period scaling by `c ^ 2` and
the column scaling by `c` on the basis columns. -/
theorem diskSourceCanonical_scale_of (n : ℕ) (c : K) (s : ℕ → ℕ → K)
    (P2 P2' : List ℕ → List ℕ → K) (C C' : List ℕ → K)
    (hP : ∀ r ∈ DiskKernelRows.columns n, ∀ r' ∈ DiskKernelRows.columns n, P2' r r' = c ^ 2 * P2 r r')
    (hC : ∀ r ∈ DiskKernelRows.columns n, C' r = c * C r) :
    DiskKernelRows.diskSourceCanonical n (scaleTable c s) P2' C' =
      c ^ 4 * DiskKernelRows.diskSourceCanonical n s P2 C := by
  have hin : ∀ r ∈ DiskKernelRows.columns n,
      ((DiskKernelRows.columns n).map fun r' => P2' r r' * C' r').sum =
        c ^ 3 * ((DiskKernelRows.columns n).map fun r' => P2 r r' * C r').sum := by
    intro r hr
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r' hr' => ?_)
    rw [hP r hr r' hr', hC r' hr']
    ring
  have h3 : ((DiskKernelRows.columns n).map fun r =>
      DiskKernelRows.K3row n (scaleTable c s) r * C' r).sum =
      c ^ 4 * ((DiskKernelRows.columns n).map fun r => DiskKernelRows.K3row n s r * C r).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [K3row_scale, hC r hr]
    ring
  have h1 : ((DiskKernelRows.columns n).map fun r =>
      DiskKernelRows.K1row n (scaleTable c s) r *
        ((DiskKernelRows.columns n).map fun r' => P2' r r' * C' r').sum).sum =
      c ^ 4 * ((DiskKernelRows.columns n).map fun r =>
      DiskKernelRows.K1row n s r *
        ((DiskKernelRows.columns n).map fun r' => P2 r r' * C r').sum).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [K1row_scale, hin r hr]
    ring
  unfold DiskKernelRows.diskSourceCanonical
  rw [h3, h1]
  ring

omit [CharZero K] in
/-- Below four inputs there is no signed term (`hardLabels n = []`), so the canonical source vanishes
identically. -/
theorem diskSourceCanonical_eq_zero_of_lt_four (n : ℕ) (hn : n < 4) (s : ℕ → ℕ → K)
    (P2 : List ℕ → List ℕ → K) (C : List ℕ → K) :
    DiskKernelRows.diskSourceCanonical n s P2 C = 0 := by
  have hT : DiskKernelRows.terms n = [] := by
    have h3 : n - 3 = 0 := by omega
    simp [DiskKernelRows.terms, DiskKernelRows.hardLabels, h3]
  have h1 : ∀ r, DiskKernelRows.K1row n s r = 0 := by
    intro r
    simp [DiskKernelRows.K1row, DiskKernelRows.termsOf, hT]
  have h3 : ∀ r, DiskKernelRows.K3row n s r = 0 := by
    intro r
    simp [DiskKernelRows.K3row, DiskKernelRows.termsOf, hT]
  unfold DiskKernelRows.diskSourceCanonical
  simp [h1, h3]

/-! ### B3. Legs, table, NLSM vector, words -/

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem half_smul_comm (a : K) (P : V) : (1 / 2 : K) • (a • P) = a • ((1 / 2 : K) • P) :=
  smul_comm _ _ _

omit [CharZero K] in
theorem endpointLegN_smul (a : K) (k : ℕ → V) (P : V) (n i : ℕ) :
    DiskSource.endpointLegN K (fun j => a • k j) (a • P) n i =
      a • DiskSource.endpointLegN K k P n i := by
  unfold DiskSource.endpointLegN
  split_ifs
  · rfl
  · exact half_smul_comm a P
  · exact (smul_zero a).symm

omit [CharZero K] in
/-- **BJ1(a), table.**  The 029 Mandelstam table of the scaled momenta is the `a ^ 2`-scaled table (all `a`). -/
theorem mandelstam_smul (B : LinearMap.BilinForm K V) (a : K) (k : ℕ → V) (P : V) (n : ℕ) :
    DiskSource.mandelstam B (fun j => a • k j) (a • P) n =
      scaleTable (a ^ 2) (DiskSource.mandelstam B k P n) := by
  funext i j
  simp only [DiskSource.mandelstam, scaleTable, endpointLegN_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  ring

omit [CharZero K] in
theorem diskWord_smul (a : K) (k : ℕ → V) (P : V) (r : List ℕ) :
    DiskSource.diskWord K (fun j => a • k j) (a • P) r =
      CayleyTrees.scale a (DiskSource.diskWord K k P r) := by
  simp only [DiskSource.diskWord, CayleyTrees.scale, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, half_smul_comm]

omit [CharZero K] in
/-- **BJ1(a), NLSM vector.**  `Cvec` of the scaled momenta is `a ^ 2` times `Cvec` (`a ≠ 0`; 027
`amplitude_scale`). -/
theorem Cvec_smul (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (k : ℕ → V) (P : V) (n : ℕ)
    (r : List ℕ) :
    DiskSource.Cvec B (fun j => a • k j) (a • P) n r = a ^ 2 * DiskSource.Cvec B k P n r := by
  rw [DiskSource.Cvec_eq_amplitude, DiskSource.Cvec_eq_amplitude, diskWord_smul,
    SourceHomogeneous.amplitude_scale B ha]

omit [CharZero K] in
theorem hardWord_smul (a : K) (k : ℕ → V) (n : ℕ) :
    DiskSource.hardWord (fun j => a • k j) n = CayleyTrees.scale a (DiskSource.hardWord k n) := by
  simp only [DiskSource.hardWord, CayleyTrees.scale, List.map_map, Function.comp_def]

omit [CharZero K] in
theorem scale_rotate (a : K) (w : List V) (j : ℕ) :
    (CayleyTrees.scale a w).rotate j = CayleyTrees.scale a (w.rotate j) :=
  (List.map_rotate _ _ _).symm

omit [CharZero K] in
theorem subBlock_scale (a : K) (w : List V) (i l : ℕ) :
    DiskSource.subBlock (CayleyTrees.scale a w) i l =
      CayleyTrees.scale a (DiskSource.subBlock w i l) := by
  simp only [DiskSource.subBlock, CayleyTrees.scale, List.map_take, List.map_drop]

/-! ### B4. Regularity, disk source, tree sum, contact difference -/

omit [CharZero K] in
theorem regularWord_scale_iff (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (w : List V) :
    DiskSource.RegularWord B (CayleyTrees.scale a w) ↔ DiskSource.RegularWord B w := by
  unfold DiskSource.RegularWord
  simp only [CayleyTrees.length_scale, subBlock_scale, CayleyTrees.total_scale, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ha, false_or]

omit [CharZero K] in
/-- **BJ1(d).**  `RegularChannels` is invariant under the scaling (`a ≠ 0`). -/
theorem regularChannels_smul_iff (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (k : ℕ → V)
    (P : V) (n : ℕ) :
    DiskSource.RegularChannels B (fun j => a • k j) (a • P) n ↔
      DiskSource.RegularChannels B k P n := by
  unfold DiskSource.RegularChannels
  simp only [diskWord_smul, SourceHomogeneous.scale_dropLast, regularWord_scale_iff B ha,
    hardWord_smul, scale_rotate]

/-- **BJ1(b).**  The 029 disk source with the 083 actual period, of the scaled configuration, is `a ^ 8` times
the original (`a ≠ 0`), at every `n` (for `n < 4` both sides vanish). -/
theorem diskSource_actual_smul (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (k : ℕ → V)
    (P : V) (n : ℕ) :
    DiskSource.diskSource B (fun j => a • k j) (a • P) n
        (DiskActualPeriodSpecialization.actualPeriod K n
          (DiskSource.mandelstam B (fun j => a • k j) (a • P) n)) =
      a ^ 8 * DiskSource.diskSource B k P n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) := by
  unfold DiskSource.diskSource
  rw [mandelstam_smul]
  by_cases hn : 4 ≤ n
  · rw [diskSourceCanonical_scale_of n (a ^ 2) (DiskSource.mandelstam B k P n)
      (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) _
      (DiskSource.Cvec B k P n) _
      (fun r hr r' hr' => actualPeriod_scaleTable n hn r r' hr hr' _ _)
      (fun r _ => Cvec_smul B ha k P n r)]
    ring
  · rw [diskSourceCanonical_eq_zero_of_lt_four n (by omega),
      diskSourceCanonical_eq_zero_of_lt_four n (by omega), mul_zero]

omit [CharZero K] in
/-- **BJ1(c).**  The local tree sum of the scaled hard word with the scaled parent is `a ^ 8` times the original
(`a ≠ 0`; `ChiralAction.treeSum_scale`). -/
theorem treeSum_hard_smul (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (k : ℕ → V) (P : V)
    (h : ℕ) :
    ChiralAction.treeSum B (a • P) ((List.range h).map fun i => a • k (i + 1)) =
      a ^ 8 * ChiralAction.treeSum B P ((List.range h).map fun i => k (i + 1)) := by
  have hw : ((List.range h).map fun i => a • k (i + 1)) =
      CayleyTrees.scale a ((List.range h).map fun i => k (i + 1)) := by
    simp only [CayleyTrees.scale, List.map_map, Function.comp_def]
  rw [hw, ChiralAction.treeSum_scale B ha]

/-- **BJ1, headline.**  The literal left side of 262 `ContactRep` (disk source with the 083 actual period minus
the local tree sum, at `n = h + 2`), evaluated on the scaled configuration, is `a ^ 8` times its value on the
original configuration, for every `h` and every `a ≠ 0`.  No kinematic hypothesis. -/
theorem contactLHS_smul (B : LinearMap.BilinForm K V) {a : K} (ha : a ≠ 0) (k : ℕ → V) (P : V)
    (h : ℕ) :
    DiskSource.diskSource B (fun j => a • k j) (a • P) (h + 2)
        (DiskActualPeriodSpecialization.actualPeriod K (h + 2)
          (DiskSource.mandelstam B (fun j => a • k j) (a • P) (h + 2))) -
      ChiralAction.treeSum B (a • P) ((List.range h).map fun i => a • k (i + 1)) =
    a ^ 8 * (DiskSource.diskSource B k P (h + 2)
        (DiskActualPeriodSpecialization.actualPeriod K (h + 2)
          (DiskSource.mandelstam B k P (h + 2))) -
      ChiralAction.treeSum B P ((List.range h).map fun i => k (i + 1))) := by
  rw [diskSource_actual_smul B ha, treeSum_hard_smul B ha, mul_sub]

omit [CharZero K] in
/-- The kinematic hypotheses of `ContactRep` (nullity, conservation) are preserved by the scaling (all `a`). -/
theorem contactHyps_smul (B : LinearMap.BilinForm K V) (a : K) (k : ℕ → V) (P : V) (h : ℕ)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 h, k i) + P = 0) :
    (∀ i, 1 ≤ i → i ≤ h → B (a • k i) (a • k i) = 0) ∧ B (a • P) (a • P) = 0 ∧
      (∑ i ∈ Finset.Icc 1 h, a • k i) + a • P = 0 := by
  refine ⟨fun i h1 h2 => ?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull i h1 h2, mul_zero]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  · rw [← Finset.smul_sum, ← smul_add, hcons, smul_zero]

omit [CharZero K] in
/-- The 262 physical table of the scaled legs is the `a ^ 2`-scaled table (all `a`). -/
theorem physTable_legOf_smul (B : LinearMap.BilinForm K V) (a : K) (k : ℕ → V) (P : V) (h : ℕ) :
    EndgameFrame262.physTable B (EndgameFrame262.legOf (fun j => a • k j) (a • P) h) =
      fun e => a ^ 2 * EndgameFrame262.physTable B (EndgameFrame262.legOf k P h) e := by
  funext e
  have hl : ∀ o, EndgameFrame262.legOf (fun j => a • k j) (a • P) h o =
      a • EndgameFrame262.legOf k P h o := by
    intro o
    cases o <;> rfl
  simp only [EndgameFrame262.physTable, hl, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end

/-! ## C. BJ2: a scaling-covariant polynomial is its degree-four component modulo the row ideal -/

section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Scaled evaluation through the homogeneous components (every `c`). -/
theorem eval_mul_eq_sum_components {σ : Type*} (Q : MvPolynomial σ K) (y : σ → K) (c : K) :
    eval (fun e => c * y e) Q =
      ∑ d ∈ Finset.range (Q.totalDegree + 1), c ^ d * eval y (homogeneousComponent d Q) := by
  conv_lhs => rw [← sum_homogeneousComponent Q]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ =>
    eval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous d Q) c y

omit [CharZero K] in
theorem eval_eq_sum_components {σ : Type*} (Q : MvPolynomial σ K) (y : σ → K) :
    eval y Q = ∑ d ∈ Finset.range (Q.totalDegree + 1), eval y (homogeneousComponent d Q) := by
  conv_lhs => rw [← sum_homogeneousComponent Q]
  rw [map_sum]

/-- The squares of the nonzero elements of a characteristic-zero field form an infinite set. -/
theorem infinite_of_forall_sq {S : Set K} (hS : ∀ a : K, a ≠ 0 → a ^ 2 ∈ S) : S.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m : K) + 1) ^ 2) ?_ ?_
  · intro m m' hmm
    have h1 : (((m + 1) ^ 2 : ℕ) : K) = (((m' + 1) ^ 2 : ℕ) : K) := by
      push_cast
      exact hmm
    have h2 : (m + 1) ^ 2 = (m' + 1) ^ 2 := Nat.cast_injective h1
    have h3 : m + 1 = m' + 1 := Nat.pow_left_injective (by norm_num) h2
    omega
  · intro m
    exact hS _ (Nat.cast_add_one_ne_zero m)

/-- **Pointwise step.**  If `Q (a ^ 2 • y) = a ^ 8 * Q y` for every `a ≠ 0`, then every homogeneous component of
`Q` of degree `d ≠ 4` vanishes at `y` (the univariate polynomial `Σ_j Q_j(y) t ^ j − Q(y) t ^ 4` has every nonzero
square as a root). -/
theorem eval_component_eq_zero {σ : Type*} (Q : MvPolynomial σ K) (y : σ → K)
    (hy : ∀ a : K, a ≠ 0 → eval (fun e => a ^ 2 * y e) Q = a ^ 8 * eval y Q) (d : ℕ)
    (hd : d ≠ 4) : eval y (homogeneousComponent d Q) = 0 := by
  by_cases hdN : d ≤ Q.totalDegree
  · have hroot : ∀ a : K, a ≠ 0 → a ^ 2 ∈ {t : K | Polynomial.IsRoot
        (∑ j ∈ Finset.range (Q.totalDegree + 1),
            Polynomial.C (eval y (homogeneousComponent j Q)) * Polynomial.X ^ j -
          Polynomial.C (eval y Q) * Polynomial.X ^ 4) t} := by
      intro a ha
      have h1 := hy a ha
      rw [eval_mul_eq_sum_components] at h1
      have h2 : (∑ j ∈ Finset.range (Q.totalDegree + 1),
          eval y (homogeneousComponent j Q) * (a ^ 2) ^ j) =
          ∑ j ∈ Finset.range (Q.totalDegree + 1), (a ^ 2) ^ j * eval y (homogeneousComponent j Q) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [h2, h1]
      ring
    have hF := Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_forall_sq hroot)
    have hc := congrArg (fun p : Polynomial K => p.coeff d) hF
    have hdN' : d < Q.totalDegree + 1 := by omega
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, hdN', hd, ite_true, ite_false,
      sub_zero] at hc
    exact hc
  · rw [homogeneousComponent_eq_zero d Q (by omega), map_zero]

/-- **BJ2, pointwise form.**  Under the scaling covariance at `y`, `Q − Q₄` vanishes at `y`. -/
theorem eval_sub_homogeneousComponent_four {σ : Type*} (Q : MvPolynomial σ K) (y : σ → K)
    (hy : ∀ a : K, a ≠ 0 → eval (fun e => a ^ 2 * y e) Q = a ^ 8 * eval y Q) :
    eval y (Q - homogeneousComponent 4 Q) = 0 := by
  have h4 : ∑ d ∈ Finset.range (Q.totalDegree + 1), eval y (homogeneousComponent d Q) =
      eval y (homogeneousComponent 4 Q) := by
    refine Finset.sum_eq_single 4 (fun d _ hd => eval_component_eq_zero Q y hy d hd) (fun h4 => ?_)
    rw [Finset.mem_range] at h4
    rw [homogeneousComponent_eq_zero 4 Q (by omega), map_zero]
  rw [map_sub, eval_eq_sum_components Q y, h4, sub_self]

omit [CharZero K] in
/-- The degree-four component has total degree at most four. -/
theorem totalDegree_homogeneousComponent_four_le {σ : Type*} (Q : MvPolynomial σ K) :
    (homogeneousComponent 4 Q).totalDegree ≤ 4 :=
  (homogeneousComponent_isHomogeneous 4 Q).totalDegree_le

attribute [local instance] LinearDivisorCriterion255.optionOrder

/-- **BJ2.**  In the 255 copy of the 009 Mandelstam ring (`OPair h`, `row`, `rowIdeal`), over a characteristic-zero
field: if `Q (a ^ 2 • y) = a ^ 8 * Q y` for every `a ≠ 0` at every conserved table `y` with `D y ≠ 0`, and
`D ∉ rowIdeal`, then `Q` is congruent to its degree-four homogeneous component modulo the row ideal (`2 ≤ h`:
255 `mem_rowIdeal_iff`, `rowIdeal_isPrime`). -/
theorem homogeneous_rep_mod_rowIdeal {h : ℕ} (hh : 2 ≤ h)
    (Q D : MvPolynomial (LinearDivisorCriterion255.OPair h) K)
    (hD : D ∉ LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h)))
    (hsc : ∀ y : LinearDivisorCriterion255.OPair h → K,
      (∀ o, eval y (LinearDivisorCriterion255.row (K := K) o) = 0) → eval y D ≠ 0 →
        ∀ a : K, a ≠ 0 → eval (fun e => a ^ 2 * y e) Q = a ^ 8 * eval y Q) :
    Q - homogeneousComponent 4 Q ∈ LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h)) := by
  have hmem : (Q - homogeneousComponent 4 Q) * D ∈
      LinearDivisorCriterion255.rowIdeal (K := K) (ν := Option (Fin h)) := by
    rw [LinearDivisorCriterion255.mem_rowIdeal_iff hh]
    intro y hy
    rw [map_mul]
    by_cases hDy : eval y D = 0
    · rw [hDy, mul_zero]
    · rw [eval_sub_homogeneousComponent_four Q y (hsc y hy hDy), zero_mul]
  exact ((LinearDivisorCriterion255.rowIdeal_isPrime (K := K) hh).mem_or_mem hmem).resolve_right hD

end

/-! ## D. BJ3: the degree-four contact representative (labelled reduction; the only section using `hD`, `hreg`,
`hQ0`, `hQ`) -/

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- Rational realization, hard legs: `realK h j = Pi.single (j - 1) 1` for `1 ≤ j ≤ h`, else `0`. -/
def realK (h : ℕ) (j : ℕ) : Fin h → ℚ :=
  if hj : 1 ≤ j ∧ j ≤ h then Pi.single ⟨j - 1, by omega⟩ 1 else 0

/-- Rational realization, parent: minus the sum of the hard legs. -/
def realP (h : ℕ) : Fin h → ℚ := -∑ j ∈ Finset.Icc 1 h, realK h j

theorem realK_succ (h : ℕ) (i : Fin h) : realK h ((i : ℕ) + 1) = Pi.single i 1 := by
  have h1 : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ h := ⟨by omega, by omega⟩
  rw [realK, dite_eq_left h1]
  congr 1

theorem realP_eq (h : ℕ) : realP h = -∑ i : Fin h, Pi.single i (1 : ℚ) := by
  rw [realP, ← EndgameFrame262.sum_fin_eq_sum_Icc]
  simp only [realK_succ]

theorem realK_cons (h : ℕ) : (∑ j ∈ Finset.Icc 1 h, realK h j) + realP h = 0 := by
  rw [realP, add_neg_cancel]

theorem matrixBilin_symm {h : ℕ} (G : Matrix (Fin h) (Fin h) ℚ) (hG : ∀ i j, G i j = G j i)
    (v w : Fin h → ℚ) : Matrix.toBilin' G v w = Matrix.toBilin' G w v := by
  rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hG]
  ring

/-- The pair products of the realized legs are the 255 extended Gram entries `gExt G`. -/
theorem bilin_legOf_real {h : ℕ} (G : Matrix (Fin h) (Fin h) ℚ) (o o' : Option (Fin h)) :
    Matrix.toBilin' G (EndgameFrame262.legOf (realK h) (realP h) h o)
        (EndgameFrame262.legOf (realK h) (realP h) h o') =
      LinearDivisorCriterion255.gExt G o o' := by
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [EndgameFrame262.legOf, realP_eq, LinearDivisorCriterion255.gExt, map_neg,
        LinearMap.neg_apply, map_sum, LinearMap.sum_apply, Matrix.toBilin'_single]
      simp only [Finset.sum_neg_distrib, neg_neg]
      exact Finset.sum_comm
    | some j =>
      simp only [EndgameFrame262.legOf, realP_eq, realK_succ, LinearDivisorCriterion255.gExt,
        map_neg, LinearMap.neg_apply, map_sum, LinearMap.sum_apply, Matrix.toBilin'_single]
  | some i =>
    cases o' with
    | none =>
      simp only [EndgameFrame262.legOf, realP_eq, realK_succ, LinearDivisorCriterion255.gExt,
        map_neg, map_sum, Matrix.toBilin'_single]
    | some j =>
      simp only [EndgameFrame262.legOf, realK_succ, LinearDivisorCriterion255.gExt,
        Matrix.toBilin'_single]

/-- Over `ℚ`, `aeval` (for any `Algebra ℚ ℚ` instance: `ContactRep` carries the characteristic-zero one) is `eval`. -/
theorem aeval_eq_eval_rat {σ : Type*} [inst : Algebra ℚ ℚ] (x : σ → ℚ) (p : MvPolynomial σ ℚ) :
    @MvPolynomial.aeval ℚ ℚ σ _ _ inst x p = MvPolynomial.eval x p := by
  rw [aeval_def]
  have h : @algebraMap ℚ ℚ _ _ inst = RingHom.id ℚ := RingHom.ext_rat _ _
  rw [h]
  rfl

/-- **Realization of a conserved rational table** (255 `gOf`, `tabOf_gOf`): the 262 physical table of the legs
`realK h`, `realP h` in the form `Matrix.toBilin' (gOf y)` is `y`. -/
theorem real_physTable {h : ℕ} (y : ConstrainedGramActual.StrictPair (Option (Fin h)) → ℚ)
    (hy : ∀ o, eval y (ConstrainedGramActual.row (K := ℚ) o) = 0) :
    EndgameFrame262.physTable (Matrix.toBilin' (LinearDivisorCriterion255.gOf y))
      (EndgameFrame262.legOf (realK h) (realP h) h) = y := by
  have ht := LinearDivisorCriterion255.tabOf_gOf (K := ℚ) (h := h) y (fun j => hy (some j))
  funext e
  rw [← congrFun ht e]
  show 2 * _ = 2 * LinearDivisorCriterion255.gExt _ e.1.1 e.1.2
  rw [bilin_legOf_real]

/-- **BJ3 step (uses `hreg`, `hQ0` only).**  A contact representative `Q` (universe `0`) is scaling covariant
of weight `a ^ 8` under `y ↦ a ^ 2 • y` at every conserved rational table `y` with `D y ≠ 0`: realize `y`
(`real_physTable`), apply `hQ0` at the realization and at its `a`-scaled copy (regular by `hreg` and
`regularChannels_smul_iff`), and compare with BJ1 `contactLHS_smul`. -/
theorem scaling_of_contactRep (h : ℕ) (Q D : EndgameFrame262.MQ h)
    (hreg : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (k : ℕ → V)
      (P : V), (∀ v w, B v w = B w v) → (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
      (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) D ≠ 0 →
      DiskSource.RegularChannels B k P (h + 2))
    (hQ0 : EndgameFrame262.ContactRep.{0, 0} h Q) :
    ∀ y : ConstrainedGramActual.StrictPair (Option (Fin h)) → ℚ,
      (∀ o, eval y (ConstrainedGramActual.row (K := ℚ) o) = 0) → eval y D ≠ 0 →
        ∀ a : ℚ, a ≠ 0 → eval (fun e => a ^ 2 * y e) Q = a ^ 8 * eval y Q := by
  intro y hy hDy a ha
  have htab := real_physTable y hy
  have hsymm : ∀ v w, Matrix.toBilin' (LinearDivisorCriterion255.gOf y) v w =
      Matrix.toBilin' (LinearDivisorCriterion255.gOf y) w v :=
    matrixBilin_symm _ (LinearDivisorCriterion255.gOf_symm y)
  have hnull : ∀ i, 1 ≤ i → i ≤ h →
      Matrix.toBilin' (LinearDivisorCriterion255.gOf y) (realK h i) (realK h i) = 0 := by
    intro i h1 h2
    rw [realK, dite_eq_left ⟨h1, h2⟩, Matrix.toBilin'_single]
    exact LinearDivisorCriterion255.gOf_diag y _
  have hPn : Matrix.toBilin' (LinearDivisorCriterion255.gOf y) (realP h) (realP h) = 0 := by
    have h1 := bilin_legOf_real (LinearDivisorCriterion255.gOf y) none none
    simp only [EndgameFrame262.legOf, LinearDivisorCriterion255.gExt] at h1
    rw [h1]
    exact LinearDivisorCriterion255.gOf_total y hy
  have hD' : MvPolynomial.aeval (EndgameFrame262.physTable (Matrix.toBilin' (LinearDivisorCriterion255.gOf y))
      (EndgameFrame262.legOf (realK h) (realP h) h)) D ≠ 0 := by
    rw [htab, aeval_eq_eval_rat]
    exact hDy
  have hreg1 := hreg (Fin h → ℚ) (Matrix.toBilin' (LinearDivisorCriterion255.gOf y)) (realK h) (realP h)
    hsymm hnull hPn (realK_cons h) hD'
  have hreg2 := (regularChannels_smul_iff (Matrix.toBilin' (LinearDivisorCriterion255.gOf y)) ha
    (realK h) (realP h) (h + 2)).mpr hreg1
  obtain ⟨hnull2, hPn2, hcons2⟩ := contactHyps_smul (Matrix.toBilin' (LinearDivisorCriterion255.gOf y))
    a (realK h) (realP h) h hnull hPn (realK_cons h)
  have e1 := hQ0 ℚ (Fin h → ℚ) (Matrix.toBilin' (LinearDivisorCriterion255.gOf y)) (realK h) (realP h)
    hsymm hnull hPn (realK_cons h) hreg1
  have e2 := hQ0 ℚ (Fin h → ℚ) (Matrix.toBilin' (LinearDivisorCriterion255.gOf y))
    (fun j => a • realK h j) (a • realP h) hsymm hnull2 hPn2 hcons2 hreg2
  rw [physTable_legOf_smul, htab, aeval_eq_eval_rat] at e2
  rw [htab, aeval_eq_eval_rat] at e1
  rw [← e1, ← e2]
  exact contactLHS_smul (Matrix.toBilin' (LinearDivisorCriterion255.gOf y)) ha (realK h) (realP h) h

/-- A contact representative changed by a rational row-ideal element is again a contact representative, in any
universe instance (262 `aeval_physTable_eq_zero_of_row`). -/
theorem contactRep_of_sub_mem.{u, v} {h : ℕ} {Q pc : EndgameFrame262.MQ h}
    (hmem : Q - pc ∈ ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)))
    (hQ : EndgameFrame262.ContactRep.{u, v} h Q) : EndgameFrame262.ContactRep.{u, v} h pc := by
  intro K _ _ V _ _ B k P hsymm hnull hP hcons hreg
  rw [hQ K V B k P hsymm hnull hP hcons hreg]
  have hz := EndgameFrame262.aeval_physTable_eq_zero_of_row h (Q - pc)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hmem) B (EndgameFrame262.legOf k P h) hsymm
    (EndgameFrame262.legOf_null B k P h hnull hP) (EndgameFrame262.legOf_sum k P h hcons)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- **BJ3, core (`2 ≤ h`).  LABELLED REDUCTION, not a proof of C3**: `hD` (task BG) and `hreg` (task BI) and the
two contact representations `hQ0`, `hQ` of some `Q` are inputs; the output is the degree-four component. -/
theorem contactRep_degree_four_of_two_le.{u, v} (h : ℕ) (hh : 2 ≤ h) (Q D : EndgameFrame262.MQ h)
    (hD : D ∉ ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)))
    (hreg : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (k : ℕ → V)
      (P : V), (∀ v w, B v w = B w v) → (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
      (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) D ≠ 0 →
      DiskSource.RegularChannels B k P (h + 2))
    (hQ0 : EndgameFrame262.ContactRep.{0, 0} h Q) (hQ : EndgameFrame262.ContactRep.{u, v} h Q) :
    ∃ pc : EndgameFrame262.MQ h, pc.totalDegree ≤ 4 ∧
      EndgameFrame262.ContactRep.{0, 0} h pc ∧ EndgameFrame262.ContactRep.{u, v} h pc := by
  have hmem : Q - homogeneousComponent 4 Q ∈
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) :=
    homogeneous_rep_mod_rowIdeal hh Q D hD (scaling_of_contactRep h Q D hreg hQ0)
  exact ⟨homogeneousComponent 4 Q, totalDegree_homogeneousComponent_four_le Q,
    contactRep_of_sub_mem hmem hQ0, contactRep_of_sub_mem hmem hQ⟩

/-- **BJ3 (packet statement, `4 ≤ h`).  LABELLED REDUCTION to the inputs `hD` (task BG), `hreg` (task BI) and the
contact representations `hQ0`, `hQ` (the open C3 divisor argument).  Theorem 1 stays OPEN.** -/
theorem contactRep_degree_four.{u, v} (h : ℕ) (hh : 4 ≤ h) (Q D : EndgameFrame262.MQ h)
    (hD : D ∉ ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)))
    (hreg : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (k : ℕ → V)
      (P : V), (∀ v w, B v w = B w v) → (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
      (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) D ≠ 0 →
      DiskSource.RegularChannels B k P (h + 2))
    (hQ0 : EndgameFrame262.ContactRep.{0, 0} h Q) (hQ : EndgameFrame262.ContactRep.{u, v} h Q) :
    ∃ pc : EndgameFrame262.MQ h, pc.totalDegree ≤ 4 ∧
      EndgameFrame262.ContactRep.{0, 0} h pc ∧ EndgameFrame262.ContactRep.{u, v} h pc :=
  contactRep_degree_four_of_two_le h (by omega) Q D hD hreg hQ0 hQ

end

end

end YMEYM.ContactDegree267
