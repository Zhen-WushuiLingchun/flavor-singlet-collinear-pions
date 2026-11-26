import YMEYM.QTDSQuarticTreeSum237
import YMEYM.QTDSPolarizedRoot

/-!
# Component 272, module 1 (T1): the literal matrix source operator on position-tagged waves

Paper `manuscript/paper-v1.15.tex` (SHA-256 `de5b92d3...1c9a`), `eq:qtds-operator` (right side),
`eq:qtds-vertices`, `prop:finite-source` (`eq:qtds-alln`), appendix `app:qtds-proof`.

Model (frozen package `qtds-finite-matrix-variation-20260930`): for a momentum word `u` the
positions are `Fin (u.length + 1)`; the entry `(i, j)` of a field is the coefficient of the
interval word `intervalWord u i j` (letters `i, ..., j-1`), the edge momentum is
`edgeMomentum (wordPotential u) i j = total (intervalWord u i j)`, and
`QTDSFourierMatrix.fourierInner im h mu` is the Fourier derivative `d_mu` with `im` playing `i`.

New objects (all defined literally, nothing assumed about them):
* `sourceDeriv g im h P = sum_mu (-2 im (g P)_mu) d_mu`, the paper's `D^_P = -2 i D_P`
  (`D^_P e^{ik.x} = (2 P.k) e^{ik.x}` exactly when `im ^ 2 = -1`, `sourceDeriv_entry_of_sq`);
* `sourceOperator D X B = ((D X)(D B) + (D X) B (D X) B)^2`, the bracket of `eq:qtds-operator`;
* `parityProj`, `OddSupp`, `EvenSupp` (position parity bookkeeping);
* `posInterval`, `wordMatrix` (the coefficient map from graded word series to position matrices);
* `quarticRoot`: the root entry of `sourceOperator` on the `j`-th open reading `w.rotate j` of the
  cyclic word, with the actual polarity of the reading (`decide (j % 2 = s)`).

Modelling choice (stated, not proved): the paper's trace `Tr` at the coefficient of a cyclic word
with distinct position labels is represented by the sum over the open readings `w.rotate j` of the
root entry `(firstPosition, lastPosition)`, each reading in its own position-matrix model.

Headlines: `root_eq`, `root_positive_eq_wc`, `root_negative_eq_zero`, `quartic_root_sum_eq_W`,
`quartic_root_sum_eq_W_action`. Nothing here proves `prop:finite-source`, `eq:qtds-action`,
`eq:qtds-operator` or Theorem 2; no function spaces, LSZ or Euler-Lagrange chain rule.
-/

set_option autoImplicit false

namespace YMEYM.QTDSSourceCoefficient272

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSWordDerivation121
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131 YMEYM.QTDSCurrentMap129
  YMEYM.QTDSFourierMatrix YMEYM.QTDSWordPathBridge YMEYM.QTDSPolarizedRoot
  YMEYM.QTDSQuarticTreeSum237

/-! ## 1. Cut positions and position intervals -/

section
variable {α β : Type*} [AddCommMonoid β]

/-- The two-piece cuts of a list are indexed by the cut position `m <= |L|`. -/
theorem sum_cuts2_eq_sum_range (L : List α) (F : List α × List α → β) :
    ((cuts2 L).map F).sum = ∑ m ∈ Finset.range (L.length + 1), F (L.take m, L.drop m) := by
  induction L generalizing F with
  | nil => simp [cuts2]
  | cons x l ih =>
    rw [sum_cuts2_cons, ih (fun t => F (x :: t.1, t.2)), List.length_cons,
      Finset.sum_range_succ' (fun m => F ((x :: l).take m, (x :: l).drop m))]
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
    rw [add_comm]

end

section
variable {ι : Type*}

/-- Letters `i, ..., j-1` of a position word. -/
def posInterval (v : List ι) (i j : ℕ) : List ι := (v.drop i).take (j - i)

theorem posInterval_length (v : List ι) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v.length) :
    (posInterval v i j).length = j - i := by
  simp only [posInterval, List.length_take, List.length_drop]
  omega

theorem posInterval_take (v : List ι) {i j m : ℕ} (hm : m ≤ j - i) :
    (posInterval v i j).take m = posInterval v i (i + m) := by
  simp only [posInterval, List.take_take]
  congr 1
  omega

theorem posInterval_drop (v : List ι) (i j m : ℕ) :
    (posInterval v i j).drop m = posInterval v (i + m) j := by
  simp only [posInterval, List.drop_take, List.drop_drop]
  congr 1
  omega

theorem posInterval_self (v : List ι) (i : ℕ) : posInterval v i i = [] := by
  simp [posInterval]

end

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q] {ι : Type*}

omit [Field K] [Fintype q] [DecidableEq q] in
/-- The interval word of a momentum word realised by a position word `v` (`v.map k = u`). -/
theorem intervalWord_eq_map {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u)
    (i j : Fin (u.length + 1)) : intervalWord u i j = (posInterval v i.val j.val).map k := by
  subst hk
  simp [intervalWord, posInterval, List.map_take, List.map_drop]

omit [Field K] [Fintype q] [DecidableEq q] in
theorem intervalWord_infix (u : List (q → K)) (i j : Fin (u.length + 1)) :
    intervalWord u i j <:+: u :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

end

/-! ## 2. The word-matrix map -/

section
variable {K : Type*} [Field K] {W ι : Type*}

theorem graded_add {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g) : Graded (f + g) :=
  fun n w hn => by
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hf n w hn, hg n w hn, add_zero]

/-- Entry `(i, j)`, `i <= j`, is the word coefficient of the position interval `v[i, j)`. -/
noncomputable def wordMatrix (u : List W) (v : List ι) (f : WordSeries K ι) :
    Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K :=
  fun i j => if i.val ≤ j.val then wc f (posInterval v i.val j.val) else 0

theorem wordMatrix_add (u : List W) (v : List ι) (f g : WordSeries K ι) :
    wordMatrix u v (f + g) = wordMatrix u v f + wordMatrix u v g := by
  ext i j
  simp only [wordMatrix, Matrix.add_apply]
  split_ifs
  · exact wc_add f g _
  · simp

theorem wordMatrix_one {u : List W} {v : List ι} (hv : v.length = u.length) :
    wordMatrix u v (1 : WordSeries K ι) = 1 := by
  ext i j
  have hj := j.isLt
  simp only [wordMatrix, Matrix.one_apply]
  by_cases hij : i.val ≤ j.val
  · rw [iteT hij, QTDSChiralDictionary236.wc_one]
    by_cases heq : i = j
    · subst heq
      simp [posInterval_self]
    · have hne : posInterval v i.val j.val ≠ [] := by
        intro h
        have hl := congrArg List.length h
        rw [posInterval_length v hij (by omega), List.length_nil] at hl
        exact heq (Fin.ext (by omega))
      rw [iteF hne, iteF heq]
  · rw [iteF hij, iteF (fun h : i = j => hij (by rw [h]))]

/-- **Multiplicativity on graded series** (131 `wc_mul` and the cut-position lemma). -/
theorem wordMatrix_mul {u : List W} {v : List ι} (hv : v.length = u.length)
    {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g) :
    wordMatrix u v (f * g) = wordMatrix u v f * wordMatrix u v g := by
  ext i j
  have hj := j.isLt
  rw [Matrix.mul_apply]
  simp only [wordMatrix]
  by_cases hij : i.val ≤ j.val
  · rw [iteT hij, wc_mul hf hg, sum_cuts2_eq_sum_range, posInterval_length v hij (by omega)]
    have hsub : Finset.Ico i.val (j.val + 1) ⊆ Finset.range (u.length + 1) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      omega
    calc ∑ m ∈ Finset.range (j.val - i.val + 1),
          wc f ((posInterval v i.val j.val).take m) * wc g ((posInterval v i.val j.val).drop m)
        = ∑ m ∈ Finset.range (j.val + 1 - i.val),
            wc f (posInterval v i.val (i.val + m)) * wc g (posInterval v (i.val + m) j.val) := by
          rw [show j.val + 1 - i.val = j.val - i.val + 1 by omega]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [posInterval_take v (by omega), posInterval_drop]
      _ = ∑ x ∈ Finset.Ico i.val (j.val + 1),
            wc f (posInterval v i.val x) * wc g (posInterval v x j.val) :=
          (Finset.sum_Ico_eq_sum_range
            (fun x => wc f (posInterval v i.val x) * wc g (posInterval v x j.val)) _ _).symm
      _ = ∑ x ∈ Finset.Ico i.val (j.val + 1),
            (if i.val ≤ x then wc f (posInterval v i.val x) else 0) *
              (if x ≤ j.val then wc g (posInterval v x j.val) else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_Ico] at hx
          rw [iteT hx.1, iteT (by omega)]
      _ = ∑ x ∈ Finset.range (u.length + 1),
            (if i.val ≤ x then wc f (posInterval v i.val x) else 0) *
              (if x ≤ j.val then wc g (posInterval v x j.val) else 0) := by
          refine Finset.sum_subset hsub fun x _ hx => ?_
          rw [Finset.mem_Ico] at hx
          by_cases h1 : i.val ≤ x
          · rw [iteF (show ¬ x ≤ j.val by omega), mul_zero]
          · rw [iteF h1, zero_mul]
      _ = _ := (Fin.sum_univ_eq_sum_range (fun x => (if i.val ≤ x then
            wc f (posInterval v i.val x) else 0) *
              (if x ≤ j.val then wc g (posInterval v x j.val) else 0)) (u.length + 1)).symm
  · rw [iteF hij]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : i.val ≤ x.val
    · rw [iteF (show ¬ x.val ≤ j.val by omega), mul_zero]
    · rw [iteF h1, zero_mul]

theorem wordMatrix_pow {u : List W} {v : List ι} (hv : v.length = u.length)
    {f : WordSeries K ι} (hf : Graded f) (r : ℕ) :
    wordMatrix u v (f ^ r) = wordMatrix u v f ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, wordMatrix_one hv]
  | succ r ih =>
    rw [pow_succ, pow_succ, wordMatrix_mul hv (QTDSChiralDictionary236.graded_pow hf r) hf, ih]

/-- The root entry reads the coefficient of the whole position word. -/
theorem wordMatrix_root {u : List W} {v : List ι} (hv : v.length = u.length)
    (f : WordSeries K ι) :
    wordMatrix u v f 0 ⟨u.length, by omega⟩ = wc f v := by
  simp only [wordMatrix, posInterval, Fin.val_zero, Nat.zero_le, ↓reduceIte, List.drop_zero,
    Nat.sub_zero]
  rw [← hv, List.take_length]

end

/-! ## 3. The source derivation `D^_P` on position matrices -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The source derivation** `D^_P = sum_mu (-2 im (g P)_mu) d_mu` (paper: `D^_P = -2 i D_P`,
`D_P = P^mu d_mu`), built literally from the frozen Fourier derivative `fourierInner`. -/
noncomputable def sourceDeriv (g : Matrix q q K) (im : K) (h : n → q → K) (P : q → K) :
    NCDerivation (Matrix n n K) where
  toAdd :=
    { toFun := fun A => ∑ μ, (-2 * im * Matrix.mulVec g P μ) • (fourierInner im h μ).apply A
      map_zero' := by simp [NCDerivation.apply]
      map_add' := by
        intro A B
        simp only [NCDerivation.map_add, smul_add, Finset.sum_add_distrib] }
  leibniz := by
    intro A B
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, NCDerivation.map_mul, smul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- Entry formula: multiplication by `-2 im^2 G(Delta_ij, P)`, `Delta_ij = h j - h i`. -/
theorem sourceDeriv_entry (g : Matrix q q K) (im : K) (h : n → q → K) (P : q → K)
    (A : Matrix n n K) (i j : n) :
    (sourceDeriv g im h P).apply A i j =
      -2 * im ^ 2 * Matrix.toBilin' g (edgeMomentum h i j) P * A i j := by
  change (∑ μ, (-2 * im * Matrix.mulVec g P μ) • (fourierInner im h μ).apply A) i j = _
  rw [Matrix.sum_apply, Matrix.toBilin'_apply']
  simp only [Matrix.smul_apply, fourierInner_entry, smul_eq_mul, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- **The `im ^ 2 = -1` convention**: the entry weight is `2 G(Delta_ij, P) = 2 P.Delta_ij`. -/
theorem sourceDeriv_entry_of_sq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (h : n → q → K) (P : q → K) (A : Matrix n n K) (i j : n) :
    (sourceDeriv g im h P).apply A i j =
      2 * Matrix.toBilin' g (edgeMomentum h i j) P * A i j := by
  rw [sourceDeriv_entry, him]
  ring

theorem sourceDeriv_diagonal_mul (g : Matrix q q K) (im : K) (h : n → q → K) (P : q → K)
    (d : n → K) (A : Matrix n n K) :
    (sourceDeriv g im h P).apply (Matrix.diagonal d * A) =
      Matrix.diagonal d * (sourceDeriv g im h P).apply A := by
  ext i j
  rw [sourceDeriv_entry, Matrix.diagonal_mul, Matrix.diagonal_mul, sourceDeriv_entry]
  ring

omit [Fintype q] [DecidableEq q] in
theorem currentMap_X_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (k : ι → q → K) :
    (currentMap G k).X = currentSeries G k := rfl

end

/-! ## 4. The derivation intertwines the word-series derivation (121) -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem wordMatrix_deriv (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) (f : WordSeries K ι) :
    wordMatrix u v ((seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)).apply f) =
      (sourceDeriv g im (wordPotential u) P).apply (wordMatrix u v f) := by
  ext i j
  rw [sourceDeriv_entry_of_sq g him]
  simp only [wordMatrix]
  split_ifs with hij
  · rw [wc_deriv (Matrix.toBilin' g) k P f, edgeMomentum_wordPotential u i j hij,
      intervalWord_eq_map hk]
    rfl
  · rw [mul_zero]

omit [Fintype q] [DecidableEq q] in
theorem wordMatrix_currentSeries (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    wordMatrix u v (currentSeries G k) = tableField u (curr G) := by
  ext i j
  simp only [wordMatrix, tableField]
  by_cases hlt : i.val < j.val
  · rw [iteT hlt.le, iteT hlt, wc_currentSeries, intervalWord_eq_map hk]
  · rw [iteF hlt]
    split_ifs with hle
    · rw [show j.val = i.val by omega, posInterval_self, wc_currentSeries, List.map_nil]
      exact curr_of_even G rfl
    · rfl

omit [Fintype q] [DecidableEq q] in
theorem wordMatrix_currentMap_B (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    wordMatrix u v (currentMap G k).B = tableField u (negCurrent G) := by
  ext i j
  simp only [wordMatrix, tableField]
  by_cases hlt : i.val < j.val
  · rw [iteT hlt.le, iteT hlt, wc_currentMap_B, intervalWord_eq_map hk]
  · rw [iteF hlt]
    split_ifs with hle
    · rw [show j.val = i.val by omega, posInterval_self, wc_currentMap_B, List.map_nil]
      exact negCurrent_of_even G rfl
    · rfl

end

/-! ## 5. Position parity -/

section
variable {K : Type*} [Field K]

/-- Projector onto the positions `i` with `i % 2 = (if b then 0 else 1)`
(the selector of the frozen `startField`). -/
def parityProj (m : ℕ) (b : Bool) : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal fun i => if i.val % 2 = (if b then 0 else 1) then 1 else 0

/-- Nonzero entries join positions of opposite parity (odd intervals). -/
def OddSupp {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j : Fin m, i.val % 2 = j.val % 2 → M i j = 0

/-- Nonzero entries join positions of equal parity (even intervals). -/
def EvenSupp {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j : Fin m, i.val % 2 ≠ j.val % 2 → M i j = 0

theorem parityProj_mul_apply {m : ℕ} (b : Bool) (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (parityProj m b * M : Matrix (Fin m) (Fin m) K) i j =
      if i.val % 2 = (if b then 0 else 1) then M i j else 0 := by
  rw [parityProj, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem mul_parityProj_apply {m : ℕ} (b : Bool) (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (M * parityProj m b : Matrix (Fin m) (Fin m) K) i j =
      if j.val % 2 = (if b then 0 else 1) then M i j else 0 := by
  rw [parityProj, Matrix.mul_diagonal]
  split_ifs <;> simp

theorem parityProj_add (m : ℕ) (b : Bool) :
    parityProj m b + parityProj m (!b) = (1 : Matrix (Fin m) (Fin m) K) := by
  ext i j
  simp only [parityProj, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> cases b <;> simp [h]
  · simp [hij]

theorem oddSupp_proj {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : OddSupp M) (b : Bool) :
    parityProj m b * M * parityProj m b = 0 := by
  ext i j
  rw [mul_parityProj_apply, parityProj_mul_apply, Matrix.zero_apply]
  by_cases h1 : j.val % 2 = (if b then 0 else 1)
  · rw [iteT h1]
    by_cases h2 : i.val % 2 = (if b then 0 else 1)
    · rw [iteT h2]
      exact hM i j (h2.trans h1.symm)
    · rw [iteF h2]
  · rw [iteF h1]

theorem evenSupp_proj {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : EvenSupp M) (b : Bool) :
    parityProj m b * M * parityProj m (!b) = 0 := by
  ext i j
  rw [mul_parityProj_apply, parityProj_mul_apply, Matrix.zero_apply]
  by_cases h1 : j.val % 2 = (if !b then 0 else 1)
  · rw [iteT h1]
    by_cases h2 : i.val % 2 = (if b then 0 else 1)
    · rw [iteT h2]
      refine hM i j ?_
      rw [h1, h2]
      cases b <;> simp
    · rw [iteF h2]
  · rw [iteF h1]

theorem oddSupp_mul_oddSupp {m : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : OddSupp M)
    (hN : OddSupp N) : EvenSupp (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : i.val % 2 = x.val % 2
  · rw [hM i x hx, zero_mul]
  · rw [hN x j (by omega), mul_zero]

theorem evenSupp_mul_oddSupp {m : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : EvenSupp M)
    (hN : OddSupp N) : OddSupp (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : i.val % 2 = x.val % 2
  · rw [hN x j (by omega), mul_zero]
  · rw [hM i x hx, zero_mul]

theorem evenSupp_add {m : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : EvenSupp M)
    (hN : EvenSupp N) : EvenSupp (M + N) := by
  intro i j hij
  rw [Matrix.add_apply, hM i j hij, hN i j hij, add_zero]

/-- The frozen polarised background is the parity projection of the coefficient table. -/
theorem startField_eq {q : Type*} [Fintype q] [DecidableEq q] (u : List (q → K))
    (A : List (q → K) → K) (b : Bool) :
    startField u A b = parityProj (u.length + 1) b * tableField u A := by
  ext i j
  rw [parityProj_mul_apply]
  rfl

/-- A coefficient table of a current vanishing on even words has odd support. -/
theorem tableField_oddSupp {q : Type*} [Fintype q] [DecidableEq q] (u : List (q → K))
    {A : List (q → K) → K} (hA : ∀ x : List (q → K), x.length % 2 = 0 → A x = 0) :
    OddSupp (tableField u A) := by
  intro i j hij
  simp only [tableField]
  split_ifs with h
  · apply hA
    rw [QTDSPolarizedRoot.intervalWord_length u i j h.le]
    omega
  · rfl

theorem sourceDeriv_oddSupp {q : Type*} [Fintype q] [DecidableEq q] (g : Matrix q q K)
    (im : K) {m : ℕ} (h : Fin m → q → K) (P : q → K) {M : Matrix (Fin m) (Fin m) K}
    (hM : OddSupp M) : OddSupp ((sourceDeriv g im h P).apply M) := by
  intro i j hij
  rw [sourceDeriv_entry, hM i j hij, mul_zero]

theorem sourceDeriv_parityProj_mul {q : Type*} [Fintype q] [DecidableEq q] (g : Matrix q q K)
    (im : K) {m : ℕ} (h : Fin m → q → K) (P : q → K) (b : Bool) (M : Matrix (Fin m) (Fin m) K) :
    (sourceDeriv g im h P).apply (parityProj m b * M) =
      parityProj m b * (sourceDeriv g im h P).apply M :=
  sourceDeriv_diagonal_mul g im h P _ M

theorem parityProj_mul_root {q : Type*} [Fintype q] [DecidableEq q] (u : List (q → K))
    (b : Bool) (M : Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K) :
    (parityProj (u.length + 1) b * M : Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K)
      (firstPosition u) (lastPosition u) =
      if b then M (firstPosition u) (lastPosition u) else 0 := by
  rw [parityProj_mul_apply]
  cases b <;> simp [firstPosition]

end

/-! ## 6. The quartic operator and its polarisation -/

section

/-- **The bracket of `eq:qtds-operator`**: `((D X)(D B) + (D X) B (D X) B)^2` for an arbitrary
derivation `D` and arbitrary independent fields `X`, `B`. -/
def sourceOperator {A : Type*} [Ring A] (D : NCDerivation A) (X B : A) : A :=
  (D.apply X * D.apply B + D.apply X * B * D.apply X * B) ^ 2

/-- On a 119 local map the operator is the 119 `(U + V)^2`, by definition. -/
theorem sourceOperator_localMap {A : Type*} [Ring A] (m : LocalMap A) (D : NCDerivation A) :
    sourceOperator D m.X m.B = (QTDSBlockTrace119.U m D + QTDSBlockTrace119.V m D) ^ 2 := rfl

/-- Ring identity behind the polarisation (no idempotence of `E` used). -/
theorem polarised_square {R : Type*} [Ring R] (E O a n n' : R) (hEO : E + O = 1)
    (h1 : E * a * E = 0) (h2 : E * (a * n) * O = 0) (h4 : E * (a * n * a) * E = 0)
    (h3 : E * (a * n' + a * n * a * n) * O = 0) :
    ((E * a) * (O * n') + (E * a) * (O * n) * (E * a) * (O * n)) ^ 2 =
      E * (a * n' + a * n * a * n) ^ 2 := by
  have hO : O = 1 - E := by rw [← hEO]; abel
  have k1 : E * a * O = E * a := by rw [hO, mul_sub, mul_one, h1, sub_zero]
  have k2 : E * (a * n) * E = E * (a * n) := by
    have h := h2
    rw [hO, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have k4 : E * (a * n * a) * O = E * (a * n * a) := by rw [hO, mul_sub, mul_one, h4, sub_zero]
  have k3 : E * (a * n' + a * n * a * n) * E = E * (a * n' + a * n * a * n) := by
    have h := h3
    rw [hO, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have inner : (E * a) * (O * n') + (E * a) * (O * n) * (E * a) * (O * n) =
      E * (a * n' + a * n * a * n) := by
    have t1 : (E * a) * (O * n') = E * (a * n') := by
      rw [← mul_assoc, k1, mul_assoc]
    have t2 : (E * a) * (O * n) * (E * a) * (O * n) = E * (a * n * a * n) := by
      calc (E * a) * (O * n) * (E * a) * (O * n)
          = (E * a * O) * n * (E * a) * (O * n) := by simp only [mul_assoc]
        _ = (E * (a * n) * E) * a * (O * n) := by rw [k1]; simp only [mul_assoc]
        _ = (E * (a * n * a) * O) * n := by rw [k2]; simp only [mul_assoc]
        _ = E * (a * n * a * n) := by rw [k4]; simp only [mul_assoc]
    rw [t1, t2, mul_add]
  rw [inner, sq, sq, ← mul_assoc (E * _) E, k3, mul_assoc]

variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- **Polarisation.** On the actual alternating backgrounds (`X` starting at polarity `b`, `B` at
`!b`), the quartic operator is the parity projection of the operator on the unpolarised tables. -/
theorem sourceOperator_polarised (g : Matrix q q K) (im : K) (P : q → K) (u : List (q → K))
    (h : Fin (u.length + 1) → q → K) {A C : List (q → K) → K}
    (hA : ∀ x : List (q → K), x.length % 2 = 0 → A x = 0)
    (hC : ∀ x : List (q → K), x.length % 2 = 0 → C x = 0) (b : Bool) :
    sourceOperator (sourceDeriv g im h P) (startField u A b) (startField u C (!b)) =
      parityProj (u.length + 1) b *
        sourceOperator (sourceDeriv g im h P) (tableField u A) (tableField u C) := by
  rw [startField_eq, startField_eq]
  unfold sourceOperator
  rw [sourceDeriv_parityProj_mul, sourceDeriv_parityProj_mul]
  have ha := sourceDeriv_oddSupp g im h P (tableField_oddSupp u hA)
  have hn := tableField_oddSupp u hC
  have hn' := sourceDeriv_oddSupp g im h P hn
  have han := oddSupp_mul_oddSupp ha hn
  have hana := evenSupp_mul_oddSupp han ha
  have hT := evenSupp_add (oddSupp_mul_oddSupp ha hn') (oddSupp_mul_oddSupp hana hn)
  exact polarised_square _ _ _ _ _ (parityProj_add (u.length + 1) b) (oddSupp_proj ha b)
    (evenSupp_proj han b) (oddSupp_proj hana b) (evenSupp_proj hT b)

end

/-! ## 7. The unpolarised operator is the word-matrix image of `(U + V)^2` -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sourceOperator_eq_wordMatrix (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    sourceOperator (sourceDeriv g im (wordPotential u) P)
        (tableField u (curr (Matrix.toBilin' g))) (tableField u (negCurrent (Matrix.toBilin' g))) =
      wordMatrix u v ((QTDSBlockTrace119.U (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)) +
        QTDSBlockTrace119.V (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P))) ^ 2) := by
  have hv : v.length = u.length := by rw [← hk, List.length_map]
  have gX : Graded (currentMap (Matrix.toBilin' g) k).X := graded_currentSeries _ k
  have gB : Graded (currentMap (Matrix.toBilin' g) k).B :=
    QTDSChiralDictionary236.graded_currentMap_B _ k
  have gDX := graded_deriv (fun a => 2 * Matrix.toBilin' g (k a) P) gX
  have gDB := graded_deriv (fun a => 2 * Matrix.toBilin' g (k a) P) gB
  have g1 := graded_mul gDX gB
  have g2 := graded_mul g1 gDX
  have gU := graded_mul gDX gDB
  have gV := graded_mul g2 gB
  unfold QTDSBlockTrace119.U QTDSBlockTrace119.V
  rw [wordMatrix_pow hv (graded_add gU gV), wordMatrix_add, wordMatrix_mul hv gDX gDB,
    wordMatrix_mul hv g2 gB, wordMatrix_mul hv g1 gDX, wordMatrix_mul hv gDX gB,
    wordMatrix_deriv g him P hk, wordMatrix_deriv g him P hk, currentMap_X_eq,
    wordMatrix_currentSeries _ hk, wordMatrix_currentMap_B _ hk]
  rfl

/-- **T1, one reading.** Root entry of the operator on the actual polarised backgrounds:
the word coefficient of the 129/237 `(U + V)^2` for a positive first position, zero otherwise. -/
theorem root_eq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) (b : Bool) :
    sourceOperator (sourceDeriv g im (wordPotential u) P)
        (startField u (curr (Matrix.toBilin' g)) b)
        (startField u (negCurrent (Matrix.toBilin' g)) (!b)) (firstPosition u) (lastPosition u) =
      if b then wc ((QTDSBlockTrace119.U (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)) +
        QTDSBlockTrace119.V (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P))) ^ 2) v else 0 := by
  have hv : v.length = u.length := by rw [← hk, List.length_map]
  rw [sourceOperator_polarised g im P u _ (fun x hx => curr_of_even (Matrix.toBilin' g) hx)
    (fun x hx => negCurrent_of_even (Matrix.toBilin' g) hx) b, parityProj_mul_root,
    sourceOperator_eq_wordMatrix g him P hk]
  cases b
  · simp
  · rw [iteT rfl, iteT rfl]
    exact wordMatrix_root hv _

theorem root_positive_eq_wc (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) :
    sourceOperator (sourceDeriv g im (wordPotential u) P)
        (startField u (curr (Matrix.toBilin' g)) true)
        (startField u (negCurrent (Matrix.toBilin' g)) false) (firstPosition u) (lastPosition u) =
      wc ((QTDSBlockTrace119.U (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)) +
        QTDSBlockTrace119.V (currentMap (Matrix.toBilin' g) k)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P))) ^ 2) v :=
  root_eq g him P hk true

end

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- A negative first position gives a vanishing root entry (any even-vanishing currents). -/
theorem root_negative_eq_zero (g : Matrix q q K) (im : K) (P : q → K) (u : List (q → K))
    {A C : List (q → K) → K} (hA : ∀ x : List (q → K), x.length % 2 = 0 → A x = 0)
    (hC : ∀ x : List (q → K), x.length % 2 = 0 → C x = 0) :
    sourceOperator (sourceDeriv g im (wordPotential u) P) (startField u A false)
      (startField u C true) (firstPosition u) (lastPosition u) = 0 := by
  have h := sourceOperator_polarised g im P u (wordPotential u) hA hC false
  rw [Bool.not_false] at h
  rw [h, parityProj_mul_root]
  rfl

/-- **The root entry on the `j`-th open reading** `w.rotate j` of the cyclic word, with the actual
polarity of that reading for the global alternating assignment `s` (position `i` of `w` positive iff
`i % 2 = s`): `X` = positive current table starting at the polarity `decide (j % 2 = s)`, `B` =
negative current table starting at the other polarity. -/
noncomputable def quarticRoot (g : Matrix q q K) (im : K) (P : q → K) (A C : List (q → K) → K)
    (s : ℕ) (w : List (q → K)) (j : ℕ) : K :=
  sourceOperator (sourceDeriv g im (wordPotential (w.rotate j)) P)
    (startField (w.rotate j) A (decide (j % 2 = s)))
    (startField (w.rotate j) C (!decide (j % 2 = s)))
    (firstPosition (w.rotate j)) (lastPosition (w.rotate j))

omit [Fintype q] [DecidableEq q] in
theorem startField_congr (u : List (q → K)) {A A' : List (q → K) → K}
    (h : ∀ x : List (q → K), x <:+: u → A x = A' x) (b : Bool) :
    startField u A b = startField u A' b := by
  ext i j
  simp only [startField, tableField]
  rw [h _ (intervalWord_infix u i j)]

omit [DecidableEq q] in
/-- **Locality**: the root entry only reads the currents on infixes of the reading. -/
theorem quarticRoot_congr (g : Matrix q q K) (im : K) (P : q → K) {A C A' C' : List (q → K) → K}
    (s : ℕ) (w : List (q → K)) (j : ℕ)
    (h : ∀ x : List (q → K), x <:+: w.rotate j → A x = A' x ∧ C x = C' x) :
    quarticRoot g im P A C s w j = quarticRoot g im P A' C' s w j := by
  unfold quarticRoot
  rw [startField_congr _ (fun x hx => (h x hx).1), startField_congr _ (fun x hx => (h x hx).2)]

theorem quarticRoot_eq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (w : List (q → K)) (j : ℕ) :
    quarticRoot g im P (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) s w j =
      if j % 2 = s then wc ((QTDSBlockTrace119.U (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)) +
        QTDSBlockTrace119.V (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 2)
            ((List.finRange w.length).rotate j) else 0 := by
  have hk : ((List.finRange w.length).rotate j).map w.get = w.rotate j := by
    rw [List.map_rotate, List.map_get_finRange]
  unfold quarticRoot
  rw [root_eq g him P hk]
  simp only [decide_eq_true_eq]

/-- **T1 headline.** `(1/24)` times the sum over the open readings of the root entry of the literal
matrix operator `((D^X)(D^B) + (D^X)B(D^X)B)^2`, on the actual polarised backgrounds built from
`J_C = curr G` and `J_Q^- = negCurrent G`, equals the 237 quartic one-source tree sum, for either
global alternating assignment. Hypotheses: the convention `im ^ 2 = -1` and `s < 2` only. -/
theorem quartic_root_sum_eq_W [CharZero K] (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) (w : List (q → K)) (s : ℕ) (hs : s < 2) :
    (1 / 24 : K) * ((List.range w.length).map fun j =>
      quarticRoot g im P (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) P (curr (Matrix.toBilin' g))
        (negCurrent (Matrix.toBilin' g)) s w := by
  have h := quartic_operator_eq_W (Matrix.toBilin' g) w.get P (List.finRange w.length) s hs
  rw [List.map_get_finRange, sum_filter_eq_sum_ite, List.length_finRange] at h
  rw [← h]
  refine congrArg (fun x => (1 / 24 : K) * x) (congrArg List.sum
    (List.map_congr_left fun j _ => ?_))
  rw [quarticRoot_eq g him P s w j]
  simp only [decide_eq_true_eq]

/-- **T1 headline, quartic-action currents.** The same statement with the Berends-Giele currents of
the literal quartic action (238 `quarticCurrents`), on the 237/238 domain (symmetric metric,
massless letters, nonvanishing odd propagators on cyclic infixes). -/
theorem quartic_root_sum_eq_W_action [CharZero K] {g : Matrix q q K} (hg : g.IsSymm) {im : K}
    (him : im ^ 2 = -1) (P : q → K) (w : List (q → K))
    (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0)
    (s : ℕ) (hs : s < 2) :
    (1 / 24 : K) * ((List.range w.length).map fun j =>
      quarticRoot g im P (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) P
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w := by
  have him0 : im ≠ 0 := by
    intro h0
    rw [h0] at him
    norm_num at him
  have hloc := QTDSQuarticAction238.quarticCurrents_eq_cyclic hg him0 w hmass hprop
  rw [quarticSourceTreeSum_congr (Matrix.toBilin' g) P
    (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
    (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (curr (Matrix.toBilin' g))
    (negCurrent (Matrix.toBilin' g)) s w (fun j _ x hx => by rw [hloc j x hx]; exact ⟨rfl, rfl⟩),
    ← quartic_root_sum_eq_W g him P w s hs]
  refine congrArg (fun x => (1 / 24 : K) * x) (congrArg List.sum
    (List.map_congr_left fun j _ => ?_))
  exact quarticRoot_congr g im P s w j (fun x hx => by rw [hloc j x hx]; exact ⟨rfl, rfl⟩)

end

end YMEYM.QTDSSourceCoefficient272
