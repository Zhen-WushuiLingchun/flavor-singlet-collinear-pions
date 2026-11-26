import YMEYM.QTDSFiniteSource273Trace
import YMEYM.Theorem1Composition270

/-!
# Component 273: assembly of the finite-source proposition on the actual finite objects

Paper `manuscript/paper-v1.15.tex` (SHA-256 `de5b92d3...1c9a`): `prop:finite-source`, `eq:qtds-alln`,
`eq:qtds-action`, `eq:qtds-operator`, `eq:qtds-vertices`, `app:qtds-proof`, `app:qtds-currents`.

* B `cayley_kinetic_density`: the Cayley block kinetic density of the actual alternating background
  (272 `cayleyBlockMap`, Fourier derivations of the position model) is the package quartic density
  `QTDSMatrixVariation.density` at `X = startField u J_C b`, `B = startField u J_Q^- (!b)`; also with the literal
  `Π = fromBlocks 0 X Y 0`, `R = (1 + Π²)⁻¹` (`cayley_literal_kinetic_density`), and the link to the variation
  that defines `plusWordVariation` / `minusWordVariation` (`cayley_density_variation`).
  **Documented fact, kernel-checked:** on the open position matrices every field is strictly upper triangular,
  so both sides of B are `0` (`cayley_kinetic_density_vanishes`); the nontrivial content of the action used
  by the Lean route is the first variation in the reverse-root probe direction and the 271 identity for
  arbitrary matrices, not the value of the density at the background. Likewise the `Matrix.trace` of both
  diagonal blocks of `((D̂ Π) R)^4` is `0` (`position_trace_cayley_block_zero`).
* C `finite_source_actual`: the assembled proposition with exactly the packet hypotheses (six items), and the
  corollary at `P = -(w.sum)` (`finite_source_actual_conserved`).
* E `diskSource_finite_source` (composition, not a new result): 270 + 237.

Not formalized here (see README, concordance): function-space/LSZ meaning of "pure classical solution" and
"free on-shell waves"; the Euler–Lagrange chain rule for `(X, Y) ↔ (X, B)` as a statement about functionals
(the Lean route proves both recursions and their uniqueness instead); `|_alt` from a general `Π` (the
`σ`-symmetry argument); the identification of the paper's `Tr` with `rotSum` (modelling choice; `rotSum` is
proved to be an additive cyclic functional in the helper module).
-/

set_option autoImplicit false

namespace YMEYM.QTDSFiniteSource273

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSWordDerivation121
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131 YMEYM.QTDSCurrentMap129
  YMEYM.QTDSFourierMatrix YMEYM.QTDSWordPathBridge YMEYM.QTDSPolarizedRoot
  YMEYM.QTDSQuarticTreeSum237 YMEYM.QTDSSourceCoefficient272

/-! ## 1. Strictly upper triangular position matrices (the documented vanishing of `Matrix.trace`) -/

section
variable {K : Type*} [Field K]

/-- Strictly upper triangular matrices on the positions `Fin m` (forward intervals only). -/
def StrictUpper {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j : Fin m, j.val ≤ i.val → M i j = 0

theorem strictUpper_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) K} (hA : StrictUpper A)
    (hB : StrictUpper B) : StrictUpper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.val ≤ i.val
  · rw [hA i x hx, zero_mul]
  · rw [hB x j (by omega), mul_zero]

theorem strictUpper_add {m : ℕ} {A B : Matrix (Fin m) (Fin m) K} (hA : StrictUpper A)
    (hB : StrictUpper B) : StrictUpper (A + B) := by
  intro i j hji
  rw [Matrix.add_apply, hA i j hji, hB i j hji, add_zero]

theorem trace_strictUpper {m : ℕ} {A : Matrix (Fin m) (Fin m) K} (hA : StrictUpper A) :
    Matrix.trace A = 0 :=
  Finset.sum_eq_zero fun i _ => hA i i le_rfl

/-- The quartic source operator of strictly upper triangular fields under a derivation preserving strict
upper triangularity is strictly upper triangular. -/
theorem sourceOperator_strictUpper {m : ℕ} {D : NCDerivation (Matrix (Fin m) (Fin m) K)}
    (hD : ∀ M : Matrix (Fin m) (Fin m) K, StrictUpper M → StrictUpper (D.apply M))
    {X B : Matrix (Fin m) (Fin m) K} (hX : StrictUpper X) (hB : StrictUpper B) :
    StrictUpper (sourceOperator D X B) := by
  unfold sourceOperator
  rw [pow_two]
  have hS := strictUpper_add (strictUpper_mul (hD X hX) (hD B hB))
    (strictUpper_mul (strictUpper_mul (strictUpper_mul (hD X hX) hB) (hD X hX)) hB)
  exact strictUpper_mul hS hS

variable {q : Type*} [Fintype q] [DecidableEq q]

omit [Fintype q] [DecidableEq q] in
theorem startField_strictUpper (u : List (q → K)) (A : List (q → K) → K) (b : Bool) :
    StrictUpper (startField u A b) :=
  fun _ _ h => startField_eq_zero_of_le u A b h

theorem fourierInner_strictUpper (im : K) {m : ℕ} (h : Fin m → q → K) (μ : q)
    (M : Matrix (Fin m) (Fin m) K) (hM : StrictUpper M) :
    StrictUpper ((fourierInner im h μ).apply M) := by
  intro i j hji
  rw [fourierInner_entry, hM i j hji, mul_zero]

theorem sourceDeriv_strictUpper (g : Matrix q q K) (im : K) {m : ℕ} (h : Fin m → q → K)
    (P : q → K) (M : Matrix (Fin m) (Fin m) K) (hM : StrictUpper M) :
    StrictUpper ((sourceDeriv g im h P).apply M) := by
  intro i j hji
  rw [sourceDeriv_entry, hM i j hji, mul_zero]

/-- **Documented fact.** On the open position matrices the `Matrix.trace` of both diagonal blocks of the
Cayley block `((D̂_P Π) R)^4` vanishes: the position-matrix trace cannot represent the paper's `Tr`
(the root entries on the readings, i.e. `rotSum`, do). -/
theorem position_trace_cayley_block_zero (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (g : Matrix q q K)
    (im : K) (P : q → K) (u : List (q → K)) (b : Bool) :
    Matrix.trace (((QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b)
        (sourceDeriv g im (wordPotential u) P)) ^ 4) 0 0) = 0 ∧
      Matrix.trace (((QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b)
        (sourceDeriv g im (wordPotential u) P)) ^ 4) 1 1) = 0 := by
  rw [cayleyBlock_upper_eq_sourceOperator, cayleyBlock_lower_eq_sourceOperator]
  exact ⟨trace_strictUpper (sourceOperator_strictUpper (sourceDeriv_strictUpper g im _ P)
      (startField_strictUpper u _ b) (startField_strictUpper u _ (!b))),
    trace_strictUpper (sourceOperator_strictUpper (sourceDeriv_strictUpper g im _ P)
      (startField_strictUpper u _ (!b)) (startField_strictUpper u _ b))⟩

/-- **Documented fact.** The package quartic density vanishes at every pair of polarised backgrounds of
the open position model (all traces are traces of strictly upper triangular matrices). -/
theorem density_startField_zero (g : Matrix q q K) (im : K) (u : List (q → K))
    (A C : List (q → K) → K) (b b' : Bool) :
    QTDSMatrixVariation.density g (fourierInner im (wordPotential u)) (startField u A b)
      (startField u C b') = 0 := by
  have hX := startField_strictUpper u A b
  have hB := startField_strictUpper u C b'
  unfold QTDSMatrixVariation.density QTDSMatrixVariation.contract
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
    mul_eq_zero_of_right _ (trace_strictUpper ?_)
  exact strictUpper_add
    (strictUpper_mul (fourierInner_strictUpper im _ μ _ hX) (fourierInner_strictUpper im _ ν _ hB))
    (strictUpper_mul (strictUpper_mul (strictUpper_mul (fourierInner_strictUpper im _ μ _ hX) hB)
      (fourierInner_strictUpper im _ ν _ hX)) hB)

end

/-! ## 2. Target B: the kinetic density on the actual Cayley block backgrounds -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- **B.** The Cayley block kinetic density of the actual alternating background
(`X = startField u J_C b`, `Y = startField u J_C (!b)`, 272 `cayleyBlockMap`), with the frozen Fourier
derivations of the position model and an arbitrary metric `g`, equals the package quartic density at the
mapped fields `X`, `B = startField u J_Q^- (!b)`. Only `2 ≠ 0` (271 `fourier_mixed_density_any_metric`). -/
theorem cayley_kinetic_density (h2 : (2 : K) ≠ 0) (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    (g : Matrix q q K) (im : K) (u : List (q → K)) (b : Bool) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
        QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
          (QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b) (fourierInner im (wordPotential u) μ) *
            QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b)
              (fourierInner im (wordPotential u) ν))) =
      QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) := by
  rw [QTDSMixedDensity271.fourier_mixed_density_any_metric h2, cayleyBlockMap_X, cayleyBlockMap_B]

/-- **B, literal `Π` form.** `(1/2) Σ g_{μν} Tr[(∂_μ Π) R (∂_ν Π) R]` with `Π = fromBlocks 0 X Y 0`,
`R = (1 + Π²)⁻¹` (Mathlib inverse) on the actual background, any metric. -/
theorem cayley_literal_kinetic_density (h2 : (2 : K) ≠ 0) (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    (g : Matrix q q K) (im : K) (u : List (q → K)) (b : Bool) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν * Matrix.trace
      ((QTDSMixedDensity271.blockDeriv (fourierInner im (wordPotential u) μ)).apply
          (QTDSMixedDensity271.PiBlock (startField u (curr G) b) (startField u (curr G) (!b))) *
        (1 + QTDSMixedDensity271.PiBlock (startField u (curr G) b)
          (startField u (curr G) (!b)) ^ 2)⁻¹ *
      ((QTDSMixedDensity271.blockDeriv (fourierInner im (wordPotential u) ν)).apply
          (QTDSMixedDensity271.PiBlock (startField u (curr G) b) (startField u (curr G) (!b))) *
        (1 + QTDSMixedDensity271.PiBlock (startField u (curr G) b)
          (startField u (curr G) (!b)) ^ 2)⁻¹)) =
      QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) := by
  have hk := cayley_kinetic_density h2 G g im u b
  unfold QTDSMatrixVariation.contract at hk
  rw [← hk]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  exact QTDSMixedDensity271.literal_trace_current_mul (cayleyBlockMap G u b) _ _

/-- **B, the variation.** The package density polynomial in the variation parameter at the actual
background: the trace of its constant term is the Cayley block kinetic density, the trace of its linear
term is the frozen `firstVariation` (whose reverse-root probes are `plusWordVariation` for `b = true`,
`minusWordVariation` for `b = false`). -/
theorem cayley_density_variation (h2 : (2 : K) ≠ 0) (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    (g : Matrix q q K) (im : K) (u : List (q → K)) (b : Bool)
    (U V : Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K) :
    Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) U V).coeff 0) =
      (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
        QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
          (QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b) (fourierInner im (wordPotential u) μ) *
            QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b)
              (fourierInner im (wordPotential u) ν))) ∧
    Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) U V).coeff 1) =
      QTDSMatrixVariation.firstVariation g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) U V :=
  ⟨by rw [QTDSMatrixVariation.densityPolynomial_coeff_zero, cayley_kinetic_density h2 G g im u b],
    QTDSMatrixVariation.densityPolynomial_coeff_one _ _ _ _ _ _⟩

/-- **Documented fact: B is `0 = 0` on the open position model.** -/
theorem cayley_kinetic_density_vanishes (h2 : (2 : K) ≠ 0)
    (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (g : Matrix q q K) (im : K) (u : List (q → K)) (b : Bool) :
    (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
        QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
          (QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b) (fourierInner im (wordPotential u) μ) *
            QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b)
              (fourierInner im (wordPotential u) ν))) = 0 ∧
      QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
        (startField u (curr G) b) (startField u (negCurrent G) (!b)) = 0 := by
  have h0 := density_startField_zero g im u (curr G) (negCurrent G) b (!b)
  exact ⟨(cayley_kinetic_density h2 G g im u b).trans h0, h0⟩

end

/-! ## 3. Target C: the six items -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

theorem im_ne_zero_of_sq {im : K} (him : im ^ 2 = -1) : im ≠ 0 := by
  intro h0
  rw [h0] at him
  norm_num at him

/-- On a word where the quartic currents are the Cayley pair, the quartic backgrounds are the Cayley
backgrounds. -/
theorem quartic_startField {g : Matrix q q K} {im : K} {u : List (q → K)}
    (hloc : ∀ x : List (q → K), x <:+: u → QTDSQuarticAction238.quarticCurrents g im x =
      (curr (Matrix.toBilin' g) x, negCurrent (Matrix.toBilin' g) x)) (b : Bool) :
    startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b =
        startField u (curr (Matrix.toBilin' g)) b ∧
      startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) b =
        startField u (negCurrent (Matrix.toBilin' g)) b :=
  ⟨startField_congr u (fun x hx => congrArg Prod.fst (hloc x hx)) b,
    startField_congr u (fun x hx => congrArg Prod.snd (hloc x hx)) b⟩

/-- **Item 1 (`F^chiral`).** The literal chiral one-source tree sum is `(1/48)` x the rotation sum of the
upper + lower Cayley block root entries, `(1/24)` x either parity class (272), the rotation sum is `rotSum`
of block `0 0` of the unpolarised `((D̂ Π) R)^4` on word series (target A), and for an even word the two
parity classes agree by the parity-resolved cyclic law. -/
theorem item_chiral [CharZero K] (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (w : List (q → K)) (hw : w.length % 2 = 0) (s : ℕ) (hs : s < 2) :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      rotSum (List.finRange w.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) 0 0) ∧
    (1 / 48 : K) * rotSum (List.finRange w.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) 0 0) =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum := by
  obtain ⟨h1, h2, h3⟩ := cayley_alt_trace_eq_treeSum g him P w s hs
  exact ⟨h1, h2, h3, cayley_root_sum_eq_rotSum g him P s w,
    rotSum_block_eq_treeSum (Matrix.toBilin' g) P w, cayley_upper_eq_lower g him P s hs w hw⟩

/-- **Item 4 (the currents are the solutions).** On every odd cyclic infix the 238 currents satisfy the two
root-variation equations of the literal matrix action; on every rotation they are the unique pair with
singleton seeds and even vanishing that does (hypotheses of the package uniqueness theorem, unweakened);
they equal the Cayley pair `(J_C, J_Q^-)`; and their polarised backgrounds are the fields `X`, `B` of the 272
Cayley block map. -/
theorem item_solutions {g : Matrix q q K} (hg : g.IsSymm) {im : K} (him : im ^ 2 = -1)
    (w : List (q → K)) (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0) :
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → u.length % 2 = 1 →
      plusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) = 0 ∧
        minusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) = 0) ∧
    (∀ j : ℕ, ∀ A C : List (q → K) → K, (∀ v, A [v] = 1) → (∀ v, C [v] = 1) →
      (∀ u : List (q → K), u.length % 2 = 0 → A u = 0) →
      (∀ u : List (q → K), u.length % 2 = 0 → C u = 0) →
      (∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length → u.length % 2 = 1 →
        plusWordVariation g im u A C = 0) →
      (∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length → u.length % 2 = 1 →
        minusWordVariation g im u A C = 0) →
      ∀ u : List (q → K), u <:+: w.rotate j →
        (A u, C u) = QTDSQuarticAction238.quarticCurrents g im u) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j →
      QTDSQuarticAction238.quarticCurrents g im u =
        (curr (Matrix.toBilin' g) u, negCurrent (Matrix.toBilin' g) u)) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → ∀ b : Bool,
      startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b =
          (cayleyBlockMap (Matrix.toBilin' g) u b).X ∧
        startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b) =
          (cayleyBlockMap (Matrix.toBilin' g) u b).B) := by
  have him0 := im_ne_zero_of_sq him
  have hloc := QTDSQuarticAction238.quarticCurrents_eq_cyclic hg him0 w hmass hprop
  refine ⟨?_, ?_, hloc, ?_⟩
  · intro j u hu hodd
    exact quarticCurrents_rootVariations_zero g hg im him0 u hodd
      (fun x hx => hmass x (List.mem_rotate.mp (hu.subset hx)))
      (fun u' hu' => hprop j u' (hu'.trans hu))
  · intro j A C hA1 hC1 hAe hCe hAV hCV
    exact rootVariations_eq_quarticCurrents238 g hg im him0 (w.rotate j)
      (fun x hx => hmass x (List.mem_rotate.mp hx)) (hprop j) A C hA1 hC1 hAe hCe hAV hCV
  · intro j u hu b
    have hl : ∀ x : List (q → K), x <:+: u → QTDSQuarticAction238.quarticCurrents g im x =
        (curr (Matrix.toBilin' g) x, negCurrent (Matrix.toBilin' g) x) :=
      fun x hx => hloc j x (hx.trans hu)
    rw [cayleyBlockMap_X, cayleyBlockMap_B]
    exact ⟨(quartic_startField hl b).1, (quartic_startField hl (!b)).2⟩

/-- **Item 5 (the action and the operator used).** On every cyclic infix: (a) the Cayley block kinetic
density at the actual background is the package quartic density at the quartic backgrounds (target B) and
both vanish on the open position model; (b) the package density polynomial whose linear term is the root
variation (`plusWordVariation` for `b = true`, `minusWordVariation` for `b = false`) has as constant term
this Cayley block density; (c) the root entries of the source operator used by item 2 are the root entries
of the upper block of `((D̂_P Π) R)^4` on the Cayley block map, and both blocks are `sourceOperator`s. -/
theorem item_action_operator [CharZero K] {g : Matrix q q K} (hg : g.IsSymm) {im : K}
    (him : im ^ 2 = -1) (P : q → K) (w : List (q → K))
    (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0) (s : ℕ) :
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → ∀ b : Bool,
      (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) ν))) =
        QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b)) ∧
      QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b)) = 0) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j →
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) true)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) false)
          0 (Matrix.single (lastPosition u) (firstPosition u) (1 : K))).coeff 0) =
        (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u true)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u true)
                (fourierInner im (wordPotential u) ν))) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) true)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) false)
          0 (Matrix.single (lastPosition u) (firstPosition u) (1 : K))).coeff 1) =
        plusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) false)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) true)
          (Matrix.single (lastPosition u) (firstPosition u) (1 : K)) 0).coeff 0) =
        (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u false)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u false)
                (fourierInner im (wordPotential u) ν))) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) false)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) true)
          (Matrix.single (lastPosition u) (firstPosition u) (1 : K)) 0).coeff 1) =
        minusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2)) ∧
    (∀ j : ℕ, quarticRoot g im P (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j =
      cayleyUpperRoot g im P s w j) ∧
    (∀ (u : List (q → K)) (b : Bool)
      (D : NCDerivation (Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K)),
      ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b) D) ^ 4) 0 0 =
          sourceOperator D (startField u (curr (Matrix.toBilin' g)) b)
            (startField u (negCurrent (Matrix.toBilin' g)) (!b)) ∧
        ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b) D) ^ 4) 1 1 =
          sourceOperator D (startField u (curr (Matrix.toBilin' g)) (!b))
            (startField u (negCurrent (Matrix.toBilin' g)) b)) := by
  have him0 := im_ne_zero_of_sq him
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hloc := QTDSQuarticAction238.quarticCurrents_eq_cyclic hg him0 w hmass hprop
  have hA : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → ∀ b : Bool,
      (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) ν))) =
        QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b)) := by
    intro j u hu b
    have hl : ∀ x : List (q → K), x <:+: u → QTDSQuarticAction238.quarticCurrents g im x =
        (curr (Matrix.toBilin' g) x, negCurrent (Matrix.toBilin' g) x) :=
      fun x hx => hloc j x (hx.trans hu)
    rw [(quartic_startField hl b).1, (quartic_startField hl (!b)).2]
    exact cayley_kinetic_density h2 (Matrix.toBilin' g) g im u b
  refine ⟨fun j u hu b => ⟨hA j u hu b, density_startField_zero g im u _ _ b (!b)⟩, ?_, ?_, ?_⟩
  · intro j u hu
    refine ⟨?_, QTDSMatrixVariation.densityPolynomial_coeff_one _ _ _ _ _ _, ?_,
      QTDSMatrixVariation.densityPolynomial_coeff_one _ _ _ _ _ _⟩
    · rw [QTDSMatrixVariation.densityPolynomial_coeff_zero]
      exact (hA j u hu true).symm
    · rw [QTDSMatrixVariation.densityPolynomial_coeff_zero]
      exact (hA j u hu false).symm
  · intro j
    rw [cayleyUpperRoot_eq_quarticRoot]
    exact quarticRoot_congr g im P s w j
      (fun x hx => ⟨congrArg Prod.fst (hloc j x hx), congrArg Prod.snd (hloc j x hx)⟩)
  · intro u b D
    exact ⟨cayleyBlock_upper_eq_sourceOperator (Matrix.toBilin' g) u b D,
      cayleyBlock_lower_eq_sourceOperator (Matrix.toBilin' g) u b D⟩

end

/-! ## 4. Item 6: the three source vertices -/

section
variable {K : Type*} [Field K]

/-- `eq:qtds-vertices`, eight blocks, negative first leg: `W₈ = t₂t₄t₆t₈/6`. -/
theorem wVertex_eight_neg (t1 t2 t3 t4 t5 t6 t7 t8 : K) :
    wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern false 8) = t2 * t4 * t6 * t8 / 6 := by
  have e : altPattern false 8 = [false, true, false, true, false, true, false, true] := rfl
  simp [wVertex, e, selProd]
  ring

/-- **No other source vertex** (for `wVertex` itself; 237 `opVertex_eq_zero` is the operator side). -/
theorem wVertex_eq_zero (ts : List K) (pos : List Bool) (h4 : ts.length ≠ 4) (h6 : ts.length ≠ 6)
    (h8 : ts.length ≠ 8) : wVertex ts pos = 0 := by
  simp [wVertex, h4, h6, h8]

/-- **Item 6.** `wVertex` is `W₄, W₆, W₈` of `eq:qtds-vertices` on 4, 6, 8 legs (both polarity patterns),
vanishes on every other number of legs, and is derived from the literal operator (237). -/
theorem item_vertices [CharZero K] :
    (∀ (t1 t2 t3 t4 : K) (pos : List Bool), wVertex [t1, t2, t3, t4] pos = t1 * t2 * t3 * t4 / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 : K, wVertex [t1, t2, t3, t4, t5, t6] (altPattern true 6) =
      t1 * t3 * t5 * (t2 + t4 + t6) / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 : K, wVertex [t1, t2, t3, t4, t5, t6] (altPattern false 6) =
      t2 * t4 * t6 * (t1 + t3 + t5) / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 t7 t8 : K, wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern true 8) =
      t1 * t3 * t5 * t7 / 6) ∧
    (∀ t1 t2 t3 t4 t5 t6 t7 t8 : K, wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern false 8) =
      t2 * t4 * t6 * t8 / 6) ∧
    (∀ (ts : List K) (pos : List Bool), ts.length ≠ 4 → ts.length ≠ 6 → ts.length ≠ 8 →
      wVertex ts pos = 0) ∧
    (∀ (ts : List K) (b : Bool), wVertex ts (altPattern b ts.length) =
      (1 / 24 : K) * ∑ i ∈ Finset.range ts.length,
        (if altBit b i then opVertex (ts.rotate i) else 0)) :=
  ⟨wVertex_four, wVertex_six_pos, wVertex_six_neg, wVertex_eight_pos, wVertex_eight_neg,
    wVertex_eq_zero, wVertex_eq_opSym⟩

end

/-! ## 5. Target C: the assembled proposition -/

section
variable {K : Type*} [Field K] [CharZero K] {q : Type*} [Fintype q] [DecidableEq q]

/-- **C. `prop:finite-source` / `eq:qtds-alln` assembled on the actual finite objects.** Hypotheses exactly
those of the packet: characteristic zero, symmetric `g`, `im ^ 2 = -1`, a word of `2m ≥ 4` massless letters,
the generic propagator domain on every rotation, an alternating assignment `s < 2`, and an ARBITRARY source
momentum `P` (no `P² = 0`, no Gram relation, no momentum conservation). `_h4` is not used: every item holds
for every word. Items: (1) `F^chiral` as the `(1/48)` Cayley block rotation sum (= `rotSum` of the
unpolarised block) and `(1/24)` x either parity class, with the two classes equal by the parity-resolved
cyclic law; (2) `F^{Q+W}` as `(1/24)` x the rotation sum of the literal quartic operator root entries on the
quartic backgrounds; (3) the identity for both assignments; (4) the currents are the unique solutions of the
root-variation equations and equal the Cayley pair; (5) the action and operator used; (6) the three
vertices. -/
theorem finite_source_actual {g : Matrix q q K} (hg : g.IsSymm) {im : K} (him : im ^ 2 = -1)
    (w : List (q → K)) (_h4 : 4 ≤ w.length) (heven : w.length % 2 = 0)
    (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0)
    (s : ℕ) (hs : s < 2) (P : q → K) :
    -- (1) F^chiral
    ((1 / 48 : K) * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      rotSum (List.finRange w.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) 0 0) ∧
    (1 / 48 : K) * rotSum (List.finRange w.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) 0 0) =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum) ∧
    -- (2) F^{Q+W}
    ((1 / 24 : K) * ((List.range w.length).map fun j =>
      quarticRoot g im P (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) P
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w) ∧
    -- (3) the identity, both assignments
    (∀ s' : ℕ, s' < 2 → ChiralAction.treeSum (Matrix.toBilin' g) P w =
      quarticSourceTreeSum (Matrix.toBilin' g) P
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s' w) ∧
    -- (4) the currents are the solutions
    ((∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → u.length % 2 = 1 →
      plusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) = 0 ∧
        minusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) = 0) ∧
    (∀ j : ℕ, ∀ A C : List (q → K) → K, (∀ v, A [v] = 1) → (∀ v, C [v] = 1) →
      (∀ u : List (q → K), u.length % 2 = 0 → A u = 0) →
      (∀ u : List (q → K), u.length % 2 = 0 → C u = 0) →
      (∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length → u.length % 2 = 1 →
        plusWordVariation g im u A C = 0) →
      (∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length → u.length % 2 = 1 →
        minusWordVariation g im u A C = 0) →
      ∀ u : List (q → K), u <:+: w.rotate j →
        (A u, C u) = QTDSQuarticAction238.quarticCurrents g im u) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j →
      QTDSQuarticAction238.quarticCurrents g im u =
        (curr (Matrix.toBilin' g) u, negCurrent (Matrix.toBilin' g) u)) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → ∀ b : Bool,
      startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b =
          (cayleyBlockMap (Matrix.toBilin' g) u b).X ∧
        startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b) =
          (cayleyBlockMap (Matrix.toBilin' g) u b).B)) ∧
    -- (5) the action and the operator
    ((∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → ∀ b : Bool,
      (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
                (fourierInner im (wordPotential u) ν))) =
        QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b)) ∧
      QTDSMatrixVariation.density g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) b)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) (!b)) = 0) ∧
    (∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j →
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) true)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) false)
          0 (Matrix.single (lastPosition u) (firstPosition u) (1 : K))).coeff 0) =
        (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u true)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u true)
                (fourierInner im (wordPotential u) ν))) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) true)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) false)
          0 (Matrix.single (lastPosition u) (firstPosition u) (1 : K))).coeff 1) =
        plusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) false)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) true)
          (Matrix.single (lastPosition u) (firstPosition u) (1 : K)) 0).coeff 0) =
        (1 / 2 : K) * QTDSMatrixVariation.contract g (fun μ ν =>
          QTDSBlockTrace119.blockTrace QTDSMixedDensity271.traceCyclic
            (QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u false)
                (fourierInner im (wordPotential u) μ) *
              QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u false)
                (fourierInner im (wordPotential u) ν))) ∧
      Matrix.trace ((QTDSMatrixVariation.densityPolynomial g (fourierInner im (wordPotential u))
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1) false)
          (startField u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) true)
          (Matrix.single (lastPosition u) (firstPosition u) (1 : K)) 0).coeff 1) =
        minusWordVariation g im u (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2)) ∧
    (∀ j : ℕ, quarticRoot g im P (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j =
      cayleyUpperRoot g im P s w j) ∧
    (∀ (u : List (q → K)) (b : Bool)
      (D : NCDerivation (Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K)),
      ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b) D) ^ 4) 0 0 =
          sourceOperator D (startField u (curr (Matrix.toBilin' g)) b)
            (startField u (negCurrent (Matrix.toBilin' g)) (!b)) ∧
        ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b) D) ^ 4) 1 1 =
          sourceOperator D (startField u (curr (Matrix.toBilin' g)) (!b))
            (startField u (negCurrent (Matrix.toBilin' g)) b))) ∧
    -- (6) only three source vertices
    ((∀ (t1 t2 t3 t4 : K) (pos : List Bool), wVertex [t1, t2, t3, t4] pos = t1 * t2 * t3 * t4 / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 : K, wVertex [t1, t2, t3, t4, t5, t6] (altPattern true 6) =
      t1 * t3 * t5 * (t2 + t4 + t6) / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 : K, wVertex [t1, t2, t3, t4, t5, t6] (altPattern false 6) =
      t2 * t4 * t6 * (t1 + t3 + t5) / 12) ∧
    (∀ t1 t2 t3 t4 t5 t6 t7 t8 : K, wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern true 8) =
      t1 * t3 * t5 * t7 / 6) ∧
    (∀ t1 t2 t3 t4 t5 t6 t7 t8 : K, wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern false 8) =
      t2 * t4 * t6 * t8 / 6) ∧
    (∀ (ts : List K) (pos : List Bool), ts.length ≠ 4 → ts.length ≠ 6 → ts.length ≠ 8 →
      wVertex ts pos = 0) ∧
    (∀ (ts : List K) (b : Bool), wVertex ts (altPattern b ts.length) =
      (1 / 24 : K) * ∑ i ∈ Finset.range ts.length,
        (if altBit b i then opVertex (ts.rotate i) else 0))) :=
  ⟨item_chiral g him P w heven s hs,
    quartic_root_sum_eq_W_action hg him P w hmass hprop s hs,
    fun s' hs' => finite_source hg (im_ne_zero_of_sq him) P w hmass hprop s' hs',
    item_solutions hg him w hmass hprop,
    item_action_operator hg him P w hmass hprop s,
    item_vertices⟩

/-- **C, corollary at the paper's source momentum `P = -Σ k_i`** (`eq:qtds-alln` as displayed): the identity
for both assignments and the two operator representations. -/
theorem finite_source_actual_conserved {g : Matrix q q K} (hg : g.IsSymm) {im : K}
    (him : im ^ 2 = -1) (w : List (q → K)) (h4 : 4 ≤ w.length) (heven : w.length % 2 = 0)
    (hmass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (q → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0)
    (s : ℕ) (hs : s < 2) :
    (∀ s' : ℕ, s' < 2 → ChiralAction.treeSum (Matrix.toBilin' g) (-w.sum) w =
      quarticSourceTreeSum (Matrix.toBilin' g) (-w.sum)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s' w) ∧
    (1 / 48 : K) * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im (-w.sum) s w j + cayleyLowerRoot g im (-w.sum) s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) (-w.sum) w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j =>
      quarticRoot g im (-w.sum) (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w j).sum =
      quarticSourceTreeSum (Matrix.toBilin' g) (-w.sum)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) s w := by
  obtain ⟨h1, h2, h3, -⟩ := finite_source_actual hg him w h4 heven hmass hprop s hs (-w.sum)
  exact ⟨h3, h1.1, h2⟩

end

/-! ## 6. E: composition with component 270 (a composition, not a new result) -/

section
variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **E (composition).** Under exactly the hypotheses of 270 `diskSource_actualPeriod_eq_treeSum` (even
`n ≥ 6`, symmetric form, null hard legs and parent `P² = 0`, momentum conservation, `RegularChannels`), the
029 disk source of the actual period equals the finite `W₄/W₆/W₈` representation with the Cayley pair
`(J_C, J_Q^-)`, for either alternating assignment (237 `finite_source_words`). -/
theorem diskSource_finite_source (B : LinearMap.BilinForm K V) (n : ℕ) (hn : 6 ≤ n)
    (hpar : n % 2 = 0) (k : ℕ → V) (P : V) (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) (hreg : DiskSource.RegularChannels B k P n)
    (s : ℕ) (hs : s < 2) :
    DiskSource.diskSource B k P n
        (DiskActualPeriodSpecialization.actualPeriod K n (DiskSource.mandelstam B k P n)) =
      quarticSourceTreeSum B P (curr B) (negCurrent B) s
        ((List.range (n - 2)).map fun i => k (i + 1)) := by
  rw [Theorem1Composition270.diskSource_actualPeriod_eq_treeSum B n hn hpar k P hsymm hnull hP hcons
    hreg]
  exact finite_source_words B P _ s hs

end

end YMEYM.QTDSFiniteSource273
