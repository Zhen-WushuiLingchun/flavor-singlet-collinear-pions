import YMEYM.CayleyActionRecursion
import YMEYM.QTDSQuarticUniqueness134

/-!
# Component 238: ordered Feynman rules of the quartic action and the quartic currents

Paper v1.15 `eq:qtds-action` (line 351): `L_Q = Tr[∂_μ X ∂^μ B] + Tr[∂_μ X B ∂^μ X B]`.

Word model (the one of `ChiralAction`, `CayleyKinetic`, `CayleyActionRecursion`): `n` plane waves
`ε_0, …, ε_{n-1}` in `MvPowerSeries (Fin n) K`; a field is an `n × n` shift matrix whose entry
`(j, j+1)` carries the plane wave `ε_j`; the ordered (colour-ordered) coupling is the coefficient of
the squarefree monomial `ε_0 ⋯ ε_{n-1}` in the trace, i.e. the sum over the cyclic starting points.

* Polarity `s : Fin n → Bool`: `true` = positive = `X` type, `false` = negative = `B` type.
  `fieldX s`/`fieldB s` are the free plane-wave expansions of `X` and of `B` (the independent
  variables `(X, B)` of `eq:qtds-map`).
* Derivative: `∂_μ` is the frozen weight derivation `wD` with weight `im * p j μ` on `ε_j`
  (`fourierDer`), i.e. `∂_μ e^{ik·x} = i k_μ e^{ik·x}` with the Fourier factor `im : K` kept as a
  parameter. The exact kernels of component 131 need `im ^ 2 = -1`.
* Contraction `∂_μ … ∂^μ ↦ Σ_μ Σ_ν g μ ν (…)`; `G = Matrix.toBilin' g` (as `kineticTrace`).
* Vertex: children block totals then the root with momentum `−total` in the last position (frozen
  `CayleyActionRecursion.vertexMomenta`); alternating polarities with the root polarity `b` in the
  last position (`rootAlt`).
* Propagator: `−1 / V₂`, with `V₂` the 2-point coefficient of the same Lagrangian.

The ordered-coefficient (planar Berends–Giele) prescription itself — root last, sum over ordered
decompositions — is the same one used by `CayleyActionRecursion`; its equivalence with the
Euler–Lagrange equations of the matrix Lagrangian is NOT formalized here. No paper statement is
proved; `prop:finite-source` is not closed by this component; Theorem 1 is unaffected.
-/

set_option autoImplicit false

namespace YMEYM.QTDSQuarticAction238

open YMEYM.CayleyTrees YMEYM.ChiralAction YMEYM.CayleyActionRecursion
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticUniqueness134
open scoped Fin.NatCast Fin.CommRing

/-! ## 1. The two-field word model and the literal quartic Lagrangian -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- Plane-wave weights of the positive-polarity (`X`-type) positions. -/
def posWeight (s : Fin n → Bool) : Fin n → K := fun j => if s j then 1 else 0

/-- Plane-wave weights of the negative-polarity (`B`-type) positions. -/
def negWeight (s : Fin n → Bool) : Fin n → K := fun j => if s j then 0 else 1

/-- The free field `X = Σ_{j positive} ε_j E_{j,j+1}`. -/
noncomputable def fieldX (s : Fin n → Bool) : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  shift (posWeight s)

/-- The free field `B = Σ_{j negative} ε_j E_{j,j+1}`. -/
noncomputable def fieldB (s : Fin n → Bool) : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K) :=
  shift (negWeight s)

/-- The directional derivative `∂_μ` on plane waves: `ε_j ↦ (im * p j μ) ε_j`
(`∂_μ e^{ik·x} = i k_μ e^{ik·x}`, the Fourier factor `im` kept as a parameter). -/
noncomputable def fourierDer (im : K) (p : Fin n → ι → K) (μ : ι) :
    Der (MvPowerSeries (Fin n) K) :=
  wD fun j => im * p j μ

/-- The kinetic term `Tr[∂_μ X ∂^μ B]` of `eq:qtds-action`. -/
noncomputable def kineticQ (g : Matrix ι ι K) (im : K) (p : Fin n → ι → K) (s : Fin n → Bool) :
    MvPowerSeries (Fin n) K :=
  ∑ μ : ι, ∑ ν : ι, g μ ν • Matrix.trace
    ((fourierDer im p μ).matrix (fieldX s) * (fourierDer im p ν).matrix (fieldB s))

/-- The quartic term `Tr[∂_μ X B ∂^μ X B]` of `eq:qtds-action`. -/
noncomputable def quarticQ (g : Matrix ι ι K) (im : K) (p : Fin n → ι → K) (s : Fin n → Bool) :
    MvPowerSeries (Fin n) K :=
  ∑ μ : ι, ∑ ν : ι, g μ ν • Matrix.trace
    ((fourierDer im p μ).matrix (fieldX s) * fieldB s * (fourierDer im p ν).matrix (fieldX s) *
      fieldB s)

/-- The literal quartic Lagrangian `L_Q = Tr[∂X ∂B] + Tr[∂X B ∂X B]` of `eq:qtds-action`. -/
noncomputable def lagrangianQ (g : Matrix ι ι K) (im : K) (p : Fin n → ι → K)
    (s : Fin n → Bool) : MvPowerSeries (Fin n) K :=
  kineticQ g im p s + quarticQ g im p s

omit [Field K] in
/-- The weight derivation acts entrywise on a general shift matrix. -/
theorem matDer_shift {R : Type*} [CommRing R] (t c : Fin n → R) :
    (wD t).matrix (shift c) = shift (fun j => c j * t j) := by
  refine Matrix.ext fun i j => ?_
  simp only [Der.matrix_apply, shift]
  split_ifs
  · rw [wD_smul, wD_X, smul_smul]
  · exact (wD t).map_zero

omit [Field K] in
theorem shift_mul_shift {R : Type*} [CommRing R] (a b : Fin n → R) :
    shift a * shift b = pathProd [a, b] := by
  simp [pathProd]

omit [Field K] in
theorem shift_mul_four {R : Type*} [CommRing R] (a b c d : Fin n → R) :
    shift a * shift b * shift c * shift d = pathProd [a, b, c, d] := by
  simp [pathProd, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem kinetic_word (im : K) (p : Fin n → ι → K) (s : Fin n → Bool) (μ ν : ι) :
    (fourierDer im p μ).matrix (fieldX s) * (fourierDer im p ν).matrix (fieldB s) =
      pathProd [fun j => posWeight s j * (im * p j μ), fun j => negWeight s j * (im * p j ν)] := by
  rw [fourierDer, fourierDer, fieldX, fieldB, matDer_shift, matDer_shift, shift_mul_shift]

omit [Fintype ι] [DecidableEq ι] in
theorem quartic_word (im : K) (p : Fin n → ι → K) (s : Fin n → Bool) (μ ν : ι) :
    (fourierDer im p μ).matrix (fieldX s) * fieldB s * (fourierDer im p ν).matrix (fieldX s) *
      fieldB s =
      pathProd [fun j => posWeight s j * (im * p j μ), negWeight s,
        fun j => posWeight s j * (im * p j ν), negWeight s] := by
  rw [fourierDer, fourierDer, fieldX, fieldB, matDer_shift, matDer_shift, shift_mul_four]

omit [DecidableEq ι] in
/-- The kinetic term has no coupling at any valency other than two. -/
theorem coeff_kineticQ_of_ne (g : Matrix ι ι K) (im : K) (p : Fin n → ι → K)
    (s : Fin n → Bool) (hn : n ≠ 2) :
    MvPowerSeries.coeff (sqf n) (kineticQ g im p s) = 0 := by
  simp only [kineticQ, map_sum, MvPowerSeries.coeff_smul, kinetic_word]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  rw [coeff_sqf_trace_pathProd_of_ne _ (by simp only [List.length_cons, List.length_nil]; omega),
    mul_zero]

omit [DecidableEq ι] in
/-- The quartic term has no coupling at any valency other than four. -/
theorem coeff_quarticQ_of_ne (g : Matrix ι ι K) (im : K) (p : Fin n → ι → K)
    (s : Fin n → Bool) (hn : n ≠ 4) :
    MvPowerSeries.coeff (sqf n) (quarticQ g im p s) = 0 := by
  simp only [quarticQ, map_sum, MvPowerSeries.coeff_smul, quartic_word]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  rw [coeff_sqf_trace_pathProd_of_ne _ (by simp only [List.length_cons, List.length_nil]; omega),
    mul_zero]

end

/-! ## 2. Explicit ordered couplings at valency two and four -/

section

theorem coeff_pathProd_two {R : Type*} [CommRing R] (a b : Fin 2 → R) :
    MvPowerSeries.coeff (sqf 2) (Matrix.trace (pathProd [a, b])) = a 0 * b 1 + a 1 * b 0 := by
  rw [coeff_sqf_trace_pathProd _ rfl, Fin.sum_univ_two]
  simp only [pw_cons, pw_nil, mul_one, show (0 : Fin 2) + 1 = 1 from rfl,
    show (1 : Fin 2) + 1 = 0 from rfl]

theorem coeff_pathProd_four {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    MvPowerSeries.coeff (sqf 4) (Matrix.trace (pathProd [a, b, c, d])) =
      a 0 * (b 1 * (c 2 * d 3)) + a 1 * (b 2 * (c 3 * d 0)) +
        a 2 * (b 3 * (c 0 * d 1)) + a 3 * (b 0 * (c 1 * d 2)) := by
  rw [coeff_sqf_trace_pathProd _ rfl, Fin.sum_univ_four]
  simp only [pw_cons, pw_nil, mul_one, show (0 : Fin 4) + 1 = 1 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl]

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Metric contraction of a product of two momentum components. -/
theorem sum_metric_mul (g : Matrix ι ι K) (c : K) (x y : ι → K) :
    ∑ μ : ι, ∑ ν : ι, g μ ν * (c * (x μ * y ν)) = c * Matrix.toBilin' g x y := by
  rw [Matrix.toBilin'_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- Two-point coupling, positive leg first: `(X, B)` at positions `(0, 1)`. -/
theorem coeff_kineticQ_two_pos (g : Matrix ι ι K) (im : K) (p : Fin 2 → ι → K)
    (s : Fin 2 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) :
    MvPowerSeries.coeff (sqf 2) (kineticQ g im p s) =
      im ^ 2 * Matrix.toBilin' g (p 0) (p 1) := by
  simp only [kineticQ, map_sum, MvPowerSeries.coeff_smul, kinetic_word, coeff_pathProd_two,
    posWeight, negWeight, h0, h1, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
  rw [← sum_metric_mul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- Two-point coupling, negative leg first: `(B, X)` at positions `(0, 1)`. -/
theorem coeff_kineticQ_two_neg (g : Matrix ι ι K) (im : K) (p : Fin 2 → ι → K)
    (s : Fin 2 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) :
    MvPowerSeries.coeff (sqf 2) (kineticQ g im p s) =
      im ^ 2 * Matrix.toBilin' g (p 1) (p 0) := by
  simp only [kineticQ, map_sum, MvPowerSeries.coeff_smul, kinetic_word, coeff_pathProd_two,
    posWeight, negWeight, h0, h1, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_add]
  rw [← sum_metric_mul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- Four-point coupling for the pattern `(+, -, +, -)`: the two compatible cyclic starts. -/
theorem coeff_quarticQ_four_pos (g : Matrix ι ι K) (im : K) (p : Fin 4 → ι → K)
    (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) (h2 : s 2 = true)
    (h3 : s 3 = false) :
    MvPowerSeries.coeff (sqf 4) (quarticQ g im p s) =
      im ^ 2 * (Matrix.toBilin' g (p 0) (p 2) + Matrix.toBilin' g (p 2) (p 0)) := by
  simp only [quarticQ, map_sum, MvPowerSeries.coeff_smul, quartic_word, coeff_pathProd_four,
    posWeight, negWeight, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
    mul_one, mul_zero, add_zero]
  rw [mul_add, ← sum_metric_mul, ← sum_metric_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- Four-point coupling for the pattern `(-, +, -, +)`: the two compatible cyclic starts. -/
theorem coeff_quarticQ_four_neg (g : Matrix ι ι K) (im : K) (p : Fin 4 → ι → K)
    (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) (h2 : s 2 = false)
    (h3 : s 3 = true) :
    MvPowerSeries.coeff (sqf 4) (quarticQ g im p s) =
      im ^ 2 * (Matrix.toBilin' g (p 1) (p 3) + Matrix.toBilin' g (p 3) (p 1)) := by
  simp only [quarticQ, map_sum, MvPowerSeries.coeff_smul, quartic_word, coeff_pathProd_four,
    posWeight, negWeight, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
    mul_one, mul_zero, add_zero, zero_add]
  rw [mul_add, ← sum_metric_mul, ← sum_metric_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

end

/-! ## 3. The ordered Feynman rules of `L_Q` (X1) -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Alternating polarities with the root polarity `b` in the last position `n - 1`. -/
def rootAlt (b : Bool) (n : ℕ) (j : Fin n) : Bool :=
  if j.val % 2 = (n - 1) % 2 then b else !b

/-- **Ordered vertex of the literal quartic action.** The coefficient of `ε_0 ⋯ ε_{|p|}` in
`L_Q = Tr[∂X ∂B] + Tr[∂X B ∂X B]`, with the child block totals followed by the root momentum
`−total` (frozen `vertexMomenta`) and alternating polarities with root polarity `b`
(`b = false`: the root is a `B` leg, the equation of the `X` current; `b = true`: the root is an
`X` leg, the equation of the `B` current). -/
noncomputable def quarticActionVertex (g : Matrix ι ι K) (im : K) (p : List (List (ι → K)))
    (b : Bool) : K :=
  MvPowerSeries.coeff (sqf (p.length + 1))
    (lagrangianQ g im (vertexMomenta p) (rootAlt b (p.length + 1)))

/-- **Propagator of the literal quartic action**: `−1 / V₂`, with `V₂` the two-point coefficient
of the same Lagrangian (one child carrying the word `w`, root polarity `b`). -/
noncomputable def quarticActionPropagator (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (b : Bool) : K :=
  -1 / quarticActionVertex g im [w] b

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_three_zero (u v z : List (ι → K)) :
    vertexMomenta [u, v, z] (0 : Fin 4) = total u := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_three_one (u v z : List (ι → K)) :
    vertexMomenta [u, v, z] (1 : Fin 4) = total v := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_three_two (u v z : List (ι → K)) :
    vertexMomenta [u, v, z] (2 : Fin 4) = total z := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_three_three (u v z : List (ι → K)) :
    vertexMomenta [u, v, z] (3 : Fin 4) = -total (u ++ v ++ z) := by
  change -total [u, v, z].flatten = _
  simp [List.append_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_one_zero (w : List (ι → K)) :
    vertexMomenta [w] (0 : Fin 2) = total w := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_one_one (w : List (ι → K)) :
    vertexMomenta [w] (1 : Fin 2) = -total w := by
  change -total [w].flatten = _
  simp

/-- A symmetric component metric gives a symmetric bilinear form. -/
theorem metric_bilin_symm {g : Matrix ι ι K} (hg : g.IsSymm) (x y : ι → K) :
    Matrix.toBilin' g x y = Matrix.toBilin' g y x := by
  rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hg.apply i j]
  ring

omit [DecidableEq ι] in
/-- **The literal action has only the two- and four-point ordered couplings**: for every other
number of children the extracted vertex vanishes (derived, not imposed). -/
theorem quarticActionVertex_eq_zero (g : Matrix ι ι K) (im : K) (p : List (List (ι → K)))
    (b : Bool) (h1 : p.length ≠ 1) (h3 : p.length ≠ 3) : quarticActionVertex g im p b = 0 := by
  rw [quarticActionVertex, lagrangianQ, map_add, coeff_kineticQ_of_ne _ _ _ _ (by omega),
    coeff_quarticQ_of_ne _ _ _ _ (by omega), add_zero]

/-- **X1, `(+,-,+)` branch, as extracted.** Root a `B` leg: the two positive legs are the outer
children, and the two compatible cyclic starts give both orders of the contraction. -/
theorem quarticActionVertex_plus (g : Matrix ι ι K) (im : K) (u v z : List (ι → K)) :
    quarticActionVertex g im [u, v, z] false =
      im ^ 2 * (Matrix.toBilin' g (total u) (total z) + Matrix.toBilin' g (total z) (total u)) := by
  have hq := coeff_quarticQ_four_pos g im (vertexMomenta [u, v, z]) (rootAlt false 4)
    (by decide) (by decide) (by decide) (by decide)
  have hk := coeff_kineticQ_of_ne g im (vertexMomenta [u, v, z]) (rootAlt false 4) (n := 4)
    (by decide)
  rw [quarticActionVertex]
  change MvPowerSeries.coeff (sqf 4) (lagrangianQ g im (vertexMomenta [u, v, z])
    (rootAlt false 4)) = _
  rw [lagrangianQ, map_add, hk, hq, zero_add, vertexMomenta_three_zero, vertexMomenta_three_two]

/-- **X1, `(-,+,-)` branch, as extracted.** Root an `X` leg with momentum `−K_w`: the two positive
legs are the middle child and the root. -/
theorem quarticActionVertex_minus (g : Matrix ι ι K) (im : K) (u v z : List (ι → K)) :
    quarticActionVertex g im [u, v, z] true =
      im ^ 2 * (Matrix.toBilin' g (total v) (-total (u ++ v ++ z)) +
        Matrix.toBilin' g (-total (u ++ v ++ z)) (total v)) := by
  have hq := coeff_quarticQ_four_neg g im (vertexMomenta [u, v, z]) (rootAlt true 4)
    (by decide) (by decide) (by decide) (by decide)
  have hk := coeff_kineticQ_of_ne g im (vertexMomenta [u, v, z]) (rootAlt true 4) (n := 4)
    (by decide)
  rw [quarticActionVertex]
  change MvPowerSeries.coeff (sqf 4) (lagrangianQ g im (vertexMomenta [u, v, z])
    (rootAlt true 4)) = _
  rw [lagrangianQ, map_add, hk, hq, zero_add, vertexMomenta_three_one, vertexMomenta_three_three]

/-- **X1, kernel of 131 B1.** With a symmetric metric and `im ^ 2 = -1` (`∂ ↔ i k`), the
`(+,-,+)` vertex is `−2 G(K_u, K_z)` (paper: ordered numerator `−2 k₊·k'₊`). -/
theorem quarticActionVertex_plus_kernel {g : Matrix ι ι K} (hg : g.IsSymm) {im : K}
    (him : im ^ 2 = -1) (u v z : List (ι → K)) :
    quarticActionVertex g im [u, v, z] false = -2 * Matrix.toBilin' g (total u) (total z) := by
  rw [quarticActionVertex_plus, metric_bilin_symm hg (total z) (total u), him]
  ring

/-- **X1, kernel of 131 B2.** With a symmetric metric and `im ^ 2 = -1`, the `(-,+,-)` vertex with
root momentum `−K_w` is `−2 G(K_v, −K_w) = 2 G(K_v, K_w)`. -/
theorem quarticActionVertex_minus_kernel {g : Matrix ι ι K} (hg : g.IsSymm) {im : K}
    (him : im ^ 2 = -1) (u v z : List (ι → K)) :
    quarticActionVertex g im [u, v, z] true =
      2 * Matrix.toBilin' g (total v) (total (u ++ v ++ z)) := by
  rw [quarticActionVertex_minus, metric_bilin_symm hg (-total (u ++ v ++ z)) (total v), him, map_neg]
  ring

/-- **X1, two-point coupling** (either root polarity; no symmetry needed):
`V₂ = im² G(K_w, −K_w) = −im² G(K_w, K_w)`. -/
theorem quarticActionVertex_two (g : Matrix ι ι K) (im : K) (w : List (ι → K)) (b : Bool) :
    quarticActionVertex g im [w] b = -(im ^ 2) * Matrix.toBilin' g (total w) (total w) := by
  cases b with
  | false =>
    have h := coeff_kineticQ_two_pos g im (vertexMomenta [w]) (rootAlt false 2)
      (by decide) (by decide)
    have hq := coeff_quarticQ_of_ne g im (vertexMomenta [w]) (rootAlt false 2) (n := 2)
      (by decide)
    rw [quarticActionVertex]
    change MvPowerSeries.coeff (sqf 2) (lagrangianQ g im (vertexMomenta [w])
      (rootAlt false 2)) = _
    rw [lagrangianQ, map_add, h, hq, add_zero, vertexMomenta_one_zero, vertexMomenta_one_one,
      map_neg]
    ring
  | true =>
    have h := coeff_kineticQ_two_neg g im (vertexMomenta [w]) (rootAlt true 2)
      (by decide) (by decide)
    have hq := coeff_quarticQ_of_ne g im (vertexMomenta [w]) (rootAlt true 2) (n := 2)
      (by decide)
    rw [quarticActionVertex]
    change MvPowerSeries.coeff (sqf 2) (lagrangianQ g im (vertexMomenta [w])
      (rootAlt true 2)) = _
    rw [lagrangianQ, map_add, h, hq, add_zero, vertexMomenta_one_zero, vertexMomenta_one_one,
      map_neg, LinearMap.neg_apply]
    ring

/-- The propagator for a general Fourier factor: `−1 / (−im² K²) = 1 / (im² K²)`. -/
theorem quarticActionPropagator_eq_general (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (b : Bool) :
    quarticActionPropagator g im w b = 1 / (im ^ 2 * Matrix.toBilin' g (total w) (total w)) := by
  rw [quarticActionPropagator, quarticActionVertex_two, neg_mul, neg_div_neg_eq]

/-- **X1, propagator.** With `im ^ 2 = -1` the stripped propagator is `−1 / G(K_w, K_w)` for both
root polarities (paper: stripped propagator `−1/K²`). -/
theorem quarticActionPropagator_eq (g : Matrix ι ι K) {im : K} (him : im ^ 2 = -1)
    (w : List (ι → K)) (b : Bool) :
    quarticActionPropagator g im w b = -1 / Matrix.toBilin' g (total w) (total w) := by
  rw [quarticActionPropagator, quarticActionVertex_two, him, neg_neg, one_mul]

/-- Normalization cross-check: with `im ^ 2 = -1` the quadratic part of `L_Q` gives the same
two-point coupling as the normalized kinetic Cayley action (`CayleyActionRecursion`), as it must
by `eq:qtds-action` at quadratic order. -/
theorem quarticActionVertex_two_eq_cayley [CharZero K] (g : Matrix ι ι K) (c a : K)
    (hca : c ^ 2 = -a ^ 2) (ha : a ≠ 0) {im : K} (him : im ^ 2 = -1) (w : List (ι → K))
    (b : Bool) : quarticActionVertex g im [w] b = actionPropagator g c a w := by
  rw [quarticActionVertex_two, actionPropagator_eq_prop g c a hca ha, him, prop]
  ring

end

/-! ## 4. The Berends–Giele fuel recursion built from the extracted rules (X2) -/

section

variable {α : Type*}

/-- The empty word has no decomposition into three nonempty blocks. -/
theorem triples_nil : triples ([] : List α) = [] := rfl

/-- Every block of a triple is strictly shorter than the word. -/
theorem triples_length_lt {w : List α} {t : List α × List α × List α} (ht : t ∈ triples w) :
    t.1.length < w.length ∧ t.2.1.length < w.length ∧ t.2.2.length < w.length := by
  obtain ⟨h1, h2, h3, hcat⟩ := mem_triples_iff.mp ht
  have hl := congrArg List.length hcat
  simp only [List.length_append] at hl
  have p1 := List.length_pos_of_ne_nil h1
  have p2 := List.length_pos_of_ne_nil h2
  have p3 := List.length_pos_of_ne_nil h3
  omega

/-- A triple of an even word has a block of even length. -/
theorem triples_even_block {w : List α} (hw : w.length % 2 = 0) {t : List α × List α × List α}
    (ht : t ∈ triples w) :
    t.1.length % 2 = 0 ∨ t.2.1.length % 2 = 0 ∨ t.2.2.length % 2 = 0 := by
  obtain ⟨-, -, -, hcat⟩ := mem_triples_iff.mp ht
  have hl := congrArg List.length hcat
  simp only [List.length_append] at hl
  omega

end

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The current of polarity `pol` in a pair `(X current, B current)`. -/
def polCurrent (pol : Bool) (c : K × K) : K := if pol then c.1 else c.2

/-- **X2. The planar current recursion of the literal quartic action.** The first component is
the positive-polarity (`X`) current, the second the negative-polarity (`B`) current. A word of one
letter has both seeds equal to one; otherwise the current is the propagator of `L_Q` times the sum,
over the ordered decompositions `w = u ++ v ++ z` into nonempty blocks (131 `triples`), of the
extracted four-point vertex of `L_Q` times the child currents. The `X` current is the equation of
a root `B` leg (`b = false`), the `B` current that of a root `X` leg (`b = true`); the polarity of
the child in position `j` is read off from the same alternating assignment `rootAlt b 4 j` that is
used in the vertex extraction. No other valency occurs (`quarticActionVertex_eq_zero`). Even words
are not special-cased; their vanishing is derived (`quarticCurrFuel_even`). Out of fuel: `(0, 0)`. -/
noncomputable def quarticCurrFuel (g : Matrix ι ι K) (im : K) : ℕ → List (ι → K) → K × K
  | 0, _ => (0, 0)
  | d + 1, w =>
    if w.length = 1 then (1, 1) else
      (quarticActionPropagator g im w false * ((triples w).map fun t =>
          quarticActionVertex g im [t.1, t.2.1, t.2.2] false *
            polCurrent (rootAlt false 4 0) (quarticCurrFuel g im d t.1) *
            polCurrent (rootAlt false 4 1) (quarticCurrFuel g im d t.2.1) *
            polCurrent (rootAlt false 4 2) (quarticCurrFuel g im d t.2.2)).sum,
        quarticActionPropagator g im w true * ((triples w).map fun t =>
          quarticActionVertex g im [t.1, t.2.1, t.2.2] true *
            polCurrent (rootAlt true 4 0) (quarticCurrFuel g im d t.1) *
            polCurrent (rootAlt true 4 1) (quarticCurrFuel g im d t.2.1) *
            polCurrent (rootAlt true 4 2) (quarticCurrFuel g im d t.2.2)).sum)

/-- **X2.** The quartic currents `(J_Q^+(u), J_Q^-(u))` with fuel equal to the word length. -/
noncomputable def quarticCurrents (g : Matrix ι ι K) (im : K) (u : List (ι → K)) : K × K :=
  quarticCurrFuel g im u.length u

omit [DecidableEq ι] in
theorem quarticCurrFuel_single (g : Matrix ι ι K) (im : K) (d : ℕ) (v : ι → K) :
    quarticCurrFuel g im (d + 1) [v] = (1, 1) := by
  rw [quarticCurrFuel, ite_eq_left (show [v].length = 1 from rfl)]

omit [DecidableEq ι] in
theorem quarticCurrFuel_fst (g : Matrix ι ι K) (im : K) (d : ℕ) (w : List (ι → K))
    (hw : w.length ≠ 1) :
    (quarticCurrFuel g im (d + 1) w).1 = quarticActionPropagator g im w false *
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] false * (quarticCurrFuel g im d t.1).1 *
          (quarticCurrFuel g im d t.2.1).2 * (quarticCurrFuel g im d t.2.2).1).sum := by
  rw [quarticCurrFuel, ite_eq_right hw]
  rfl

omit [DecidableEq ι] in
theorem quarticCurrFuel_snd (g : Matrix ι ι K) (im : K) (d : ℕ) (w : List (ι → K))
    (hw : w.length ≠ 1) :
    (quarticCurrFuel g im (d + 1) w).2 = quarticActionPropagator g im w true *
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] true * (quarticCurrFuel g im d t.1).2 *
          (quarticCurrFuel g im d t.2.1).1 * (quarticCurrFuel g im d t.2.2).2).sum := by
  rw [quarticCurrFuel, ite_eq_right hw]
  rfl

omit [DecidableEq ι] in
/-- **Even words carry no current** — derived from the recursion (every triple of an even word
has an even block), not imposed. -/
theorem quarticCurrFuel_even (g : Matrix ι ι K) (im : K) :
    ∀ (d : ℕ) (w : List (ι → K)), w.length % 2 = 0 → quarticCurrFuel g im d w = (0, 0)
  | 0, _, _ => rfl
  | d + 1, w, hw => by
    have h1 : w.length ≠ 1 := by omega
    refine Prod.ext ?_ ?_
    · rw [quarticCurrFuel_fst g im d w h1, sum_map_eq_zero_of, mul_zero]
      intro t ht
      rcases triples_even_block hw ht with h | h | h <;>
        simp [quarticCurrFuel_even g im d _ h]
    · rw [quarticCurrFuel_snd g im d w h1, sum_map_eq_zero_of, mul_zero]
      intro t ht
      rcases triples_even_block hw ht with h | h | h <;>
        simp [quarticCurrFuel_even g im d _ h]

omit [DecidableEq ι] in
/-- Fuel independence once the fuel is at least the word length. -/
theorem quarticCurrFuel_congr (g : Matrix ι ι K) (im : K) :
    ∀ (d e : ℕ) (w : List (ι → K)), w.length ≤ d → w.length ≤ e →
      quarticCurrFuel g im d w = quarticCurrFuel g im e w
  | 0, e, w, hd, _ => by
    have hw : w.length % 2 = 0 := by omega
    rw [quarticCurrFuel_even g im 0 w hw, quarticCurrFuel_even g im e w hw]
  | d + 1, 0, w, _, he => by
    have hw : w.length % 2 = 0 := by omega
    rw [quarticCurrFuel_even g im (d + 1) w hw, quarticCurrFuel_even g im 0 w hw]
  | d + 1, e + 1, w, hd, he => by
    by_cases h1 : w.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [quarticCurrFuel_single, quarticCurrFuel_single]
    · have hc : ∀ t ∈ triples w, ∀ x ∈ [t.1, t.2.1, t.2.2],
          quarticCurrFuel g im d x = quarticCurrFuel g im e x := by
        intro t ht x hx
        obtain ⟨l1, l2, l3⟩ := triples_length_lt ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact quarticCurrFuel_congr g im d e _ (by omega) (by omega)
      refine Prod.ext ?_ ?_
      · rw [quarticCurrFuel_fst g im d w h1, quarticCurrFuel_fst g im e w h1]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        rw [hc t ht t.1 (by simp), hc t ht t.2.1 (by simp), hc t ht t.2.2 (by simp)]
      · rw [quarticCurrFuel_snd g im d w h1, quarticCurrFuel_snd g im e w h1]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        rw [hc t ht t.1 (by simp), hc t ht t.2.1 (by simp), hc t ht t.2.2 (by simp)]

omit [DecidableEq ι] in
theorem quarticCurrFuel_eq_currents (g : Matrix ι ι K) (im : K) (d : ℕ) (w : List (ι → K))
    (h : w.length ≤ d) : quarticCurrFuel g im d w = quarticCurrents g im w :=
  quarticCurrFuel_congr g im d w.length w h le_rfl

omit [DecidableEq ι] in
/-- Single-leg seeds `(1, 1)`. -/
theorem quarticCurrents_single (g : Matrix ι ι K) (im : K) (v : ι → K) :
    quarticCurrents g im [v] = (1, 1) :=
  quarticCurrFuel_single g im 0 v

omit [DecidableEq ι] in
/-- Even words: `(0, 0)` (derived). -/
theorem quarticCurrents_even (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (hw : w.length % 2 = 0) : quarticCurrents g im w = (0, 0) :=
  quarticCurrFuel_even g im _ w hw

omit [DecidableEq ι] in
/-- Fuel-free recursion of the positive current. -/
theorem quarticCurrents_fst_eq (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (hw : w.length ≠ 1) :
    (quarticCurrents g im w).1 = quarticActionPropagator g im w false *
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] false * (quarticCurrents g im t.1).1 *
          (quarticCurrents g im t.2.1).2 * (quarticCurrents g im t.2.2).1).sum := by
  cases w with
  | nil => simp [quarticCurrents, quarticCurrFuel, triples_nil]
  | cons x w' =>
    have hsub : ∀ t ∈ triples (x :: w'), ∀ y ∈ [t.1, t.2.1, t.2.2],
        quarticCurrFuel g im w'.length y = quarticCurrents g im y := by
      intro t ht y hy
      obtain ⟨l1, l2, l3⟩ := triples_length_lt ht
      simp only [List.length_cons] at l1 l2 l3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact quarticCurrFuel_eq_currents g im _ _ (by omega)
    change (quarticCurrFuel g im (w'.length + 1) (x :: w')).1 = _
    rw [quarticCurrFuel_fst g im _ _ hw]
    congr 2
    refine List.map_congr_left fun t ht => ?_
    rw [hsub t ht t.1 (by simp), hsub t ht t.2.1 (by simp), hsub t ht t.2.2 (by simp)]

omit [DecidableEq ι] in
/-- Fuel-free recursion of the negative current. -/
theorem quarticCurrents_snd_eq (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (hw : w.length ≠ 1) :
    (quarticCurrents g im w).2 = quarticActionPropagator g im w true *
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] true * (quarticCurrents g im t.1).2 *
          (quarticCurrents g im t.2.1).1 * (quarticCurrents g im t.2.2).2).sum := by
  cases w with
  | nil => simp [quarticCurrents, quarticCurrFuel, triples_nil]
  | cons x w' =>
    have hsub : ∀ t ∈ triples (x :: w'), ∀ y ∈ [t.1, t.2.1, t.2.2],
        quarticCurrFuel g im w'.length y = quarticCurrents g im y := by
      intro t ht y hy
      obtain ⟨l1, l2, l3⟩ := triples_length_lt ht
      simp only [List.length_cons] at l1 l2 l3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact quarticCurrFuel_eq_currents g im _ _ (by omega)
    change (quarticCurrFuel g im (w'.length + 1) (x :: w')).2 = _
    rw [quarticCurrFuel_snd g im _ _ hw]
    congr 2
    refine List.map_congr_left fun t ht => ?_
    rw [hsub t ht t.1 (by simp), hsub t ht t.2.1 (by simp), hsub t ht t.2.2 (by simp)]

end

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The positive current solves the ordered field equation assembled from the couplings of `L_Q`
(root a `B` leg): `V₂(w) J⁺(w) + Σ_{w=uvz} V₄(u,v,z) J⁺(u) J⁻(v) J⁺(z) = 0`, wherever the
two-point coupling `V₂` is nonzero. This is the word-coefficient form of the equation of motion of
the root field; its derivation as an Euler–Lagrange equation is not formalized. -/
theorem quarticCurrents_fst_field_equation (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (hw : w.length ≠ 1) (h2 : quarticActionVertex g im [w] false ≠ 0) :
    quarticActionVertex g im [w] false * (quarticCurrents g im w).1 +
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] false * (quarticCurrents g im t.1).1 *
          (quarticCurrents g im t.2.1).2 * (quarticCurrents g im t.2.2).1).sum = 0 := by
  rw [quarticCurrents_fst_eq g im w hw, quarticActionPropagator, ← mul_assoc,
    show quarticActionVertex g im [w] false * (-1 / quarticActionVertex g im [w] false) = -1 by
      field_simp, neg_one_mul, neg_add_cancel]

omit [DecidableEq ι] in
/-- The negative current solves the ordered field equation of a root `X` leg:
`V₂(w) J⁻(w) + Σ_{w=uvz} V₄(u,v,z) J⁻(u) J⁺(v) J⁻(z) = 0`, wherever `V₂ ≠ 0`. -/
theorem quarticCurrents_snd_field_equation (g : Matrix ι ι K) (im : K) (w : List (ι → K))
    (hw : w.length ≠ 1) (h2 : quarticActionVertex g im [w] true ≠ 0) :
    quarticActionVertex g im [w] true * (quarticCurrents g im w).2 +
      ((triples w).map fun t =>
        quarticActionVertex g im [t.1, t.2.1, t.2.2] true * (quarticCurrents g im t.1).2 *
          (quarticCurrents g im t.2.1).1 * (quarticCurrents g im t.2.2).2).sum = 0 := by
  rw [quarticCurrents_snd_eq g im w hw, quarticActionPropagator, ← mul_assoc,
    show quarticActionVertex g im [w] true * (-1 / quarticActionVertex g im [w] true) = -1 by
      field_simp, neg_one_mul, neg_add_cancel]

end

/-! ## 5. Identification with the literal currents via 134 uniqueness (X3) -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The `(+,-,+)` branch equation of the action recursion is 131 B1.** The extracted vertex
and propagator of `L_Q` reproduce exactly the kernel of `quartic_plus` (for any nonzero Fourier
factor `im`: the common `im²` of vertex and inverse propagator cancels). -/
theorem quarticCurrents_branch_plus {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ≠ 0)
    (u : List (ι → K)) (hu : u.length ≠ 1) (hp : prop (Matrix.toBilin' g) u ≠ 0) :
    prop (Matrix.toBilin' g) u * (quarticCurrents g im u).1 =
      2 * ((triples u).map fun t =>
        Matrix.toBilin' g (total t.1) (total t.2.2) * (quarticCurrents g im t.1).1 *
          (quarticCurrents g im t.2.1).2 * (quarticCurrents g im t.2.2).1).sum := by
  rw [quarticCurrents_fst_eq g im u hu, quarticActionPropagator_eq_general]
  have hsum : ((triples u).map fun t =>
      quarticActionVertex g im [t.1, t.2.1, t.2.2] false * (quarticCurrents g im t.1).1 *
        (quarticCurrents g im t.2.1).2 * (quarticCurrents g im t.2.2).1).sum =
      (im ^ 2 * 2) * ((triples u).map fun t =>
        Matrix.toBilin' g (total t.1) (total t.2.2) * (quarticCurrents g im t.1).1 *
          (quarticCurrents g im t.2.1).2 * (quarticCurrents g im t.2.2).1).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [quarticActionVertex_plus, metric_bilin_symm hg (total t.2.2) (total t.1)]
    ring
  rw [hsum]
  unfold prop at hp ⊢
  have him2 : im ^ 2 ≠ 0 := pow_ne_zero 2 him
  field_simp

/-- **The `(-,+,-)` branch equation of the action recursion is 131 B2**, including the sign from
the root momentum `−K_w`. -/
theorem quarticCurrents_branch_minus {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ≠ 0)
    (u : List (ι → K)) (hu : u.length ≠ 1) (hp : prop (Matrix.toBilin' g) u ≠ 0) :
    prop (Matrix.toBilin' g) u * (quarticCurrents g im u).2 =
      -2 * ((triples u).map fun t =>
        Matrix.toBilin' g (total t.2.1) (total u) * (quarticCurrents g im t.1).2 *
          (quarticCurrents g im t.2.1).1 * (quarticCurrents g im t.2.2).2).sum := by
  rw [quarticCurrents_snd_eq g im u hu, quarticActionPropagator_eq_general]
  have hsum : ((triples u).map fun t =>
      quarticActionVertex g im [t.1, t.2.1, t.2.2] true * (quarticCurrents g im t.1).2 *
        (quarticCurrents g im t.2.1).1 * (quarticCurrents g im t.2.2).2).sum =
      (-(im ^ 2 * 2)) * ((triples u).map fun t =>
        Matrix.toBilin' g (total t.2.1) (total u) * (quarticCurrents g im t.1).2 *
          (quarticCurrents g im t.2.1).1 * (quarticCurrents g im t.2.2).2).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have hcat : t.1 ++ t.2.1 ++ t.2.2 = u := (mem_triples_iff.mp ht).2.2.2
    rw [quarticActionVertex_minus, hcat, metric_bilin_symm hg (-total u) (total t.2.1), map_neg]
    ring
  rw [hsum]
  unfold prop at hp ⊢
  have him2 : im ^ 2 ≠ 0 := pow_ne_zero 2 him
  field_simp

/-- **X3 (general Fourier factor).** On every infix of `w`, the currents generated by the ordered
Feynman rules of the literal quartic action are the literal Cayley current and its finite
negative-polarity transform (paper `eq:qtds-current-dictionary`). Proof: the two branch equations
above are exactly the recursion hypotheses of 134 `quartic_recursion_unique`; seeds and even-word
vanishing are derived from the recursion. `hprop` is used unchanged. -/
theorem quarticCurrents_eq_of_ne_zero {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ≠ 0)
    (w : List (ι → K)) (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (ι → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) :
    ∀ u : List (ι → K), u <:+: w →
      quarticCurrents g im u = (curr (Matrix.toBilin' g) u, negCurrent (Matrix.toBilin' g) u) := by
  have h := quartic_recursion_unique (Matrix.toBilin' g) w (metric_bilin_symm hg) hmass hprop
    (fun u => (quarticCurrents g im u).1) (fun u => (quarticCurrents g im u).2)
    (fun v => by simp only [quarticCurrents_single])
    (fun v => by simp only [quarticCurrents_single])
    (fun u hu => by simp only [quarticCurrents_even g im u hu])
    (fun u hu => by simp only [quarticCurrents_even g im u hu])
    (fun u hu h3 hodd => quarticCurrents_branch_plus hg him u (by omega) (hprop u hu h3 hodd))
    (fun u hu h3 hodd => quarticCurrents_branch_minus hg him u (by omega) (hprop u hu h3 hodd))
  intro u hu
  obtain ⟨h1, h2⟩ := h u hu
  exact Prod.ext h1 h2

/-- **X3 (packet form, `∂ ↔ i k`).** With `im ^ 2 = -1` — the convention in which the extracted
vertices are literally `−2 G(K_u, K_z)` and `2 G(K_v, K_w)` and the propagator `−1 / G(K_w, K_w)`
(`quarticActionVertex_plus_kernel`, `quarticActionVertex_minus_kernel`,
`quarticActionPropagator_eq`). -/
theorem quarticCurrents_eq {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ^ 2 = -1)
    (w : List (ι → K)) (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ u : List (ι → K), u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop (Matrix.toBilin' g) u ≠ 0) :
    ∀ u : List (ι → K), u <:+: w →
      quarticCurrents g im u = (curr (Matrix.toBilin' g) u, negCurrent (Matrix.toBilin' g) u) := by
  have him0 : im ≠ 0 := by
    intro h0
    have h1 : (-1 : K) = 0 := by rw [← him, h0]; ring
    exact one_ne_zero (neg_eq_zero.mp h1)
  exact quarticCurrents_eq_of_ne_zero hg him0 w hmass hprop

/-- **Cyclic form (preparation for X4, report F4).** With `hprop` on the odd infixes of every
rotation of `w`, the identification holds on every infix of every rotation — exactly the words on
which a one-source tree sum over the cyclic word evaluates its branch currents. -/
theorem quarticCurrents_eq_cyclic {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ≠ 0)
    (w : List (ι → K)) (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (ι → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0) :
    ∀ j : ℕ, ∀ u : List (ι → K), u <:+: w.rotate j →
      quarticCurrents g im u = (curr (Matrix.toBilin' g) u, negCurrent (Matrix.toBilin' g) u) :=
  fun j => quarticCurrents_eq_of_ne_zero hg him (w.rotate j)
    (fun v hv => hmass v (List.mem_rotate.mp hv)) (hprop j)

end

end YMEYM.QTDSQuarticAction238
