import YMEYM.Round8Batch3
import AlgebraAppendicesFrozen
import YMEYM.DRFrame
import YMEYM.TensorGenerators275
import YMEYM.CayleyTrees
import YMEYM.PionProjection
import YMEYM.NullShiftDomain
import YMEYM.EndgameFrame262
import YMEYM.FourDChart268Chart
import Mathlib

/- Frozen statement text, supplement to batch 3 (2026-11-27): the remaining steps of Appendix A.1,
   the independence of Pf'A of the deleted rows and columns, the assembly theorem for (a), and
   the passage from generic four-dimensional kinematics to R_N.
   Read together with FROZEN-BATCH3S.md.

   16 propositions are frozen, in three sub-namespaces of `PionProjection`:

     TracePair   MinorIdentityContract, ReducedPfaffianContract, TracePairWitnessContract
     Contact     SpecializationContract, SimplePolesContract, ResidueDivisibilityContract,
                 ScalingContract, LinearFormContract, CopySoftContract, SoftPathExistsContract,
                 SoftFaceContract, AssemblyContract
     FourDim     GenericLocusContract, GenericNotInShellContract, FourDimLiftContract,
                 ShiftRouteContract

   Each `…Contract : Prop` is to be proved by a theorem whose type is exactly the proposition, with
   no added binder.  `TracePair.TracePairIndependent` is a proposition used as the hypothesis of
   `Contact.AssemblyContract`; it is proved only through `TracePair.TracePairWitnessContract`.

   This text is placed after the statement texts of batch 2 and batch 3 (same namespace
   `PionProjection`).  It uses their definitions `PfaffianPhase.pf` (batch 2) and
   `Residues.pointEval`, `Residues.CutPoint`, `SoftShift.sh`, `SoftShift.Generic` (batch 3), and the
   library definitions
     `PionProjection.projectedTree`, `rawYM`, `genericPions`, `gram`, `q`, `Axis`, `Edge`, `Base`,
       `Func`, `RegularAt`, `RegularContract`;
     `TensorGenerators275.dot`, `mom`;  `CayleyTrees.prop`, `amplitude`;
     `NullShiftDomain.gram`;
     `ConstrainedGramActual.rowIdeal`, `optionLinearOrder`;
     `EndgameFrame262.MQ`, `Kbar`, `physTable`, `chartLeg`, `shiftTable`;
     `FourDChart268Chart.Comp`, `shell`, `mom`, `gramC`.
   These, with the definitions below, are the statement definitions of this baseline.  The library
   is at commit 22e546217521bf2b5d42b3c97a642b0e77f2344a.

   Two things may be adapted to the layout of the main library without another review:
   the import lines, and the name of the enclosing namespace.  Any other change returns for review.

   Division.  `/ (z a - z b)` occurs only for labels `a ≠ b` of `1, …, n`, under the hypothesis that
   the `z` are pairwise different.  `(a ℓ)⁻¹` occurs only inside `FourDim.AvoidingShift`, which also
   asserts `a ℓ ≠ 0`, and `(2 : Kbar)⁻¹` in characteristic zero.  `gram n` carries the library's own
   `/ 2` in the field `Func n`.  Every statement about a value on a divisor, at a soft
   point or along a soft path uses `RegularAt` with explicit nonvanishing hypotheses; no statement
   evaluates a tree at a point where one of its denominators vanishes.

   No Lean process was invoked for this file. -/
set_option autoImplicit false
universe u v w

namespace PionProjection
noncomputable section
open YMEYM
open scoped BigOperators

/-! ## Part I.  The trace pair (Appendix A.1, line 1981) -/

namespace TracePair

/-- Pfaffian minors of an antisymmetric matrix with two kernel vectors `x`, `y`: the signed minor
obtained by deleting the rows and columns `i < j` is proportional to `x_i y_j - x_j y_i`.
Labels `1, …, n`; `PfaffianPhase.pf` is the first-row expansion of batch 2. -/
def MinorIdentityContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ) (M : ℕ → ℕ → K) (x y : ℕ → K) (i j p q : ℕ),
    n % 2 = 0 → 1 ≤ i → i < j → j ≤ n → 1 ≤ p → p < q → q ≤ n →
    (∀ a b, M a b = -M b a) → (∀ a, M a a = 0) →
    (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, M a b * x b = 0) →
    (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, M a b * y b = 0) →
    let all : List ℕ := (List.range n).map (· + 1)
    (-1 : K) ^ (i + j) * PfaffianPhase.pf M (all.filter fun a => a ≠ i ∧ a ≠ j) *
        (x p * y q - x q * y p) =
      (-1 : K) ^ (p + q) * PfaffianPhase.pf M (all.filter fun a => a ≠ p ∧ a ≠ q) *
        (x i * y j - x j * y i)

/-- On the scattering equations `Pf'A` does not depend on the deleted rows and columns.
`kk a b` is `k_a·k_b`; the first hypothesis on `kk` after symmetry is masslessness with momentum
conservation, the second is the scattering equations `E_a = 0`.  The matrix `A` and the prefactor
are those of `PfaffianPhase.PfaffianPhaseContract`.  First conjunct: `(z_a)` is in the kernel of `A`
(the vector `(1, …, 1)` is in the kernel by the scattering equations themselves). -/
def ReducedPfaffianContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ) (z : ℕ → K) (kk : ℕ → ℕ → K) (i j p q : ℕ),
    n % 2 = 0 → 1 ≤ i → i < j → j ≤ n → 1 ≤ p → p < q → q ≤ n →
    (∀ a b, kk a b = kk b a) → (∀ a b, 1 ≤ a → a < b → b ≤ n → z a ≠ z b) →
    (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, (if a = b then 0 else kk a b) = 0) →
    (∀ a, 1 ≤ a → a ≤ n →
      ∑ b ∈ Finset.Icc 1 n, (if a = b then 0 else kk a b / (z a - z b)) = 0) →
    let A : ℕ → ℕ → K := fun a b => if a = b then 0 else kk a b / (z a - z b)
    let all : List ℕ := (List.range n).map (· + 1)
    (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, A a b * z b = 0) ∧
    (-1 : K) ^ (i + j) / (z i - z j) * PfaffianPhase.pf A (all.filter fun a => a ≠ i ∧ a ≠ j) =
      (-1 : K) ^ (p + q) / (z p - z q) * PfaffianPhase.pf A (all.filter fun a => a ≠ p ∧ a ≠ q)

/-- The reduced tree of the word `1, …, n` does not depend on the trace pair, as an identity of
rational functions of the Mandelstam invariants subject to masslessness and conservation.
This is the hypothesis of the assembly theorem. -/
def TracePairIndependent : Prop :=
  ∀ (n i j i' j' : ℕ), 4 ≤ n → n % 2 = 0 →
    1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j →
    1 ≤ i' → i' ≤ n → 1 ≤ j' → j' ≤ n → i' ≠ j' →
    rawYM n i j (List.range' 1 n) = rawYM n i' j' (List.range' 1 n)

/-- The hypothesis holds.  This contract alone may be proved from (a), `regularContract`. -/
def TracePairWitnessContract : Prop := TracePairIndependent

end TracePair

/-! ## Part II.  The remaining steps of Appendix A.1 (lines 1992–2000) and the assembly -/

namespace Contact

/-- The channel invariant of a block in the generic kinematics. -/
def chan (n : ℕ) (X : List ℕ) : Func n :=
  CayleyTrees.prop (Matrix.toBilin' (gram n)) (X.map (q n))

/-- The blocks of the word `1, …, n` that carry a propagator: `[a+1, …, a+l]` with `2 ≤ l ≤ n-2`
and `a + l ≤ n - 1`, i.e. the consecutive blocks that do not contain the last label. -/
def blocks (n : ℕ) : List (List ℕ) :=
  (List.range (n - 1)).flatMap fun a =>
    ((List.range (n - 1)).filter fun l => 2 ≤ l ∧ l + 2 ≤ n ∧ a + l ≤ n - 1).map fun l =>
      List.range' (a + 1) l

/-- `Y_n - f_n A_n` for the word `1, …, n` and the trace pair `i, j`, in the generic kinematics. -/
def diff (n i j : ℕ) : Func n :=
  rawYM n i j (List.range' 1 n) - (-1 : Func n) ^ (n / 2) * genericPions n (List.range' 1 n)

/-- Regular evaluation.  At a massless conserved configuration on which every channel of the word
is nonzero, both generic trees are regular and take the values of the trees of the
configuration. -/
def SpecializationContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (n i j : ℕ) (W : List ℕ),
    W.Perm (List.range' 1 n) → 4 ≤ n → G.IsSymm →
    (∀ r, 1 ≤ r → r ≤ n → TensorGenerators275.dot G (k r) (k r) = 0) →
    TensorGenerators275.mom k (List.range' 1 n) = 0 →
    (∀ X : List ℕ, X <:+: W.dropLast → 2 ≤ X.length → X.length + 2 ≤ n →
      TensorGenerators275.dot G (TensorGenerators275.mom k X) (TensorGenerators275.mom k X) ≠ 0) →
    RegularAt (Residues.pointEval n G k) (rawYM n i j W) (projectedTree G k i j W) ∧
    RegularAt (Residues.pointEval n G k) (genericPions n W)
      (CayleyTrees.amplitude (Matrix.toBilin' G) (W.map k))

/-- Line 1992.  Both trees have at most simple poles, on the planar channels only: the product of
all channel invariants clears their denominators. -/
def SimplePolesContract : Prop :=
  ∀ (n i j : ℕ), 4 ≤ n →
    ∃ NY NC : Base n,
      ((blocks n).map (chan n)).prod * rawYM n i j (List.range' 1 n) =
        algebraMap (Base n) (Func n) NY ∧
      ((blocks n).map (chan n)).prod * genericPions n (List.range' 1 n) =
        algebraMap (Base n) (Func n) NC

/-- Line 1993, first half.  If the residue of `Y_n - f_n A_n` vanishes at every rational point of
the divisor of the block `[a+1, …, a+l]`, the difference has no pole on that divisor: its product
with the other channel invariants is a polynomial. -/
def ResidueDivisibilityContract : Prop :=
  ∀ (n i j a l : ℕ), 4 ≤ n → 2 ≤ l → l + 2 ≤ n → a + l ≤ n - 1 →
    (∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : Matrix σ σ ℚ) (k : ℕ → σ → ℚ),
      Residues.CutPoint n G k (List.range' 1 a) (List.range' (a + 1) l)
        (List.range' (a + l + 1) (n - a - l)) →
      RegularAt (Residues.pointEval n G k) (chan n (List.range' (a + 1) l) * diff n i j) 0) →
    ∃ A : Base n,
      (((blocks n).erase (List.range' (a + 1) l)).map (chan n)).prod * diff n i j =
        algebraMap (Base n) (Func n) A

/-- Power counting.  Both trees are homogeneous of degree one in the metric.  No hypothesis on the
momenta. -/
def ScalingContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (c : K) (i j : ℕ) (W : List ℕ),
    c ≠ 0 → W.Nodup → i ∈ W → j ∈ W → i ≠ j →
    projectedTree (c • G) k i j W = c * projectedTree G k i j W ∧
    CayleyTrees.amplitude (Matrix.toBilin' (c • G)) (W.map k) =
      c * CayleyTrees.amplitude (Matrix.toBilin' G) (W.map k)

/-- Line 1993, second half.  If the difference is a polynomial, it is a linear form in the
Mandelstam invariants. -/
def LinearFormContract : Prop :=
  ∀ (n i j : ℕ) (A : Base n), 4 ≤ n → 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j →
    diff n i j = algebraMap (Base n) (Func n) A → MvPolynomial.IsHomogeneous A 1

/-- A soft path at the leg `ℓ` of the word `pre ++ ℓ :: post`.  `R` is the ring of the path
parameter with the point `ev` (for a polynomial path `R = K[ε]`, `ev` the value at `ε = 0`), and
the configuration `(G, k)` has entries in its fraction field.
* `k ℓ = ε • kh`, with `ev ε = 0`;
* all legs are null and the total momentum vanishes, for every value of the parameter;
* the invariants `2 k_a·k_b` of the hard legs and `2 kh·k_a` are regular at the point, with the
  values `s0 a b` and `t0 a`;
* at the point every channel of the cyclic hard word is nonzero, and `kh` is not orthogonal to the
  two neighbours of `ℓ`. -/
def SoftPath {R : Type*} [CommRing R] [IsDomain R] {K σ : Type*} [Field K] [Fintype σ]
    (ev : R →+* K) (ε : R) (n : ℕ) (G : Matrix σ σ (FractionRing R))
    (k : ℕ → σ → FractionRing R) (kh : σ → FractionRing R)
    (pre : List ℕ) (ℓ : ℕ) (post : List ℕ) (s0 : ℕ → ℕ → K) (t0 : ℕ → K) : Prop :=
  (pre ++ ℓ :: post).Perm (List.range' 1 n) ∧ ev ε = 0 ∧ G.IsSymm ∧
  (∀ r, 1 ≤ r → r ≤ n → TensorGenerators275.dot G (k r) (k r) = 0) ∧
  TensorGenerators275.mom k (List.range' 1 n) = 0 ∧
  k ℓ = algebraMap R (FractionRing R) ε • kh ∧
  (∀ a ∈ pre ++ post, ∀ b ∈ pre ++ post,
    RegularAt ev (2 * TensorGenerators275.dot G (k a) (k b)) (s0 a b)) ∧
  (∀ a ∈ pre ++ post, RegularAt ev (2 * TensorGenerators275.dot G kh (k a)) (t0 a)) ∧
  (∀ (r : ℕ) (X : List ℕ), X <:+: (post ++ pre).rotate r → 2 ≤ X.length → X.length + 3 ≤ n →
    (X.map fun a => (X.map fun b => s0 a b).sum).sum ≠ 0) ∧
  (∀ a : ℕ, ((post ++ pre).head? = some a ∨ (post ++ pre).getLast? = some a) → t0 a ≠ 0)

/-- Lines 1995–1997.  When a copy leg becomes soft along a generic soft path, the projected
Yang–Mills tree is regular at the soft point and its value there is zero. -/
def CopySoftContract : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (K : Type v) [Field K]
    (σ : Type w) [Fintype σ] [DecidableEq σ] (ev : R →+* K) (ε : R)
    (G : Matrix σ σ (FractionRing R)) (k : ℕ → σ → FractionRing R) (kh : σ → FractionRing R)
    (n i j ℓ : ℕ) (pre post : List ℕ) (s0 : ℕ → ℕ → K) (t0 : ℕ → K),
    4 ≤ n → SoftPath ev ε n G k kh pre ℓ post s0 t0 →
    i ∈ pre ++ post → j ∈ pre ++ post → i ≠ j →
    RegularAt ev (projectedTree G k i j (pre ++ ℓ :: post)) 0

/-- Every rational point of the soft face of `ℓ` on which the channels of the hard word are nonzero
is the end point of a soft path with polynomial invariants, for the word `1, …, n`. -/
def SoftPathExistsContract : Prop :=
  ∀ (n ℓ : ℕ) (s : ℕ → ℕ → ℚ), 4 ≤ n → 1 ≤ ℓ → ℓ ≤ n →
    (∀ a b, s a b = s b a) → (∀ a, s a a = 0) →
    (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) → (∀ a, s ℓ a = 0) →
    (∀ (r : ℕ) (X : List ℕ),
      X <:+: (List.range' (ℓ + 1) (n - ℓ) ++ List.range' 1 (ℓ - 1)).rotate r →
      2 ≤ X.length → X.length + 3 ≤ n → (X.map fun a => (X.map fun b => s a b).sum).sum ≠ 0) →
    ∃ (G : Matrix (Axis n) (Axis n) (FractionRing (Polynomial ℚ)))
      (k : ℕ → Axis n → FractionRing (Polynomial ℚ)) (kh : Axis n → FractionRing (Polynomial ℚ))
      (t0 : ℕ → ℚ),
      SoftPath (Polynomial.evalRingHom (0 : ℚ)) Polynomial.X n G k kh
        (List.range' 1 (ℓ - 1)) ℓ (List.range' (ℓ + 1) (n - ℓ)) s t0

/-- Line 1998.  For `n ≥ 6` and a copy leg `ℓ`, a polynomial equal to `Y_n - f_n A_n` vanishes on
the whole soft face of `ℓ`: on every massless conserved table whose row `ℓ` is zero. -/
def SoftFaceContract : Prop :=
  ∀ (n i j ℓ : ℕ) (A : Base n), 6 ≤ n → n % 2 = 0 →
    1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → 1 ≤ ℓ → ℓ ≤ n → ℓ ≠ i → ℓ ≠ j →
    diff n i j = algebraMap (Base n) (Func n) A →
    ∀ s : ℕ → ℕ → ℚ, (∀ a b, s a b = s b a) → (∀ a, s a a = 0) →
      (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) → (∀ a, s ℓ a = 0) →
      MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1)) A = 0

/-- The assembly of Appendix A.1: if the reduced tree does not depend on the trace pair, then (a)
holds. -/
def AssemblyContract : Prop := TracePair.TracePairIndependent → RegularContract.{u, v}

end Contact

/-! ## Part III.  From generic four-dimensional kinematics to `R_N`
(Section 3.5, lines 1391 and 1393, with lines 1236–1239) -/

namespace FourDim

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- The split form of `NullShiftDomain` on four-vectors over the algebraic closure of `ℚ`. -/
def splitForm : LinearMap.BilinForm EndgameFrame262.Kbar (Fin 4 → EndgameFrame262.Kbar) :=
  Matrix.toBilin' (NullShiftDomain.gram (K := EndgameFrame262.Kbar))

/-- The generic polynomial of `h` retained legs and the eliminated leg `none`: the product of the
determinants of all quadruples of momenta and of all products `p_o·p_o'`, `o ≠ o'`. -/
def genericPoly (h : ℕ) : FourDChart268Chart.Comp h :=
  (∏ f : Fin 4 ↪ Option (Fin h),
      (Matrix.of fun (a b : Fin 4) => FourDChart268Chart.mom h (f a) b :
        Matrix (Fin 4) (Fin 4) (FourDChart268Chart.Comp h)).det) *
  (∏ o : Option (Fin h), ∏ o' : Option (Fin h),
      if o = o' then (1 : FourDChart268Chart.Comp h)
      else Matrix.toBilin' (FourDChart268Chart.gramC h)
        (FourDChart268Chart.mom h o) (FourDChart268Chart.mom h o'))

/-- The generic polynomial is nonzero at a component point exactly when its legs are generic in
the sense of Appendix B. -/
def GenericLocusContract : Prop :=
  ∀ (h : ℕ) (x : Fin h × Fin 4 → EndgameFrame262.Kbar),
    MvPolynomial.aeval x (genericPoly h) ≠ 0 ↔ SoftShift.Generic splitForm (EndgameFrame262.chartLeg x)

/-- The generic polynomial is not in the shell ideal: generic configurations exist on the shell. -/
def GenericNotInShellContract : Prop :=
  ∀ h : ℕ, 5 ≤ h → genericPoly h ∉ FourDChart268Chart.shell h

/-- Lines 1236–1239 and 1393.  A Mandelstam polynomial of degree at most four that vanishes on
every massless, conserved, generic four-dimensional configuration is zero in `R_N`, `N = h + 1`. -/
def FourDimLiftContract : Prop :=
  ∀ (h : ℕ) (pc : EndgameFrame262.MQ h), 5 ≤ h → pc.totalDegree ≤ 4 →
    (∀ p : Option (Fin h) → Fin 4 → EndgameFrame262.Kbar,
      (∀ o, splitForm (p o) (p o) = 0) → ∑ o, p o = 0 → SoftShift.Generic splitForm p →
      MvPolynomial.aeval (EndgameFrame262.physTable splitForm p) pc = 0) →
    Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0

/-- The conclusion of `SoftShift.CommonShiftContract` for the legs `Option (Fin h)`, with the
singlet at `none`: a conserved shift with nonzero, pairwise different coefficients that avoids
every other channel at every soft point. -/
def AvoidingShift {h : ℕ} (p : Option (Fin h) → Fin 4 → EndgameFrame262.Kbar)
    (a : Option (Fin h) → EndgameFrame262.Kbar) : Prop :=
  ∑ o, a o • p o = 0 ∧ (∀ o, a o ≠ 0) ∧ Function.Injective a ∧
  (∀ (ℓ : Option (Fin h)) (C : Finset (Option (Fin h))), ℓ ∉ C → 2 ≤ C.card →
    C.card + 3 ≤ Fintype.card (Option (Fin h)) →
    splitForm (∑ x ∈ C, SoftShift.sh p a (a ℓ)⁻¹ x) (∑ x ∈ C, SoftShift.sh p a (a ℓ)⁻¹ x) ≠ 0) ∧
  (∀ (ℓ : Option (Fin h)) (I : Finset (Option (Fin h))), ℓ ≠ none → ℓ ∉ I → none ∉ I →
    1 ≤ I.card → I.card + 3 ≤ Fintype.card (Option (Fin h)) →
    splitForm
      ((∑ x ∈ I, SoftShift.sh p a (a ℓ)⁻¹ x) +
        (2 : EndgameFrame262.Kbar)⁻¹ • SoftShift.sh p a (a ℓ)⁻¹ none)
      ((∑ x ∈ I, SoftShift.sh p a (a ℓ)⁻¹ x) +
        (2 : EndgameFrame262.Kbar)⁻¹ • SoftShift.sh p a (a ℓ)⁻¹ none) ≠ 0)

/-- Eq. (3.60) with lines 1391 and 1393.  `N = h + 1 ≥ 7` legs, the singlet at `none`.  If, on every
generic configuration and for every avoiding shift, the shifted polynomial has one zero at the soft
point of each pion and three at the soft point of the singlet, the polynomial is zero in `R_N`. -/
def ShiftRouteContract : Prop :=
  ∀ (h : ℕ) (pc : EndgameFrame262.MQ h), 6 ≤ h → pc.totalDegree ≤ 4 →
    (∀ (p : Option (Fin h) → Fin 4 → EndgameFrame262.Kbar)
        (a : Option (Fin h) → EndgameFrame262.Kbar),
      (∀ o, splitForm (p o) (p o) = 0) → ∑ o, p o = 0 → SoftShift.Generic splitForm p →
      AvoidingShift p a →
      ∀ o : Option (Fin h),
        (1 - Polynomial.C (a o) * Polynomial.X) ^ (if o = none then 3 else 1) ∣
          MvPolynomial.aeval
            (EndgameFrame262.shiftTable (NullShiftDomain.gram (K := EndgameFrame262.Kbar)) p a) pc) →
    Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) pc = 0

end FourDim

end
end PionProjection
