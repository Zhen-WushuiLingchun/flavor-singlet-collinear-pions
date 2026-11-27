import YMEYM.DRFrame
import YMEYM.TensorGenerators275
import YMEYM.CayleyTrees
import YMEYM.PionProjection
import YMEYM.ConservedShift
import YMEYM.NullShiftDomain
import YMEYM.PlanarTreeWeights20261015
import Mathlib

/- Frozen statement text, batch 3: the six groups of derivation steps that the completeness
   check of 2026-11-26 listed as uncovered (20 rows of the paper/Lean/CAS table).
   Read together with FROZEN-BATCH3.md.

   21 propositions are frozen, in six sub-namespaces of `PionProjection`:

     OddZero      ProjectedOddContract, CayleyOddContract
     CutPhase     CutPhaseContract
     HalfParent   HalfDivisorContract
     PlanarTrees  SameChannelContract, TreeExpansionContract, CrossingContract
     Residues     AnchorCurrentContract, FourPointContract, YMResidueContract, NLSMResidueContract,
                  DistinctChannelsContract, ResidueCancelContract
     SoftShift    ShiftContract, DegreeCountContract, FiveRelationContract, RankAfterDeletionContract,
                  ChannelTestContract, HalfParentTestContract, CommonShiftContract, GenericExistsContract

   Each `…Contract : Prop` is to be proved by a theorem whose type is exactly the proposition, with
   no added binder.  The definitions below, and the library definitions they call
   (`PionProjection.projectedTree`, `rawYM`, `genericPions`, `gram`, `q`, `Base`, `Func`, `RegularAt`;
   `TensorGenerators275.dot`, `mom`, `numer`, `current`; `DRFrame.drMetric`, `phys`, `copy`, `anchor`;
   `CayleyTrees.vertex`, `prop`, `curr`, `amplitude`; `PlanarTreeCore20261015.PlanarTree`,
   `PlanarForest`, `leafWord`, `forestWord`, `Admissible`; `PlanarTreeWeights20261015.treeSum`, `rootSum`
   with the enumeration `PlanarTreeEnumeration20261015.completeTrees` they sum over;
   `ConservedShift.ComplementsSpan`; `NullShiftDomain.B`, `gram`), are the statement definitions of
   this baseline.  The library is at commit 68f19f17b78c9be54bbefa1ea1c5993209e79f1d.

   Two things may be adapted to the layout of the main library without another review:
   the import lines, and the name of the enclosing namespace.  Any other change returns for review.

   Division.  `(2 : K)⁻¹` and `/ 2` occur only under `[CharZero K]`.  `(a ℓ)⁻¹` occurs only under the
   hypothesis `a ℓ ≠ 0`, or inside a conclusion that also asserts `a ℓ ≠ 0`.  In `TreeExpansionContract`
   the inverse `(prop …)⁻¹` is the field operation of the library's own `currFuel`; the contract is an
   identity between two such expressions and makes no claim about a domain.  Every statement about
   a value on a divisor uses `RegularAt` with explicit nonvanishing hypotheses.

   No Lean process was invoked for this file. -/
set_option autoImplicit false
universe u v w

namespace PionProjection
noncomputable section
open YMEYM
open scoped BigOperators

/-! ## Group 1.  Odd multiplicity (Section 3.1, lines 665–666; Appendix A.1, line 1981) -/

namespace OddZero

/-- The projected tree of a word of odd length vanishes.  No hypothesis on the metric, the momenta,
the labels or the pair `i, j`. -/
def ProjectedOddContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ),
    W.length % 2 = 1 → projectedTree G k i j W = 0

/-- The Cayley tree with an odd number of legs vanishes. -/
def CayleyOddContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (ks : List V),
    ks.length % 2 = 1 → CayleyTrees.amplitude B ks = 0

end OddZero

/-! ## Group 2.  The phase on a cut, Eq. (3.32) -/

namespace CutPhase

/-- `f_n = - f_{n_L} f_{n_R}` with `f_m = (-1)^(m/2)` and `n = n_L + n_R - 2`. -/
def CutPhaseContract : Prop :=
  ∀ (K : Type u) [Field K] (nL nR : ℕ), nL % 2 = 0 → nR % 2 = 0 → 2 ≤ nL + nR →
    (-1 : K) ^ ((nL + nR - 2) / 2) = -((-1 : K) ^ (nL / 2) * (-1 : K) ^ (nR / 2))

end CutPhase

/-! ## Group 3.  The half-parent divisor, Eq. (3.41) -/

namespace HalfParent

/-- With `P` null and `K_I + K_J + P = 0`:
`D_I = (K_I + P/2)^2 = (K_I^2 + K_J^2)/2 = K_I^2 + Q_I`, `D_J = D_I`, `Q_I = -Q_J`,
where `Q_I = K_I·P`. -/
def HalfDivisorContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (KI KJ P : V),
    (∀ x y, B x y = B y x) → B P P = 0 → KI + KJ + P = 0 →
    B (KI + (2 : K)⁻¹ • P) (KI + (2 : K)⁻¹ • P) = (B KI KI + B KJ KJ) / 2 ∧
    B (KI + (2 : K)⁻¹ • P) (KI + (2 : K)⁻¹ • P) = B KI KI + B KI P ∧
    B (KJ + (2 : K)⁻¹ • P) (KJ + (2 : K)⁻¹ • P) = B (KI + (2 : K)⁻¹ • P) (KI + (2 : K)⁻¹ • P) ∧
    B KI P = -(B KJ P)

end HalfParent

/-! ## Group 4.  Crossing sets on a planar tree (Section 3.4, lines 1194–1197) -/

namespace PlanarTrees

/-- At equal splitting the cuts through `I ∪ {a}`, `I ∪ {b}` and their complements `J ∪ {b}`,
`J ∪ {a}` have one channel invariant. -/
def SameChannelContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (KI KJ ka kb : V),
    ka = kb → KI + KJ + ka + kb = 0 →
    B (KI + ka) (KI + ka) = B (KI + kb) (KI + kb) ∧
    B (KJ + kb) (KJ + kb) = B (KI + ka) (KI + ka) ∧
    B (KJ + ka) (KJ + ka) = B (KI + kb) (KI + kb)

/-- The Cayley current of a word is the sum of the weights of the library's planar trees on that
word (`PlanarTreeEnumeration20261015.completeTrees`): a vertex factor for every node and `-1/s_X`
for the leaf word `X` of every node.  The amplitude is the same sum without the root propagator. -/
def TreeExpansionContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (w : List ℕ),
    CayleyTrees.curr B (w.map k) =
      PlanarTreeWeights20261015.treeSum
        (fun p : List (List ℕ) => CayleyTrees.vertex B (p.map (List.map k)))
        (fun X : List ℕ => -(CayleyTrees.prop B (X.map k))⁻¹) w ∧
    CayleyTrees.amplitude B (w.map k) =
      PlanarTreeWeights20261015.rootSum
        (fun p : List (List ℕ) => CayleyTrees.vertex B (p.map (List.map k)))
        (fun X : List ℕ => -(CayleyTrees.prop B (X.map k))⁻¹) w.dropLast

mutual
/-- The blocks of a planar tree: the leaf word of every internal node.  Each block is the set of
legs on one side of an internal edge, or of the root edge. -/
def blocks : PlanarTreeCore20261015.PlanarTree ℕ → List (List ℕ)
  | .leaf _ => []
  | .node f => PlanarTreeCore20261015.forestWord f :: forestBlocks f
def forestBlocks : PlanarTreeCore20261015.PlanarForest ℕ → List (List ℕ)
  | .nil => []
  | .cons t f => blocks t ++ forestBlocks f
end

/-- A set of external labels is a cut of a tree if it, or its complement, is one of the blocks. -/
def IsCut (W : List ℕ) (F : List (List ℕ)) (S : Finset ℕ) : Prop :=
  S ∈ F.map List.toFinset ∨ (W.toFinset \ S) ∈ F.map List.toFinset

/-- For every planar tree on the word `W.dropLast` (the last letter of `W` is the root leg): the
blocks are consecutive and pairwise nested or disjoint.  Hence two sets that overlap without
nesting, and do not together exhaust the labels, are never both cuts of one planar tree; in
particular `I ∪ {a}` and `I ∪ {b}`.  On the admissible trees, the ones that occur in the Cayley
expansion, the blocks are pairwise different. -/
def CrossingContract : Prop :=
  ∀ (W : List ℕ) (t : PlanarTreeCore20261015.PlanarTree ℕ),
    W.Nodup → PlanarTreeCore20261015.leafWord t = W.dropLast →
    (∀ X ∈ blocks t, X <:+: W.dropLast) ∧
    (∀ X ∈ blocks t, ∀ Y ∈ blocks t, X <:+: Y ∨ Y <:+: X ∨ List.Disjoint X Y) ∧
    (PlanarTreeCore20261015.Admissible t →
      (blocks t).Nodup ∧ ∀ X ∈ blocks t, 3 ≤ X.length ∧ X.length % 2 = 1) ∧
    (∀ S T : Finset ℕ, S ⊆ W.toFinset → T ⊆ W.toFinset →
      (S ∩ T).Nonempty → (S \ T).Nonempty → (T \ S).Nonempty → S ∪ T ≠ W.toFinset →
      ¬ (IsCut W (blocks t) S ∧ IsCut W (blocks t) T)) ∧
    (∀ (I : Finset ℕ) (a b : ℕ), I ⊆ W.toFinset → I.Nonempty → a ∈ W → b ∈ W → a ≠ b →
      a ∉ I → b ∉ I → insert a (insert b I) ≠ W.toFinset →
      ¬ (IsCut W (blocks t) (insert a I) ∧ IsCut W (blocks t) (insert b I)))

end PlanarTrees

/-! ## Group 5.  The two residue formulas, Eq. (A.7), and their use (Appendix A.1) -/

namespace Residues

/-- Evaluation of the table kinematics at a configuration `(G, k)`: `s_{ab} ↦ 2 k_a·k_b`. -/
def pointEval {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (n : ℕ) (G : Matrix σ σ K) (k : ℕ → σ → K) : Base n →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun e =>
    2 * TensorGenerators275.dot G (k (e.val.1.val+1)) (k (e.val.2.val+1)))

/-- `(G, k)` is a massless conserved configuration of `n` legs on the divisor of the block `I` of
the word `pre ++ I ++ post`, and on no other channel of that word. -/
def CutPoint {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (n : ℕ) (G : Matrix σ σ K) (k : ℕ → σ → K) (pre I post : List ℕ) : Prop :=
  (pre ++ I ++ post).Perm (List.range' 1 n) ∧ post ≠ [] ∧ 2 ≤ I.length ∧ I.length + 2 ≤ n ∧
  G.IsSymm ∧
  (∀ r, 1 ≤ r → r ≤ n → TensorGenerators275.dot G (k r) (k r) = 0) ∧
  TensorGenerators275.mom k (List.range' 1 n) = 0 ∧
  TensorGenerators275.dot G (TensorGenerators275.mom k I) (TensorGenerators275.mom k I) = 0 ∧
  (∀ X : List ℕ, X <:+: (pre ++ I ++ post).dropLast → 2 ≤ X.length → X.length + 2 ≤ n → X ≠ I →
    TensorGenerators275.dot G (TensorGenerators275.mom k X) (TensorGenerators275.mom k X) ≠ 0)

/-- Reflection of the anchor direction: a block that contains exactly one of the two anchor legs
has its numerator and its current along the anchor direction. -/
def AnchorCurrentContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (I : List ℕ),
    I.Nodup → i ∈ I → j ∉ I →
    let M := DRFrame.drMetric G
    let p : ℕ → DRFrame.DRIndex σ → K := fun r => DRFrame.phys (k r)
    let e : ℕ → DRFrame.DRIndex σ → K :=
      fun r => if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)
    let v : DRFrame.DRIndex σ → K := DRFrame.anchor
    TensorGenerators275.numer M p e I =
      TensorGenerators275.dot M (TensorGenerators275.numer M p e I) v • v ∧
    TensorGenerators275.current M p e I =
      TensorGenerators275.dot M (TensorGenerators275.current M p e I) v • v

/-- The four-point base case with anchors on the first and third letters: both cubic exchanges
vanish and the quartic vertex gives `-2 k_b·k_d`.  No hypothesis. -/
def FourPointContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (a b c d : ℕ),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    projectedTree G k a c [a, b, c, d] = -(2 * TensorGenerators275.dot G (k b) (k d))

/-- First formula of (A.7).  With one anchor leg on each side of the cut, `s_I` times the projected
tree is regular at the point and its value is the product of the two lower projected trees, the
internal leg `0` carrying the anchor polarisation and the momenta `∓K_I`. -/
def YMResidueContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (n i j : ℕ) (pre I post : List ℕ),
    CutPoint n G k pre I post → i ∈ I → j ∈ pre ++ post →
    RegularAt (pointEval n G k)
      (CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) * rawYM n i j (pre ++ I ++ post))
      (projectedTree G (Function.update k 0 (-(TensorGenerators275.mom k I))) i 0 (I ++ [0]) *
       projectedTree G (Function.update k 0 (TensorGenerators275.mom k I)) 0 j (pre ++ [0] ++ post))

/-- Second formula of (A.7): the same for the Cayley tree, with the opposite sign. -/
def NLSMResidueContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (n : ℕ) (pre I post : List ℕ),
    CutPoint n G k pre I post →
    RegularAt (pointEval n G k)
      (CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) * genericPions n (pre ++ I ++ post))
      (-(CayleyTrees.amplitude (Matrix.toBilin' G) (I.map k ++ [-(I.map k).sum]) *
         CayleyTrees.amplitude (Matrix.toBilin' G) (pre.map k ++ [(I.map k).sum] ++ post.map k)))

/-- Before Gram relations are imposed, two different channels have relatively prime channel
polynomials; a channel and its complement count as one. -/
def DistinctChannelsContract : Prop :=
  ∀ (n : ℕ) (I I' : List ℕ), 4 ≤ n →
    I.Nodup → (∀ r ∈ I, 1 ≤ r ∧ r ≤ n) → 2 ≤ I.length → I.length + 2 ≤ n →
    I'.Nodup → (∀ r ∈ I', 1 ≤ r ∧ r ≤ n) → 2 ≤ I'.length → I'.length + 2 ≤ n →
    I.toFinset ≠ I'.toFinset → I.toFinset ≠ Finset.Icc 1 n \ I'.toFinset →
    ∃ c c' : Base n,
      algebraMap (Base n) (Func n) c = CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) ∧
      algebraMap (Base n) (Func n) c' = CayleyTrees.prop (Matrix.toBilin' (gram n)) (I'.map (q n)) ∧
      IsRelPrime c c'

/-- The inductive step: if the two lower trees satisfy the lower-point identities, the residue of
`Y_n - f_n A_n` on the cut vanishes. -/
def ResidueCancelContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (n i j : ℕ) (pre I post : List ℕ),
    CutPoint n G k pre I post → i ∈ I → j ∈ pre ++ post → n % 2 = 0 →
    (I.length % 2 = 1 →
      projectedTree G (Function.update k 0 (-(TensorGenerators275.mom k I))) i 0 (I ++ [0]) =
        (-1 : K) ^ ((I.length + 1) / 2) *
          CayleyTrees.amplitude (Matrix.toBilin' G) (I.map k ++ [-(I.map k).sum])) →
    (I.length % 2 = 1 →
      projectedTree G (Function.update k 0 (TensorGenerators275.mom k I)) 0 j (pre ++ [0] ++ post) =
        (-1 : K) ^ ((n + 1 - I.length) / 2) *
          CayleyTrees.amplitude (Matrix.toBilin' G) (pre.map k ++ [(I.map k).sum] ++ post.map k)) →
    RegularAt (pointEval n G k)
      (CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) *
        (rawYM n i j (pre ++ I ++ post) - (-1 : Func n) ^ (n / 2) * genericPions n (pre ++ I ++ post)))
      0

end Residues

/-! ## Group 6.  The soft shift on generic four-dimensional momenta (Section 3.5, Appendix B) -/

namespace SoftShift

/-- The shifted momentum `p_x(z) = (1 - a_x z) p_x`. -/
def sh {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (p : ι → V) (a : ι → K) (z : K) (x : ι) : V := (1 - a x * z) • p x

/-- What Appendix B uses of "generic momenta": any four are linearly independent, and no two are
orthogonal. -/
def Generic {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (g : LinearMap.BilinForm K V) (p : ι → V) : Prop :=
  (∀ s : Finset ι, s.card = 4 → LinearIndependent K (fun t : {x : ι // x ∈ s} => p t.1)) ∧
  (∀ x y : ι, x ≠ y → g (p x) (p y) ≠ 0)

/-- The shift preserves the mass shells and the total momentum; pair invariants and the singleton
half-parent divisor factorise; at `z = 1/a_ℓ` leg `ℓ` is soft, the surviving momenta are
`(a_ℓ - a_x) p_x` up to the common scale `1/a_ℓ` and are conserved; an invariant containing the soft
leg has the first-order coefficient `(1 - a_x/a_ℓ) s_{xℓ}` in `1 - a_ℓ z`. -/
def ShiftContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] (g : LinearMap.BilinForm K V) (p : ι → V) (a : ι → K),
    (∀ s t, g s t = g t s) → (∀ x, g (p x) (p x) = 0) → ∑ x, p x = 0 → ∑ x, a x • p x = 0 →
    (∀ z x, g (sh p a z x) (sh p a z x) = 0) ∧
    (∀ z, ∑ x, sh p a z x = 0) ∧
    (∀ z x y, g (sh p a z x) (sh p a z y) = (1 - a x * z) * (1 - a y * z) * g (p x) (p y)) ∧
    (∀ z x y, g (sh p a z x + (2 : K)⁻¹ • sh p a z y) (sh p a z x + (2 : K)⁻¹ • sh p a z y) =
      (1 - a x * z) * (1 - a y * z) * g (p x) (p y)) ∧
    (∀ ℓ, a ℓ ≠ 0 →
      sh p a (a ℓ)⁻¹ ℓ = 0 ∧
      (∀ x, sh p a (a ℓ)⁻¹ x = (a ℓ)⁻¹ • ((a ℓ - a x) • p x)) ∧
      ∑ x, (a ℓ - a x) • p x = 0 ∧
      (∀ z x, g (sh p a z x) (sh p a z ℓ) =
        (1 - a ℓ * z) * ((1 - a x * (a ℓ)⁻¹) + a x * (a ℓ)⁻¹ * (1 - a ℓ * z)) * g (p x) (p ℓ)))

/-- Eq. (3.60).  Distinct roots make the factors coprime; a polynomial of degree below the total
multiplicity vanishes.  The second clause is the paper's count: one zero for each of the `N - 1`
pions and three for the singlet, `N + 2 ≥ 9 > 8`. -/
def DegreeCountContract : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ (ι : Type w) [Fintype ι] (r : ι → K) (m : ι → ℕ) (Δ : Polynomial K),
      Function.Injective r → (∀ x, (Polynomial.X - Polynomial.C (r x)) ^ m x ∣ Δ) →
      Δ.natDegree < ∑ x, m x → Δ = 0) ∧
    (∀ (N : ℕ) (a : Fin N → K) (φ : Fin N) (Δ : Polynomial K), 7 ≤ N →
      (∀ x, a x ≠ 0) → Function.Injective a →
      (∀ x, (1 - Polynomial.C (a x) * Polynomial.X) ^ (if x = φ then 3 else 1) ∣ Δ) →
      Δ.natDegree ≤ 8 → Δ = 0)

/-- Five vectors of a four-dimensional space, any four independent, have one linear relation up
to scale, and every coefficient of it is nonzero. -/
def FiveRelationContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] (x : Fin 5 → V),
    Module.finrank K V = 4 →
    (∀ t : Fin 5, LinearIndependent K (fun s : {s : Fin 5 // s ≠ t} => x s.1)) →
    ∃ c : Fin 5 → K, (∀ t, c t ≠ 0) ∧ ∑ t, c t • x t = 0 ∧
      ∀ c' : Fin 5 → K, ∑ t, c' t • x t = 0 → ∃ μ : K, c' = μ • c

/-- Rank four after deleting any two columns: the hypothesis of
`ConservedShift.exists_conserved_shift`. -/
def RankAfterDeletionContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] [DecidableEq ι] (p : ι → V),
    Module.finrank K V = 4 → 6 ≤ Fintype.card ι →
    (∀ s : Finset ι, s.card = 4 → LinearIndependent K (fun t : {x : ι // x ∈ s} => p t.1)) →
    ConservedShift.ComplementsSpan K p

/-- Eq. (B.1).  Two legs `i, j` of the channel and three legs outside it, none of them the soft
leg `ℓ`: the relation of the five momenta, extended by zero, is a conserved coefficient vector
`b` with `b ℓ = 0` on which the channel invariant is `2 b_i b_j p_i·p_j ≠ 0`. -/
def ChannelTestContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] [DecidableEq ι] (g : LinearMap.BilinForm K V) (p : ι → V)
    (ℓ : ι) (C : Finset ι) (i j k l m : ι),
    Module.finrank K V = 4 → (∀ s t, g s t = g t s) → (∀ x, g (p x) (p x) = 0) → Generic g p →
    ℓ ∉ C → i ∈ C → j ∈ C → i ≠ j → k ∉ C → l ∉ C → m ∉ C → k ≠ l → k ≠ m → l ≠ m →
    k ≠ ℓ → l ≠ ℓ → m ≠ ℓ →
    ∃ b : ι → K, b ℓ = 0 ∧ (∀ x, x ∉ ({i, j, k, l, m} : Finset ι) → b x = 0) ∧
      ∑ x, b x • p x = 0 ∧ b i ≠ 0 ∧ b j ≠ 0 ∧
      g (∑ x ∈ C, b x • p x) (∑ x ∈ C, b x • p x) = 2 * b i * b j * g (p i) (p j) ∧
      g (∑ x ∈ C, b x • p x) (∑ x ∈ C, b x • p x) ≠ 0

/-- The same test for a channel that carries half the singlet momentum: one hard leg `i` of the
block, the singlet `φ`, and three hard legs outside the block; the value is `b_i b_φ k_i·P ≠ 0`. -/
def HalfParentTestContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] [DecidableEq ι] (g : LinearMap.BilinForm K V) (p : ι → V)
    (ℓ φ : ι) (I : Finset ι) (i k l m : ι),
    Module.finrank K V = 4 → (∀ s t, g s t = g t s) → (∀ x, g (p x) (p x) = 0) → Generic g p →
    ℓ ≠ φ → ℓ ∉ I → φ ∉ I → i ∈ I → k ∉ I → l ∉ I → m ∉ I → k ≠ l → k ≠ m → l ≠ m →
    k ≠ ℓ → l ≠ ℓ → m ≠ ℓ → k ≠ φ → l ≠ φ → m ≠ φ →
    ∃ b : ι → K, b ℓ = 0 ∧ (∀ x, x ∉ ({i, φ, k, l, m} : Finset ι) → b x = 0) ∧
      ∑ x, b x • p x = 0 ∧ b i ≠ 0 ∧ b φ ≠ 0 ∧
      g ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) =
        b i * b φ * g (p i) (p φ) ∧
      g ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) ≠ 0

/-- A common shift.  For `N ≥ 7` generic null conserved momenta of a four-dimensional space there
are conserved coefficients `a`, nonzero and pairwise distinct, such that at the soft point of every
leg `ℓ` every channel of the surviving legs is nonzero: the ordinary channels `C` (at least two
legs on each side) and, for a soft pion, the channels `K_I + P/2` (at least one hard leg on each
side).  `φ` is the singlet. -/
def CommonShiftContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] [DecidableEq ι] (g : LinearMap.BilinForm K V) (p : ι → V) (φ : ι),
    Module.finrank K V = 4 → 7 ≤ Fintype.card ι → (∀ s t, g s t = g t s) →
    (∀ x, g (p x) (p x) = 0) → ∑ x, p x = 0 → Generic g p →
    ∃ a : ι → K, ∑ x, a x • p x = 0 ∧ (∀ x, a x ≠ 0) ∧ Function.Injective a ∧
      (∀ (ℓ : ι) (C : Finset ι), ℓ ∉ C → 2 ≤ C.card → C.card + 3 ≤ Fintype.card ι →
        g (∑ x ∈ C, sh p a (a ℓ)⁻¹ x) (∑ x ∈ C, sh p a (a ℓ)⁻¹ x) ≠ 0) ∧
      (∀ (ℓ : ι) (I : Finset ι), ℓ ≠ φ → ℓ ∉ I → φ ∉ I → 1 ≤ I.card → I.card + 3 ≤ Fintype.card ι →
        g ((∑ x ∈ I, sh p a (a ℓ)⁻¹ x) + (2 : K)⁻¹ • sh p a (a ℓ)⁻¹ φ)
          ((∑ x ∈ I, sh p a (a ℓ)⁻¹ x) + (2 : K)⁻¹ • sh p a (a ℓ)⁻¹ φ) ≠ 0)

/-- Generic configurations exist in the split four-dimensional space of `NullShiftDomain`. -/
def GenericExistsContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), 6 ≤ N →
    ∃ p : Fin N → Fin 4 → K, (∀ x, NullShiftDomain.B (p x) (p x) = 0) ∧ ∑ x, p x = 0 ∧
      Generic (Matrix.toBilin' (NullShiftDomain.gram : Matrix (Fin 4) (Fin 4) K)) p

end SoftShift

end
end PionProjection
