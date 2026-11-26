import YMEYM.HiddenZerosFixtures
import YMEYM.PionProjection
import YMEYM.QTDSQuarticAction238
import YMEYM.QTDSQuarticTreeSum237
import YMEYM.DiskActualPeriodSpecialization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Section 5 from the frozen second batch, excluding its research proposition. -/

set_option autoImplicit false
universe u v

namespace PionProjection
noncomputable section
open YMEYM
open scoped BigOperators

/-! ## Part I.  Section 5 -/
namespace HiddenZeros

/-! ### I.1  Table kinematics (unrestricted Mandelstam space)

`r` pions.  The momenta are the standard basis of `Fin r → K`, the pairing has Gram matrix
`s/2`, and the source momentum is minus the sum of the pion momenta. -/

def gmat {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => s i j / 2

def form {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) :
    LinearMap.BilinForm K (Fin r → K) :=
  Matrix.toBilin' (gmat r s)

def leg (K : Type*) [Field K] (r : ℕ) (i : Fin r) : Fin r → K := Pi.single i 1

def vec (K : Type*) [Field K] (r : ℕ) (b : List (Fin r)) : List (Fin r → K) := b.map (leg K r)

def src (K : Type*) [Field K] (r : ℕ) : Fin r → K := fun _ => -1

-- The cyclic word starting at position `j`.
def cyc (r j : ℕ) : List (Fin r) := (List.finRange r).rotate j

def IsTable {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) : Prop :=
  (∀ i j, s i j = s j i) ∧ ∀ i, s i i = 0

-- t_i = 2 k_i·P.
def charge {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r) : K :=
  -∑ j, s i j

-- P^2.
def virtuality {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) : K :=
  ∑ i, ∑ j, s i j / 2

-- Every pion propagator of the form factor is nonzero.
def Regular {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) : Prop :=
  ∀ j < r, DiskSource.RegularWord (form r s) (vec K r (cyc r j))

-- eq:hz-form-factor, Cayley representation.
def F {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) : K :=
  ChiralAction.treeSum (form r s) (src K r) (vec K r (List.finRange r))

/-! ### I.2  H03: transport to the table, uniqueness of regular values -/

def TransportContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (w : List V),
    (∀ x y, B x y = B y x) → (∀ x ∈ w, B x x = 0) →
    let s : Fin w.length → Fin w.length → K :=
      fun i j => if i = j then 0 else 2 * B (w.get i) (w.get j)
    ChiralAction.treeSum B (-w.sum) w = F w.length s ∧
    (Regular w.length s ↔ ∀ j < w.length, DiskSource.RegularWord B (w.rotate j))

def RegularValueUniqueContract : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] (K : Type v) [Field K]
    (ev : R →+* K) (z : FractionRing R) (a b : K),
    RegularAt ev z a → RegularAt ev z b → a = b

/-! ### I.3  H01: the two representations of the source tree -/

-- The hypothesis on channels is `DiskSource.RegularWord` on the rotations: odd blocks of
-- length 3, …, |w|-3.  The block of length |w|-1, whose norm is (P + k_i)^2, is not constrained.
def SourceRepresentationContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι K) (im : K) (w : List (ι → K)),
    g.IsSymm → im ^ 2 = -1 → 4 ≤ w.length → w.length % 2 = 0 →
    (∀ x ∈ w, Matrix.toBilin' g x x = 0) →
    (∀ j < w.length, DiskSource.RegularWord (Matrix.toBilin' g) (w.rotate j)) →
    ∀ a : ℕ, a < 2 →
      ChiralAction.treeSum (Matrix.toBilin' g) (-w.sum) w =
        QTDSQuarticTreeSum237.quarticSourceTreeSum (Matrix.toBilin' g) (-w.sum)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
          (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) a w

/-! ### I.4  H02: the disk coefficient as a regular value -/

-- Generic source kinematics for n points: hard legs 1, …, n-2 and the null parent P.
def genericDisk (n : ℕ) : Func (n-1) :=
  DiskSource.diskSource (Matrix.toBilin' (gram (n-1))) (q (n-1)) (q (n-1) (n-1)) n
    (DiskActualPeriodSpecialization.actualPeriod (Func (n-1)) n
      (DiskSource.mandelstam (Matrix.toBilin' (gram (n-1))) (q (n-1)) (q (n-1) (n-1)) n))

def genericSource (n : ℕ) : Func (n-1) :=
  ChiralAction.treeSum (Matrix.toBilin' (gram (n-1))) (q (n-1) (n-1))
    (DiskSource.hardWord (q (n-1)) n)

def hardEval {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (n : ℕ) (B : LinearMap.BilinForm K V) (k : ℕ → V) : Base (n-1) →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K)
    (fun e => 2 * B (k (e.val.1.val+1)) (k (e.val.2.val+1)))

def GenericDiskContract : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 2 = 0 → genericDisk n = genericSource n

-- eq:hz-disk.  The only channel hypothesis is regularity of the hard word; the charges
-- t_a = 2 k_a·P may vanish.
def DiskValueContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (n : ℕ) (k : ℕ → V) (P : V),
    6 ≤ n → n % 2 = 0 → (∀ a b, B a b = B b a) →
    (∀ i, 1 ≤ i → i ≤ n-2 → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 (n-2), k i) + P = 0 →
    (∀ j < n-2, DiskSource.RegularWord B ((DiskSource.hardWord k n).rotate j)) →
    RegularAt (hardEval n B k) (genericDisk n)
      (ChiralAction.treeSum B P (DiskSource.hardWord k n))

/-! ### I.5  H04–H06, H11, H12: the loci and the first two zeros -/

def cycAdj (r : ℕ) (i j : Fin r) : Prop := (i.val + 1) % r = j.val ∨ (j.val + 1) % r = i.val

-- eq:hz-skinny.
def Skinny {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r) : Prop :=
  charge r s i = 0 ∧ ∀ j : Fin r, j ≠ i → ¬ cycAdj r i j → s i j = 0

-- x lies on the arc c, c+1, …, c+a-1 (mod r).
def inArc (r c a : ℕ) (x : Fin r) : Prop := (x.val + r - c % r) % r < a

-- eq:hz-rectangle: A is the arc of length a starting at c, the separators are c+a and c-1,
-- and B is the arc of length r-a-2 starting at c+a+1.
def Rectangle {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (c a : ℕ) : Prop :=
  (∀ x : Fin r, inArc r c a x → charge r s x = 0) ∧
  (∀ x y : Fin r, inArc r c a x → inArc r (c + a + 1) (r - a - 2) y → s x y = 0)

def SkinnyZeroContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r),
    4 ≤ r → r % 2 = 0 → IsTable r s → Regular r s → Skinny r s i → F r s = 0

-- eq:hz-bulk, for any pairing, any source momentum and any word; no channel hypothesis.
def BulkZeroContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (P : V) (w : List V) (S : Finset (Fin w.length)),
    S.card ≤ 3 → (∀ i : Fin w.length, i ∉ S → B (w.get i) P = 0) →
    ChiralAction.treeSum B P w = 0

def RectangleDegenerationContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (r : ℕ) (s : Fin r → Fin r → K) (c : ℕ),
    4 ≤ r →
    (Rectangle r s c 1 ↔ ∃ i : Fin r, i.val = c % r ∧ Skinny r s i) ∧
    (Rectangle r s c (r - 3) →
      ∃ S : Finset (Fin r), S.card ≤ 3 ∧ ∀ i : Fin r, i ∉ S → charge r s i = 0)

/-! ### I.6  H07–H10: sourced currents and the rooted expansion -/

-- J_Q with polarity: true for an X-type block, false for a B-type block.
def JQ {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) (pol : Bool)
    (b : List (Fin r)) : K :=
  if pol then (QTDSQuarticAction238.quarticCurrents (gmat r s) im (vec K r b)).1
  else (QTDSQuarticAction238.quarticCurrents (gmat r s) im (vec K r b)).2

def dm {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) (a : ℕ)
    (w : List (Fin r → K)) : K :=
  QTDSQuarticTreeSum237.quarticSourceTreeSum (form r s) (src K r)
    (fun x => (QTDSQuarticAction238.quarticCurrents (gmat r s) im x).1)
    (fun x => (QTDSQuarticAction238.quarticCurrents (gmat r s) im x).2) a w

-- The off-shell leg that closes a block and the source: -(K_I + P).
def rootLeg (K : Type*) [Field K] (r : ℕ) (b : List (Fin r)) : Fin r → K :=
  -((vec K r b).sum + src K r)

-- J_phi: the Dyson–Maleev source tree of the block closed by its root leg, times the sourced
-- propagator -1/(K_I+P)^2.  A singleton gives 0.
def Jphi {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) (pol : Bool)
    (b : List (Fin r)) : K :=
  if b.length = 1 then 0
  else -(dm r s im (if pol then 0 else 1) (vec K r b ++ [rootLeg K r b])) /
        form r s (rootLeg K r b) (rootLeg K r b)

-- Cuts of an odd word into three consecutive odd blocks L, M, R.
def threeBlocks (r : ℕ) (u : List (Fin r)) : List (List (List (Fin r))) :=
  (CayleyTrees.oddSplits u).filter fun p => p.length = 3

-- eq:hz-three-currents, with polarities (B, X, B) for (L, M, R).
def T3 {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (p : List (List (Fin r))) : K :=
  match p with
  | [L, M, R] =>
      Jphi r s im false L * JQ r s im true M * JQ r s im false R
      + JQ r s im false L * Jphi r s im true M * JQ r s im false R
      + JQ r s im false L * JQ r s im true M * Jphi r s im false R
  | _ => 0

def mid3 {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (p : List (List (Fin r))) : K :=
  match p with
  | [L, M, R] => JQ r s im false L * Jphi r s im true M * JQ r s im false R
  | _ => 0

def pairSum {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r)
    (b : List (Fin r)) : K :=
  (b.map fun j => s i j).sum

-- t_i D_i: the part of the Dyson–Maleev tree sum, in the assignment that makes pion i an
-- X leg, in which pion i is alone in a block of the source cut.  With `strip = true` the
-- charge of that block is replaced by 1, which gives D_i.
def directSum {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) (i : Fin r)
    (strip : Bool) : K :=
  ((List.range r).map fun j =>
    (((ChiralAction.srcSplits ((cyc r i.val).rotate j)).filter fun p => decide ([i] ∈ p)).map
      fun p =>
        (1 / (p.length : K)) *
          QTDSQuarticTreeSum237.wVertex
            (p.map fun b =>
              if strip && decide (b = [i]) then (1 : K)
              else ChiralAction.tBlock (form r s) (src K r) (vec K r b))
            (QTDSQuarticTreeSum237.altPattern (decide (j % 2 = 0)) p.length) *
          QTDSQuarticTreeSum237.polProd (JQ r s im true) (JQ r s im false) p
            (QTDSQuarticTreeSum237.altPattern (decide (j % 2 = 0)) p.length)).sum).sum

-- eq:hz-rooted.
def RootedContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (im : K) (r : ℕ) (s : Fin r → Fin r → K) (i : Fin r),
    im ^ 2 = -1 → 4 ≤ r → r % 2 = 0 → IsTable r s → Regular r s →
    directSum r s im i false = charge r s i * directSum r s im i true ∧
    F r s =
      directSum r s im i false
      - charge r s i * ((threeBlocks r (cyc r i.val).tail).map (mid3 r s im)).sum
      - ((threeBlocks r (cyc r i.val).tail).map
          fun p => pairSum r s i (p.getD 1 []) * T3 r s im p).sum

-- eq:hz-skinny-release.
def SkinnyReleaseContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (im : K) (r : ℕ) (s : Fin r → Fin r → K)
    (i jstar : Fin r),
    im ^ 2 = -1 → 6 ≤ r → r % 2 = 0 → IsTable r s → Regular r s →
    charge r s i = 0 → jstar ≠ i → ¬ cycAdj r i jstar →
    (∀ j : Fin r, j ≠ i → ¬ cycAdj r i j → j ≠ jstar → s i j = 0) →
    F r s =
      -(s i jstar) *
        (((threeBlocks r (cyc r i.val).tail).filter
            fun p => decide (jstar ∈ p.getD 1 [])).map (T3 r s im)).sum

/-! ### I.7  H13–H15: the two-pion arc -/

-- G_L: root pion 1 (position 0), L = (2) alone.  G_R: root pion 2 (position 1), R = (1) alone.
def «GL» {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) : K :=
  -(((threeBlocks r (cyc r 0).tail).filter fun p => (p.getD 0 []).length = 1).map
      (T3 r s im)).sum

def GR {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) (im : K) : K :=
  -(((threeBlocks r (cyc r 1).tail).filter fun p => (p.getD 2 []).length = 1).map
      (T3 r s im)).sum

-- eq:hz-two-roots, each half on its own locus.  i1, i2, i3, ir are pions 1, 2, 3, r.
def TwoRootContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (im : K) (r : ℕ) (s : Fin r → Fin r → K)
    (i1 i2 i3 ir : Fin r),
    im ^ 2 = -1 → 6 ≤ r → r % 2 = 0 → IsTable r s → Regular r s →
    i1.val = 0 → i2.val = 1 → i3.val = 2 → ir.val = r - 1 →
    ((charge r s i1 = 0 ∧ ∀ y : Fin r, 3 ≤ y.val → y.val ≤ r - 2 → s i1 y = 0) →
      F r s = s i1 i3 * «GL» r s im) ∧
    ((charge r s i2 = 0 ∧ ∀ y : Fin r, 3 ≤ y.val → y.val ≤ r - 2 → s i2 y = 0) →
      F r s = s i2 ir * GR r s im)

-- G_L and G_R depend only on the pair invariants among pions 3, …, r, their charges and P^2.
-- The shift eq:hz-shift is a special case.
def TwoRootSupportContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (im : K) (r : ℕ) (s s' : Fin r → Fin r → K),
    6 ≤ r → r % 2 = 0 → IsTable r s → IsTable r s' →
    (∀ a b : Fin r, 2 ≤ a.val → 2 ≤ b.val → s a b = s' a b) →
    (∀ a : Fin r, 2 ≤ a.val → charge r s a = charge r s' a) →
    virtuality r s = virtuality r s' →
    «GL» r s im = «GL» r s' im ∧ GR r s im = GR r s' im

def TwoPionArcContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (r : ℕ) (s : Fin r → Fin r → K) (c : ℕ),
    6 ≤ r → r % 2 = 0 → IsTable r s → Regular r s → Rectangle r s c 2 → F r s = 0

/-! ### I.8  H16–H18: wider rectangles -/

def WideEightContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 8 → Fin 8 → K) (c a : ℕ),
    (a = 3 ∨ a = 4) → IsTable 8 s → Regular 8 s → Rectangle 8 s c a → F 8 s = 0

def pairIdx (r i j : ℕ) : ℕ := i * (2 * r - i - 1) / 2 + (j - i - 1)

def pairEntry (r : ℕ) (L : List ℚ) (i j : ℕ) : ℚ :=
  if i < j then L.getD (pairIdx r i j) 0
  else if j < i then L.getD (pairIdx r j i) 0
  else 0

def tableOfPairs (r : ℕ) (L : List ℚ) : Fin r → Fin r → ℚ :=
  fun i j => pairEntry r L i.val j.val

-- H17.  `fixtures` is the data list of FrozenBatch2Fixtures.lean.txt.
def FixtureContract : Prop :=
  ∀ c ∈ fixtures,
    Regular c.r (tableOfPairs c.r c.pairs) ∧ F c.r (tableOfPairs c.r c.pairs) = c.value

/-! ### I.9  H19–H23: seven points.  Positions 0, …, 5 are pions 1, …, 6. -/

def X7 {K : Type*} [Field K] (s : Fin 6 → Fin 6 → K) : K := s 0 1 + s 0 2 + s 1 2
def Y7 {K : Type*} [Field K] (s : Fin 6 → Fin 6 → K) : K := s 5 0 + s 5 1 + s 0 1
def f4 {K : Type*} [Field K] (s : Fin 6 → Fin 6 → K) : K :=
  charge 6 s 2 * charge 6 s 3 * charge 6 s 4 * charge 6 s 5 / 12

def cross7 (a b : Fin 6) : Prop := (a = 0 ∨ a = 1) ∧ (b = 3 ∨ b = 4)

-- eq:compact-seven, at arbitrary P^2.
def SevenCompactContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K),
    IsTable 6 s → Regular 6 s →
    F 6 s = (1 / 12 : K) * ∑ a : Fin 6,
      (s a (a+2) * (charge 6 s a + charge 6 s (a+1) + charge 6 s (a+2)) *
          charge 6 s (a+3) * charge 6 s (a+4) * charge 6 s (a+5) /
          (s a (a+1) + s a (a+2) + s (a+1) (a+2))
        - charge 6 s a * charge 6 s (a+1) * charge 6 s (a+2) * charge 6 s (a+3))

-- eq:hz-seven-reduced.
def SevenReducedContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K),
    IsTable 6 s → Regular 6 s → charge 6 s 0 = 0 → charge 6 s 1 = 0 →
    F 6 s = f4 s * (s 0 2 / X7 s + s 1 5 / Y7 s - 1)

-- eq:hz-seven-sum.
def SevenSumContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K),
    IsTable 6 s →
    X7 s + Y7 s + charge 6 s 0 + charge 6 s 1 = -(s 0 3 + s 0 4 + s 1 3 + s 1 4)

-- eq:hz-hard-release: g_1 = s_26, g_2 = s_13.
def SevenHardReleaseContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K) (a b : Fin 6),
    cross7 a b → IsTable 6 s → Regular 6 s → charge 6 s 0 = 0 → charge 6 s 1 = 0 →
    (∀ a' b' : Fin 6, cross7 a' b' → (a', b') ≠ (a, b) → s a' b' = 0) →
    let g : K := if a = 0 then s 1 5 else s 0 2
    X7 s + Y7 s = -(s a b) ∧
    F 6 s = f4 s * g * (1 / X7 s + 1 / Y7 s) ∧
    F 6 s = -(s a b) * f4 s * g / (X7 s * Y7 s)

-- eq:hz-charge-release: l is the pion whose charge is released, o the other pion of A.
def SevenChargeReleaseContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K) (l o : Fin 6),
    ((l = 0 ∧ o = 1) ∨ (l = 1 ∧ o = 0)) → IsTable 6 s → Regular 6 s →
    (∀ a' b' : Fin 6, cross7 a' b' → s a' b' = 0) → charge 6 s o = 0 →
    let g : K := if l = 0 then s 1 5 else s 0 2
    let t3 := charge 6 s 2
    let t4 := charge 6 s 3
    let t5 := charge 6 s 4
    let t6 := charge 6 s 5
    let tl := charge 6 s l
    X7 s + Y7 s = -tl ∧
    F 6 s = g * t4 * t5 / 12 * (t6 * (t3 + tl) / X7 s + t3 * (t6 + tl) / Y7 s) ∧
    F 6 s = tl * g * t4 * t5 / (12 * X7 s * Y7 s) * (t6 * Y7 s + t3 * X7 s - t3 * t6)

/-! ### I.10  H24–H30: contact terms -/

-- H24, the algebraic step: a rational function whose poles are at most simple and lie on
-- pairwise relatively prime divisors, and which has no pole on any one of them, is a polynomial.
def LocalDifferenceContract : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (c : List R) (z : FractionRing R),
    c.Pairwise IsRelPrime →
    (∀ k < c.length, ∃ A : R,
      algebraMap R (FractionRing R) (c.eraseIdx k).prod * z = algebraMap R (FractionRing R) A) →
    1 ≤ c.length → ∃ A : R, z = algebraMap R (FractionRing R) A

-- On-shell Mandelstam coordinates of r pions: the pairs i<j other than (0,1); s_01 is fixed
-- by P^2 = 0.  This is `Base (r+1)` of the DR contract with the pions indexed by `Fin r`.
abbrev Pair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)}
abbrev ShellRing (r : ℕ) := MvPolynomial (Pair r) ℚ

def shellS (r : ℕ) (a b : Fin r) : ShellRing r :=
  if (a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1)
  then -(∑ e : Pair r, MvPolynomial.X e)
  else ∑ e : Pair r, if e.val = (a, b) ∨ e.val = (b, a) then MvPolynomial.X e else 0

def chargePoly (r : ℕ) (i : Fin r) : ShellRing r := -∑ j, shellS r i j

def shellEval (r : ℕ) (s : Fin r → Fin r → ℚ) : ShellRing r →+* ℚ :=
  MvPolynomial.eval fun e => s e.val.1 e.val.2

def OnShell (r : ℕ) (s : Fin r → Fin r → ℚ) : Prop :=
  IsTable r s ∧ virtuality r s = 0 ∧ Regular r s

def BulkVanishing (r : ℕ) (Δ : ShellRing r) : Prop :=
  ∀ s : Fin r → Fin r → ℚ, OnShell r s →
    (∃ S : Finset (Fin r), S.card ≤ 3 ∧ ∀ i : Fin r, i ∉ S → charge r s i = 0) →
    shellEval r s Δ = 0

def SkinnyVanishing (r : ℕ) (Δ : ShellRing r) : Prop :=
  ∀ (s : Fin r → Fin r → ℚ) (i : Fin r), OnShell r s → Skinny r s i → shellEval r s Δ = 0

-- H25.  eq:hz-contact-charge-conservation, and the charge map is onto.
def ChargeMapContract : Prop :=
  (∀ (K : Type u) [Field K] [CharZero K] (r : ℕ) (s : Fin r → Fin r → K),
      IsTable r s → ∑ i, charge r s i = -2 * virtuality r s) ∧
  (∀ (r : ℕ) (t : Fin r → ℚ), 3 ≤ r →
      ∃ s : Fin r → Fin r → ℚ, IsTable r s ∧ ∀ i, charge r s i = t i) ∧
  (∀ (r : ℕ) (t : Fin r → ℚ), 3 ≤ r → ∑ i, t i = 0 →
      ∃ s : Fin r → Fin r → ℚ, IsTable r s ∧ virtuality r s = 0 ∧ ∀ i, charge r s i = t i) ∧
  Matrix.det (!![-1, -1, 0; -1, 0, -1; 0, -1, -1] : Matrix (Fin 3) (Fin 3) ℚ) = 2

-- H26, H27: the bulk zero alone leaves the span of the products of four distinct charges.
def BulkQuarticContract : Prop :=
  ∀ (r : ℕ) (Δ : ShellRing r), 4 ≤ r → r % 2 = 0 → Δ.totalDegree ≤ 4 → BulkVanishing r Δ →
    ∃ coeff : Finset (Fin r) → ℚ,
      Δ = ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
            MvPolynomial.C (coeff S) * ∏ i ∈ S, chargePoly r i

-- H28: every skinny locus reaches all charges with t_i = 0, and each of the loci used above
-- contains a regular on-shell point.
def SkinnyReachContract : Prop :=
  ∀ (r : ℕ) (i : Fin r) (t : Fin r → ℚ), 4 ≤ r → t i = 0 → ∑ j, t j = 0 →
    ∃ s : Fin r → Fin r → ℚ,
      IsTable r s ∧ virtuality r s = 0 ∧ Skinny r s i ∧ ∀ j, charge r s j = t j

def RegularPointContract : Prop :=
  ∀ r : ℕ, 4 ≤ r → r % 2 = 0 →
    (∀ S : Finset (Fin r), S.card = 3 →
      ∃ s : Fin r → Fin r → ℚ, OnShell r s ∧
        (∀ i : Fin r, i ∉ S → charge r s i = 0) ∧ ∀ i ∈ S, charge r s i ≠ 0) ∧
    (∀ i : Fin r, ∃ s : Fin r → Fin r → ℚ, OnShell r s ∧ Skinny r s i ∧
        ∀ j : Fin r, j ≠ i → charge r s j ≠ 0)

-- H29: eq:hz-contact-product.
def ContactProductContract : Prop :=
  ∀ (r : ℕ) (Δ : ShellRing r), 4 ≤ r → r % 2 = 0 → Δ.totalDegree ≤ 4 →
    BulkVanishing r Δ → SkinnyVanishing r Δ → (∏ i : Fin r, chargePoly r i) ∣ Δ

-- H30.
def ContactUniquenessContract : Prop :=
  ∀ (r : ℕ) (Δ : ShellRing r), 4 ≤ r → r % 2 = 0 → Δ.totalDegree ≤ 4 →
    BulkVanishing r Δ → SkinnyVanishing r Δ →
    (6 ≤ r → Δ = 0) ∧
    (r = 4 → ∃ c : ℚ, Δ = MvPolynomial.C c * ∏ i : Fin r, chargePoly r i)

/-! ### I.11  H31: five seven-point values of the disk coefficient -/

-- `diskPoints` is the data list of FrozenBatch2Fixtures.lean.txt.
def DiskPointsContract : Prop :=
  ∀ c ∈ diskPoints,
    c.r = 6 ∧
    IsTable 6 (tableOfPairs 6 c.pairs) ∧ virtuality 6 (tableOfPairs 6 c.pairs) = 0 ∧
    Regular 6 (tableOfPairs 6 c.pairs) ∧
    F 6 (tableOfPairs 6 c.pairs) = c.value ∧
    RegularAt
      (MvPolynomial.eval fun e : Edge 7 => pairEntry 6 c.pairs e.val.1.val e.val.2.val)
      (genericDisk 8) c.value

end HiddenZeros

end
end PionProjection
