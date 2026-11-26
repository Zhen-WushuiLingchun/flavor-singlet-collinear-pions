import YMEYM.HiddenZerosFixtures
import Mathlib.Data.Fin.Basic

/-! Rational computations used by the fixture certificates, with a small import closure.
Their agreement with the published chiral definitions is proved separately. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.FixtureArithmetic

def cyclic (r j : ℕ) : List (Fin r) := (List.finRange r).rotate j

def table (r : ℕ) (L : List ℚ) (i j : Fin r) : ℚ :=
  let index (i j : ℕ) := i * (2 * r - i - 1) / 2 + (j - i - 1)
  if i.val < j.val then L.getD (index i j) 0
  else if j.val < i.val then L.getD (index j i) 0
  else 0

def pair {r : ℕ} (L : List ℚ) (a b : List (Fin r)) : ℚ :=
  (a.map fun i => (b.map fun j => table r L i j / 2).sum).sum

def partitions {α : Type*} : List α → List (List (List α))
  | [] => [[]]
  | a :: w => (partitions w).flatMap fun p =>
    match p with
    | [] => [[[a]]]
    | b :: bs => [[a] :: b :: bs, (a :: b) :: bs]

def alternating {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: w => a :: alternating w

def currentPartitions {α : Type*} (w : List α) : List (List (List α)) :=
  (partitions w).filter fun p => p.length % 2 = 1 && 3 ≤ p.length &&
    p.all fun b => b.length % 2 = 1

def sourcePartitions {α : Type*} (w : List α) : List (List (List α)) :=
  (partitions w).filter fun p => 4 ≤ p.length && p.length % 2 = 0 &&
    p.all fun b => b.length % 2 = 1

def currentStep {r : ℕ} (L : List ℚ) (fetch : List (Fin r) → ℚ) (w : List (Fin r)) : ℚ :=
  if w.length = 1 then 1 else
    -((currentPartitions w).map fun p =>
      (-1 : ℚ) ^ ((p.length - 1) / 2) *
        pair L (alternating p).flatten (alternating p).flatten * (p.map fetch).prod).sum / pair L w w

def lookup {r : ℕ} (memo : List (List ℚ)) (w : List (Fin r)) : ℚ :=
  (memo.getD (w.length / 2) []).getD ((w.head?.map Fin.val).getD 0) 0

def prefixes (r : ℕ) : List (List (Fin r)) :=
  (List.range r).flatMap fun j => (List.range (r + 1)).map fun n => (cyclic r j).take n

def currentsOK (r : ℕ) (L : List ℚ) (memo : List (List ℚ)) : Bool :=
  (prefixes r).all fun w =>
    if w.length ≤ r - 3 ∧ w.length % 2 = 1 then decide (lookup memo w = currentStep L (lookup memo) w)
    else true

def legCharge (r : ℕ) (L : List ℚ) (i : Fin r) : ℚ :=
  -((List.finRange r).map (table r L i)).sum

def chargesOK (r : ℕ) (L qs : List ℚ) : Bool :=
  (List.finRange r).all fun i => decide (qs.getD i.val 0 = legCharge r L i)

private def segments {α : Type*} (w : List α) : List (List α) :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length-i+1)).map fun l => (w.drop i).take l

def regular (r : ℕ) (L : List ℚ) : Bool :=
  (((List.range r).flatMap fun j => segments (cyclic r j)).eraseDups).all fun w =>
    if 3 ≤ w.length ∧ w.length + 2 ≤ r ∧ w.length % 2 = 1 then decide (pair L w w ≠ 0)
    else true

private abbrev Tup (m : ℕ) := Fin m × Fin m × Fin m × Fin m

private def vertexPattern {m : ℕ} (entries : List (Tup m)) (ts : List ℚ) : ℚ :=
  (-1 : ℚ) ^ (m / 2 - 2) / 12 * (entries.map fun p =>
    ts.getD p.1 0 * ts.getD p.2.1 0 * ts.getD p.2.2.1 0 * ts.getD p.2.2.2 0).sum

private def marks4 : List (Tup 4) := [
  (0, 1, 2, 3)
]

private def marks6 : List (Tup 6) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 4, 5), (0, 3, 4, 5), (1, 2, 3, 4), (2, 3, 4, 5)
]

private def marks8 : List (Tup 8) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 6, 7),
  (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 6, 7), (0, 5, 6, 7), (1, 2, 3, 4), (1, 2, 3, 6),
  (1, 2, 5, 6), (1, 4, 5, 6), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 6, 7), (2, 5, 6, 7),
  (3, 4, 5, 6), (4, 5, 6, 7)
]

private def marks10 : List (Tup 10) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 4, 5), (0, 1, 4, 7),
  (0, 1, 4, 9), (0, 1, 6, 7), (0, 1, 6, 9), (0, 1, 8, 9), (0, 3, 4, 5), (0, 3, 4, 7),
  (0, 3, 4, 9), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 8, 9), (0, 5, 6, 7), (0, 5, 6, 9),
  (0, 5, 8, 9), (0, 7, 8, 9), (1, 2, 3, 4), (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 5, 6),
  (1, 2, 5, 8), (1, 2, 7, 8), (1, 4, 5, 6), (1, 4, 5, 8), (1, 4, 7, 8), (1, 6, 7, 8),
  (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 6, 7), (2, 3, 6, 9), (2, 3, 8, 9),
  (2, 5, 6, 7), (2, 5, 6, 9), (2, 5, 8, 9), (2, 7, 8, 9), (3, 4, 5, 6), (3, 4, 5, 8),
  (3, 4, 7, 8), (3, 6, 7, 8), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 8, 9), (4, 7, 8, 9),
  (5, 6, 7, 8), (6, 7, 8, 9)
]

private def marks12 : List (Tup 12) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 2, 11), (0, 1, 4, 5),
  (0, 1, 4, 7), (0, 1, 4, 9), (0, 1, 4, 11), (0, 1, 6, 7), (0, 1, 6, 9), (0, 1, 6, 11),
  (0, 1, 8, 9), (0, 1, 8, 11), (0, 1, 10, 11), (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 4, 9),
  (0, 3, 4, 11), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 6, 11), (0, 3, 8, 9), (0, 3, 8, 11),
  (0, 3, 10, 11), (0, 5, 6, 7), (0, 5, 6, 9), (0, 5, 6, 11), (0, 5, 8, 9), (0, 5, 8, 11),
  (0, 5, 10, 11), (0, 7, 8, 9), (0, 7, 8, 11), (0, 7, 10, 11), (0, 9, 10, 11), (1, 2, 3, 4),
  (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 3, 10), (1, 2, 5, 6), (1, 2, 5, 8), (1, 2, 5, 10),
  (1, 2, 7, 8), (1, 2, 7, 10), (1, 2, 9, 10), (1, 4, 5, 6), (1, 4, 5, 8), (1, 4, 5, 10),
  (1, 4, 7, 8), (1, 4, 7, 10), (1, 4, 9, 10), (1, 6, 7, 8), (1, 6, 7, 10), (1, 6, 9, 10),
  (1, 8, 9, 10), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 4, 11), (2, 3, 6, 7),
  (2, 3, 6, 9), (2, 3, 6, 11), (2, 3, 8, 9), (2, 3, 8, 11), (2, 3, 10, 11), (2, 5, 6, 7),
  (2, 5, 6, 9), (2, 5, 6, 11), (2, 5, 8, 9), (2, 5, 8, 11), (2, 5, 10, 11), (2, 7, 8, 9),
  (2, 7, 8, 11), (2, 7, 10, 11), (2, 9, 10, 11), (3, 4, 5, 6), (3, 4, 5, 8), (3, 4, 5, 10),
  (3, 4, 7, 8), (3, 4, 7, 10), (3, 4, 9, 10), (3, 6, 7, 8), (3, 6, 7, 10), (3, 6, 9, 10),
  (3, 8, 9, 10), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 6, 11), (4, 5, 8, 9), (4, 5, 8, 11),
  (4, 5, 10, 11), (4, 7, 8, 9), (4, 7, 8, 11), (4, 7, 10, 11), (4, 9, 10, 11), (5, 6, 7, 8),
  (5, 6, 7, 10), (5, 6, 9, 10), (5, 8, 9, 10), (6, 7, 8, 9), (6, 7, 8, 11), (6, 7, 10, 11),
  (6, 9, 10, 11), (7, 8, 9, 10), (8, 9, 10, 11)
]

private def marks14 : List (Tup 14) := [
  (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 2, 7), (0, 1, 2, 9), (0, 1, 2, 11), (0, 1, 2, 13),
  (0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 4, 9), (0, 1, 4, 11), (0, 1, 4, 13), (0, 1, 6, 7),
  (0, 1, 6, 9), (0, 1, 6, 11), (0, 1, 6, 13), (0, 1, 8, 9), (0, 1, 8, 11), (0, 1, 8, 13),
  (0, 1, 10, 11), (0, 1, 10, 13), (0, 1, 12, 13), (0, 3, 4, 5), (0, 3, 4, 7), (0, 3, 4, 9),
  (0, 3, 4, 11), (0, 3, 4, 13), (0, 3, 6, 7), (0, 3, 6, 9), (0, 3, 6, 11), (0, 3, 6, 13),
  (0, 3, 8, 9), (0, 3, 8, 11), (0, 3, 8, 13), (0, 3, 10, 11), (0, 3, 10, 13), (0, 3, 12, 13),
  (0, 5, 6, 7), (0, 5, 6, 9), (0, 5, 6, 11), (0, 5, 6, 13), (0, 5, 8, 9), (0, 5, 8, 11),
  (0, 5, 8, 13), (0, 5, 10, 11), (0, 5, 10, 13), (0, 5, 12, 13), (0, 7, 8, 9), (0, 7, 8, 11),
  (0, 7, 8, 13), (0, 7, 10, 11), (0, 7, 10, 13), (0, 7, 12, 13), (0, 9, 10, 11), (0, 9, 10, 13),
  (0, 9, 12, 13), (0, 11, 12, 13), (1, 2, 3, 4), (1, 2, 3, 6), (1, 2, 3, 8), (1, 2, 3, 10),
  (1, 2, 3, 12), (1, 2, 5, 6), (1, 2, 5, 8), (1, 2, 5, 10), (1, 2, 5, 12), (1, 2, 7, 8),
  (1, 2, 7, 10), (1, 2, 7, 12), (1, 2, 9, 10), (1, 2, 9, 12), (1, 2, 11, 12), (1, 4, 5, 6),
  (1, 4, 5, 8), (1, 4, 5, 10), (1, 4, 5, 12), (1, 4, 7, 8), (1, 4, 7, 10), (1, 4, 7, 12),
  (1, 4, 9, 10), (1, 4, 9, 12), (1, 4, 11, 12), (1, 6, 7, 8), (1, 6, 7, 10), (1, 6, 7, 12),
  (1, 6, 9, 10), (1, 6, 9, 12), (1, 6, 11, 12), (1, 8, 9, 10), (1, 8, 9, 12), (1, 8, 11, 12),
  (1, 10, 11, 12), (2, 3, 4, 5), (2, 3, 4, 7), (2, 3, 4, 9), (2, 3, 4, 11), (2, 3, 4, 13),
  (2, 3, 6, 7), (2, 3, 6, 9), (2, 3, 6, 11), (2, 3, 6, 13), (2, 3, 8, 9), (2, 3, 8, 11),
  (2, 3, 8, 13), (2, 3, 10, 11), (2, 3, 10, 13), (2, 3, 12, 13), (2, 5, 6, 7), (2, 5, 6, 9),
  (2, 5, 6, 11), (2, 5, 6, 13), (2, 5, 8, 9), (2, 5, 8, 11), (2, 5, 8, 13), (2, 5, 10, 11),
  (2, 5, 10, 13), (2, 5, 12, 13), (2, 7, 8, 9), (2, 7, 8, 11), (2, 7, 8, 13), (2, 7, 10, 11),
  (2, 7, 10, 13), (2, 7, 12, 13), (2, 9, 10, 11), (2, 9, 10, 13), (2, 9, 12, 13), (2, 11, 12, 13),
  (3, 4, 5, 6), (3, 4, 5, 8), (3, 4, 5, 10), (3, 4, 5, 12), (3, 4, 7, 8), (3, 4, 7, 10),
  (3, 4, 7, 12), (3, 4, 9, 10), (3, 4, 9, 12), (3, 4, 11, 12), (3, 6, 7, 8), (3, 6, 7, 10),
  (3, 6, 7, 12), (3, 6, 9, 10), (3, 6, 9, 12), (3, 6, 11, 12), (3, 8, 9, 10), (3, 8, 9, 12),
  (3, 8, 11, 12), (3, 10, 11, 12), (4, 5, 6, 7), (4, 5, 6, 9), (4, 5, 6, 11), (4, 5, 6, 13),
  (4, 5, 8, 9), (4, 5, 8, 11), (4, 5, 8, 13), (4, 5, 10, 11), (4, 5, 10, 13), (4, 5, 12, 13),
  (4, 7, 8, 9), (4, 7, 8, 11), (4, 7, 8, 13), (4, 7, 10, 11), (4, 7, 10, 13), (4, 7, 12, 13),
  (4, 9, 10, 11), (4, 9, 10, 13), (4, 9, 12, 13), (4, 11, 12, 13), (5, 6, 7, 8), (5, 6, 7, 10),
  (5, 6, 7, 12), (5, 6, 9, 10), (5, 6, 9, 12), (5, 6, 11, 12), (5, 8, 9, 10), (5, 8, 9, 12),
  (5, 8, 11, 12), (5, 10, 11, 12), (6, 7, 8, 9), (6, 7, 8, 11), (6, 7, 8, 13), (6, 7, 10, 11),
  (6, 7, 10, 13), (6, 7, 12, 13), (6, 9, 10, 11), (6, 9, 10, 13), (6, 9, 12, 13), (6, 11, 12, 13),
  (7, 8, 9, 10), (7, 8, 9, 12), (7, 8, 11, 12), (7, 10, 11, 12), (8, 9, 10, 11), (8, 9, 10, 13),
  (8, 9, 12, 13), (8, 11, 12, 13), (9, 10, 11, 12), (10, 11, 12, 13)
]

def vertex (ts : List ℚ) : ℚ :=
  match ts.length with
  | 4 => vertexPattern marks4 ts
  | 6 => vertexPattern marks6 ts
  | 8 => vertexPattern marks8 ts
  | 10 => vertexPattern marks10 ts
  | 12 => vertexPattern marks12 ts
  | 14 => vertexPattern marks14 ts
  | _ => 0

def rotation (r j : ℕ) (qs : List ℚ) (memo : List (List ℚ)) : ℚ :=
  (((sourcePartitions (cyclic r j)).filter fun p => decide (j < (p.getLastD []).length)).map fun p =>
    let v := vertex (p.map fun b => (b.map fun i => qs.getD i.val 0).sum)
    if v = 0 then 0 else v * (p.map (lookup memo)).prod).sum

def Checked (c : Fixture) : Prop :=
  c.r ≤ 14 ∧ ∃ qs memo,
    regular c.r c.pairs = true ∧ chargesOK c.r c.pairs qs = true ∧
    currentsOK c.r c.pairs memo = true ∧
    ((List.range c.r).map fun j => rotation c.r j qs memo).sum = c.value

end PionProjection.HiddenZeros.FixtureArithmetic
