import YMEYM.HiddenZerosBase
import YMEYM.HiddenZerosRegular
import YMEYM.PionProjectionChannels

/-! The source chart has one label for each hard leg and one for the unsplit parent. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM
open scoped BigOperators

noncomputable section

def chartMomentum (m : ℕ) : Option (Axis m) → (Axis m → Func m)
  | some i => leg (Func m) (m - 1) i
  | none => src (Func m) (m - 1)

theorem chartMomentum_some (m : ℕ) (i : Axis m) :
    chartMomentum m (some i) = q m (i.val + 1) :=
  (chartLeg_axis (Func m) m i).symm

theorem chartMomentum_none (m : ℕ) : chartMomentum m none = q m m := by
  ext i
  simp [chartMomentum, q, src]

theorem chartMomentum_parent_sum (m : ℕ) :
    chartMomentum m none = -((List.finRange (m - 1)).map fun i => chartMomentum m (some i)).sum := by
  simpa only [chartMomentum, vec] using src_eq_neg_sum_legs (Func m) (m - 1)

def physicalMomentum {V : Type*} (k : ℕ → V) (P : V) {m : ℕ} : Option (Axis m) → V
  | some i => k (i.val + 1)
  | none => P

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

set_option maxHeartbeats 1200000 in
theorem chart_pairs_regular {n : ℕ} (hn : 6 ≤ n) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (hB : ∀ a b, B a b = B b a)
    (hk : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0) :
    ∀ a b : Option (Axis (n-1)), RegularAt (hardEval n B k)
      (Matrix.toBilin' (gram (n-1)) (chartMomentum (n-1) a) (chartMomentum (n-1) b))
      (B (physicalMomentum k P a) (physicalMomentum k P b)) := by
  let m := n - 1
  let H := List.finRange (m - 1)
  let ev := hardEval n B k
  let G := Matrix.toBilin' (gram m)
  let y := chartMomentum m
  let x := physicalMomentum (m := m) k P
  have hs : (∑ d : Axis m, k (d.val + 1)) = -P := by
    rw [sum_axis_labels, show m - 1 = n - 2 by omega]
    exact eq_neg_of_add_eq_zero_left hcons
  have hxsum : x none = -(H.map fun i => x (some i)).sum := by
    simp only [physicalMomentum, x, H, sum_finRange_map, hs, neg_neg]
  have hysum : y none = -(H.map fun i => y (some i)).sum := chartMomentum_parent_sum m
  let M : Matrix (Axis m) (Axis m) K := Matrix.of fun i j => B (k (i.val+1)) (k (j.val+1))
  have hMsymm : M.IsSymm := by
    apply Matrix.ext
    intro a b
    exact hB _ _
  have hMdiag (i : Axis m) : M i i = 0 := by
    have hi := i.isLt
    exact hk (i.val+1) (by omega) (by omega)
  have hMtotal : (∑ i, ∑ j, M i j) = 0 := by
    calc
      (∑ i, ∑ j, M i j) = B (∑ d : Axis m, k (d.val+1)) (∑ d : Axis m, k (d.val+1)) := by
        simp only [M, Matrix.of_apply, map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      _ = 0 := by rw [hs]; simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hP
  have hM : mappedGram ev = M :=
    mappedGram_eq (n := m) (by omega) M hMsymm hMdiag hMtotal
  have hh (i j : Axis m) : RegularAt ev (G (y (some i)) (y (some j))) (B (x (some i)) (x (some j))) := by
    change RegularAt ev (Matrix.toBilin' (gram m) (Pi.single i 1) (Pi.single j 1)) (M i j)
    rw [Matrix.toBilin'_single, ← hM]
    have htwo : RegularAt ev (2 : Func m) (2 : K) := by
      simpa only [map_ofNat] using regularAt_of_base (ev := ev) (2 : Base m)
    exact (regularAt_of_base (ev := ev) (smallS m i j)).div htwo two_ne_zero
  intro a b
  change RegularAt ev (G (y a) (y b)) (B (x a) (x b))
  cases a with
  | none =>
    cases b with
    | none =>
      rw [hysum, hxsum]
      simpa only [map_neg, LinearMap.neg_apply, neg_neg] using
        regularPairSum ev G B (fun i => y (some i)) (fun i => x (some i)) hh H H
    | some j =>
      rw [hysum, hxsum, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply]
      simpa only [List.map_singleton, List.sum_singleton] using
        (regularPairSum ev G B (fun i => y (some i)) (fun i => x (some i)) hh H [j]).neg
  | some i =>
    cases b with
    | none =>
      rw [hysum, hxsum, map_neg, map_neg]
      simpa only [List.map_singleton, List.sum_singleton] using
        (regularPairSum ev G B (fun i => y (some i)) (fun i => x (some i)) hh [i] H).neg
    | some j => exact hh i j

private theorem finRange_values (r : ℕ) : (List.finRange r).map Fin.val = List.range r := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem hardWord_on_indices {V' : Type*} {r n : ℕ} (f : ℕ → V') (h : r = n-2) :
    ((List.finRange r).map fun i => f (i.val + 1)) = DiskSource.hardWord f n := by
  rw [DiskSource.hardWord, ← h, ← finRange_values, List.map_map]
  rfl

theorem genericSource_regular {n : ℕ} (hn : 6 ≤ n) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (hB : ∀ a b, B a b = B b a)
    (hk : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0) (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (n - 2), k i) + P = 0)
    (hreg : ∀ j < n-2, DiskSource.RegularWord B ((DiskSource.hardWord k n).rotate j)) :
    RegularAt (hardEval n B k) (genericSource n)
      (ChiralAction.treeSum B P (DiskSource.hardWord k n)) := by
  let m := n-1
  let w := (List.finRange (m - 1)).map some
  let y := chartMomentum m
  let x := physicalMomentum (m := m) k P
  have hm : m - 1 = n - 2 := by omega
  have hy : w.map y = DiskSource.hardWord (q m) n := by
    change (((List.finRange (m-1)).map some).map y) = _
    rw [List.map_map, ← hardWord_on_indices (q m) hm]
    exact List.map_congr_left fun i _ => chartMomentum_some m i
  have hx : w.map x = DiskSource.hardWord k n := by
    change (((List.finRange (m-1)).map some).map x) = _
    rw [List.map_map]
    exact hardWord_on_indices k hm
  have hw : w.length = n - 2 := by simp [w, hm]
  have hgood j (hj : j < w.length) : DiskSource.RegularWord B ((w.rotate j).map x) := by
    rw [List.map_rotate, hx]
    exact hreg j (by omega)
  have h := regularSourceTree (hardEval n B k) (Matrix.toBilin' (gram m)) B y x
    (chart_pairs_regular hn B k P hB hk hP hcons) none w hgood
  simpa only [hy, hx, x, physicalMomentum, y, chartMomentum_none, genericSource] using h

end
end PionProjection.HiddenZeros

