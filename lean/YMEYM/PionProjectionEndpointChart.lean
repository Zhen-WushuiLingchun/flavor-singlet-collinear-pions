import YMEYM.PionProjectionChannels
import YMEYM.PionProjectionRational

/-! Endpoint reconstruction of the pairings of the actual disk legs. -/

set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM Matrix
open scoped BigOperators

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private def realize {n : ℕ} (x : ℕ → V) (v : Axis n → K) : V := ∑ r, v r • x (r.val + 1)

omit [CharZero K] in
private theorem realize_pair {n : ℕ} (B : LinearMap.BilinForm K V) (x : ℕ → V)
    (u v : Axis n → K) :
    Matrix.toBilin' (of (fun (r s : Axis n) => B (x (r.val + 1)) (x (s.val + 1)))) u v =
      B (realize x u) (realize x v) := by
  simp only [Matrix.toBilin'_apply, of_apply, realize, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

omit [CharZero K] in
private theorem endpoint_null (B : LinearMap.BilinForm K V) {n : ℕ} (k : ℕ → V) (P : V)
    (hn : 4 ≤ n) (hk : ∀ r, 1 ≤ r → r ≤ n - 2 → B (k r) (k r) = 0) (hP : B P P = 0)
    (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r ≤ n) :
    B (DiskSource.endpointLegN K k P n r) (DiskSource.endpointLegN K k P n r) = 0 := by
  by_cases hr : r ≤ n - 2
  · simpa [DiskSource.endpointLegN, hr₁, hr] using hk r hr₁ hr
  · have hsplit : r = n - 1 ∨ r = n := by omega
    simp [DiskSource.endpointLegN, hr, hsplit, hP, smul_eq_mul]

private theorem endpoint_prefix_sum {n : ℕ} (hn : 4 ≤ n) (k : ℕ → V) (P : V)
    (hcons : (∑ r ∈ Finset.Icc 1 (n-2), k r) + P = 0) :
    (∑ r : Axis n, DiskSource.endpointLegN K k P n (r.val + 1)) =
      -DiskSource.endpointLegN K k P n n := by
  let x := DiskSource.endpointLegN K k P n
  have hh : x (n - 1) = (1 / 2 : K) • P := by
    simp [x, DiskSource.endpointLegN, show ¬(n-1 ≤ n-2) by omega]
  have hl : x n = (1 / 2 : K) • P := by
    simp [x, DiskSource.endpointLegN, show ¬ n ≤ n-2 by omega]
  have hIcc : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hout : n - 1 ∉ Finset.Icc 1 (n - 2) := by
    simp only [Finset.mem_Icc]
    omega
  have hi : (∑ r ∈ Finset.Icc 1 (n - 2), x r) = ∑ r ∈ Finset.Icc 1 (n - 2), k r := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [x, DiskSource.endpointLegN, Finset.mem_Icc.mp hr]
  have hhalf : (1 / 2 : K) • P + (1 / 2 : K) • P = P := by
    rw [← add_smul]
    norm_num
  apply eq_neg_of_add_eq_zero_left
  change (∑ r : Axis n, x (r.val + 1)) + x n = 0
  rw [sum_axis_labels, hIcc, Finset.sum_insert hout, hi, hh, hl]
  calc
    _ = (∑ r ∈ Finset.Icc 1 (n-2), k r) + ((1 / 2 : K) • P + (1 / 2 : K) • P) := by abel
    _ = 0 := by rw [hhalf, hcons]

omit [CharZero K] in
private theorem realize_endpoint_leg {n : ℕ} (hn : 4 ≤ n) (k : ℕ → V) (P : V)
    (hsum : (∑ r : Axis n, DiskSource.endpointLegN K k P n (r.val + 1)) =
      -DiskSource.endpointLegN K k P n n) (i : ℕ) :
    realize (DiskSource.endpointLegN K k P n) (chartLeg K n i) = DiskSource.endpointLegN K k P n i := by
  by_cases hi : i = n
  · subst i
    simp only [realize, chartLeg, ite_true, neg_one_smul, Finset.sum_neg_distrib, hsum, neg_neg]
  · by_cases hslot : 1 ≤ i ∧ i < n
    · let d : Axis n := ⟨i - 1, by have := hslot.1; have := hslot.2; omega⟩
      have hd : d.val + 1 = i := by dsimp [d]; omega
      rw [← hd, chartLeg_axis]
      simp [realize, Pi.single_apply, ite_smul]
    · have hslot' (r : Axis n) : i ≠ r.val + 1 := by have := r.isLt; omega
      have hhard : ¬ (1 ≤ i ∧ i ≤ n - 2) := by omega
      have hlast : i ≠ n - 1 := by omega
      simp [realize, chartLeg, hi, hslot', DiskSource.endpointLegN, hhard, hlast]

/-- All entrywise pairings are regular, with their actual endpoint values. -/
theorem endpoint_pairs_regular {n : ℕ} (hn : 4 ≤ n) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (hB : ∀ a b, B a b = B b a)
    (hk : ∀ r, 1 ≤ r → r ≤ n - 2 → B (k r) (k r) = 0) (hP : B P P = 0)
    (hcons : (∑ r ∈ Finset.Icc 1 (n-2), k r) + P = 0)
    (i j : ℕ) : RegularAt (endpointEval n B k P) (Matrix.toBilin' (gram n) (q n i) (q n j))
      (B (DiskSource.endpointLegN K k P n i) (DiskSource.endpointLegN K k P n j)) := by
  let x := DiskSource.endpointLegN K k P n
  let M : Matrix (Axis n) (Axis n) K := of fun r s => B (x (r.val+1)) (x (s.val+1))
  let ev := endpointEval n B k P
  have hs : M.IsSymm := by
    apply Matrix.ext
    intro a b
    exact hB _ _
  have hd (a : Axis n) : M a a = 0 := by
    have ha := a.isLt
    exact endpoint_null B k P hn hk hP _ (by omega) (by omega)
  have hsum : (∑ r : Axis n, x (r.val + 1)) = -x n := endpoint_prefix_sum hn k P hcons
  have ht : (∑ r, ∑ s, M r s) = 0 := by
    calc
      _ = B (∑ r : Axis n, x (r.val + 1)) (∑ s : Axis n, x (s.val + 1)) := by
        simp only [M, Matrix.of_apply, map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      _ = 0 := by
        rw [hsum]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using
          endpoint_null B k P hn hk hP n (by omega) le_rfl
  have hgram : mappedGram ev = M := mappedGram_eq hn M hs hd ht
  have hendpoint : Matrix.toBilin' (mappedGram ev) (chartLeg K n i) (chartLeg K n j) = B (x i) (x j) := by
    rw [hgram]
    exact (realize_pair B x _ _).trans (by
      rw [realize_endpoint_leg hn k P hsum i, realize_endpoint_leg hn k P hsum j])
  refine ⟨twicePair n [i] [j], 2, by rw [map_ofNat]; exact two_ne_zero, ?_, ?_⟩
  · change (algebraMap (Base n) (Func n)) 2 *
      Matrix.toBilin' (mappedGram (algebraMap (Base n) (Func n)))
        (chartLeg (Func n) n i) (chartLeg (Func n) n j) =
          (algebraMap (Base n) (Func n)) (twicePair n [i] [j])
    rw [map_ofNat]
    simpa only [List.map_singleton, List.sum_singleton] using
      (mapped_twicePair (algebraMap (Base n) (Func n)) [i] [j]).symm
  · have h := mapped_twicePair ev [i] [j]
    simp only [List.map_singleton, List.sum_singleton, hendpoint] at h
    simpa only [map_ofNat] using h.symm

end
end PionProjection
