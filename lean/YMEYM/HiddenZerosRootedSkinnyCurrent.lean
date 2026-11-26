import YMEYM.HiddenZerosRootedSkinnyGeometry
import YMEYM.QTDSQuarticBridge131

/-! The ordinary source-rooted quartic current vanishes if it contains the marked X leg
as part of a proper, non-singleton block on the skinny locus. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open YMEYM.QTDSQuarticAction238 YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131
open YMEYM.QTDSQuarticTreeSum237

noncomputable section

private theorem JQ_branch {K : Type*} [Field K] {r : ℕ} (s : Fin r → Fin r → K)
    (im : K) (pol : Bool) (w : List (Fin r)) (hlen : w.length ≠ 1) :
    JQ r s im pol w = quarticActionPropagator (gmat r s) im (vec K r w) (!pol) *
      ((triples w).map fun t =>
        quarticActionVertex (gmat r s) im
            [vec K r t.1, vec K r t.2.1, vec K r t.2.2] (!pol) *
          JQ r s im pol t.1 * JQ r s im (!pol) t.2.1 * JQ r s im pol t.2.2).sum := by
  have h : (vec K r w).length ≠ 1 := by simpa [vec] using hlen
  cases pol
  · simpa only [JQ, Bool.false_eq_true, Bool.not_false, ite_false, ite_true, vec, triples_map,
      List.map_map, Function.comp_def] using quarticCurrents_snd_eq (gmat r s) im (vec K r w) h
  · simpa only [JQ, Bool.false_eq_true, Bool.not_true, ite_false, ite_true, vec, triples_map,
      List.map_map, Function.comp_def] using quarticCurrents_fst_eq (gmat r s) im (vec K r w) h

private theorem JQ_even {K : Type*} [Field K] {r : ℕ} (s : Fin r → Fin r → K)
    (im : K) (pol : Bool) (w : List (Fin r)) (hlen : w.length % 2 = 0) :
    JQ r s im pol w = 0 := by
  have h := quarticCurrents_even (gmat r s) im (vec K r w) (by simpa [vec] using hlen)
  cases pol <;> simp [JQ, h]

private theorem singleton_of_marked {r : ℕ} (i : Fin r) (b : List (Fin r))
    (hi : i ∈ b) (hlen : b.length = 1) : b = [i] := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.mem_singleton] at hi
  rw [hi]

private abbrev positive (offset : ℕ) : Bool := decide (offset % 2 = 0)

private theorem positive_odd (offset n : ℕ) (h : n % 2 = 1) :
    positive (offset + n) = !positive offset := by
  simpa [positive, altBit, h] using decide_parity offset 0 (by decide) n

/-- Induct on the ordinary quartic current. When the marked pion is reached, its other X leg
either lies across a nonempty sibling block or is the parent momentum of a block containing
both neighbours. In each case the actual quartic numerator vanishes. -/
theorem marked_quartic_current_zero {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1) (i : Fin r) (ev : r % 2 = 0)
    (table : IsTable r s) (ski : Skinny r s i) (start : ℕ) (pre w post : List (Fin r))
    (word : (cyc r i.val).rotate start = pre ++ w ++ post)
    (proper : 0 < pre.length + post.length) (mark : i ∈ w) (len : w.length ≠ 1) :
    JQ r s im (decide ((start + pre.length) % 2 = 0)) w = 0 := by
  have gs : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  suffices proof : ∀ n : ℕ, ∀ (pre w post : List (Fin r)),
      w.length = n → (cyc r i.val).rotate start = pre ++ w ++ post →
      0 < pre.length + post.length → i ∈ w → w.length ≠ 1 →
      JQ r s im (positive (start + pre.length)) w = 0 from
    proof w.length pre w post rfl word proper mark len
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pre w post hn word proper mark len
    let pol := positive (start + pre.length)
    change JQ r s im pol w = 0
    rw [JQ_branch s im pol w len]
    suffices terms : ∀ t ∈ triples w,
        quarticActionVertex (gmat r s) im
            [vec K r t.1, vec K r t.2.1, vec K r t.2.2] (!pol) *
          JQ r s im pol t.1 * JQ r s im (!pol) t.2.1 * JQ r s im pol t.2.2 = 0 by
      rw [List.sum_eq_zero (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        exact terms t ht), mul_zero]
    rintro ⟨L, M, R⟩ ht
    obtain ⟨hL, hM, hR, cat⟩ := mem_triples_iff.mp ht
    change L ≠ [] at hL
    change M ≠ [] at hM
    change R ≠ [] at hR
    change L ++ M ++ R = w at cat
    have lp := List.length_pos_iff.mpr hL
    have mp := List.length_pos_iff.mpr hM
    have rp := List.length_pos_iff.mpr hR
    have ns : L.length + M.length + R.length = n := by
      simpa only [List.length_append, hn] using congrArg List.length cat
    have full : (cyc r i.val).rotate start = pre ++ L ++ M ++ R ++ post := by
      simpa only [← cat, List.append_assoc] using word
    have hits : i ∈ L ∨ i ∈ M ∨ i ∈ R := by
      simpa only [← cat, List.mem_append, or_assoc] using mark
    rcases Nat.mod_two_eq_zero_or_one L.length with l0 | l1
    · simp [JQ_even s im pol L l0]
    rcases Nat.mod_two_eq_zero_or_one M.length with m0 | m1
    · simp [JQ_even s im (!pol) M m0]
    have polM : positive (start + (pre ++ L).length) = !pol := by
      simpa only [pol, List.length_append, ← Nat.add_assoc] using
        positive_odd (start + pre.length) L.length l1
    have polR : positive (start + (pre ++ L ++ M).length) = pol := by
      have par : (start + (pre ++ L ++ M).length) % 2 = (start + pre.length) % 2 := by
        simp only [List.length_append]
        omega
      change decide ((start + (pre ++ L ++ M).length) % 2 = 0) =
        decide ((start + pre.length) % 2 = 0)
      rw [par]
    rcases hits with mL | mM | mR
    · by_cases single : L.length = 1
      · have eq := singleton_of_marked i L mL single
        subst L
        have markL : pol = true := by
          have even := marked_singleton_even i start pre (M ++ R ++ post)
            (by simpa only [List.append_assoc] using full) ev
          simp [pol, positive, even]
        have row := skinny_row_right s i ski start pre M R post full hM proper
        have vertex : quarticActionVertex (gmat r s) im
            [vec K r [i], vec K r M, vec K r R] false = 0 := by
          rw [quarticActionVertex_plus_kernel gs him]
          have h := (skinny_pairing_row s i R).trans row
          change 2 * Matrix.toBilin' (gmat r s) (leg K r i) (CayleyTrees.total (vec K r R)) = 0 at h
          simp only [vec, List.map_cons, List.map_nil, CayleyTrees.total, List.sum_singleton] at h ⊢
          linear_combination -h
        simp [markL, vertex]
      · have current : JQ r s im pol L = 0 :=
          ih L.length (by omega) pre L (M ++ R ++ post) rfl
            (by simpa only [List.append_assoc] using full)
            (by simp only [List.length_append]; omega) mL single
        simp [current]
    · by_cases single : M.length = 1
      · have eq := singleton_of_marked i M mM single
        subst M
        have markM : (!pol) = true := by
          rw [← polM]
          have even := marked_singleton_even i start (pre ++ L) (R ++ post)
            (by simpa only [List.append_assoc] using full) ev
          simp only [positive, even, decide_true]
        have row := skinny_row_internal s i ski start pre L R post
          (by simpa only [List.append_assoc] using full) hL hR
        have vertex : quarticActionVertex (gmat r s) im
            [vec K r L, vec K r [i], vec K r R] true = 0 := by
          rw [quarticActionVertex_minus_kernel gs him]
          have h := (skinny_pairing_row s i (L ++ [i] ++ R)).trans row
          change 2 * Matrix.toBilin' (gmat r s) (leg K r i)
            (CayleyTrees.total (vec K r (L ++ [i] ++ R))) = 0 at h
          simpa only [vec, List.map_append, List.map_cons, List.map_nil, CayleyTrees.total,
            List.sum_singleton] using h
        simp [markM, vertex]
      · have current := ih M.length (by omega) (pre ++ L) M (R ++ post) rfl
          (by simpa only [List.append_assoc] using full)
          (by simp only [List.length_append]; omega) mM single
        rw [polM] at current
        simp [current]
    · by_cases single : R.length = 1
      · have eq := singleton_of_marked i R mR single
        subst R
        have markR : pol = true := by
          rw [← polR]
          have even := marked_singleton_even i start (pre ++ L ++ M) post full ev
          simp only [positive, even, decide_true]
        have row := skinny_row_left s i ski start pre L M post full hM proper
        have vertex : quarticActionVertex (gmat r s) im
            [vec K r L, vec K r M, vec K r [i]] false = 0 := by
          rw [quarticActionVertex_plus_kernel gs him, metric_bilin_symm gs]
          have h := (skinny_pairing_row s i L).trans row
          change 2 * Matrix.toBilin' (gmat r s) (leg K r i) (CayleyTrees.total (vec K r L)) = 0 at h
          simp only [vec, List.map_cons, List.map_nil, CayleyTrees.total, List.sum_singleton] at h ⊢
          linear_combination -h
        simp [markR, vertex]
      · have current := ih R.length (by omega) (pre ++ L ++ M) R post rfl full
          (by simp only [List.length_append]; omega) mR single
        rw [polR] at current
        simp [current]

end
end PionProjection.HiddenZeros
