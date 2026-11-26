import YMEYM.ActualYMCovariant20261003
import YMEYM.F4RowInterface20261003
import YMEYM.TensorWardF4285Blocks
import YMEYM.ActualVectorCyclic283YM
import YMEYM.CayleyRowIdentity
import YMEYM.RootOffshellCompletion20261002
import YMEYM.RootVectorInsertion20261002
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Gauge

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMRowReroot20261003.lean`.
Original SHA-256 `37eb9a248eefe47011a582f15ba4621f3178827ae2d48a778a499d01092912d7`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMRowReroot20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285
open F4RowInterface20261003 ActualVectorCyclic283 RootVectorInsertion20261002
open ActualYMCovariant20261003 CayleyRowIdentity RootOffshellCompletion20261002

def rowOrderAt (W : List ℕ) (a b r : ℕ) : List ℕ :=
  W.take r ++ a :: (W.drop r ++ [b])

theorem rowOrderAt_eq (W : List ℕ) (a b r : ℕ) :
    rowOrderAt W a b r = W.take r ++ a :: W.drop r ++ [b] := by
  simp only [rowOrderAt, List.append_assoc, List.cons_append]

theorem rowOrderAt_length (W : List ℕ) (a b r : ℕ) :
    (rowOrderAt W a b r).length = W.length + 2 := by
  simp only [rowOrderAt, List.length_append, List.length_cons, List.length_nil,
    List.length_take, List.length_drop]
  omega

theorem rowOrderAt_perm (W : List ℕ) (a b r : ℕ) :
    (rowOrderAt W a b r).Perm (a :: b :: W) := by
  unfold rowOrderAt
  calc
    (W.take r ++ a :: (W.drop r ++ [b])).Perm (a :: (W.take r ++ W.drop r ++ [b])) := by
      simpa only [List.append_assoc] using
        (@List.perm_middle ℕ a (W.take r) (W.drop r ++ [b]))
    _ = a :: (W ++ [b]) := by rw [List.take_append_drop]
    (a :: (W ++ [b])).Perm (a :: b :: W) := List.Perm.cons a (@List.perm_append_comm ℕ W [b])

theorem rowOrderAt_mom {K σ : Type*} [Field K] [Fintype σ]
    (p : ℕ → σ → K) (W : List ℕ) (a b r : ℕ) :
    mom p (rowOrderAt W a b r) = mom p (a :: b :: W) :=
  ((rowOrderAt_perm W a b r).map p).sum_eq

theorem rowOrderAt_rotate (W : List ℕ) (a b : ℕ) {r : ℕ} (hr : r ≤ W.length) :
    (rowOrderAt W a b r).rotate (r + 1) = rotateWord (W ++ [b]) r ++ [a] := by
  have heq : rowOrderAt W a b r = (W.take r ++ [a]) ++ (W.drop r ++ [b]) := by
    simp only [rowOrderAt, List.append_assoc, List.singleton_append]
  have hlen : (W.take r ++ [a]).length = r + 1 := by simp [Nat.min_eq_left hr]
  rw [heq, ← hlen, List.rotate_append_length_eq]
  simp only [rotateWord, List.drop_append_of_le_length hr, List.take_append_of_le_length hr,
    List.append_assoc]

variable {K σ : Type*} [Field K] [Fintype σ]

theorem rowRegular_hard_block {G : Matrix σ σ K} {p : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (hreg : RowRegular G p a b W)
    {r : ℕ} (hr : r ≤ W.length) {v : List ℕ}
    (hv : v <:+: rotateWord (W ++ [b]) r) (hv2 : 2 ≤ v.length)
    (hvlen : v.length ≤ W.length) : dot G (mom p v) (mom p v) ≠ 0 := by
  have hc : (W.take r, W.drop r) ∈ cuts W := mem_cuts.mpr (List.take_append_drop r W)
  have hi : v <:+: (rowOrderAt W a b r).rotate (r + 1) := by
    rw [rowOrderAt_rotate W a b hr]
    exact hv.trans ⟨[], [a], by simp⟩
  have hh := hreg (W.take r, W.drop r) hc (r + 1) v
  apply hh _ hv2 hvlen
  simpa only [rowOrderAt_eq] using hi

theorem actual_row_reroot {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) :
    ymAmp G p e (rowOrderAt W a b r) =
      dot G (numer G p e (rotateWord (W ++ [b]) r)) (e a) := by
  rcases h with ⟨hG, _, hk, he, hP, hreg⟩
  have hrot := ymAmp_rotate hG p e (rowOrderAt W a b r)
    (fun i hi => hk i ((rowOrderAt_perm W a b r).mem_iff.mp hi))
    (fun i hi => he i ((rowOrderAt_perm W a b r).mem_iff.mp hi))
    ((rowOrderAt_mom p W a b r).trans hP)
    (by
      intro s v hv hv2 hvlen
      have hc : (W.take r, W.drop r) ∈ cuts W := mem_cuts.mpr (List.take_append_drop r W)
      exact hreg (W.take r, W.drop r) hc s v
        (by simpa only [rowOrderAt_eq] using hv) hv2
        (by rw [rowOrderAt_length] at hvlen; omega))
    (r + 1)
  rw [rowOrderAt_rotate W a b hr, ymAmp_append_root] at hrot
  exact hrot.symm

theorem actual_ymRowMoment_cyclic (degree : ℕ) {G : Matrix σ σ K}
    {p e : ℕ → σ → K} {a b : ℕ} {W : List ℕ}
    (h : RowHypotheses G p e a b W) :
    ymRowMoment degree G p e a b W =
      ((List.range (W ++ [b]).length).map fun r =>
        phase G p a ((W ++ [b]).take r) ^ degree *
          dot G (numer G p e (rotateWord (W ++ [b]) r)) (e a)).sum := by
  rw [ymRowMoment, cuts_eq_positions]
  simp only [List.map_map, Function.comp_def, List.length_append, List.length_singleton]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrl : r ≤ W.length := by have := List.mem_range.mp hr; omega
  rw [List.take_append_of_le_length hrl]
  congr 1
  simpa only [rowOrderAt_eq] using actual_row_reroot h hrl

omit [Fintype σ] in
/-- Momentum of every cyclic hard word is the negative inserted momentum. -/
theorem hardRow_mom (p : ℕ → σ → K) (a b : ℕ) (W : List ℕ)
    (hP : mom p (a :: b :: W) = 0) (r : ℕ) :
    mom p (rotateWord (W ++ [b]) r) = -p a := by
  have hrot : mom p (rotateWord (W ++ [b]) r) = mom p (W ++ [b]) :=
    ((rotateWord_perm (W ++ [b]) r).map p).sum_eq
  rw [hrot, mom_append, mom_singleton]
  simp only [mom_cons] at hP
  ext i
  have hp := congrFun hP i
  simp only [Pi.add_apply, Pi.zero_apply] at hp
  simp only [Pi.add_apply, Pi.neg_apply]
  linear_combination hp

theorem hardRow_letter_mem (W : List ℕ) (a b r i : ℕ)
    (hi : i ∈ rotateWord (W ++ [b]) r) : i ∈ a :: b :: W := by
  have hm := (rotateWord_perm (W ++ [b]) r).mem_iff.mp hi
  rcases List.mem_append.mp hm with hiW | hiB
  · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hiW)
  · have hib : i = b := List.mem_singleton.mp hiB
    subst i
    simp

theorem actual_hard_block_eom {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) {v : List ℕ}
    (hv : v <:+: rotateWord (W ++ [b]) r) (hne : v ≠ [])
    (hvlen : v.length ≤ W.length) :
    divergenceWith G p (current G p e) v = 0 := by
  rcases h with ⟨hG, _, hk, he, _, hreg⟩
  apply actual_covariant_eom hG p e hne
  · exact fun i hi => hk i (hardRow_letter_mem W a b r i (hv.subset hi))
  · exact fun i hi => he i (hardRow_letter_mem W a b r i (hv.subset hi))
  · intro t htv ht2
    exact rowRegular_hard_block hreg hr (htv.trans hv) ht2
      (le_trans htv.length_le hvlen)

theorem actual_hard_root_divergence {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W)
    {r : ℕ} (hr : r ≤ W.length) :
    divergenceWith G p (current G p e) (rotateWord (W ++ [b]) r) =
      numer G p e (rotateWord (W ++ [b]) r) := by
  rcases h with ⟨hG, hW, hk, he, hP, hreg⟩
  apply actual_amputated_divergence hG p e
  · intro hn
    have hlen := length_rotateWord (W ++ [b]) r
    rw [hn] at hlen
    simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
    omega
  · exact fun i hi => hk i (hardRow_letter_mem W a b r i hi)
  · exact fun i hi => he i (hardRow_letter_mem W a b r i hi)
  · intro v hv hv2 hvlen
    apply rowRegular_hard_block hreg hr hv hv2
    rw [length_rotateWord] at hvlen
    simp only [List.length_append, List.length_singleton] at hvlen
    omega
  · rw [hardRow_mom p a b W hP r, dot_neg_left, dot_neg_right, neg_neg]
    exact hk a (by simp)

end YMEYM.ActualYMRowReroot20261003

