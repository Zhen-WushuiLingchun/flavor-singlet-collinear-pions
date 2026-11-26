import YMEYM.ActualYMWordDifferential20261003
import YMEYM.TensorWardF4285Blocks
import YMEYM.CayleyShuffleSplits
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Gauge
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMTwistedCyclic20261003.lean`.
Original SHA-256 `e0dbd09948947b4a8ad7e06db7595de6deb9bbb8e7359112b0d2dbfcf8e3316f`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMTwistedCyclic20261003

open TensorGenerators275 TensorWardYM282 TensorWardF4285
open ActualYMWordDifferential20261003

variable {K : Type*} [CommRing K]

theorem prefix_advance (wt : ℕ → K) (c : List ℕ)
    (htotal : wordWeight wt c = 0) {r t : ℕ}
    (hr : r < c.length) (ht : t ≤ c.length) :
    wordWeight wt (c.take ((r + t) % c.length)) =
      wordWeight wt (c.take r) + wordWeight wt ((rotateWord c r).take t) := by
  by_cases hwrap : r + t < c.length
  · rw [Nat.mod_eq_of_lt hwrap, List.take_add, wordWeight_append]
    congr 1
    unfold rotateWord
    rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · have hmod : (r + t) % c.length = r + t - c.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlen : (c.drop r).length ≤ t := by simp only [List.length_drop]; omega
    have hd : r + t - c.length ≤ r := by omega
    have hsum : wordWeight wt (c.take r) + wordWeight wt (c.drop r) = 0 := by
      rw [← wordWeight_append, List.take_append_drop, htotal]
    rw [hmod]
    unfold rotateWord
    rw [List.take_append, List.take_of_length_le hlen, List.length_drop, List.take_take,
      show min (t - (c.length - r)) r = r + t - c.length by omega, wordWeight_append]
    linear_combination -hsum

theorem cyclic_moment2_exchange (degree : ℕ) (wt : ℕ → K) (c : List ℕ)
    (htotal : wordWeight wt c = 0) (f : List ℕ → List ℕ → K) :
    ((List.range c.length).map fun r =>
      wordWeight wt (c.take r) ^ degree * sum2 (rotateWord c r) f).sum =
    ((List.range c.length).map fun r => sum2 (rotateWord c r) fun x y =>
      (wordWeight wt (c.take r) + wordWeight wt x) ^ degree * f y x).sum := by
  simp only [sum2_eq_range, length_rotateWord, list_sum_range_eq, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((x.1 + x.2 + 1) % c.length, c.length - 2 - x.2))
    (fun x => ((x.1 + x.2 + 1) % c.length, c.length - 2 - x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    refine Prod.ext ?_ ?_
    · show ((r + k + 1) % c.length + (c.length - 2 - k) + 1) % c.length = r
      rw [Nat.add_assoc, Nat.mod_add_mod,
        show r + k + 1 + (c.length - 2 - k + 1) = r + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · show c.length - 2 - (c.length - 2 - k) = k
      omega
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    refine Prod.ext ?_ ?_
    · show ((r + k + 1) % c.length + (c.length - 2 - k) + 1) % c.length = r
      rw [Nat.add_assoc, Nat.mod_add_mod,
        show r + k + 1 + (c.length - 2 - k + 1) = r + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · show c.length - 2 - (c.length - 2 - k) = k
      omega
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    have hlen : ((rotateWord c r).drop (k + 1)).length = c.length - 2 - k + 1 := by
      rw [List.length_drop, length_rotateWord]
      omega
    have hphase := prefix_advance wt c htotal hr (t := k + 1) (by omega)
    have hsplit : wordWeight wt ((rotateWord c r).take (k + 1)) +
        wordWeight wt ((rotateWord c r).drop (k + 1)) = 0 := by
      rw [← wordWeight_append, List.take_append_drop]
      exact ((rotateWord_perm c r).map wt).sum_eq.trans htotal
    have hphase' : wordWeight wt (c.take ((r + k + 1) % c.length)) +
        wordWeight wt ((rotateWord c r).drop (k + 1)) = wordWeight wt (c.take r) := by
      rw [show r + k + 1 = r + (k + 1) by omega]
      linear_combination hphase + hsplit
    change wordWeight wt (c.take r) ^ degree *
        f ((rotateWord c r).take (k + 1)) ((rotateWord c r).drop (k + 1)) =
      (wordWeight wt (c.take ((r + k + 1) % c.length)) +
        wordWeight wt ((rotateWord c ((r + k + 1) % c.length)).take (c.length - 2 - k + 1))) ^ degree *
      f ((rotateWord c ((r + k + 1) % c.length)).drop (c.length - 2 - k + 1))
        ((rotateWord c ((r + k + 1) % c.length)).take (c.length - 2 - k + 1))
    rw [rotateWord_shift hr (by omega), List.drop_left' hlen, List.take_left' hlen, hphase']

end YMEYM.ActualYMTwistedCyclic20261003

