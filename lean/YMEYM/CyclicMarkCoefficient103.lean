import YMEYM.CyclicCutLengths103

/-! The literal cyclic fourfold Cauchy coefficient is the positive four-mark
sum. The proof reindexes both the four nonempty cuts and the positional
rotation; it does not identify equal-valued repeated letters. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.CyclicGradient103
noncomputable section
open ChiralAction
open scoped Fin.NatCast Fin.CommRing

variable {α K : Type*} [CommSemiring K]
variable (H : List α) [NeZero H.length]

theorem rotate_fin_add (j : Fin H.length) (o : ℕ) :
    H.rotate ((j + (o : Fin H.length)).val) =
      (H.rotate j.val).rotate o := by
  rw [List.rotate_rotate]
  rw [Fin.val_add, Fin.val_natCast]
  simp only [Nat.add_mod_mod, List.rotate_mod]

theorem segment_rotate_eq_markSegment (j : Fin H.length) (o l : ℕ)
    (ho : o + l ≤ H.length) (hl : l < H.length) :
    segment (H.rotate j.val) o l =
      markSegment H (j + (o : Fin H.length))
        (j + ((o + l : ℕ) : Fin H.length)) := by
  have hend : j + ((o + l : ℕ) : Fin H.length) =
      j + (o : Fin H.length) + (l : Fin H.length) := by
    push_cast
    ring
  rw [markSegment, hend, gap_add H.length _ l hl,
    rotate_fin_add H j o]
  have hr : (H.rotate j.val).rotate o =
      (H.rotate j.val).drop o ++ (H.rotate j.val).take o :=
    List.rotate_eq_drop_append_take (by simpa using (show o ≤ H.length by omega))
  rw [hr]
  simp only [segment]
  rw [List.take_append_of_le_length]
  simp only [List.length_drop, List.length_rotate]
  omega

theorem lengthWeight_eq_markedWeight (L : List α → K)
    (j : Fin H.length) {k : FourLengths}
    (hk : k ∈ lengths4 H.length) :
    lengthWeight L (H.rotate j.val) k =
      markedWeight H L (marksOfLengths H.length j k) := by
  obtain ⟨a,b,c,d⟩ := k
  rw [mem_lengths4_iff] at hk
  obtain ⟨ha,hb,hc,hd,hs⟩ := hk
  have h1 := segment_rotate_eq_markSegment H j 0 a (by omega) (by omega)
  have h2 := segment_rotate_eq_markSegment H j a b (by omega) (by omega)
  have h3 := segment_rotate_eq_markSegment H j (a+b) c (by omega) (by omega)
  have h4 := segment_rotate_eq_markSegment H j (a+b+c) d (by omega) (by omega)
  simp only [lengthWeight, fourParts, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one,
    markedWeight, marksOfLengths]
  simp only [zero_add] at h1
  rw [h1]
  have he2 : j + ((a+b : ℕ) : Fin H.length) =
      j + (a : Fin H.length) + (b : Fin H.length) := by push_cast; ring
  rw [he2] at h2
  rw [h2]
  have he3a : j + ((a+b : ℕ) : Fin H.length) =
      j + (a : Fin H.length) + (b : Fin H.length) := by push_cast; ring
  have he3b : j + ((a+b+c : ℕ) : Fin H.length) =
      j + (a : Fin H.length) + (b : Fin H.length) + (c : Fin H.length) := by
    push_cast; ring
  rw [he3a,he3b] at h3
  rw [h3]
  have he4a : j + ((a+b+c : ℕ) : Fin H.length) =
      j + (a : Fin H.length) + (b : Fin H.length) + (c : Fin H.length) := by
    push_cast; ring
  have he4b : j + ((a+b+c+d : ℕ) : Fin H.length) = j := by
    rw [hs, Fin.natCast_self, add_zero]
  rw [he4a,he4b] at h4
  rw [h4]
  simp only [Fin.natCast_zero, add_zero]
  ring

theorem cyclicCoeff_four_eq_marks (L : List α → K) :
    cyclicCoeff 4 L H =
      ∑ p ∈ positiveMarks H.length, markedWeight H L p := by
  have hcyc : cyclicCoeff 4 L H =
      ∑ j : Fin H.length,
        ∑ k ∈ lengths4 H.length, lengthWeight L (H.rotate j.val) k := by
    simp only [cyclicCoeff]
    change (∑ j ∈ Finset.range H.length, cauchyCoeff 4 L (H.rotate j)) = _
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => cauchyCoeff 4 L (H.rotate j)) H.length]
    apply Finset.sum_congr rfl
    intro j _
    rw [cauchyCoeff_four_eq_lengths]
    simp
  rw [hcyc]
  have hprod : (∑ j : Fin H.length,
        ∑ k ∈ lengths4 H.length, lengthWeight L (H.rotate j.val) k) =
      ∑ x ∈ ((Finset.univ : Finset (Fin H.length)) ×ˢ lengths4 H.length),
        markedWeight H L (marksOfLengths H.length x.1 x.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k hk
    exact lengthWeight_eq_markedWeight H L j hk
  rw [hprod]
  exact sum_lengths4_eq_marks H.length (markedWeight H L)

end
end YMEYM.CyclicGradient103
