/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-partition-collapse-283-20261002/ActualF4CarrierSupport283.lean`.
Original SHA-256 `d70ddb5e0b041aeaa610f090d3682f49378a1e97f908ef0a6cb830176e2a2da2`. -/
import YMEYM.ActualF4PartitionCollapse283

/-! The linear-infix carrier test equals complete cyclic-interval support.
In particular a wrapped block `suffix J ++ I ++ prefix J` is retained. -/
set_option autoImplicit false

namespace YMEYM.ActualF4PartitionCollapse283
open YMEYM.TensorGenerators275

theorem infix_of_infix_support {I u w : List ℕ} (hI : I ≠ [])
    (hn : w.Nodup) (hi : I <:+: w) (hu : u <:+: w) (hs : I ⊆ u) :
    I <:+: u := by
  obtain ⟨a, c, rfl⟩ := hi
  have hnI : I.Nodup := (List.nodup_append'.1 (List.nodup_append'.1 hn).1).2.1
  have hd : List.Disjoint a I := (List.nodup_append'.1 (List.nodup_append'.1 hn).1).2.2
  have hnRest : (I ++ c).Nodup := by
    have ha : (a ++ (I ++ c)).Nodup := by simpa only [List.append_assoc] using hn
    exact ha.of_append_right
  rw [List.append_assoc, List.infix_append_iff] at hu
  rcases hu with hu | hu | ⟨b, d, rfl, hb, hdpre⟩
  · exact (List.disjoint_left.1 hd (hu.subset (hs (List.head_mem hI)))
      (List.head_mem hI)).elim
  · have hRest : I ++ c ≠ [] := by
      intro h; exact hI (List.append_eq_nil_iff.1 h |>.1)
    have hhead : (I ++ c).head hRest ∈ u := by
      rw [List.head_append_left hI]
      exact hs (List.head_mem hI)
    have hp := List.Nodup.prefix_of_head_mem_of_infix hu hhead hnRest
    exact (List.prefix_of_prefix_length_le (List.prefix_append I c) hp
      (hnI.length_le_of_subset hs)).isInfix
  · have hsd : I ⊆ d := by
      intro x hx
      rcases List.mem_append.1 (hs hx) with hxb | hxd
      · exact (List.disjoint_left.1 hd (hb.subset hxb) hx).elim
      · exact hxd
    have hip := List.prefix_of_prefix_length_le (List.prefix_append I c) hdpre
      (hnI.length_le_of_subset hsd)
    exact hip.isInfix.trans List.infix_append_right

/-- A proper cyclic interval containing every positional label of I contains I
as one unbroken linear infix.  A start strictly inside I would force this interval
to contain both ends of the rotated full word, hence the entire word. -/
theorem cyclic_interval_infix_of_support {I J u : List ℕ} (hI : I ≠ [])
    (hn : (I ++ J).Nodup) (hcyc : ∃ v ∈ rotations (I ++ J), u <:+: v)
    (hproper : u.length < (I ++ J).length) (hs : I ⊆ u) : I <:+: u := by
  obtain ⟨v, hv, hu⟩ := hcyc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  have hne : I ++ J ≠ [] := by intro h; exact hI (List.append_eq_nil_iff.1 h |>.1)
  have hrot : (I ++ J) ~r rotateWord (I ++ J) r :=
    (mem_rotations_iff hne).1 (List.mem_map.2 ⟨r, hr, rfl⟩)
  have hnv := hrot.nodup_iff.1 hn
  by_cases hz : r = 0
  · subst r
    simp only [rotateWord, List.drop_zero, List.take_zero, List.append_nil] at hu
    exact infix_of_infix_support hI hn List.infix_append_left hu hs
  · by_cases hin : r < I.length
    · have hv : rotateWord (I ++ J) r = I.drop r ++ J ++ I.take r := by
        simp only [rotateWord, List.drop_append_of_le_length hin.le,
          List.take_append_of_le_length hin.le]
      have hA : I.drop r ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      have hB : I.take r ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_nil, Nat.min_eq_left hin.le] at this
        omega
      have hvne : rotateWord (I ++ J) r ≠ [] := by
        intro h; have := congrArg List.length h
        rw [length_rotateWord] at this
        have hp := List.length_pos_of_ne_nil hne
        simp only [List.length_nil] at this
        omega
      have hh : (rotateWord (I ++ J) r).head hvne ∈ u := by
        simpa only [hv, List.append_assoc, List.head_append_left hA] using
          hs ((List.drop_sublist r I).subset (List.head_mem hA))
      have ht : (rotateWord (I ++ J) r).getLast hvne ∈ u := by
        simpa only [hv, List.getLast_append_right hB] using
          hs ((List.take_sublist r I).subset (List.getLast_mem hB))
      have he := List.Nodup.eq_of_head_mem_of_getLast_mem_of_infix hu hh ht hnv
      have hl : u.length = (I ++ J).length := by rw [he, length_rotateWord]
      omega
    · have hge : I.length ≤ r := by omega
      have hv : rotateWord (I ++ J) r = J.drop (r - I.length) ++ I ++ J.take (r - I.length) := by
        simp only [rotateWord, List.drop_append, List.take_append,
          List.drop_eq_nil_of_le hge, List.take_of_length_le hge,
          List.nil_append, List.append_assoc]
      have hi : I <:+: rotateWord (I ++ J) r := by
        rw [hv]
        exact List.infix_append _ _ _
      exact infix_of_infix_support hI hnv hi hu hs

theorem carrier_iff_full_support {I J : List ℕ} {bs : List (List ℕ)}
    (hI : I ≠ []) (hn : (I ++ J).Nodup) (hb : bs ∈ fourBlockings (I ++ J)) :
    carrier I bs ↔ ∃ b ∈ bs, I ⊆ b := by
  have hl := (mem_fourBlockings_iff.1 hb).1
  rw [carrier_iff hl]
  constructor
  · rintro ⟨b, hmem, hi⟩
    exact ⟨b, hmem, hi.subset⟩
  · rintro ⟨b, hmem, hs⟩
    obtain ⟨v, hv, c, hc, rfl⟩ := by
      simpa only [fourBlockings, List.mem_flatMap, List.mem_map] using hb
    obtain ⟨hbi, s, hsc, hbl⟩ := YMEYM.TensorSpecialization281.mem_blocksOf v c b hmem
    have hsbound := YMEYM.TensorSpecialization281.compositions_bound _ 4 c hc s hsc
    refine ⟨b, hmem, cyclic_interval_infix_of_support hI hn ?_ ?_ hs⟩
    · exact ⟨v, hv, hbi⟩
    · omega

end YMEYM.ActualF4PartitionCollapse283
