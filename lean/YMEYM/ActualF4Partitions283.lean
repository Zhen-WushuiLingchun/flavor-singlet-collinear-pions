/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-partition-collapse-283-20261002/ActualF4Partitions283.lean`.
Original SHA-256 `9a7f21f67e71e269f4629b7a86b4ac3b6dfc103bad64b024de0e325b653f5d4b`. -/
import YMEYM.TensorSpecialization281Rel

/-! Exact structural dictionary for the literal component-275 enumerator.
No new partition enumerator or physical amplitude law is an input. -/
set_option autoImplicit false

namespace YMEYM.ActualF4PartitionCollapse283
open YMEYM.TensorGenerators275

theorem length_le_sum_positive (c : List ℕ) (hp : ∀ s ∈ c, 0 < s) :
    c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons s c ih =>
    have hs := hp s List.mem_cons_self
    have ht := ih (fun t ht => hp t (List.mem_cons_of_mem s ht))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem mem_compositions_iff : ∀ (n k : ℕ) (c : List ℕ),
    c ∈ compositions n k ↔
      0 < k ∧ c.length = k ∧ c.sum = n ∧ ∀ s ∈ c, 0 < s
  | n, 0, c => by simp [compositions]
  | n, 1, c => by
    rw [compositions]
    split_ifs with hn
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp [hn]
      · rintro ⟨_, hl, hs, _⟩
        rcases c with _ | ⟨a, t⟩
        · simp at hl
        · have ht : t = [] := by simpa using hl
          subst ht
          simpa using hs
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, _, hs, hp⟩
      have hc := length_le_sum_positive c hp
      omega
  | n, k + 2, c => by
    rw [compositions]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, t, ht, rfl⟩
      obtain ⟨_, hl, hs, hp⟩ := (mem_compositions_iff _ _ _).1 ht
      refine ⟨by omega, by simp [hl], ?_, ?_⟩
      · simp only [List.sum_cons]; omega
      · intro s hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · omega
        · exact hp s hmem
    · rintro ⟨_, hl, hs, hp⟩
      rcases c with _ | ⟨a, t⟩
      · simp at hl
      · have ha := hp a List.mem_cons_self
        have htp : ∀ s ∈ t, 0 < s := fun s ht => hp s (List.mem_cons_of_mem a ht)
        have hts := length_le_sum_positive t htp
        simp only [List.length_cons, List.sum_cons] at hl hs
        refine ⟨a - 1, by omega, t, ?_, ?_⟩
        · apply (mem_compositions_iff _ _ _).2
          exact ⟨by omega, by omega, by omega, htp⟩
        · congr 1; omega

theorem compositions_nodup : ∀ n k : ℕ, (compositions n k).Nodup
  | _, 0 => by simp [compositions]
  | n, 1 => by simp [compositions]; split <;> simp
  | n, k + 2 => by
    rw [compositions, List.nodup_flatMap]
    constructor
    · intro j _
      exact (compositions_nodup _ _).map (fun _ _ h => List.cons.inj h |>.2)
    · apply (show (List.range (n + 1 - (k + 2))).Nodup from List.nodup_range).imp
      intro j l hne
      apply List.disjoint_left.2
      intro c hc hd
      obtain ⟨a, _, ha⟩ := List.mem_map.1 hc
      obtain ⟨b, _, hb⟩ := List.mem_map.1 hd
      have hj := List.cons.inj (ha.trans hb.symm) |>.1
      exact hne (by omega)

theorem blocksOf_map_length (w c : List ℕ) (hs : c.sum = w.length) :
    (blocksOf w c).map List.length = c := by
  induction c generalizing w with
  | nil => rfl
  | cons s c ih =>
    simp only [List.sum_cons] at hs
    have hle : s ≤ w.length := by omega
    simp only [blocksOf, List.map_cons, List.length_take, Nat.min_eq_left hle]
    congr 1
    apply ih
    simp only [List.length_drop]
    omega

theorem blocksOf_flatten (w c : List ℕ) (hs : c.sum = w.length) :
    (blocksOf w c).flatten = w := by
  induction c generalizing w with
  | nil => simpa [blocksOf] using hs.symm
  | cons s c ih =>
    simp only [List.sum_cons] at hs
    have ht : c.sum = (w.drop s).length := by simp; omega
    simp only [blocksOf, List.flatten_cons, ih _ ht]
    exact List.take_append_drop s w

theorem blocksOf_reconstruct (bs : List (List ℕ)) :
    blocksOf bs.flatten (bs.map List.length) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simpa [blocksOf] using congrArg (List.cons b) ih

theorem mem_rotations_iff {w v : List ℕ} (hw : w ≠ []) :
    v ∈ rotations w ↔ w ~r v := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    have hlt := List.mem_range.1 hr
    refine ⟨r, ?_⟩
    exact List.rotate_eq_drop_append_take (by omega)
  · rintro ⟨r, rfl⟩
    have hp : 0 < w.length := List.length_pos_of_ne_nil hw
    refine List.mem_map.2 ⟨r % w.length, List.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
    rw [rotateWord, ← List.rotate_eq_drop_append_take (Nat.mod_lt _ hp).le,
      List.rotate_mod]

theorem length_rotateWord (w : List ℕ) (r : ℕ) : (rotateWord w r).length = w.length := by
  simp only [rotateWord, List.length_append, List.length_drop, List.length_take]
  omega

theorem rotations_nodup {w : List ℕ} (hw : w.Nodup) : (rotations w).Nodup := by
  apply (show (List.range w.length).Nodup from List.nodup_range).map_on
  intro r hr s hs he
  have hrl := List.mem_range.1 hr
  have hsl := List.mem_range.1 hs
  have hne : w ≠ [] := by intro hz; simp [hz] at hrl
  have he' : w.rotate r = w.rotate s := by
    simpa [rotateWord, List.rotate_eq_drop_append_take hrl.le,
      List.rotate_eq_drop_append_take hsl.le] using he
  have hm := hw.rotate_congr hne r s he'
  simpa [Nat.mod_eq_of_lt hrl, Nat.mod_eq_of_lt hsl] using hm

theorem mem_fourBlockings_iff {w : List ℕ} {bs : List (List ℕ)} :
    bs ∈ fourBlockings w ↔
      bs.length = 4 ∧ (∀ b ∈ bs, b ≠ []) ∧ w ~r bs.flatten := by
  constructor
  · intro h
    obtain ⟨v, hv, c, hc, rfl⟩ := by
      simpa only [fourBlockings, List.mem_flatMap, List.mem_map] using h
    obtain ⟨_, hl, hs, hp⟩ := (mem_compositions_iff _ _ _).1 hc
    have hvl : v.length = w.length := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
      exact length_rotateWord w r
    have hmap := blocksOf_map_length v c (hs.trans hvl.symm)
    have hlen : (blocksOf v c).length = 4 := by
      have := congrArg List.length hmap
      simpa [hl] using this
    refine ⟨hlen, ?_, ?_⟩
    · intro b hb hz
      have hbc : b.length ∈ c := hmap ▸ List.mem_map_of_mem hb
      have hbpos := hp b.length hbc
      simp [hz] at hbpos
    · rw [blocksOf_flatten v c (hs.trans hvl.symm)]
      apply (mem_rotations_iff (by intro hz; simp [hz, rotations] at hv)).1 hv
  · rintro ⟨hl, hp, hr⟩
    have hne : w ≠ [] := by
      intro hz
      have hbs : bs.flatten = [] := (List.isRotated_nil_iff.1 (hz ▸ hr.symm))
      cases bs with
      | nil => simp at hl
      | cons b bs =>
        have hb : b = [] :=
          ((List.append_eq_nil_iff).1 (show b ++ bs.flatten = [] from hbs)).1
        exact hp b List.mem_cons_self hb
    have hc : bs.map List.length ∈ compositions w.length 4 := by
      apply (mem_compositions_iff _ _ _).2
      refine ⟨by decide, by simp [hl], ?_, ?_⟩
      · simpa only [List.length_flatten] using hr.perm.length_eq.symm
      · intro s hs
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
        exact List.length_pos_of_ne_nil (hp b hb)
    apply List.mem_flatMap.2
    refine ⟨bs.flatten, (mem_rotations_iff hne).2 hr, ?_⟩
    exact List.mem_map.2 ⟨bs.map List.length, hc, blocksOf_reconstruct bs⟩

theorem fourBlockings_nodup {w : List ℕ} (hw : w.Nodup) :
    (fourBlockings w).Nodup := by
  unfold fourBlockings
  rw [List.nodup_flatMap]
  constructor
  · intro v hv
    have hvl : v.length = w.length := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
      exact length_rotateWord w r
    apply (compositions_nodup w.length 4).map_on
    intro c hc d hd he
    have hcs := (mem_compositions_iff _ _ _).1 hc |>.2.2.1
    have hds := (mem_compositions_iff _ _ _).1 hd |>.2.2.1
    have he' := congrArg (List.map List.length) he
    simpa only [blocksOf_map_length v c (hcs.trans hvl.symm),
      blocksOf_map_length v d (hds.trans hvl.symm)] using he'
  · apply (rotations_nodup hw).imp_of_mem
    intro v z hv hz hne
    apply List.disjoint_left.2
    intro bs hb hd
    obtain ⟨c, hc, he⟩ := List.mem_map.1 hb
    obtain ⟨d, hdc, hf⟩ := List.mem_map.1 hd
    have hcs := (mem_compositions_iff _ _ _).1 hc |>.2.2.1
    have hds := (mem_compositions_iff _ _ _).1 hdc |>.2.2.1
    -- Both rotations have the original length, so flatten recovers the start.
    have hvl : v.length = w.length := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
      exact length_rotateWord w r
    have hzl : z.length = w.length := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hz
      exact length_rotateWord w r
    exact hne (by
      have he' := congrArg List.flatten (he.trans hf.symm)
      rw [blocksOf_flatten v c (hcs.trans hvl.symm),
        blocksOf_flatten z d (hds.trans hzl.symm)] at he'
      exact he')

end YMEYM.ActualF4PartitionCollapse283
