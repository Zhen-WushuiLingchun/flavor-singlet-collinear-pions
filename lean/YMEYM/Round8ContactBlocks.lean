import YMEYM.Round8Supplement

set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section
open YMEYM

theorem dropLast_standard (n : ℕ) :
    (List.range' 1 n).dropLast = List.range' 1 (n - 1) := by
  rw [List.dropLast_eq_take, List.length_range', List.take_range'_of_length_ge (Nat.sub_le ..)]

theorem block_shape {n : ℕ} {X : List ℕ} :
    X ∈ blocks n ↔ ∃ a l, 2 ≤ l ∧ l + 2 ≤ n ∧ a + l ≤ n - 1 ∧ X = List.range' (a + 1) l := by
  simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, l, ⟨-, h2, hu, ha⟩, rfl⟩
    exact ⟨a, l, h2, hu, ha, rfl⟩
  · rintro ⟨a, l, h2, hu, ha, rfl⟩
    exact ⟨a, by omega, l, ⟨by omega, h2, hu, ha⟩, rfl⟩

theorem standard_append_block (n a l : ℕ) (h : a + l ≤ n) :
    List.range' 1 a ++ List.range' (a + 1) l ++ List.range' (a + l + 1) (n - a - l) =
      List.range' 1 n := by
  rw [show a + 1 = 1 + a by omega, List.range'_append_1,
    show a + l + 1 = 1 + (a + l) by omega, List.range'_append_1]
  congr 1
  omega

theorem mem_blocks_iff {n : ℕ} {X : List ℕ} :
    X ∈ blocks n ↔ X <:+: (List.range' 1 n).dropLast ∧ 2 ≤ X.length ∧ X.length + 2 ≤ n := by
  rw [block_shape, dropLast_standard]
  constructor
  · rintro ⟨a, l, h2, hl, ha, rfl⟩
    have hw := standard_append_block (n - 1) a l ha
    refine ⟨⟨List.range' 1 a, List.range' (a + l + 1) (n - 1 - a - l), hw⟩, ?_⟩
    simpa only [List.length_range'] using And.intro h2 hl
  · rintro ⟨⟨a, b, hab⟩, h2, hl⟩
    rw [List.append_assoc] at hab
    have hpre := List.range'_eq_append_iff.mp hab.symm
    obtain ⟨s, hs, -, hrest⟩ := hpre
    have hseg := List.range'_eq_append_iff.mp hrest.symm
    obtain ⟨l, hlo, hX, -⟩ := hseg
    rw [hX, List.length_range'] at h2 hl
    refine ⟨s, l, h2, hl, by omega, ?_⟩
    simpa only [Nat.mul_one, Nat.add_comm] using hX

theorem block_not_empty {n : ℕ} {X : List ℕ} (hX : X ∈ blocks n) : X ≠ [] := by
  intro h
  have hlen := (mem_blocks_iff.mp hX).2.1
  simp [h] at hlen

theorem blocks_nodup (n : ℕ) : (blocks n).Nodup := by
  rw [blocks, List.nodup_flatMap]
  constructor
  · intro a _
    apply (List.Nodup.filter _ List.nodup_range).map
    intro x y h
    simpa only [List.length_range'] using congrArg List.length h
  · apply List.nodup_range.imp
    intro a b hab
    simp only [Function.onFun, List.disjoint_left]
    intro X hX hY
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hX
    obtain ⟨l', hl', heq⟩ := List.mem_map.mp hY
    have hlong : 2 ≤ l := (of_decide_eq_true (List.mem_filter.mp hl).2).1
    have hlong' : 2 ≤ l' := (of_decide_eq_true (List.mem_filter.mp hl').2).1
    have hm : (some (b + 1) : Option ℕ) = some (a + 1) := by
      simpa only [List.head?_range', ite_eq_right (show l ≠ 0 by omega), ite_eq_right (show l' ≠ 0 by omega)]
        using congrArg List.head? heq
    exact hab (by injection hm with hh; omega)

theorem blocks_finset_prod {K : Type*} [CommMonoid K] (n : ℕ) (f : List ℕ → K) :
    ((blocks n).map f).prod = ∏ X ∈ (blocks n).toFinset, f X :=
  (List.prod_toFinset f (blocks_nodup n)).symm

end
end PionProjection.Contact
