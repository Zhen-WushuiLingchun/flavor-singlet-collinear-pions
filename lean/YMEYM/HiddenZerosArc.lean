import YMEYM.HiddenZerosFrozen

namespace PionProjection.HiddenZeros

private theorem mod_once {x r : ℕ} (h : x < r+r) :
    x % r = if x < r then x else x-r := by
  split_ifs with lt
  · exact Nat.mod_eq_of_lt lt
  · rw [Nat.mod_eq_sub_mod (by omega : r ≤ x), Nat.mod_eq_of_lt (by omega)]

private theorem offset {x a r : ℕ} (hx : x < r) (ha : a < r) :
    (x+r-a) % r = if a ≤ x then x-a else x+r-a := by
  rw [mod_once (by omega)]
  split_ifs <;> omega

private theorem one_arc {r : ℕ} (hr : 0 < r) (c : ℕ) (x : Fin r) :
    inArc r c 1 x ↔ x.val = c % r := by
  have hc := Nat.mod_lt c hr
  rw [inArc, offset x.isLt hc]
  split_ifs <;> omega

private theorem other_arc {r : ℕ} (hr : 4 ≤ r) (c : ℕ) (x : Fin r) :
    inArc r (c+2) (r-3) x ↔ x ≠ ⟨c%r, Nat.mod_lt _ (by omega)⟩ ∧
      ¬cycAdj r ⟨c%r, Nat.mod_lt _ (by omega)⟩ x := by
  have hc := Nat.mod_lt c (by omega : 0 < r)
  have hx := x.isLt
  have k : (c+2)%r = ((c%r)+2)%r := (Nat.mod_add_mod c r 2).symm
  rw [inArc, cycAdj, Ne, Fin.ext_iff]
  change (x.val+r-(c+2)%r)%r < r-3 ↔ ¬ x.val = c%r ∧
    ¬ ((c%r+1)%r = x.val ∨ (x.val+1)%r = c%r)
  rw [offset hx (Nat.mod_lt _ (by omega)), k]
  generalize c % r = b at hc ⊢
  simp only [mod_once (show b+2 < r+r by omega), mod_once (show b+1 < r+r by omega),
    mod_once (show x.val+1 < r+r by omega)]
  split_ifs <;> omega

private theorem recover {r : ℕ} (c : ℕ) (x : Fin r) :
    (((x.val + r - c%r)%r) + c%r)%r = x.val := by
  have hx := x.isLt
  have hc := Nat.mod_lt c (by omega : 0 < r)
  rw [offset hx hc]
  split_ifs with h
  · rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hx]
  · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem rectangleDegenerationContract : RectangleDegenerationContract.{u} := by
  intro K _ _ r s c hr
  classical
  have pos : 0 < r := by omega
  let i : Fin r := ⟨c % r, Nat.mod_lt _ pos⟩
  constructor
  · constructor
    · rintro ⟨charges, cross⟩
      refine ⟨i, rfl, charges i ((one_arc pos c i).mpr rfl), ?_⟩
      intro j hj hn
      exact cross i j ((one_arc pos c i).mpr rfl) ((other_arc hr c j).mpr ⟨hj, hn⟩)
    · rintro ⟨k, hk, zero, cross⟩
      have eq : k = i := Fin.ext hk
      subst k
      constructor
      · intro x hx
        have eq : x = i := Fin.ext ((one_arc pos c x).mp hx)
        simpa [eq] using zero
      · intro x y hx hy
        have eq : x = i := Fin.ext ((one_arc pos c x).mp hx)
        obtain ⟨hne, hadj⟩ := (other_arc hr c y).mp hy
        simpa [eq] using cross y hne hadj
  · intro rect
    let fromOffset (d : ℕ) : Fin r := ⟨(d+c%r)%r, Nat.mod_lt _ pos⟩
    let S := (Finset.Ico (r-3) r).image fromOffset
    refine ⟨S, ?_, ?_⟩
    · calc
        S.card ≤ (Finset.Ico (r-3) r).card := Finset.card_image_le
        _ ≤ 3 := by rw [Nat.card_Ico]; omega
    · intro x hx
      apply rect.1 x
      change (x.val + r - c%r)%r < r-3
      by_contra! h
      exact hx (Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr ⟨h, Nat.mod_lt _ pos⟩,
        Fin.ext (recover c x)⟩)

end PionProjection.HiddenZeros
