import YMEYM.ActualPeriodCutPath146

set_option autoImplicit false
namespace YMEYM.AnchorStarDeformation150
open DiskPeriodBG DiskKernelRows
variable {K : Type*} [Field K]

def weight (b : ℕ) (m : K) (i : ℕ) : K := 1 - if i = b then m else 0

def star (a b : ℕ) (m : K) (i j : ℕ) : K :=
  (if i = a ∧ j ≠ a then weight b m j else 0) +
  (if j = a ∧ i ≠ a then weight b m i else 0)

theorem star_symmetric (a b : ℕ) (m : K) (i j : ℕ) :
    star a b m i j = star a b m j i := by
  unfold star
  exact add_comm _ _

theorem star_diagonal (a b : ℕ) (m : K) (i : ℕ) : star a b m i i = 0 := by
  simp [star]

theorem sp_star (a b : ℕ) (m : K) (i j : ℕ) :
    sp (star a b m) i j = star a b m i j := by
  unfold sp
  split
  · rfl
  · exact star_symmetric a b m j i

theorem sum_weights (b : ℕ) (m : K) (U : List ℕ) (hU : U.Nodup) :
    (U.map (weight b m)).sum = (U.length : K) - if b ∈ U then m else 0 := by
  induction U with
  | nil => simp
  | cons i U ih =>
    obtain ⟨hi, hTail⟩ := List.nodup_cons.mp hU
    rw [List.map_cons, List.sum_cons, ih hTail]
    by_cases hib : i = b
    · subst i
      simp [weight, hi, Nat.cast_add]
      ring
    · by_cases hb : b ∈ U <;> simp [weight, hib, Ne.symm hib, hb, Nat.cast_add] <;> ring

theorem sum_single_indicator (a : ℕ) (c : K) (U : List ℕ) (hU : U.Nodup) :
    (U.map fun i => if i = a then c else 0).sum = if a ∈ U then c else 0 := by
  induction U with
  | nil => simp
  | cons i U ih =>
    obtain ⟨hi, hTail⟩ := List.nodup_cons.mp hU
    rw [List.map_cons, List.sum_cons, ih hTail]
    by_cases hia : i = a
    · subst i
      simp [hi]
    · simp [hia, Ne.symm hia]

theorem star_mass (a b : ℕ) (hab : a ≠ b) (m : K) (U : List ℕ) (hU : U.Nodup) :
    sA (star a b m) U =
      if a ∈ U then (U.length : K) - 1 - (if b ∈ U then m else 0) else 0 := by
  induction U with
  | nil => simp [sA]
  | cons i U ih =>
    obtain ⟨hi, hTail⟩ := List.nodup_cons.mp hU
    rw [sA, ih hTail]
    by_cases hia : i = a
    · subst i
      have he : (U.map (sp (star a b m) a)).sum = (U.map (weight b m)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have hja : j ≠ a := fun hh => hi (hh ▸ hj)
        simp [sp_star, star, hja]
      rw [he, sum_weights b m U hTail]
      simp [hi, Ne.symm hab, Nat.cast_add]
    · have he : (U.map (sp (star a b m) i)).sum =
          if a ∈ U then weight b m i else 0 := by
        have hh : (U.map (sp (star a b m) i)) =
            U.map (fun j => if j = a then weight b m i else 0) := by
          apply List.map_congr_left
          intro j _
          simp [sp_star, star, hia]
        rw [hh, sum_single_indicator a _ U hTail]
      rw [he]
      by_cases ha : a ∈ U
      · by_cases hib : i = b
        · subst i
          simp [weight, hi, ha, Ne.symm hia, Nat.cast_add]
        · by_cases hb : b ∈ U <;>
            simp [weight, hib, Ne.symm hib, Ne.symm hia, ha, hb, Nat.cast_add] <;> ring
      · simp [ha, Ne.symm hia]

theorem star_mass_without_anchor (a b : ℕ) (hab : a ≠ b) (m : K)
    (U : List ℕ) (hU : U.Nodup) (ha : a ∉ U) : sA (star a b m) U = 0 := by
  rw [star_mass a b hab m U hU, ite_eq_right ha]

theorem star_mass_whole (a b : ℕ) (hab : a ≠ b) (I : List ℕ)
    (hI : I.Nodup) (ha : a ∉ I) (hb : b ∈ I) :
    sA (star a b (I.length : K)) (a::I) = 0 := by
  rw [star_mass a b hab _ _ (List.nodup_cons.mpr ⟨ha, hI⟩)]
  simp [hb, Nat.cast_add]

variable [CharZero K]

theorem star_mass_proper_with_anchor_ne_zero (a b : ℕ) (hab : a ≠ b)
    (m : ℕ) (U : List ℕ) (hU : U.Nodup) (ha : a ∈ U)
    (h2 : 2 ≤ U.length) (hlt : U.length ≤ m) :
    sA (star a b (m : K)) U ≠ 0 := by
  rw [star_mass a b hab _ U hU, ite_eq_left ha]
  intro hz
  by_cases hb : b ∈ U
  · rw [ite_eq_left hb] at hz
    have he : (U.length : K) = ((m+1 : ℕ) : K) := by
      push_cast
      linear_combination hz
    have hh := Nat.cast_inj.mp he
    omega
  · rw [ite_eq_right hb, sub_zero] at hz
    have he : (U.length : K) = ((1 : ℕ) : K) := by linear_combination hz
    have hh := Nat.cast_inj.mp he
    omega

end YMEYM.AnchorStarDeformation150
