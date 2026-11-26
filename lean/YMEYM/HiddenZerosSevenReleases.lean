import YMEYM.HiddenZerosSeven

/-! Regular seven-point evaluations when a cross invariant or a charge is released. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open scoped BigOperators

universe u

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem leftCoefficient (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s)
    (h13 : s 1 3 = 0) (h14 : s 1 4 = 0) (h1 : charge 6 s 1 = 0) :
    s 0 2 = X7 s + s 1 5 := by
  simp only [charge, Fin.sum_univ_six, hs.2, h13, h14, add_zero, hs.1 1 0] at h1
  unfold X7
  linear_combination h1

private theorem rightCoefficient (s : Fin 6 → Fin 6 → K) (hs : IsTable 6 s)
    (h03 : s 0 3 = 0) (h04 : s 0 4 = 0) (h0 : charge 6 s 0 = 0) :
    s 1 5 = Y7 s + s 0 2 := by
  simp only [charge, Fin.sum_univ_six, hs.2, h03, h04, add_zero, zero_add, hs.1 0 5] at h0
  rw [Y7, hs.1 5 1]
  linear_combination h0

private theorem cross_sum {s : Fin 6 → Fin 6 → K} {a b : Fin 6} (hc : cross7 a b)
    (h : ∀ a' b' : Fin 6, cross7 a' b' → (a', b') ≠ (a, b) → s a' b' = 0) :
    s 0 3 + s 0 4 + s 1 3 + s 1 4 = s a b := by
  have read (i j : Fin 6) (hij : cross7 i j) :
      s i j = if (i, j) = (a, b) then s a b else 0 := by
    split_ifs with eq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rfl
    · exact h i j hij eq
  rw [read 0 3 (by unfold cross7; decide), read 0 4 (by unfold cross7; decide), read 1 3 (by unfold cross7; decide), read 1 4 (by unfold cross7; decide)]
  obtain ⟨ha, hb⟩ := hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sevenHardRelease : SevenHardReleaseContract.{u} := by
  intro K _ _ s a b hc hs hreg h0 h1 hcross
  have hx := X7_ne_zero s hs hreg
  have hy := Y7_ne_zero s hs hreg
  let g : K := if a = 0 then s 1 5 else s 0 2
  change X7 s + Y7 s = -(s a b) ∧
    F 6 s = f4 s * g * (1 / X7 s + 1 / Y7 s) ∧
    F 6 s = -(s a b) * f4 s * g / (X7 s * Y7 s)
  have hXY : X7 s + Y7 s = -(s a b) := by
    simpa only [h0, h1, add_zero, cross_sum hc hcross] using sevenSum K s hs
  have hF : F 6 s = f4 s * g * (1 / X7 s + 1 / Y7 s) := by
    rw [sevenReduced K s hs hreg h0 h1]
    rcases hc.1 with ha | ha
    · subst a
      have h13 := hcross 1 3 (by unfold cross7; decide) (fun e => (by decide : (1 : Fin 6) ≠ 0) (congrArg Prod.fst e))
      have h14 := hcross 1 4 (by unfold cross7; decide) (fun e => (by decide : (1 : Fin 6) ≠ 0) (congrArg Prod.fst e))
      rw [leftCoefficient s hs h13 h14 h1]
      simp only [g, ite_eq_left rfl]
      field_simp [hx, hy]
      <;> ring
    · subst a
      have h03 := hcross 0 3 (by unfold cross7; decide) (fun e => (by decide : (0 : Fin 6) ≠ 1) (congrArg Prod.fst e))
      have h04 := hcross 0 4 (by unfold cross7; decide) (fun e => (by decide : (0 : Fin 6) ≠ 1) (congrArg Prod.fst e))
      rw [rightCoefficient s hs h03 h04 h0]
      simp only [g, ite_eq_right (by decide : (1 : Fin 6) ≠ 0)]
      field_simp [hx, hy]
      <;> ring
  refine ⟨hXY, hF, ?_⟩
  have hinv : 1 / X7 s + 1 / Y7 s = (X7 s + Y7 s) / (X7 s * Y7 s) := by
    field_simp [hx, hy]
    <;> ring
  rw [hF, hinv, hXY]
  ring

theorem sevenChargeRelease : SevenChargeReleaseContract.{u} := by
  intro K _ _ s l o hlo hs hreg hcross ho
  let g : K := if l = 0 then s 1 5 else s 0 2
  let t3 := charge 6 s 2
  let t4 := charge 6 s 3
  let t5 := charge 6 s 4
  let t6 := charge 6 s 5
  let tl := charge 6 s l
  change X7 s + Y7 s = -tl ∧
    F 6 s = g * t4 * t5 / 12 * (t6 * (t3 + tl) / X7 s + t3 * (t6 + tl) / Y7 s) ∧
    F 6 s = tl * g * t4 * t5 / (12 * X7 s * Y7 s) * (t6 * Y7 s + t3 * X7 s - t3 * t6)
  have hx := X7_ne_zero s hs hreg
  have hy := Y7_ne_zero s hs hreg
  have h03 := hcross 0 3 (by unfold cross7; decide)
  have h04 := hcross 0 4 (by unfold cross7; decide)
  have h13 := hcross 1 3 (by unfold cross7; decide)
  have h14 := hcross 1 4 (by unfold cross7; decide)
  have h40 : s 4 0 = 0 := (hs.1 4 0).trans h04
  have hXY : X7 s + Y7 s = -tl := by
    have h := sevenSum K s hs
    simp only [h03, h04, h13, h14, add_zero, neg_zero] at h
    rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [tl]
      rw [ho, add_zero] at h
      linear_combination h
    · dsimp only [tl]
      rw [ho, add_zero] at h
      linear_combination h
  have hF : F 6 s = g * t4 * t5 / 12 * (t6 * (t3 + tl) / X7 s + t3 * (t6 + tl) / Y7 s) := by
    rw [sevenCompact K s hs hreg]
    rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have cl := leftCoefficient s hs h13 h14 ho
      simp only [Fin.sum_univ_six, Fin.reduceAdd, ho, h13, zero_mul, mul_zero, zero_div,
        zero_add, add_zero, sub_zero, sub_self, g, ite_eq_left rfl, t3, t4, t5, t6, tl]
      rw [← X7, ← Y7, hs.1 5 1, cl]
      field_simp [hx, hy]
      <;> ring
    · have cr := rightCoefficient s hs h03 h04 ho
      simp only [Fin.sum_univ_six, Fin.reduceAdd, ho, h40, zero_mul, mul_zero, zero_div,
        zero_add, add_zero, sub_zero, sub_self, g, ite_eq_right (by decide : (1 : Fin 6) ≠ 0), t3, t4, t5, t6, tl]
      rw [← X7, ← Y7, hs.1 5 1, cr]
      field_simp [hx, hy]
      <;> ring
  refine ⟨hXY, hF, ?_⟩
  have hfraction :
      t6 * (t3 + tl) / X7 s + t3 * (t6 + tl) / Y7 s =
        tl / (X7 s * Y7 s) * (t6 * Y7 s + t3 * X7 s - t3 * t6) := by
    field_simp [hx, hy]
    linear_combination (t3 * t6) * hXY
  rw [hF, hfraction]
  field_simp [hx, hy]
  <;> ring

end
end PionProjection.HiddenZeros

