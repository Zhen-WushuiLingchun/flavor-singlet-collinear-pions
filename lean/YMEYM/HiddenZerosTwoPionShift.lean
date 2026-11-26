import YMEYM.HiddenZerosTwoRoot
import YMEYM.HiddenZerosSeven

/-! A charge-preserving shift can be chosen away from every forbidden pion channel. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

universe u

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def shifted {r : ℕ} (s δ : Fin r → Fin r → K) (z : K) (i j : Fin r) : K :=
  s i j + z * δ i j

private theorem form_shifted {r : ℕ} (s δ : Fin r → Fin r → K) (z : K) (x y : Fin r → K) :
    form r (shifted s δ z) x y = form r s x y + z * form r δ x y := by
  have hm : gmat r (shifted s δ z) = gmat r s + z • gmat r δ := by
    ext i j
    simp only [gmat, Matrix.of_apply, shifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold form
  rw [hm, map_add, map_smul]
  rfl

private theorem exists_regular_shift {r : ℕ} (s δ : Fin r → Fin r → K) (hr : Regular r s) :
    ∃ z : K, z ≠ 0 ∧ Regular r (shifted s δ z) := by
  classical
  let v (j i l : ℕ) := CayleyTrees.total (DiskSource.subBlock (vec K r (cyc r j)) i l)
  let pole (f : Fin r × Fin (r+1) × Fin (r+1)) :=
    -(form r s (v f.1.val f.2.1.val f.2.2.val) (v f.1.val f.2.1.val f.2.2.val)) /
      form r δ (v f.1.val f.2.1.val f.2.2.val) (v f.1.val f.2.1.val f.2.2.val)
  let S := insert (0 : K) (Finset.univ.image pole)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S
  refine ⟨z, fun he => hz (he ▸ Finset.mem_insert_self _ _), ?_⟩
  intro j hj i l h3 hl ho hsum
  have hh := hr j hj i l h3 hl ho hsum
  simp only [vec, cyc, List.length_map, List.length_rotate, List.length_finRange] at hsum
  let J : Fin r × Fin (r+1) × Fin (r+1) := ⟨⟨j, hj⟩, ⟨i, by omega⟩, ⟨l, by omega⟩⟩
  have hnot : z ≠ pole J := by
    intro h
    apply hz
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨J, Finset.mem_univ _, h.symm⟩)
  change form r s (v j i l) (v j i l) ≠ 0 at hh
  change form r (shifted s δ z) (v j i l) (v j i l) ≠ 0
  rw [form_shifted]
  by_cases he : form r δ (v j i l) (v j i l) = 0
  · simpa only [he, mul_zero, add_zero] using hh
  · intro h
    apply hnot
    change z = -form r s (v j i l) (v j i l) / form r δ (v j i l) (v j i l)
    apply (eq_div_iff he).mpr
    linear_combination h

private def marker {r : ℕ} (a x : Fin r) : K := if x = a then 1 else 0

private def dipole {r : ℕ} (a b x : Fin r) : K := marker a x - marker b x

omit [CharZero K] in
private theorem dipole_sum {r : ℕ} (a b : Fin r) : ∑ i, dipole (K := K) a b i = 0 := by
  simp [dipole, marker, Finset.sum_sub_distrib]

private def rectangleShift {r : ℕ} (a b c d i j : Fin r) : K :=
  dipole a b i * dipole c d j + dipole c d i * dipole a b j

private theorem rectangleShift_sum {r : ℕ} (a b c d i : Fin r) :
    ∑ j, rectangleShift (K := K) a b c d i j = 0 := by
  simp [rectangleShift, Finset.sum_add_distrib, ← Finset.mul_sum, dipole_sum]

private theorem shift_preserves_charge {r : ℕ} (s : Fin r → Fin r → K)
    (a b c d i : Fin r) (z : K) :
    charge r (shifted s (rectangleShift a b c d) z) i = charge r s i := by
  simp [charge, shifted, Finset.sum_add_distrib, ← Finset.mul_sum, rectangleShift_sum]

private theorem shift_preserves_virtuality {r : ℕ} (s : Fin r → Fin r → K)
    (a b c d : Fin r) (z : K) :
    virtuality r (shifted s (rectangleShift a b c d) z) = virtuality r s := by
  simp only [virtuality, shifted, add_div, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, rectangleShift_sum, mul_zero, zero_div, add_zero]

omit [CharZero K] in
private theorem shift_is_table {r : ℕ} (s : Fin r → Fin r → K) (h : IsTable r s)
    (a b c d : Fin r) (z : K) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IsTable r (shifted s (rectangleShift a b c d) z) := by
  constructor
  · intro i j
    simp only [shifted, rectangleShift, h.1 j i]
    ring
  · intro i
    by_cases ha : i = a
    · subst i; simp [shifted, rectangleShift, dipole, marker, h.2, hac, had]
    · by_cases hb : i = b
      · subst i; simp [shifted, rectangleShift, dipole, marker, h.2, hbc, hbd]
      · simp [shifted, rectangleShift, dipole, marker, h.2, ha, hb]

omit [CharZero K] in
private theorem shift_forbidden_cross {r : ℕ} (s : Fin r → Fin r → K) (a b c d i j : Fin r) (z : K)
    (h : j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d) :
    shifted s (rectangleShift a b c d) z i j = s i j := by
  simp [shifted, rectangleShift, dipole, marker, h.1, h.2.1, h.2.2.1, h.2.2.2]

omit [CharZero K] in
private theorem shift_surviving_pairs {r : ℕ} (s : Fin r → Fin r → K) (a b c d i j : Fin r) (z : K)
    (hi : i ≠ a ∧ i ≠ b) (hj : j ≠ a ∧ j ≠ b) :
    shifted s (rectangleShift a b c d) z i j = s i j := by
  simp [shifted, rectangleShift, dipole, marker, hi.1, hi.2, hj.1, hj.2]

set_option maxHeartbeats 1200000 in
theorem twoPionArc_from_coefficients (hroot : TwoRootContract.{u}) (hsupport : TwoRootSupportContract.{u}) :
    ∀ (K : Type u) [Field K] [CharZero K] (im : K), im ^ 2 = -1 →
    ∀ (r : ℕ), 6 ≤ r → r % 2 = 0 →
    ∀ (s : Fin r → Fin r → K) (a b c d : Fin r),
    a.val = 0 → b.val = 1 → c.val = 2 → d.val = r - 1 →
    IsTable r s → Regular r s → charge r s a = 0 → charge r s b = 0 →
    (∀ y : Fin r, 3 ≤ y.val → y.val ≤ r-2 → s a y = 0) →
    (∀ y : Fin r, 3 ≤ y.val → y.val ≤ r-2 → s b y = 0) →
    s a c - s b d ≠ 0 → F r s = 0 := by
  intro K _ _ im him r hr hpar s a b c d ha hb hc hd htable hreg hqa hqb hsa hsb hgap
  have hab : a ≠ b := fun he => by have := congrArg Fin.val he; omega
  have hac : a ≠ c := fun he => by have := congrArg Fin.val he; omega
  have had : a ≠ d := fun he => by have := congrArg Fin.val he; omega
  have hbc : b ≠ c := fun he => by have := congrArg Fin.val he; omega
  have hbd : b ≠ d := fun he => by have := congrArg Fin.val he; omega
  have hcd : c ≠ d := fun he => by have := congrArg Fin.val he; omega
  obtain ⟨z, hz, hzreg⟩ := exists_regular_shift s (rectangleShift a b c d) hreg
  let T := shifted s (rectangleShift a b c d) z
  have hT : IsTable r T := shift_is_table s htable a b c d z hac had hbc hbd
  have hband (i y : Fin r) (h₁ : 3 ≤ y.val) (h₂ : y.val ≤ r - 2) : T i y = s i y := by
    apply shift_forbidden_cross
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> have hv := congrArg Fin.val he <;> omega
  have htc (i : Fin r) : charge r T i = charge r s i := shift_preserves_charge s a b c d i z
  have hroot0 := hroot K im r s a b c d him hr hpar htable hreg ha hb hc hd
  have hl := hroot0.1 ⟨hqa, hsa⟩
  have hr₀ := hroot0.2 ⟨hqb, hsb⟩
  obtain ⟨hlT, hrT⟩ := hroot K im r T a b c d him hr hpar hT hzreg ha hb hc hd
  have hypA (y : Fin r) (h₁ : 3 ≤ y.val) (h₂ : y.val ≤ r - 2) : T a y = 0 :=
    (hband a y h₁ h₂).trans (hsa y h₁ h₂)
  have hypB (y : Fin r) (h₁ : 3 ≤ y.val) (h₂ : y.val ≤ r - 2) : T b y = 0 :=
    (hband b y h₁ h₂).trans (hsb y h₁ h₂)
  have h0 := hlT ⟨(htc a).trans hqa, hypA⟩
  have h1 := hrT ⟨(htc b).trans hqb, hypB⟩
  have preserve (i j : Fin r) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) : s i j = T i j := by
    symm
    apply shift_surviving_pairs
    · refine ⟨?_, ?_⟩ <;> intro he <;> have h := congrArg Fin.val he <;> omega
    · refine ⟨?_, ?_⟩ <;> intro he <;> have h := congrArg Fin.val he <;> omega
  obtain ⟨hGL, hGR⟩ := hsupport K im r s T hr hpar htable hT preserve
    (fun i _ => (htc i).symm) (shift_preserves_virtuality s a b c d z).symm
  have hleft : T a c = s a c + z := by
    simp [T, shifted, rectangleShift, dipole, marker, hab, hac, had, hbc.symm, hcd]
  have hright : T b d = s b d + z := by
    simp [T, shifted, rectangleShift, dipole, marker, hab.symm, hbc, hbd, had.symm, hcd.symm]
  rw [← hGL, hleft] at h0
  rw [← hGR, hright] at h1
  have hprod : z * («GL» r s im - GR r s im) = 0 := by
    linear_combination h1 - h0 + hl - hr₀
  have heq : «GL» r s im = GR r s im := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hz)
  have hfinal : (s a c - s b d) * «GL» r s im = 0 := by
    rw [← heq] at hr₀
    linear_combination hr₀ - hl
  rw [hl, (mul_eq_zero.mp hfinal).resolve_left hgap, mul_zero]

end
end PionProjection.HiddenZeros

