import YMEYM.CayleyPairingSpecialization

/-!
A Gram deformation preserving null external letters. Positions, not momentum
values, are the labels, so repeated physical momenta remain distinct. Every
subset of at least two distinct positions has a nonzero deformed norm: its
linear coefficient is m(m-1). Momentum conservation is not asserted for this
auxiliary deformation; the cross-term theorem does not require it.
-/
set_option autoImplicit false

namespace YMEYM.CayleyGramDeformation
noncomputable section
open CayleyTrees ChiralSoftRegular CayleySoftRegular CayleyPairingSpecialization
  CayleyShuffleCharacter

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (B : V →ₗ[K] V →ₗ[K] K) (p : α → V)

def gram (i j : α) : PowerSeries K :=
  PowerSeries.C (B (p i) (p j)) + if i = j then 0 else PowerSeries.X

def gramMatrix : Matrix α α (LaurentSeries K) := fun i j => inclusion (gram B p i j)

def metric : (α → LaurentSeries K) →ₗ[LaurentSeries K]
    (α → LaurentSeries K) →ₗ[LaurentSeries K] LaurentSeries K :=
  Matrix.toBilin' (gramMatrix B p)

def letter (i : α) : α → LaurentSeries K := Pi.single i 1

theorem metric_letter (i j : α) :
    metric B p (letter i) (letter j) = inclusion (gram B p i j) :=
  Matrix.toBilin'_single _ i j

theorem pair_specializes (i j : α) :
    Specializes (metric B p (letter i) (letter j)) (B (p i) (p j)) := by
  refine ⟨gram B p i j, (metric_letter B p i j).symm, ?_⟩
  by_cases h : i = j <;> simp [gram, h]

theorem letter_null (i : α) (h : B (p i) (p i) = 0) :
    metric B p (letter i) (letter i) = 0 := by
  simp [metric_letter, gram, h]

theorem metric_symmetric (h : ∀ v w, B v w = B w v)
    (v w : α → LaurentSeries K) : metric B p v w = metric B p w v := by
  have hs : ∀ i j, gram B p i j = gram B p j i := by
    intro i j
    simp only [gram, h (p i) (p j)]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  simp only [metric, Matrix.toBilin'_apply, gramMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs]
  ring

def normSeries (w : List α) : PowerSeries K :=
  (w.map fun i => (w.map fun j => gram B p i j).sum).sum

theorem prop_eq_inclusion (w : List α) :
    prop (metric B p) (w.map letter) = inclusion (normSeries B p w) := by
  simp only [prop, total, CayleyRowIdentity.map_sum_left, List.map_map, Function.comp_def]
  simp_rw [CayleyShuffleReverse.B_sum_right, metric_letter]
  simp only [normSeries, map_list_sum, List.map_map, Function.comp_def]

omit [Fintype α] in
theorem coeff_one_gram (i j : α) :
    PowerSeries.coeff 1 (gram B p i j) = if i = j then 0 else 1 := by
  by_cases h : i = j <;> simp [gram, h]

omit [Fintype α] in
theorem offdiag_sum (w : List α) (i : α) (h : i ∉ w) :
    (w.map fun j => (if i = j then (0 : K) else 1)).sum = (w.length : K) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.mem_cons, not_or] at h
    simp [h.1, ih h.2, Nat.cast_add, add_comm]

omit [Fintype α] in
theorem coeff_one_norm (w : List α) (hw : w.Nodup) :
    PowerSeries.coeff 1 (normSeries B p w) = (w.length : K) * ((w.length : K) - 1) := by
  simp only [normSeries, map_list_sum, List.map_map, Function.comp_def, coeff_one_gram]
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hw
    simp only [List.map_cons, List.sum_cons]
    rw [offdiag_sum w i hi]
    have hpoint : ∀ j ∈ w,
        (if j = i then (0 : K) else 1) + (w.map fun k => if j = k then 0 else 1).sum =
        1 + (w.map fun k => if j = k then (0 : K) else 1).sum := by
      intro j hj
      rw [if_neg (by intro h; exact hi (h ▸ hj))]
    rw [List.map_congr_left hpoint, CayleyRowIdentity.sum_map_add]
    simp only [ih hw, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hones : (w.map fun _ => (1 : K)).sum = (w.length : K) := by
      clear * -
      induction w with
      | nil => simp
      | cons _ w _ => simp [Nat.cast_add, add_comm]
    rw [hones]
    simp only [ite_true, zero_add]
    ring

theorem prop_ne_zero [CharZero K] (w : List α) (hw : w.Nodup) (h2 : 2 ≤ w.length) :
    prop (metric B p) (w.map letter) ≠ 0 := by
  rw [prop_eq_inclusion]
  intro hz
  have hi : Function.Injective (inclusion : PowerSeries K →+* LaurentSeries K) :=
    HahnSeries.ofPowerSeries_injective
  have hs : normSeries B p w = 0 := hi (by simpa using hz)
  have hc := congrArg (PowerSeries.coeff 1) hs
  rw [coeff_one_norm B p w hw, map_zero] at hc
  have hn : (w.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : (w.length : K) - 1 ≠ 0 := by
    intro h
    have : (w.length : K) = (1 : ℕ) := by simpa using sub_eq_zero.mp h
    have := Nat.cast_injective this
    omega
  exact (mul_ne_zero hn hm) hc

theorem subwordReg [CharZero K] (w : List α) (hw : w.Nodup) :
    SubwordReg (metric B p) (w.map letter) := by
  intro c hc h2
  obtain ⟨d, hcd, hd⟩ := hc
  obtain ⟨l, hl, hmap⟩ := List.sublist_map_iff.mp hd
  have hperm : c.Perm (l.map letter) := by simpa [hmap] using hcd.symm
  have heq : prop (metric B p) c = prop (metric B p) (l.map letter) := by
    unfold prop total
    rw [hperm.sum_eq]
  rw [heq]
  apply prop_ne_zero B p l (hw.sublist hl)
  have := hperm.length_eq
  simp only [List.length_map] at this
  omega

theorem crossTermVanishes_labeled [CharZero K]
    (hsymm : ∀ v w, B v w = B w v) (w : List α) (a : α)
    (hw : w.Nodup) (heven : w.length % 2 = 0)
    (hnull : ∀ i ∈ w, B (p i) (p i) = 0) (hr : OddSubwords B p w) :
    CayleyRowIdentity.CrossTermVanishes B (w.map p) (p a) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  apply cross_zero_of_deformation B (metric B p) p letter (pair_specializes B p) a w hr
  apply CayleyCrossTerm.crossTermVanishes_of_subwordReg (metric B p)
    (metric_symmetric B p hsymm) (w.map letter) (letter a)
    (by simpa using heven) _ (subwordReg B p w hw)
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact letter_null B p i (hnull i hi)

end
end YMEYM.CayleyGramDeformation
