import YMEYM.CayleySoftRegular
import YMEYM.CayleyCrossTerm

/-!
Specialization of the actual Cayley recursion under deformation of pairings.
The metric and the realization of the letters may both change. Only pairings
need a regular power-series lift. Inversion is used only for odd channels of
length at least three whose endpoint value is nonzero.
-/

set_option autoImplicit false

namespace YMEYM.CayleyPairingSpecialization
noncomputable section
open CayleyTrees CayleySoftRegular CayleyRowIdentity CayleyShuffleReverse

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module (LaurentSeries K) W]
variable {α : Type*}
variable (B : V →ₗ[K] V →ₗ[K] K)
variable (D : W →ₗ[LaurentSeries K] W →ₗ[LaurentSeries K] LaurentSeries K)
variable (p : α → V) (q : α → W)

theorem specializes_pow {x : LaurentSeries K} {y : K}
    (h : Specializes x y) (n : ℕ) : Specializes (x^n) (y^n) := by
  induction n with
  | zero => simpa using specializes_one (K := K)
  | succ n ih => simpa [pow_succ] using specializes_mul ih h

theorem specializes_unique {x : LaurentSeries K} {a b : K}
    (ha : Specializes x a) (hb : Specializes x b) : a = b := by
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  have : A = B := (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) (hA.trans hB.symm)
  exact congrArg PowerSeries.constantCoeff this

theorem pairing_sum_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (a b : List α) : Specializes (D (a.map q).sum (b.map q).sum)
      (B (a.map p).sum (b.map p).sum) := by
  induction a with
  | nil => simpa using specializes_zero (K := K)
  | cons i a ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    apply specializes_add _ ih
    clear ih
    induction b with
    | nil => simpa using specializes_zero (K := K)
    | cons j b ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using specializes_add (hpair i j) ih

theorem prop_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) : Specializes (prop D (w.map q)) (prop B (w.map p)) :=
  pairing_sum_specializes B D p q hpair w w

theorem vertex_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (bs : List (List α)) :
    Specializes (vertex D (bs.map (List.map q))) (vertex B (bs.map (List.map p))) := by
  simp only [vertex, List.length_map, oddSum, alt_map, ← List.map_flatten]
  exact specializes_mul (specializes_pow (specializes_neg specializes_one) _)
    (pairing_sum_specializes B D p q hpair _ _)

/-- The endpoint channels of a current; even subsets are deliberately absent. -/
def OddChannels (w : List α) : Prop :=
  ∀ c : List α, c.Sublist w → 3 ≤ c.length → c.length % 2 = 1 →
    prop B (c.map p) ≠ 0

theorem OddChannels.mono {w c : List α} (h : OddChannels B p w) (hc : c.Sublist w) :
    OddChannels B p c := fun d hd h3 ho => h d (hd.trans hc) h3 ho

theorem numerator_specializes_of_children
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α)
    (hc : ∀ bs ∈ oddSplits w, ∀ b ∈ bs,
      Specializes (curr D (b.map q)) (curr B (b.map p))) :
    Specializes (numer D (w.map q)) (numer B (w.map p)) := by
  rw [numer_eq, numer_eq, oddSplits_map, oddSplits_map, List.map_map, List.map_map]
  apply specializes_sum
  intro bs hbs
  apply specializes_mul (vertex_specializes B D p q hpair bs)
  simp only [List.map_map]
  exact specializes_prod bs _ _ (hc bs hbs)

theorem current_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (hr : OddChannels B p w) :
    Specializes (curr D (w.map q)) (curr B (w.map p)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length = 1
    · rw [curr_eq, curr_eq, if_pos (by simpa using h1), if_pos (by simpa using h1)]
      exact specializes_one
    by_cases he : w.length % 2 = 0
    · rw [curr_of_even D (by simpa using he), curr_of_even B (by simpa using he)]
      exact specializes_zero
    have ho : w.length % 2 = 1 := by omega
    have h3 : 3 ≤ w.length := by omega
    have hnum : Specializes (numer D (w.map q)) (numer B (w.map p)) := by
      apply numerator_specializes_of_children B D p q hpair w
      intro bs hbs b hb
      exact ih b.length (by have := length_lt_of_mem_oddSplits hbs hb; omega) b
        (hr.mono B p (CayleyDegree.block_sublist hbs hb)) rfl
    rw [curr_of_length_ne_one _ (by simpa using h1),
      curr_of_length_ne_one _ (by simpa using h1), div_eq_mul_inv, div_eq_mul_inv]
    exact specializes_mul (specializes_neg hnum)
      (specializes_inv (prop_specializes B D p q hpair w)
        (hr w (List.Sublist.refl w) h3 ho))

theorem evenSplits_map {β : Type*} (f : α → β) (w : List α) :
    evenSplits (w.map f) = (evenSplits w).map (List.map (List.map f)) := by
  rw [evenSplits, evenSplits, splits_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro bs _
  simp only [Function.comp_def, List.length_map, List.all_map]

theorem ordAt_map {β : Type*} (f : α → β) (A : List α) (x : α) (C : List α) :
    ordAt (A.map f) (f x) (C.map f) = (ordAt A x C).map (List.map f) := by
  simp only [ordAt, ← List.map_reverse, shuffles_map, List.map_map,
    Function.comp_def, List.map_append, List.map_singleton]

/-- Regularity on all reordered odd subwords, with repeated positions retained. -/
def OddSubwords (w : List α) : Prop :=
  ∀ c : List α, List.Subperm c w → 3 ≤ c.length → c.length % 2 = 1 →
    prop B (c.map p) ≠ 0

theorem OddSubwords.mono {w c : List α} (h : OddSubwords B p w) (hc : List.Subperm c w) :
    OddSubwords B p c := fun d hd h3 ho => h d (hd.trans hc) h3 ho

theorem OddSubwords.channels {w : List α} (h : OddSubwords B p w) : OddChannels B p w :=
  fun c hc h3 ho => h c hc.subperm h3 ho

theorem Yword_pair_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (a : α) (w : List α) (hr : OddChannels B p w) :
    Specializes (D (q a) (Yword D (w.map q))) (B (p a) (Yword B (w.map p))) := by
  simp only [Yword, evenSplits_map, List.map_map]
  rw [CayleyShuffleReverse.B_sum_right, CayleyShuffleReverse.B_sum_right]
  apply specializes_sum
  intro bs hbs
  dsimp only [Function.comp_def]
  simp only [map_smul, smul_eq_mul, List.length_map, List.map_map]
  apply specializes_mul
  · apply specializes_mul (specializes_pow (specializes_neg specializes_one) _)
    apply CayleySoftRegular.specializes_prod
    intro b hb
    apply current_specializes B D p q hpair b
    apply hr.mono B p
    have hf := (mem_evenSplits_iff.mp hbs).1
    rw [← hf]
    exact (List.infix_of_mem_flatten hb).sublist
  · simp only [oddSum, alt_map, ← List.map_flatten]
    simpa using pairing_sum_specializes B D p q hpair [a] (alt bs).flatten

theorem Yvec_pair_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (a : α) (A : List α) (x : α) (C : List α) (hr : OddSubwords B p (A ++ x :: C)) :
    Specializes (D (q a) (Yvec D (A.map q) (q x) (C.map q)))
      (B (p a) (Yvec B (A.map p) (p x) (C.map p))) := by
  simp only [Yvec, ordAt_map, List.map_map]
  simp_rw [CayleyShuffleReverse.B_sum_right]
  apply specializes_sum
  intro r hr'
  exact Yword_pair_specializes B D p q hpair a r
    ((hr.mono B p (perm_mem_ordAt hr').subperm).channels B p)

theorem cross_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (a : α) (w : List α) (hr : OddSubwords B p w) :
    Specializes
      (((cuts1 (w.map q)).map fun t =>
        (-1 : LaurentSeries K)^((w.map q).length + t.1.length + 1) * D t.2.1 (q a) *
          D (q a) (Yvec D t.1 t.2.1 t.2.2)).sum)
      (((cuts1 (w.map p)).map fun t =>
        (-1 : K)^((w.map p).length + t.1.length + 1) * B t.2.1 (p a) *
          B (p a) (Yvec B t.1 t.2.1 t.2.2)).sum) := by
  simp only [cuts1_map, List.map_map, Function.comp_def, List.length_map]
  apply specializes_sum
  intro t ht
  apply specializes_mul
  · exact specializes_mul (specializes_pow (specializes_neg specializes_one) _) (hpair _ _)
  · exact Yvec_pair_specializes B D p q hpair a _ _ _ (by rwa [mem_cuts1.mp ht])

/-- A proved zero on the deformed object specializes to the actual endpoint;
this is not evaluation of totalized rational division at a pole. -/
theorem cross_zero_of_deformation
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (a : α) (w : List α) (hr : OddSubwords B p w)
    (hz : CrossTermVanishes D (w.map q) (q a)) :
    CrossTermVanishes B (w.map p) (p a) := by
  have hs := cross_specializes B D p q hpair a w hr
  unfold CrossTermVanishes at hz ⊢
  rw [hz] at hs
  exact specializes_unique hs specializes_zero

end
end YMEYM.CayleyPairingSpecialization
