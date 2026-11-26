import YMEYM.QTDSQuarticRecursion131

/-!
# Uniqueness of the coupled quartic word recursion

For the exact domain and base conditions stated in component 131, any two word
functions satisfying its coupled recursions coincide with the literal Cayley
current and its finite negative-polarity transform. This is a word-recursion
uniqueness theorem. It does not derive the recursions from an action or identify
an Euler--Lagrange perturbiner.
-/

set_option autoImplicit false

namespace YMEYM.QTDSQuarticUniqueness134

open YMEYM.CayleyTrees YMEYM.QTDSQuarticRecursion131

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- Uniqueness of both coupled branch currents on every infix of a fixed word.
The recurrence hypotheses are exactly the two component-131 word recursions;
all three branches in a `triples` summand are strictly shorter words. -/
theorem quartic_recursion_unique (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0) (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length →
    u.length % 2 = 1 → prop G u ≠ 0) (A B : List V → K)
    (hA1 : ∀ v : V, A [v] = 1) (hB1 : ∀ v : V, B [v] = 1)
    (hAe : ∀ u : List V, u.length % 2 = 0 → A u = 0)
    (hBe : ∀ u : List V, u.length % 2 = 0 → B u = 0)
    (hArec : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop G u * A u = 2 * ((triples u).map fun t =>
        G (total t.1) (total t.2.2) * A t.1 * B t.2.1 * A t.2.2).sum)
    (hBrec : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 →
      prop G u * B u = -2 * ((triples u).map fun t =>
        G (total t.2.1) (total u) * B t.1 * A t.2.1 * B t.2.2).sum) :
    ∀ u : List V, u <:+: w → A u = curr G u ∧ B u = negCurrent G u := by
  suffices h : ∀ n : ℕ, ∀ u : List V, u.length = n → u <:+: w →
      A u = curr G u ∧ B u = negCurrent G u from
    fun u hu => h u.length u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hun hu
    by_cases he : u.length % 2 = 0
    · exact ⟨(hAe u he).trans (curr_of_even G he).symm,
        (hBe u he).trans (negCurrent_of_even G he).symm⟩
    · by_cases h1 : u.length = 1
      · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
        exact ⟨(hA1 v).trans (curr_singleton G v).symm,
          (hB1 v).trans (negCurrent_singleton G v).symm⟩
      · have h3 : 3 ≤ u.length := by omega
        have ho : u.length % 2 = 1 := by omega
        have hp : prop G u ≠ 0 := hprop u hu h3 ho
        have hm : ∀ v ∈ u, G v v = 0 := by
          intro v hv
          exact hmass v (hu.subset hv)
        have hd : ∀ x : List V, x <:+: u → 3 ≤ x.length →
            x.length % 2 = 1 → prop G x ≠ 0 := by
          intro x hx hx3 hxo
          exact hprop x (hx.trans hu) hx3 hxo
        have hparts (t : List V × List V × List V) (ht : t ∈ triples u) :
            (A t.1 = curr G t.1 ∧ B t.1 = negCurrent G t.1) ∧
            (A t.2.1 = curr G t.2.1 ∧ B t.2.1 = negCurrent G t.2.1) ∧
            (A t.2.2 = curr G t.2.2 ∧ B t.2.2 = negCurrent G t.2.2) := by
          obtain ⟨hl, hm', hr, hcat⟩ := mem_triples_iff.mp ht
          have hlength : t.1.length + t.2.1.length + t.2.2.length = n := by
            have h := congrArg List.length hcat
            simp only [List.length_append] at h
            omega
          have hlu : t.1 <:+: u := by
            refine ⟨[], t.2.1 ++ t.2.2, ?_⟩
            simpa [List.append_assoc] using hcat
          have hmu : t.2.1 <:+: u := ⟨t.1, t.2.2, hcat⟩
          have hru : t.2.2 <:+: u := by
            refine ⟨t.1 ++ t.2.1, [], ?_⟩
            simpa using hcat
          have hltl : t.1.length < n := by
            have hmpos := List.length_pos_of_ne_nil hm'
            have hrpos := List.length_pos_of_ne_nil hr
            omega
          have hltm : t.2.1.length < n := by
            have hlpos := List.length_pos_of_ne_nil hl
            have hrpos := List.length_pos_of_ne_nil hr
            omega
          have hltr : t.2.2.length < n := by
            have hlpos := List.length_pos_of_ne_nil hl
            have hmpos := List.length_pos_of_ne_nil hm'
            omega
          exact ⟨ih t.1.length hltl t.1 rfl (hlu.trans hu),
            ih t.2.1.length hltm t.2.1 rfl (hmu.trans hu),
            ih t.2.2.length hltr t.2.2 rfl (hru.trans hu)⟩
        have hsumA :
            ((triples u).map fun t =>
              G (total t.1) (total t.2.2) * A t.1 * B t.2.1 * A t.2.2).sum =
            ((triples u).map fun t =>
              G (total t.1) (total t.2.2) * curr G t.1 *
                negCurrent G t.2.1 * curr G t.2.2).sum := by
          congr 1
          refine List.map_congr_left fun t ht => ?_
          obtain ⟨⟨hAl, _⟩, ⟨_, hBm⟩, ⟨hAr, _⟩⟩ := hparts t ht
          rw [hAl, hBm, hAr]
        have hsumB :
            ((triples u).map fun t =>
              G (total t.2.1) (total u) * B t.1 * A t.2.1 * B t.2.2).sum =
            ((triples u).map fun t =>
              G (total t.2.1) (total u) * negCurrent G t.1 *
                curr G t.2.1 * negCurrent G t.2.2).sum := by
          congr 1
          refine List.map_congr_left fun t ht => ?_
          obtain ⟨⟨_, hBl⟩, ⟨hAm, _⟩, ⟨_, hBr⟩⟩ := hparts t ht
          rw [hBl, hAm, hBr]
        have hAeq : prop G u * A u = prop G u * curr G u := by
          calc
            prop G u * A u = 2 * ((triples u).map fun t =>
              G (total t.1) (total t.2.2) * A t.1 * B t.2.1 * A t.2.2).sum :=
                hArec u hu h3 ho
            _ = 2 * ((triples u).map fun t =>
              G (total t.1) (total t.2.2) * curr G t.1 *
                negCurrent G t.2.1 * curr G t.2.2).sum := by rw [hsumA]
            _ = prop G u * curr G u := (quartic_plus_general G u hsymm hm hd).symm
        have hBeq : prop G u * B u = prop G u * negCurrent G u := by
          calc
            prop G u * B u = -2 * ((triples u).map fun t =>
              G (total t.2.1) (total u) * B t.1 * A t.2.1 * B t.2.2).sum :=
                hBrec u hu h3 ho
            _ = -2 * ((triples u).map fun t =>
              G (total t.2.1) (total u) * negCurrent G t.1 *
                curr G t.2.1 * negCurrent G t.2.2).sum := by rw [hsumB]
            _ = prop G u * negCurrent G u := (quartic_minus_general G u hsymm hm hd).symm
        exact ⟨mul_left_cancel₀ hp hAeq, mul_left_cancel₀ hp hBeq⟩

end

end YMEYM.QTDSQuarticUniqueness134
