import YMEYM.FiniteEdgeGram20261003

/-! Exact coefficient-space classification of the interior half-parent cut.
The subset I is arbitrary. Neither a nonzero channel nor a membership
classification is an input to either headline theorem. -/

set_option autoImplicit false

namespace YMEYM.InteriorGramCutClassification20261003

noncomputable section

open FiniteEdgeGram20261003

variable {h : ℕ} {K : Type*} [Field K]

theorem cross_internal_constant_zero {I U : Finset (Fin h)} {a b : K}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (he : ∀ i j : Fin h, i ≠ j →
      crossPair (K := K) U i j = a + b * crossPair I i j) : a = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hab : crossPair (K := K) U i j = a := by
    simpa [crossPair, edgeCross, hi, hj] using he i j hij
  rcases crossPair_zero_or_one (K := K) U i j with hz | ho
  · exact hab.symm.trans hz
  · have hc : edgeCross U i j := (crossPair_eq_one_iff U i j).mp ho
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < Iᶜ.card)
    have hkI : k ∉ I := by simpa using hk
    have hik : i ≠ k := by intro hh; exact hkI (hh ▸ hi)
    have hjk : j ≠ k := by intro hh; exact hkI (hh ▸ hj)
    have hki : crossPair (K := K) U i k = a + b := by
      simpa [crossPair, edgeCross, hi, hkI] using he i k hik
    have hkj : crossPair (K := K) U j k = a + b := by
      simpa [crossPair, edgeCross, hj, hkI] using he j k hjk
    exact False.elim ((crossPair_triangle (K := K) hc k) (hki.trans hkj.symm))

theorem cross_coeff_mem_cutSpan_iff {I U : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (hU0 : U.Nonempty) (hUproper : U ≠ Finset.univ) :
    crossCoeff (K := K) U ∈ cutSpan I ↔ U = I ∨ U = Iᶜ := by
  constructor
  · intro hf
    obtain ⟨a, b, he⟩ := pair_equation_of_mem (crossPair_swap U) hf
    have ha : a = 0 := cross_internal_constant_zero hI hJ he
    have hsame : ∀ x y : Fin h, (x ∈ I ↔ y ∈ I) → (x ∈ U ↔ y ∈ U) := by
      intro x y hxy
      by_cases hne : x = y
      · subst y
        rfl
      · apply (crossPair_eq_zero_iff (K := K) U x y).mp
        rw [he x y hne, ha, (crossPair_eq_zero_iff (K := K) I x y).mpr hxy]
        simp
    obtain ⟨u, hu⟩ := hU0
    have hvex : ∃ v : Fin h, v ∉ U := by
      by_contra hn
      push Not at hn
      exact hUproper (Finset.eq_univ_iff_forall.mpr hn)
    obtain ⟨v, hv⟩ := hvex
    have hdiff : ¬(u ∈ I ↔ v ∈ I) := by
      intro hh
      exact hv ((hsame u v hh).mp hu)
    by_cases huI : u ∈ I
    · have hvI : v ∉ I := by
        intro hvI
        exact hdiff (by simp [huI, hvI])
      left
      apply Finset.ext
      intro x
      constructor
      · intro hxU
        by_contra hxI
        exact hv ((hsame x v (by simp [hxI, hvI])).mp hxU)
      · intro hxI
        exact (hsame x u (by simp [hxI, huI])).mpr hu
    · have hvI : v ∈ I := by
        by_contra hvI
        exact hdiff (by simp [huI, hvI])
      right
      apply Finset.ext
      intro x
      simp only [Finset.mem_compl]
      constructor
      · intro hxU hxI
        exact hv ((hsame x v (by simp [hxI, hvI])).mp hxU)
      · intro hxI
        exact (hsame x u (by simp [hxI, huI])).mpr hu
  · rintro (hUI | hUI)
    · subst U
      exact crossCoeff_mem_cutSpan I
    · subst U
      rw [crossCoeff_compl]
      exact crossCoeff_mem_cutSpan I

/-- The zero internal hard coefficient cannot coexist with two mixed U vertices. -/
theorem hard_mixed_impossible {I U : Finset (Fin h)} {b : K}
    (hI : 2 ≤ I.card)
    (he : ∀ i j : Fin h, i ≠ j →
      hardPair (K := K) U i j = b * crossPair I i j)
    {u v : Fin h} (hu : u ∈ U) (hv : v ∈ U) (huI : u ∈ I) (hvI : v ∉ I) : False := by
  have huv : u ≠ v := by intro hh; exact hvI (hh ▸ huI)
  have hb : b = 1 := by
    simpa [hardPair, crossPair, edgeCross, hu, hv, huI, hvI] using (he u v huv).symm
  obtain ⟨w, hw, huw⟩ := partner_of_two_le_card I hI u
  have hwU : w ∉ U := by
    intro hwU
    have hh := he u w huw
    simp [hardPair, crossPair, edgeCross, hu, hwU, huI, hw] at hh
  have hwv : w ≠ v := by intro hh; exact hvI (hh ▸ hw)
  have hh := he w v hwv
  simp [hardPair, crossPair, edgeCross, hwU, hw, hvI, hb] at hh

theorem hardCoeff_not_mem_cutSpan {I U : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (hU2 : 2 ≤ U.card) (hUproper : U ≠ Finset.univ) :
    hardCoeff (K := K) U ∉ cutSpan I := by
  intro hf
  obtain ⟨a, b, he⟩ := pair_equation_of_mem (hardPair_swap U) hf
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hab : hardPair (K := K) U i j = a := by
    simpa [crossPair, edgeCross, hi, hj] using he i j hij
  rcases hardPair_zero_or_one (K := K) U i j with hz | ho
  · have ha : a = 0 := hab.symm.trans hz
    have he0 : ∀ x y : Fin h, x ≠ y →
        hardPair (K := K) U x y = b * crossPair I x y := by
      intro x y hxy
      simpa [ha] using he x y hxy
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have hcross : edgeCross I u v := by
      by_contra hn
      have hh := he0 u v huv
      simp [hardPair, crossPair, hn, hu, hv] at hh
    rcases hcross with ⟨huI, hvI⟩ | ⟨huI, hvI⟩
    · exact hard_mixed_impossible hI he0 hu hv huI hvI
    · exact hard_mixed_impossible hI he0 hv hu hvI huI
  · have ha : a = 1 := hab.symm.trans ho
    have hall : ∀ x : Fin h, x ∈ U := by
      intro x
      by_cases hxI : x ∈ I
      · obtain ⟨y, hy, hxy⟩ := partner_of_two_le_card I hI x
        have hh : hardPair (K := K) U x y = 1 := by
          simpa [crossPair, edgeCross, hxI, hy, ha] using he x y hxy
        exact ((hardPair_eq_one_iff U x y).mp hh).1
      · obtain ⟨y, hy, hxy⟩ := partner_of_two_le_card Iᶜ hJ x
        have hyI : y ∉ I := by simpa using hy
        have hh : hardPair (K := K) U x y = 1 := by
          simpa [crossPair, edgeCross, hxI, hyI, ha] using he x y hxy
        exact ((hardPair_eq_one_iff U x y).mp hh).1
    exact hUproper (Finset.eq_univ_iff_forall.mpr hall)

theorem hardCoeff_not_mem_cutSpan_of_card_lt {I U : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) (hU2 : 2 ≤ U.card) (hUlt : U.card < h) :
    hardCoeff (K := K) U ∉ cutSpan I :=
  hardCoeff_not_mem_cutSpan hI hJ hU2 (ne_univ_of_card_lt U hUlt)

section CharacteristicZero

variable [CharZero K]

theorem halfCoeff_mem_cutSpan_iff {I U : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (hU0 : U.Nonempty) (hUproper : U ≠ Finset.univ) :
    halfCoeff (K := K) U ∈ cutSpan I ↔ U = I ∨ U = Iᶜ := by
  rw [halfCoeff_mem_iff_crossCoeff_mem]
  exact cross_coeff_mem_cutSpan_iff hI hJ hU0 hUproper

theorem halfCoeff_mem_cutSpan_iff_of_card_lt {I U : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) (hU0 : 0 < U.card) (hUlt : U.card < h) :
    halfCoeff (K := K) U ∈ cutSpan I ↔ U = I ∨ U = Iᶜ :=
  halfCoeff_mem_cutSpan_iff hI hJ (Finset.card_pos.mp hU0) (ne_univ_of_card_lt U hUlt)

end CharacteristicZero

end

end YMEYM.InteriorGramCutClassification20261003
