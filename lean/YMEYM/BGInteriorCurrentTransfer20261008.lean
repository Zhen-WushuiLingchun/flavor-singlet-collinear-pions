import YMEYM.BGInteriorChannels20261008

/-! Transfer only STRICT-CHILD numerator induction data to the actual BG
current with two-sided contexts. This is not an assumed final cut theorem. -/
noncomputable section
namespace YMEYM.BGInteriorCurrentTransfer20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

theorem perm_middle_front (R I S : List ℕ) :
    (R ++ I ++ S).Perm (I ++ (R ++ S)) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm : (R ++ I).Perm (I ++ R)).append (List.Perm.refl S)

theorem context_perm_of_exterior (R I S U J V : List ℕ)
    (hJ : J.Perm I) (hV : (U ++ V).Perm (R ++ S)) :
    (U ++ J ++ V).Perm (R ++ I ++ S) :=
  (perm_middle_front U J V).trans
    ((hJ.append hV).trans (perm_middle_front R I S).symm)

/-- A proper marked-child numerator induction result transfers by the
DERIVED nonzero encompassing mass and exact interior collapsed mass map. -/
theorem current_cut_of_numer_context
    (s : ℕ → ℕ → PowerSeries K) (A R I S U J V : List ℕ) (q : ℕ)
    (inner : K × K) (hI2 : 2 ≤ I.length)
    (hchild : (R ++ I ++ S).Sublist A) (hproper : (R ++ I ++ S).length < A.length)
    (hext : R ++ S ≠ []) (hq : q ∉ A)
    (P : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist A → 2 ≤ T.length → T.length < A.length →
      ¬ T.Perm I → sA (endpointTable s) T ≠ 0)
    (hJ : J.Perm I) (hV : (U ++ V).Perm (R ++ S))
    (hnum : SpecPair
      (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (R ++ I ++ S) (U ++ J ++ V)))
      (truncatedProduct inner
        (numer (collapsedTable (endpointTable s) I q)
          (R ++ [q] ++ S) (U ++ [q] ++ V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (phi (laurentTable s) (R ++ I ++ S) (U ++ J ++ V)))
      (truncatedProduct inner
        (phi (collapsedTable (endpointTable s) I q)
          (R ++ [q] ++ S) (U ++ [q] ++ V))) := by
  let t := collapsedTable (endpointTable s) I q
  have hpos : 0 < R.length + S.length := by
    simpa only [List.length_append] using List.length_pos_of_ne_nil hext
  have hnot : ¬ (R ++ I ++ S).Perm I := by
    intro hp
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    omega
  have hm₀ : sA (endpointTable s) (R ++ I ++ S) ≠ 0 :=
    hother _ hchild (by simp only [List.length_append]; omega) hproper hnot
  have hqR : q ∉ R := by
    intro h
    exact hq (hchild.mem (by simp [h]))
  have hqS : q ∉ S := by
    intro h
    exact hq (hchild.mem (by simp [h]))
  have hmass : sA t (R ++ [q] ++ S) = sA (endpointTable s) (R ++ I ++ S) :=
    mass_collapsed_context_at_cut s I q R S hqR hqS P hcut
  have hreginv := specializes_inv (sA_specializes s (R ++ I ++ S)) hm₀
  have hdiv₀ := specializes_mul hnum.1 hreginv
  have hdiv₂ := specializes_mul hnum.2 hreginv
  have hpL := context_perm_of_exterior R I S U J V hJ hV
  have hpR := context_perm_of_exterior R [q] S U [q] V (List.Perm.refl _) hV
  have hleft2 : 2 ≤ (R ++ I ++ S).length := by simp only [List.length_append]; omega
  have hright2 : 2 ≤ (R ++ [q] ++ S).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  rw [phi_val (laurentTable s) hleft2 hpL,phi_val t hright2 hpR]
  constructor
  · convert hdiv₀ using 1 <;> simp only [scaledPair,truncatedProduct,hmass,div_eq_mul_inv] <;> ring
  · convert hdiv₂ using 1 <;> simp only [scaledPair,truncatedProduct,hmass,div_eq_mul_inv] <;> ring

/-- The marked block's actual numerator is regular from STRICT internal
sublist masses, even though the block mass itself vanishes at the endpoint. -/
theorem internal_numer_context_specializes (s : ℕ → ℕ → PowerSeries K)
    (X I Z J : List ℕ)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (numer (laurentTable s) I J) (numer (endpointTable s) I J) := by
  have hI : I.Sublist (X ++ I ++ Z) :=
    (List.sublist_append_right X I).trans (List.sublist_append_left _ Z)
  apply numerAux_specializes s (phi (laurentTable s)) (phi (endpointTable s)) I J
  intro W B hW hproper
  apply phi_specializes_of_regular s W B
  intro T hT hT2
  have hl : T.length < I.length := lt_of_le_of_lt hT.length_le hproper
  apply hother T ((hT.trans hW).trans hI) hT2 (lt_of_lt_of_le hl hI.length_le)
  intro hp
  have he := hp.length_eq
  omega

/-- The genuine base of the marked-current induction, with exterior labels
on either side. No value of the internal coefficient is assumed. -/
theorem internal_current_context_cut (s : ℕ → ℕ → PowerSeries K)
    (X I Z J : List ℕ) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair (sA (laurentTable s) I) (phi (laurentTable s) I J))
      (numer (endpointTable s) I J) := by
  have hd := cut_channel_ne_zero s I P hP hcut
  have hn := internal_numer_context_specializes s X I Z J hother
  constructor
  · rw [phi_val (laurentTable s) hI2 hJ]
    simpa only [scaledPair,mul_div_cancel₀ _ hd] using hn.1
  · rw [phi_val (laurentTable s) hI2 hJ]
    simpa only [scaledPair,mul_div_cancel₀ _ hd] using hn.2


theorem context_perm_iff_exterior (R I S U J V : List ℕ) (hJ : J.Perm I) :
    (U ++ J ++ V).Perm (R ++ I ++ S) ↔ (U ++ V).Perm (R ++ S) := by
  constructor
  · intro hp
    apply (List.perm_append_left_iff I).mp
    exact (hJ.symm.append (List.Perm.refl (U ++ V))).trans
      ((perm_middle_front U J V).symm.trans (hp.trans (perm_middle_front R I S)))
  · exact context_perm_of_exterior R I S U J V hJ

/-- Extend the STRICT-child transfer to every right context. Off permutation
support both actual currents are zero, proved from the literal recursion. -/
theorem current_cut_of_numer_context_all_right
    (s : ℕ → ℕ → PowerSeries K) (A R I S U J V : List ℕ) (q : ℕ)
    (inner : K × K) (hI2 : 2 ≤ I.length)
    (hchild : (R ++ I ++ S).Sublist A) (hproper : (R ++ I ++ S).length < A.length)
    (hext : R ++ S ≠ []) (hq : q ∉ A)
    (P : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist A → 2 ≤ T.length → T.length < A.length →
      ¬ T.Perm I → sA (endpointTable s) T ≠ 0)
    (hJ : J.Perm I)
    (hnum : SpecPair
      (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (R ++ I ++ S) (U ++ J ++ V)))
      (truncatedProduct inner
        (numer (collapsedTable (endpointTable s) I q)
          (R ++ [q] ++ S) (U ++ [q] ++ V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (phi (laurentTable s) (R ++ I ++ S) (U ++ J ++ V)))
      (truncatedProduct inner
        (phi (collapsedTable (endpointTable s) I q)
          (R ++ [q] ++ S) (U ++ [q] ++ V))) := by
  by_cases hp : (U ++ V).Perm (R ++ S)
  · exact current_cut_of_numer_context s A R I S U J V q inner hI2 hchild hproper
      hext hq P hcut hother hJ hp hnum
  · have hL : ¬ (U ++ J ++ V).Perm (R ++ I ++ S) :=
      fun h => hp ((context_perm_iff_exterior R I S U J V hJ).mp h)
    have hR : ¬ (U ++ [q] ++ V).Perm (R ++ [q] ++ S) :=
      fun h => hp ((context_perm_iff_exterior R [q] S U [q] V (List.Perm.refl _)).mp h)
    rw [phi_zero_of_not_perm (laurentTable s) hL,
      phi_zero_of_not_perm (collapsedTable (endpointTable s) I q) hR]
    constructor <;> simpa only [scaledPair,truncatedProduct,mul_zero,add_zero] using
      (specializes_zero (K := K))

/-- The true base current in the zero-exterior-child case, for arbitrary
right contexts on BOTH sides of J; mismatched lengths vanish automatically. -/
theorem internal_current_context_base_all_outer (s : ℕ → ℕ → PowerSeries K)
    (X I Z J U V : List ℕ) (t : ℕ → ℕ → K) (q : ℕ)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (phi (laurentTable s) I (U ++ J ++ V)))
      (truncatedProduct (numer (endpointTable s) I J)
        (phi t [q] (U ++ [q] ++ V))) := by
  by_cases he : U ++ V = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
    simpa only [List.nil_append,List.append_nil,phi_single,ite_eq_left rfl,ite_true,
      truncatedProduct,mul_one,mul_zero,add_zero,zero_add] using
      internal_current_context_cut s X I Z J hI2 hJ P hP hcut hother
  · have hl : 0 < U.length + V.length := by
      simpa only [List.length_append] using List.length_pos_of_ne_nil he
    have hL : ¬ (U ++ J ++ V).Perm I := by
      intro hp
      have hh := hp.length_eq
      have hj := hJ.length_eq
      simp only [List.length_append] at hh
      omega
    have hR : ¬ (U ++ [q] ++ V).Perm [q] := by
      intro hp
      have hh := hp.length_eq
      simp only [List.length_append,List.length_singleton] at hh
      omega
    rw [phi_zero_of_not_perm (laurentTable s) hL,phi_zero_of_not_perm t hR]
    constructor <;> simpa only [scaledPair,truncatedProduct,mul_zero,add_zero] using
      (specializes_zero (K := K))

end YMEYM.BGInteriorCurrentTransfer20261008
