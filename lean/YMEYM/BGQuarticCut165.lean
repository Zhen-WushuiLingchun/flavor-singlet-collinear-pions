import YMEYM.BGRightCutGeneral140

set_option autoImplicit false

namespace YMEYM.BGQuarticCut165

open DiskPeriodBG BGRightCut140 CayleySoftRegular ChiralSoftRegular

noncomputable section

variable {K : Type*} [Field K]

/-- One of the actual sixteen signed quartic source monomials, summed over
one left and one right four-block deconcatenation. -/
def quartTerm (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) : K :=
          (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        + (ph a.1 b.1).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.2.2.1).1
        + (ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.2.2).1
        - (ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.2.2).1
        + (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.2.1).1
        - (ph a.1 b.2.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.2.1).1
        + (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.2).1 * (ph a.2.2.2 b.1).1
        + (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.1).1
        - (ph a.1 b.2.2.1).1 * (ph a.2.1 b.2.2.2).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.1).1
        + (ph a.1 b.2.2.2).1 * (ph a.2.1 b.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.2.1).1
        - (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2.1 b.2.2.1).1 * (ph a.2.2.2 b.1).1
        - (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.1).1 * (ph a.2.2.2 b.2.1).1
        + (ph a.1 b.2.2.2).1 * (ph a.2.1 b.2.2.1).1 * (ph a.2.2.1 b.2.1).1 * (ph a.2.2.2 b.1).1


theorem quartPart_eq_sum_term
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quartPart ph A B =
      ((decomp4 A).map fun a => ((decomp4 B).map fun b => quartTerm ph a b).sum).sum := rfl

/-- The four surviving signs once the marked last left block can pair only
with the first right block. -/
def quartExteriorCoeff (ph : List ℕ → List ℕ → K × K)
    (A₁ A₂ A₃ B₂ B₃ B₄ : List ℕ) : K :=
    (ph A₁ B₃).1 * (ph A₂ B₂).1 * (ph A₃ B₄).1
  - (ph A₁ B₃).1 * (ph A₂ B₄).1 * (ph A₃ B₂).1
  - (ph A₁ B₄).1 * (ph A₂ B₂).1 * (ph A₃ B₃).1
  + (ph A₁ B₄).1 * (ph A₂ B₃).1 * (ph A₃ B₂).1

theorem quartTerm_eq_last (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hz₂ : ph a.2.2.2 b.2.1 = (0, 0))
    (hz₃ : ph a.2.2.2 b.2.2.1 = (0, 0))
    (hz₄ : ph a.2.2.2 b.2.2.2 = (0, 0)) :
    quartTerm ph a b =
      quartExteriorCoeff ph a.1 a.2.1 a.2.2.1 b.2.1 b.2.2.1 b.2.2.2 *
        (ph a.2.2.2 b.1).1 := by
  simp [quartTerm, quartExteriorCoeff, hz₂, hz₃, hz₄]
  ring

theorem quartExteriorCoeff_specializes
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (A₁ A₂ A₃ B₂ B₃ B₄ : List ℕ)
    (h₁ : ∀ W, Specializes (phi (laurentTable s) A₁ W).1 (phi t A₁ W).1)
    (h₂ : ∀ W, Specializes (phi (laurentTable s) A₂ W).1 (phi t A₂ W).1)
    (h₃ : ∀ W, Specializes (phi (laurentTable s) A₃ W).1 (phi t A₃ W).1) :
    Specializes
      (quartExteriorCoeff (phi (laurentTable s)) A₁ A₂ A₃ B₂ B₃ B₄)
      (quartExteriorCoeff (phi t) A₁ A₂ A₃ B₂ B₃ B₄) := by
  unfold quartExteriorCoeff
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact h₁ _
    | exact h₂ _
    | exact h₃ _

theorem quartTerm_regular_specializes
    (s : ℕ → ℕ → PowerSeries K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (h₁ : RegularOn (endpointTable s) a.1)
    (h₂ : RegularOn (endpointTable s) a.2.1)
    (h₃ : RegularOn (endpointTable s) a.2.2.1)
    (h₄ : RegularOn (endpointTable s) a.2.2.2) :
    Specializes (quartTerm (phi (laurentTable s)) a b)
      (quartTerm (phi (endpointTable s)) a b) := by
  unfold quartTerm
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact (phi_specializes_of_regular s a.1 _ h₁).1
    | exact (phi_specializes_of_regular s a.2.1 _ h₂).1
    | exact (phi_specializes_of_regular s a.2.2.1 _ h₃).1
    | exact (phi_specializes_of_regular s a.2.2.2 _ h₄).1

theorem marked_quart_right_zeros (t : ℕ → ℕ → K)
    (I J Y R : List ℕ) (hB : (J ++ Y).Nodup)
    (hJ : J.Perm I) (hJne : J ≠ [])
    (b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp4 (J ++ Y)) :
    phi t (R ++ I) b.2.1 = (0, 0) ∧
      phi t (R ++ I) b.2.2.1 = (0, 0) ∧
      phi t (R ++ I) b.2.2.2 = (0, 0) := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄, heq⟩ := decomp4_spec hb
  have heq' : b.1 ++ (b.2.1 ++ b.2.2.1 ++ b.2.2.2) = J ++ Y := by
    simpa only [List.append_assoc] using heq
  constructor
  · exact phi_marked_zero_after_first_right_block t I J Y b.1
      (b.2.1 ++ b.2.2.1 ++ b.2.2.2) R b.2.1 hB hJ hJne hb₁ heq'
      ((List.sublist_append_left b.2.1 b.2.2.1).trans
        (List.sublist_append_left _ b.2.2.2))
  constructor
  · exact phi_marked_zero_after_first_right_block t I J Y b.1
      (b.2.1 ++ b.2.2.1 ++ b.2.2.2) R b.2.2.1 hB hJ hJne hb₁ heq'
      ((List.sublist_append_right b.2.1 b.2.2.1).trans
        (List.sublist_append_left _ b.2.2.2))
  · exact phi_marked_zero_after_first_right_block t I J Y b.1
      (b.2.1 ++ b.2.2.1 ++ b.2.2.2) R b.2.2.2 hB hJ hJne hb₁ heq'
      (List.sublist_append_right (b.2.1 ++ b.2.2.1) b.2.2.2)

theorem marked_quart_first_short_zero (t : ℕ → ℕ → K)
    (I J Y R : List ℕ) (hB : (J ++ Y).Nodup) (hJ : J.Perm I)
    (b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp4 (J ++ Y)) (hshort : b.1.length < J.length) :
    phi t (R ++ I) b.1 = (0, 0) := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄, heq⟩ := decomp4_spec hb
  apply phi_zero_of_not_perm
  intro hp
  have hsub := first_right_marked_of_phi_support I J Y R b.1
    (b.2.1 ++ b.2.2.1 ++ b.2.2.2) hB hJ
    (by simpa only [List.append_assoc] using heq) hp
  have hl := hsub.length_le
  omega

theorem quartTerm_marked_zero_of_first_short (t : ℕ → ℕ → K)
    (I J Y R : List ℕ) (hB : (J ++ Y).Nodup)
    (hJ : J.Perm I) (hJne : J ≠ [])
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a.2.2.2 = R ++ I) (hb : b ∈ decomp4 (J ++ Y))
    (hshort : b.1.length < J.length) :
    quartTerm (phi t) a b = 0 := by
  obtain ⟨hz₂, hz₃, hz₄⟩ := marked_quart_right_zeros t I J Y R hB hJ hJne b hb
  have hz₁ := marked_quart_first_short_zero t I J Y R hB hJ b hb hshort
  rw [quartTerm_eq_last (phi t) a b (by simpa only [ha] using hz₂)
    (by simpa only [ha] using hz₃) (by simpa only [ha] using hz₄)]
  simp [ha, hz₁]

theorem quart_exterior_regular
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ I)) :
    RegularOn (endpointTable s) a.1 ∧
      RegularOn (endpointTable s) a.2.1 ∧
      RegularOn (endpointTable s) a.2.2.1 := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, heq⟩ := decomp4_spec ha
  have hpref : RegularOn (endpointTable s)
      (a.1 ++ a.2.1 ++ a.2.2.1) :=
    regular_proper_prefix s X I _ a.2.2.2 hA hI ha₄
      (by simpa only [List.append_assoc] using heq) hother
  constructor
  · exact regular_sublist _ hpref
      ((List.sublist_append_left a.1 a.2.1).trans
        (List.sublist_append_left _ a.2.2.1))
  constructor
  · exact regular_sublist _ hpref
      ((List.sublist_append_right a.1 a.2.1).trans
        (List.sublist_append_left _ a.2.2.1))
  · exact regular_sublist _ hpref
      (List.sublist_append_right (a.1 ++ a.2.1) a.2.2.1)

theorem quart_last_regular_of_short
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ I))
    (hshort : a.2.2.2.length < I.length) :
    RegularOn (endpointTable s) a.2.2.2 := by
  have hsub := (sublist_block_four ha).2.2.2
  have hproper : a.2.2.2.length < (X ++ I).length := by
    simp only [List.length_append]
    omega
  have hno : ¬ I.Sublist a.2.2.2 := by
    intro h
    have := h.length_le
    omega
  exact regular_of_no_cut_sublist s X I a.2.2.2 hA hsub hproper hno hother

theorem quartTerm_cut_zero_of_last_short
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ I))
    (hshort : a.2.2.2.length < I.length)
    (b : List ℕ × List ℕ × List ℕ × List ℕ) :
    CayleySoftRegular.Specializes
      (sA (laurentTable s) I * quartTerm (phi (laurentTable s)) a b) 0 := by
  obtain ⟨hr₁, hr₂, hr₃⟩ := quart_exterior_regular s X I hA hI hother a ha
  have hr₄ := quart_last_regular_of_short s X I hA hother a ha hshort
  have hterm := quartTerm_regular_specializes s a b hr₁ hr₂ hr₃ hr₄
  simpa using specializes_mul (cut_channel_specializes_zero s I U hcut) hterm

/-- The marked strict subtree residue follows from the already proved 140
leading numerator theorem; no source factorization is assumed here. -/
theorem marked_current_specializes
    (s : ℕ → ℕ → PowerSeries K) (X I J R V : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (hR : R.Sublist X) (hRlt : R.length < X.length) :
    Specializes
      (sA (laurentTable s) I *
        (phi (laurentTable s) (R ++ I) (J ++ V)).1)
      ((numer (endpointTable s) I J).1 *
        (phi (collapsedTable (endpointTable s) I q)
          (R ++ [q]) (q :: V)).1) := by
  let t := collapsedTable (endpointTable s) I q
  by_cases hRnil : R = []
  · subst R
    simpa only [List.nil_append, scaledPair, truncatedProduct] using
      (cut_current_base_all_V s t X I J q hX hI2 hJ U hU
        hcutmass hother V).1
  by_cases hVnil : V = []
  · subst V
    simp only [List.append_nil]
    have hbad : ¬ J.Perm (R ++ I) := by
      intro hp
      have hl := hp.length_eq
      have hjl := hJ.length_eq
      simp only [List.length_append] at hl
      exact hRnil (List.length_eq_zero_iff.mp (by omega))
    have hbadq : ¬ [q].Perm (R ++ [q]) := by
      intro hp
      have hl := hp.length_eq
      simp only [List.length_append, List.length_singleton] at hl
      exact hRnil (List.length_eq_zero_iff.mp (by omega))
    rw [phi_zero_of_not_perm (laurentTable s) hbad,
      phi_zero_of_not_perm t hbadq]
    simpa using (specializes_zero (K := K))
  have hRA : (R ++ I).Sublist (X ++ I) :=
    hR.append (List.Sublist.refl I)
  have hAnodup : (R ++ I).Nodup := hA.sublist hRA
  have hqR : q ∉ R ++ I := fun z => hq (hRA.mem z)
  have hotherR : ∀ T, T.Sublist (R ++ I) → 2 ≤ T.length →
      T.length < (R ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0 := by
    intro T hT hT2 hTp hnot
    apply hother T (hT.trans hRA) hT2
    · simp only [List.length_append] at hTp ⊢
      omega
    · exact hnot
  have hnum := numer_leading_suffix_cut s I J q hI2 hJ U hU hcutmass
    R hRnil hAnodup hqR hotherR V hVnil
  exact current_cut_of_numer_leading s X I R J V q
    (numer (endpointTable s) I J).1 hI2 hR hRnil hRlt
    hq U hcutmass hother hnum

theorem phi_marked_q_zero (t : ℕ → ℕ → K) (R B : List ℕ)
    (q : ℕ) (hqB : q ∉ B) : phi t (R ++ [q]) B = (0, 0) := by
  apply phi_zero_of_not_perm
  intro hp
  exact hqB (hp.mem_iff.mpr (by simp))

theorem quart_exterior_sublist_X (X I R : List ℕ)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ I)) (hlast : a.2.2.2 = R ++ I) :
    a.1.Sublist X ∧ a.2.1.Sublist X ∧ a.2.2.1.Sublist X := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, heq⟩ := decomp4_spec ha
  have heq' : (a.1 ++ a.2.1 ++ a.2.2.1 ++ R) ++ I = X ++ I := by
    simpa only [hlast, List.append_assoc] using heq
  have hXeq : a.1 ++ a.2.1 ++ a.2.2.1 ++ R = X :=
    List.append_cancel_right heq'
  constructor
  · rw [← hXeq]
    exact ((List.sublist_append_left a.1 a.2.1).trans
      (List.sublist_append_left _ a.2.2.1)).trans
      (List.sublist_append_left _ R)
  constructor
  · rw [← hXeq]
    exact ((List.sublist_append_right a.1 a.2.1).trans
      (List.sublist_append_left _ a.2.2.1)).trans
      (List.sublist_append_left _ R)
  · rw [← hXeq]
    exact (List.sublist_append_right (a.1 ++ a.2.1) a.2.2.1).trans
      (List.sublist_append_left _ R)

/-- A marked four-vertex term has the same Laurent residue as the
corresponding collapsed term, including all sixteen original signs. -/
theorem quartTerm_marked_specializes
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (R V : List ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hB : (J ++ Y).Nodup)
    (hq : q ∉ X ++ I) (hqB : q ∉ J ++ Y)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ha : a ∈ decomp4 (X ++ I)) (hb : b ∈ decomp4 (J ++ Y))
    (hR : R.Sublist X) (hRlt : R.length < X.length)
    (hlast : a.2.2.2 = R ++ I) (hfirst : b.1 = J ++ V) :
    Specializes
      (sA (laurentTable s) I * quartTerm (phi (laurentTable s)) a b)
      ((numer (endpointTable s) I J).1 *
        quartTerm (phi (collapsedTable (endpointTable s) I q))
          (a.1, a.2.1, a.2.2.1, R ++ [q])
          (q :: V, b.2.1, b.2.2.1, b.2.2.2)) := by
  let t := collapsedTable (endpointTable s) I q
  have hIne : I ≠ [] := by intro h; simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have hl := hJ.length_eq
    simp [h] at hl
    omega
  obtain ⟨hP₁, hP₂, hP₃⟩ := quart_exterior_sublist_X X I R a ha hlast
  have hqX : q ∉ X := fun hx => hq (List.mem_append.mpr (Or.inl hx))
  have hreg₁ : ∀ W, Specializes (phi (laurentTable s) a.1 W).1 (phi t a.1 W).1 :=
    fun W => (phi_external_specializes_collapsed s X I a.1 W q hA hIne hqX hP₁ hother).1
  have hreg₂ : ∀ W, Specializes (phi (laurentTable s) a.2.1 W).1 (phi t a.2.1 W).1 :=
    fun W => (phi_external_specializes_collapsed s X I a.2.1 W q hA hIne hqX hP₂ hother).1
  have hreg₃ : ∀ W, Specializes (phi (laurentTable s) a.2.2.1 W).1 (phi t a.2.2.1 W).1 :=
    fun W => (phi_external_specializes_collapsed s X I a.2.2.1 W q hA hIne hqX hP₃ hother).1
  have hcoeff := quartExteriorCoeff_specializes s t a.1 a.2.1 a.2.2.1
    b.2.1 b.2.2.1 b.2.2.2 hreg₁ hreg₂ hreg₃
  have hmarked := marked_current_specializes s X I J R V q hX hI2 hJ
    hA hq U hU hcutmass hother hR hRlt
  have hz := marked_quart_right_zeros (laurentTable s) I J Y R hB hJ hJne b hb
  have hzb₂ : phi t (R ++ [q]) b.2.1 = (0, 0) :=
    phi_marked_q_zero t R b.2.1 q
      (fun z => hqB ((sublist_block_four hb).2.1.mem z))
  have hzb₃ : phi t (R ++ [q]) b.2.2.1 = (0, 0) :=
    phi_marked_q_zero t R b.2.2.1 q
      (fun z => hqB ((sublist_block_four hb).2.2.1.mem z))
  have hzb₄ : phi t (R ++ [q]) b.2.2.2 = (0, 0) :=
    phi_marked_q_zero t R b.2.2.2 q
      (fun z => hqB ((sublist_block_four hb).2.2.2.mem z))
  have hprod := specializes_mul hcoeff hmarked
  rw [quartTerm_eq_last (phi (laurentTable s)) a b
    (by simpa only [hlast] using hz.1)
    (by simpa only [hlast] using hz.2.1)
    (by simpa only [hlast] using hz.2.2)]
  rw [quartTerm_eq_last (phi t)
    (a.1, a.2.1, a.2.2.1, R ++ [q])
    (q :: V, b.2.1, b.2.2.1, b.2.2.2)
    hzb₂ hzb₃ hzb₄]
  rw [hlast, hfirst]
  convert hprod using 1 <;> ring

def cutQuartTerm (s₀ : ℕ → ℕ → K) (I J : List ℕ) (q : ℕ)
    (inner₀ : K) (a b : List ℕ × List ℕ × List ℕ × List ℕ) : K :=
  if I.length ≤ a.2.2.2.length then
    if J.length ≤ b.1.length then
      inner₀ * quartTerm (phi (collapsedTable s₀ I q))
        (a.1, a.2.1, a.2.2.1,
          a.2.2.2.take (a.2.2.2.length - I.length) ++ [q])
        (q :: b.1.drop J.length, b.2.1, b.2.2.1, b.2.2.2)
    else 0
  else 0

theorem quartTerm_cut_specializes
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hB : (J ++ Y).Nodup)
    (hq : q ∉ X ++ I) (hqB : q ∉ J ++ Y)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ha : a ∈ decomp4 (X ++ I)) (hb : b ∈ decomp4 (J ++ Y)) :
    Specializes
      (sA (laurentTable s) I * quartTerm (phi (laurentTable s)) a b)
      (cutQuartTerm (endpointTable s) I J q (numer (endpointTable s) I J).1 a b) := by
  have hIne : I ≠ [] := by intro h; simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have hl := hJ.length_eq
    simp [h] at hl
    omega
  by_cases haLong : I.length ≤ a.2.2.2.length
  · obtain ⟨ha₁, ha₂, ha₃, ha₄, heqA⟩ := decomp4_spec ha
    have heqA' : (a.1 ++ a.2.1 ++ a.2.2.1) ++ a.2.2.2 = X ++ I := by
      simpa only [List.append_assoc] using heqA
    obtain ⟨R₀, hR₀⟩ := marked_suffix_of_length X I
      (a.1 ++ a.2.1 ++ a.2.2.1) a.2.2.2 heqA' haLong
    have hIsub : I.Sublist a.2.2.2 := by
      rw [hR₀]
      exact List.sublist_append_right R₀ I
    obtain ⟨R, hR, hlast, hXeq, hRlt⟩ :=
      decomp4_last_marked_shape X I hA a ha hIsub
    have htake : a.2.2.2.take (a.2.2.2.length - I.length) = R := by
      rw [hlast]
      simp [List.length_append]
    by_cases hbLong : J.length ≤ b.1.length
    · obtain ⟨hb₁, hb₂, hb₃, hb₄, heqB⟩ := decomp4_spec hb
      have heqB' : b.1 ++ (b.2.1 ++ b.2.2.1 ++ b.2.2.2) = J ++ Y := by
        simpa only [List.append_assoc] using heqB
      obtain ⟨V, hfirst⟩ := marked_first_of_length J Y b.1
        (b.2.1 ++ b.2.2.1 ++ b.2.2.2) heqB' hbLong
      have hdrop : b.1.drop J.length = V := by
        rw [hfirst]
        simp
      simpa [cutQuartTerm, haLong, hbLong, htake, hdrop] using
        quartTerm_marked_specializes s X I J Y q a b R V hX hI2 hJ
          hA hB hq hqB U hU hcutmass hother ha hb hR hRlt hlast hfirst
    · have hz := quartTerm_marked_zero_of_first_short (laurentTable s)
        I J Y R hB hJ hJne a b hlast hb (Nat.lt_of_not_ge hbLong)
      rw [hz]
      simpa [cutQuartTerm, haLong, hbLong] using (specializes_zero (K := K))
  · have hz := quartTerm_cut_zero_of_last_short s X I hA hIne U
      hcutmass hother a ha (Nat.lt_of_not_ge haLong) b
    simpa [cutQuartTerm, haLong] using hz

private theorem mul_sum {R α : Type*} [Semiring R] (d : R)
    (L : List α) (f : α → R) :
    d * (L.map f).sum = (L.map fun a => d * f a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [mul_add, ih]

private theorem mul_double_sum {R α β : Type*} [Semiring R] (d : R)
    (L : List α) (M : List β) (f : α → β → R) :
    d * ((L.map fun a => (M.map fun b => f a b).sum).sum) =
      (L.map fun a => (M.map fun b => d * f a b).sum).sum := by
  rw [mul_sum d L]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact mul_sum d M (f a)

theorem quartPart_cut_specializes_reduced
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hB : (J ++ Y).Nodup)
    (hq : q ∉ X ++ I) (hqB : q ∉ J ++ Y)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        quartPart (phi (laurentTable s)) (X ++ I) (J ++ Y))
      ((decomp4 (X ++ I)).map fun a =>
        ((decomp4 (J ++ Y)).map fun b =>
          cutQuartTerm (endpointTable s) I J q
            (numer (endpointTable s) I J).1 a b).sum).sum := by
  rw [quartPart_eq_sum_term,
    mul_double_sum (sA (laurentTable s) I)
      (decomp4 (X ++ I)) (decomp4 (J ++ Y))]
  apply specializes_sum (decomp4 (X ++ I))
  intro a ha
  apply specializes_sum (decomp4 (J ++ Y))
  intro b hb
  exact quartTerm_cut_specializes s X I J Y q a b hX hI2 hJ
    hA hB hq hqB U hU hcutmass hother ha hb

theorem decomp4_first_q (Y : List ℕ) (q : ℕ)
    (b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp4 (q :: Y)) : q :: b.1.tail = b.1 := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄, heq⟩ := decomp4_spec hb
  cases h : b.1 with
  | nil => exact (hb₁ h).elim
  | cons x xs =>
    have hx : x = q := by
      rw [h] at heq
      simp only [List.cons_append, List.cons.injEq] at heq
      exact heq.1
    subst x
    simp

theorem decomp4_last_q (X : List ℕ) (q : ℕ)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ [q])) : a.2.2.2.dropLast ++ [q] = a.2.2.2 := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, heq⟩ := decomp4_spec ha
  have heq' : (a.1 ++ a.2.1 ++ a.2.2.1) ++ a.2.2.2 = X ++ [q] := by
    simpa only [List.append_assoc] using heq
  obtain ⟨R, hR⟩ := marked_suffix_of_length X [q]
    (a.1 ++ a.2.1 ++ a.2.2.1) a.2.2.2 heq'
    (by have hp := List.length_pos_of_ne_nil ha₄; simp only [List.length_singleton]; omega)
  rw [hR]
  simp

/-- The two finite four-block index maps replace the marked suffix and
prefix by one label. This is an equality for the actual 029 source sum. -/
theorem cutQuartTerm_sum_eq_collapsed
    (s₀ : ℕ → ℕ → K) (X I J Y : List ℕ) (q : ℕ)
    (inner₀ : K) (hI : I ≠ []) (hJ : J ≠ []) :
    ((decomp4 (X ++ I)).map fun a =>
      ((decomp4 (J ++ Y)).map fun b =>
        cutQuartTerm s₀ I J q inner₀ a b).sum).sum =
      inner₀ * quartPart (phi (collapsedTable s₀ I q))
        (X ++ [q]) (q :: Y) := by
  let t := collapsedTable s₀ I q
  let F : List ℕ → List ℕ → List ℕ → List ℕ → K :=
    fun A₁ A₂ A₃ R =>
      ((decomp4 (q :: Y)).map fun b =>
        inner₀ * quartTerm (phi t)
          (A₁, A₂, A₃, R ++ [q]) b).sum
  have hprefix (a : List ℕ × List ℕ × List ℕ × List ℕ) :
      ((decomp4 (J ++ Y)).map fun b =>
        if J.length ≤ b.1.length then
          inner₀ * quartTerm (phi t)
            (a.1, a.2.1, a.2.2.1,
              a.2.2.2.take (a.2.2.2.length - I.length) ++ [q])
            (q :: b.1.drop J.length, b.2.1, b.2.2.1, b.2.2.2)
        else 0).sum =
      F a.1 a.2.1 a.2.2.1
        (a.2.2.2.take (a.2.2.2.length - I.length)) := by
    have hp := sum_decomp4_prefix_marked J Y q hJ
      (fun V B₂ B₃ B₄ =>
        inner₀ * quartTerm (phi t)
          (a.1, a.2.1, a.2.2.1,
            a.2.2.2.take (a.2.2.2.length - I.length) ++ [q])
          (q :: V, B₂, B₃, B₄))
    calc
      _ = ((decomp4 (q :: Y)).map fun b =>
          inner₀ * quartTerm (phi t)
            (a.1, a.2.1, a.2.2.1,
              a.2.2.2.take (a.2.2.2.length - I.length) ++ [q])
            (q :: b.1.tail, b.2.1, b.2.2.1, b.2.2.2)).sum := hp
      _ = F a.1 a.2.1 a.2.2.1
            (a.2.2.2.take (a.2.2.2.length - I.length)) := by
        unfold F
        apply congrArg List.sum
        apply List.map_congr_left
        intro b hb
        rw [decomp4_first_q Y q b hb]
  have hrewrite :
      ((decomp4 (X ++ I)).map fun a =>
        ((decomp4 (J ++ Y)).map fun b =>
          cutQuartTerm s₀ I J q inner₀ a b).sum).sum =
      ((decomp4 (X ++ I)).map fun a =>
        if I.length ≤ a.2.2.2.length then
          F a.1 a.2.1 a.2.2.1
            (a.2.2.2.take (a.2.2.2.length - I.length))
        else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    by_cases hlong : I.length ≤ a.2.2.2.length
    · simpa [cutQuartTerm, hlong, t] using hprefix a
    · simp [cutQuartTerm, hlong]
  rw [hrewrite]
  have hsuffix := sum_decomp4_suffix_marked X I q hI F
  change ((decomp4 (X ++ I)).map fun a =>
      if I.length ≤ a.2.2.2.length then
        F a.1 a.2.1 a.2.2.1
          (a.2.2.2.take (a.2.2.2.length - I.length))
      else 0).sum =
      ((decomp4 (X ++ [q])).map fun a =>
        F a.1 a.2.1 a.2.2.1 a.2.2.2.dropLast).sum at hsuffix
  rw [hsuffix]
  rw [quartPart_eq_sum_term,
    mul_double_sum inner₀ (decomp4 (X ++ [q])) (decomp4 (q :: Y))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  unfold F
  rw [decomp4_last_q X q a ha]

/-- Actual quartic source cut for every exterior ordering on the same
distinct label set. The retained factor is the original 029 leading
marked numerator, with no vertex normalization adjustment. -/
theorem quartPart_leading_suffix_cut_of_perm
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hY : Y.Perm X) (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        quartPart (phi (laurentTable s)) (X ++ I) (J ++ Y))
      ((numer (endpointTable s) I J).1 *
        quartPart (phi (collapsedTable (endpointTable s) I q))
          (X ++ [q]) (q :: Y)) := by
  have hperm : (J ++ Y).Perm (X ++ I) :=
    (hJ.append hY).trans List.perm_append_comm
  have hB : (J ++ Y).Nodup := hA.perm hperm.symm
  have hqB : q ∉ J ++ Y := fun hx => hq (hperm.mem_iff.mp hx)
  have hIne : I ≠ [] := by intro h; simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have hl := hJ.length_eq
    simp [h] at hl
    omega
  have hred := quartPart_cut_specializes_reduced s X I J Y q hX hI2 hJ
    hA hB hq hqB U hU hcutmass hother
  rw [cutQuartTerm_sum_eq_collapsed (endpointTable s) X I J Y q
    (numer (endpointTable s) I J).1 hIne hJne] at hred
  exact hred

private theorem quartProduct_zero_not_perm (r : ℕ → ℕ → K)
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ C₁ C₂ C₃ C₄ : List ℕ)
    (hnot : ¬ (B₁ ++ B₂ ++ B₃ ++ B₄).Perm (A₁ ++ A₂ ++ A₃ ++ A₄))
    (hcount : ∀ x : ℕ,
      (C₁ ++ C₂ ++ C₃ ++ C₄).count x =
        (B₁ ++ B₂ ++ B₃ ++ B₄).count x) :
    (phi r A₁ C₁).1 * (phi r A₂ C₂).1 *
      (phi r A₃ C₃).1 * (phi r A₄ C₄).1 = 0 := by
  by_cases h₁ : C₁.Perm A₁
  · by_cases h₂ : C₂.Perm A₂
    · by_cases h₃ : C₃.Perm A₃
      · by_cases h₄ : C₄.Perm A₄
        · have hc : (C₁ ++ C₂ ++ C₃ ++ C₄).Perm
              (A₁ ++ A₂ ++ A₃ ++ A₄) := by
            simpa only [List.append_assoc] using
              (((h₁.append h₂).append h₃).append h₄)
          have hb : (B₁ ++ B₂ ++ B₃ ++ B₄).Perm
              (C₁ ++ C₂ ++ C₃ ++ C₄) :=
            (List.perm_iff_count).2 (fun x => (hcount x).symm)
          exact (hnot (hb.trans hc)).elim
        · simp [phi_zero_of_not_perm r h₄]
      · simp [phi_zero_of_not_perm r h₃]
    · simp [phi_zero_of_not_perm r h₂]
  · simp [phi_zero_of_not_perm r h₁]

theorem quartTerm_zero_of_not_perm (r : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hnot : ¬ (b.1 ++ b.2.1 ++ b.2.2.1 ++ b.2.2.2).Perm
      (a.1 ++ a.2.1 ++ a.2.2.1 ++ a.2.2.2)) :
    quartTerm (phi r) a b = 0 := by
  have z1 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.1 b.2.1 b.2.2.2 b.2.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z2 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.1 b.2.1 b.2.2.1 b.2.2.2 hnot (by intro x; simp only [List.count_append])
  have z3 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.1 b.2.2.1 b.2.1 b.2.2.2 hnot (by intro x; simp only [List.count_append] ; omega)
  have z4 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.1 b.2.2.2 b.2.1 b.2.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z5 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.1 b.1 b.2.2.1 b.2.2.2 hnot (by intro x; simp only [List.count_append] ; omega)
  have z6 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.1 b.1 b.2.2.2 b.2.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z7 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.1 b.2.2.1 b.1 b.2.2.2 hnot (by intro x; simp only [List.count_append] ; omega)
  have z8 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.1 b.2.2.2 b.1 b.2.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z9 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.1 b.1 b.2.2.2 b.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z10 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.1 b.2.1 b.2.2.2 b.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z11 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.1 b.2.2.2 b.1 b.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z12 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.1 b.2.2.2 b.2.1 b.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z13 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.2 b.1 b.2.2.1 b.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z14 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.2 b.2.1 b.2.2.1 b.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z15 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.2 b.2.2.1 b.1 b.2.1 hnot (by intro x; simp only [List.count_append] ; omega)
  have z16 := quartProduct_zero_not_perm r a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
    b.2.2.2 b.2.2.1 b.2.1 b.1 hnot (by intro x; simp only [List.count_append] ; omega)
  simp [quartTerm, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

theorem quartPart_zero_of_not_perm (r : ℕ → ℕ → K)
    (A B : List ℕ) (hnot : ¬ B.Perm A) :
    quartPart (phi r) A B = 0 := by
  rw [quartPart_eq_sum_term]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  have heA := (decomp4_spec ha).2.2.2.2
  have heB := (decomp4_spec hb).2.2.2.2
  apply quartTerm_zero_of_not_perm
  intro hp
  apply hnot
  simpa only [heA, heB] using hp

private theorem exterior_perm_of_full_perm (X I J Y : List ℕ)
    (hJ : J.Perm I) (hp : (J ++ Y).Perm (X ++ I)) : Y.Perm X := by
  have hpI : (I ++ Y).Perm (X ++ I) :=
    (hJ.symm.append (List.Perm.refl Y)).trans hp
  have hpII : (I ++ Y).Perm (I ++ X) :=
    hpI.trans List.perm_append_comm
  exact (List.perm_append_left_iff I).mp hpII

private theorem exterior_perm_of_collapsed_perm (X Y : List ℕ) (q : ℕ)
    (hp : (q :: Y).Perm (X ++ [q])) : Y.Perm X := by
  have hp' : (q :: Y).Perm (q :: X) :=
    hp.trans List.perm_append_comm
  exact hp'.cons_inv

/-- The actual four-child BG source has the leading marked suffix residue for
arbitrary right exterior words. If the exterior label sets differ, both
quartic sources vanish by their exact permutation support. -/
theorem quartPart_leading_suffix_cut
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        quartPart (phi (laurentTable s)) (X ++ I) (J ++ Y))
      ((numer (endpointTable s) I J).1 *
        quartPart (phi (collapsedTable (endpointTable s) I q))
          (X ++ [q]) (q :: Y)) := by
  by_cases hY : Y.Perm X
  · exact quartPart_leading_suffix_cut_of_perm s X I J Y q hX hI2 hJ
      hY hA hq U hU hcutmass hother
  · have hbad : ¬ (J ++ Y).Perm (X ++ I) :=
      fun hp => hY (exterior_perm_of_full_perm X I J Y hJ hp)
    have hbadq : ¬ (q :: Y).Perm (X ++ [q]) :=
      fun hp => hY (exterior_perm_of_collapsed_perm X Y q hp)
    rw [quartPart_zero_of_not_perm (laurentTable s) (X ++ I) (J ++ Y) hbad,
      quartPart_zero_of_not_perm
        (collapsedTable (endpointTable s) I q) (X ++ [q]) (q :: Y) hbadq]
    simpa using (specializes_zero (K := K))

end

end YMEYM.BGQuarticCut165
