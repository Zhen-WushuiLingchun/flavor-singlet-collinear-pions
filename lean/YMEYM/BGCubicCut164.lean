import YMEYM.BGRightCutGeneral140

/-! Actual cubic BG source at a single suffix cut. -/
set_option autoImplicit false

namespace YMEYM.BGCubicCut164

open DiskPeriodBG CayleySoftRegular ChiralSoftRegular BGRightCut140

noncomputable section
variable {K : Type*} [Field K]

private def cubTerm (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ) : K :=
  kdot s a.1 a.2.1 *
      ((ph a.1 b.1).1 * (ph a.2.1 b.2.2).1 * (ph a.2.2 b.2.1).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.2.2).1
        + (ph a.1 b.2.2).1 * (ph a.2.1 b.1).1 * (ph a.2.2 b.2.1).1
        - (ph a.1 b.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.1).1)
    + kdot s a.2.1 a.2.2 *
      ((ph a.1 b.2.1).1 * (ph a.2.1 b.1).1 * (ph a.2.2 b.2.2).1
        - (ph a.1 b.1).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.2.2).1
        + (ph a.1 b.2.1).1 * (ph a.2.1 b.2.2).1 * (ph a.2.2 b.1).1
        - (ph a.1 b.2.2).1 * (ph a.2.1 b.2.1).1 * (ph a.2.2 b.1).1)

private theorem cubPart_eq_sum_cubTerm
    (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (A B : List ℕ) :
    cubPart s ph A B =
      ((decomp3 A).map fun a => ((decomp3 B).map fun b => cubTerm s ph a b).sum).sum := rfl

private def cubLastTerm (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K)
    (A₁ A₂ A₃ B₁ B₂ B₃ : List ℕ) : K :=
  -(kdot s A₁ A₂ *
      ((ph A₁ B₃).1 * (ph A₂ B₂).1 * (ph A₃ B₁).1))
    + kdot s A₂ A₃ *
      ((ph A₁ B₂).1 * (ph A₂ B₃).1 * (ph A₃ B₁).1
        - (ph A₁ B₃).1 * (ph A₂ B₂).1 * (ph A₃ B₁).1)

private theorem cubTerm_eq_cubLastTerm
    (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ)
    (hz₂ : ph a.2.2 b.2.1 = (0, 0))
    (hz₃ : ph a.2.2 b.2.2 = (0, 0)) :
    cubTerm s ph a b =
      cubLastTerm s ph a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 := by
  simp [cubTerm, cubLastTerm, hz₂, hz₃]

private theorem cubic_exterior_regular
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I)) :
    RegularOn (endpointTable s) a.1 ∧
      RegularOn (endpointTable s) a.2.1 := by
  obtain ⟨ha1, ha2, ha3, heq⟩ := decomp3_spec ha
  have hpref : RegularOn (endpointTable s) (a.1 ++ a.2.1) :=
    regular_proper_prefix s X I (a.1 ++ a.2.1) a.2.2 hA hI ha3
      (by simpa only [List.append_assoc] using heq) hother
  constructor
  · exact regular_sublist _ hpref (List.sublist_append_left _ _)
  · exact regular_sublist _ hpref (List.sublist_append_right _ _)

private theorem cubic_last_regular_of_short
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I))
    (hshort : a.2.2.length < I.length) :
    RegularOn (endpointTable s) a.2.2 := by
  obtain ⟨ha1, ha2, ha3, heq⟩ := decomp3_spec ha
  obtain ⟨_, _, hsub⟩ := sublist_block_three ha
  have hproper : a.2.2.length < (X ++ I).length := by
    simp only [List.length_append]
    omega
  have hno : ¬ I.Sublist a.2.2 := by
    intro h
    have := h.length_le
    omega
  exact regular_of_no_cut_sublist s X I a.2.2 hA hsub hproper hno hother

private theorem cubTerm_regular_of_short
    (s : ℕ → ℕ → PowerSeries K) (X I : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I))
    (hshort : a.2.2.length < I.length)
    (b : List ℕ × List ℕ × List ℕ) :
    Specializes (cubTerm (laurentTable s) (phi (laurentTable s)) a b)
      (cubTerm (endpointTable s) (phi (endpointTable s)) a b) := by
  obtain ⟨hr1, hr2⟩ := cubic_exterior_regular s X I hA hI hother a ha
  have hr3 := cubic_last_regular_of_short s X I hA hother a ha hshort
  unfold cubTerm
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact kdot_specializes s _ _
    | exact (phi_specializes_of_regular s a.1 _ hr1).1
    | exact (phi_specializes_of_regular s a.2.1 _ hr2).1
    | exact (phi_specializes_of_regular s a.2.2 _ hr3).1

private theorem cubic_marked_right_zeros
    (t : ℕ → ℕ → K) (I J Y R : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I) (hJne : J ≠ [])
    (b : List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp3 (J ++ Y)) :
    phi t (R ++ I) b.2.1 = (0, 0) ∧
      phi t (R ++ I) b.2.2 = (0, 0) := by
  obtain ⟨hb1, hb2, hb3, heq⟩ := decomp3_spec hb
  have heq' : b.1 ++ (b.2.1 ++ b.2.2) = J ++ Y := by
    simpa only [List.append_assoc] using heq
  constructor
  · exact phi_marked_zero_after_first_right_block t I J Y b.1
      (b.2.1 ++ b.2.2) R b.2.1 hB hJ hJne hb1 heq'
      (List.sublist_append_left _ _)
  · exact phi_marked_zero_after_first_right_block t I J Y b.1
      (b.2.1 ++ b.2.2) R b.2.2 hB hJ hJne hb1 heq'
      (List.sublist_append_right _ _)

private theorem cubic_marked_first_short_zero
    (t : ℕ → ℕ → K) (I J Y R : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I)
    (b : List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp3 (J ++ Y))
    (hshort : b.1.length < J.length) :
    phi t (R ++ I) b.1 = (0, 0) := by
  obtain ⟨hb1, hb2, hb3, heq⟩ := decomp3_spec hb
  apply phi_zero_of_not_perm
  intro hp
  have hsub := first_right_marked_of_phi_support I J Y R b.1
    (b.2.1 ++ b.2.2) hB hJ (by simpa only [List.append_assoc] using heq) hp
  have hl := hsub.length_le
  omega

private theorem cubTerm_marked_zero_of_first_short
    (t : ℕ → ℕ → K) (I J Y R : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I) (hJne : J ≠ [])
    (a b : List ℕ × List ℕ × List ℕ)
    (ha : a.2.2 = R ++ I) (hb : b ∈ decomp3 (J ++ Y))
    (hshort : b.1.length < J.length) :
    cubTerm t (phi t) a b = 0 := by
  obtain ⟨hz₂, hz₃⟩ := cubic_marked_right_zeros t I J Y R hB hJ hJne b hb
  have hz₁ := cubic_marked_first_short_zero t I J Y R hB hJ b hb hshort
  simp [cubTerm, ha, hz₁, hz₂, hz₃]

private theorem cubTerm_marked_eq_last
    (t : ℕ → ℕ → K) (I J Y R : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I) (hJne : J ≠ [])
    (a b : List ℕ × List ℕ × List ℕ)
    (ha : a.2.2 = R ++ I) (hb : b ∈ decomp3 (J ++ Y)) :
    cubTerm t (phi t) a b =
      cubLastTerm t (phi t) a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 := by
  obtain ⟨hz₂, hz₃⟩ := cubic_marked_right_zeros t I J Y R hB hJ hJne b hb
  exact cubTerm_eq_cubLastTerm t (phi t) a b
    (by simpa only [ha] using hz₂) (by simpa only [ha] using hz₃)

theorem sum_decomp3_bimarked (X I J Y : List ℕ) (q : ℕ)
    (hI : I ≠ []) (hJ : J ≠ [])
    (f : List ℕ → List ℕ → List ℕ →
      List ℕ → List ℕ → List ℕ → K) :
    ((decomp3 (X ++ I)).map fun a =>
      if I.length ≤ a.2.2.length then
        ((decomp3 (J ++ Y)).map fun b =>
          if J.length ≤ b.1.length then
            f a.1 a.2.1 (a.2.2.take (a.2.2.length - I.length))
              (b.1.drop J.length) b.2.1 b.2.2 else 0).sum
      else 0).sum =
    ((decomp3 (X ++ [q])).map fun a =>
      ((decomp3 (q :: Y)).map fun b =>
        f a.1 a.2.1 a.2.2.dropLast b.1.tail b.2.1 b.2.2).sum).sum := by
  calc
    _ = ((decomp3 (X ++ [q])).map fun a =>
          ((decomp3 (J ++ Y)).map fun b =>
            if J.length ≤ b.1.length then
              f a.1 a.2.1 a.2.2.dropLast
                (b.1.drop J.length) b.2.1 b.2.2 else 0).sum).sum := by
      exact sum_decomp3_suffix_marked X I q hI
        (fun P Q R => ((decomp3 (J ++ Y)).map fun b =>
          if J.length ≤ b.1.length then
            f P Q R (b.1.drop J.length) b.2.1 b.2.2 else 0).sum)
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      exact sum_decomp3_prefix_marked J Y q hJ
        (fun V W Z => f a.1 a.2.1 a.2.2.dropLast V W Z)

/-- The marked child needed by the cubic source is strictly shorter on the
exterior side.  This follows from the already proved 140 leading numerator
factorization, with the empty exterior child handled by the single cut. -/
theorem marked_child_leading_cut
    (s : ℕ → ℕ → PowerSeries K) (X I J : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    ∀ R, R.Sublist X → R.length < X.length → ∀ V,
      Specializes
        (sA (laurentTable s) I *
          (phi (laurentTable s) (R ++ I) (J ++ V)).1)
        ((numer (endpointTable s) I J).1 *
          (phi (collapsedTable (endpointTable s) I q)
            (R ++ [q]) (q :: V)).1) := by
  intro R hR hRlt V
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
  have hRI : (R ++ I).Sublist (X ++ I) :=
    hR.append (List.Sublist.refl I)
  have hAnodup : (R ++ I).Nodup := hA.sublist hRI
  have hqR : q ∉ R ++ I := by
    intro z
    exact hq (hRI.mem z)
  have hotherR : ∀ T, T.Sublist (R ++ I) → 2 ≤ T.length →
      T.length < (R ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0 := by
    intro T hT hT2 hTp hnot
    apply hother T (hT.trans hRI) hT2
    · simp only [List.length_append] at hTp ⊢
      omega
    · exact hnot
  have hnum := numer_leading_suffix_cut s I J q hI2 hJ U hU
    hcutmass R hRnil hAnodup hqR hotherR V hVnil
  exact current_cut_of_numer_leading s X I R J V q
    (numer (endpointTable s) I J).1 hI2 hR hRnil hRlt
    hq U hcutmass hother hnum

private theorem scaled_four_specializes (d : LaurentSeries K)
    (x y z w : LaurentSeries K) (a b c e inner₀ : K)
    (hx : Specializes x a) (hy : Specializes y b)
    (hz : Specializes z c)
    (hw : Specializes (d * w) (inner₀ * e)) :
    Specializes (d * (x * y * z * w))
      (inner₀ * (a * b * c * e)) := by
  have h := specializes_mul (specializes_mul (specializes_mul hx hy) hz) hw
  convert h using 1 <;> ring

private theorem cubLastTerm_scaled_specializes
    (d : LaurentSeries K)
    (sL : ℕ → ℕ → LaurentSeries K) (t : ℕ → ℕ → K)
    (P Q M M' V V' W Z : List ℕ) (inner₀ : K)
    (hk12 : Specializes (kdot sL P Q) (kdot t P Q))
    (hk23 : Specializes (kdot sL Q M) (kdot t Q M'))
    (hPZ : Specializes (phi sL P Z).1 (phi t P Z).1)
    (hPW : Specializes (phi sL P W).1 (phi t P W).1)
    (hQW : Specializes (phi sL Q W).1 (phi t Q W).1)
    (hQZ : Specializes (phi sL Q Z).1 (phi t Q Z).1)
    (hM : Specializes (d * (phi sL M V).1)
      (inner₀ * (phi t M' V').1)) :
    Specializes
      (d * cubLastTerm sL (phi sL) P Q M V W Z)
      (inner₀ * cubLastTerm t (phi t) P Q M' V' W Z) := by
  have h1 := scaled_four_specializes d _ _ _ _ _ _ _ _ inner₀
    hk12 hPZ hQW hM
  have h2 := scaled_four_specializes d _ _ _ _ _ _ _ _ inner₀
    hk23 hPW hQZ hM
  have h3 := scaled_four_specializes d _ _ _ _ _ _ _ _ inner₀
    hk23 hPZ hQW hM
  have h := specializes_add (specializes_neg h1)
    (specializes_sub h2 h3)
  convert h using 1 <;> simp only [cubLastTerm] <;> ring

theorem right_word_nodup (X I J Y : List ℕ)
    (hA : (X ++ I).Nodup) (hJ : J.Perm I) (hY : Y.Perm X) :
    (J ++ Y).Nodup := by
  have hp : (J ++ Y).Perm (X ++ I) :=
    (hJ.append hY).trans List.perm_append_comm
  exact hp.nodup_iff.mpr hA

private theorem concat3_perm_of_blocks {α : Type*}
    (b₁ b₂ b₃ d₁ d₂ d₃ : List α)
    (h : [b₁, b₂, b₃].Perm [d₁, d₂, d₃]) :
    (b₁ ++ b₂ ++ b₃).Perm (d₁ ++ d₂ ++ d₃) := by
  have hf := h.flatMap_right id
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, id] using hf

private theorem block_perm_132 {α : Type*} (a b c : α) :
    [a, b, c].Perm [a, c, b] :=
  List.Perm.cons a (List.Perm.swap b c []).symm

private theorem block_perm_213 {α : Type*} (a b c : α) :
    [a, b, c].Perm [b, a, c] :=
  (List.Perm.swap a b [c]).symm

private theorem block_perm_231 {α : Type*} (a b c : α) :
    [a, b, c].Perm [b, c, a] :=
  (block_perm_213 a b c).trans
    (List.Perm.cons b (List.Perm.swap a c []).symm)

private theorem block_perm_312 {α : Type*} (a b c : α) :
    [a, b, c].Perm [c, a, b] :=
  (block_perm_132 a b c).trans (List.Perm.swap a c [b]).symm

private theorem block_perm_321 {α : Type*} (a b c : α) :
    [a, b, c].Perm [c, b, a] :=
  (block_perm_312 a b c).trans
    (List.Perm.cons c (List.Perm.swap a b []).symm)

private theorem cubic_product_zero_of_not_perm
    (t : ℕ → ℕ → K)
    (A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ D₃ : List ℕ)
    (hbad : ¬ (B₁ ++ B₂ ++ B₃).Perm (A₁ ++ A₂ ++ A₃))
    (hp : [B₁, B₂, B₃].Perm [D₁, D₂, D₃]) :
    (phi t A₁ D₁).1 * (phi t A₂ D₂).1 *
      (phi t A₃ D₃).1 = 0 := by
  have hblock := concat3_perm_of_blocks B₁ B₂ B₃ D₁ D₂ D₃ hp
  by_cases h₁ : D₁.Perm A₁
  · by_cases h₂ : D₂.Perm A₂
    · have h₃ : ¬ D₃.Perm A₃ := by
        intro h₃
        exact hbad (hblock.trans ((h₁.append h₂).append h₃))
      rw [phi_zero_of_not_perm t h₃]
      simp
    · rw [phi_zero_of_not_perm t h₂]
      simp
  · rw [phi_zero_of_not_perm t h₁]
    simp

private theorem cubTerm_zero_of_not_perm
    (t : ℕ → ℕ → K) (A B : List ℕ)
    (a b : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 A) (hb : b ∈ decomp3 B)
    (hbad : ¬ B.Perm A) : cubTerm t (phi t) a b = 0 := by
  have heqa := (decomp3_spec ha).2.2.2
  have heqb := (decomp3_spec hb).2.2.2
  have hbad' : ¬ (b.1 ++ b.2.1 ++ b.2.2).Perm
      (a.1 ++ a.2.1 ++ a.2.2) := by
    rwa [heqa, heqb]
  have z123 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.1 b.2.1 b.2.2 hbad' (List.Perm.refl _)
  have z132 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.1 b.2.2 b.2.1 hbad' (block_perm_132 _ _ _)
  have z213 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.2.1 b.1 b.2.2 hbad' (block_perm_213 _ _ _)
  have z231 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.2.1 b.2.2 b.1 hbad' (block_perm_231 _ _ _)
  have z312 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.2.2 b.1 b.2.1 hbad' (block_perm_312 _ _ _)
  have z321 := cubic_product_zero_of_not_perm t
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    b.2.2 b.2.1 b.1 hbad' (block_perm_321 _ _ _)
  simp only [cubTerm]
  rw [z132, z123, z312, z321, z213, z231]
  ring

theorem cubPart_zero_of_not_perm (t : ℕ → ℕ → K)
    (A B : List ℕ) (hbad : ¬ B.Perm A) :
    cubPart t (phi t) A B = 0 := by
  rw [cubPart_eq_sum_cubTerm]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  exact cubTerm_zero_of_not_perm t A B a b ha hb hbad

private theorem cubTerm_marked_specializes
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hY : Y.Perm X)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a b : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 (X ++ I)) (hb : b ∈ decomp3 (J ++ Y))
    (hamark : I.length ≤ a.2.2.length)
    (hbmark : J.length ≤ b.1.length) :
    Specializes
      (sA (laurentTable s) I *
        cubTerm (laurentTable s) (phi (laurentTable s)) a b)
      ((numer (endpointTable s) I J).1 *
        cubLastTerm (collapsedTable (endpointTable s) I q)
          (phi (collapsedTable (endpointTable s) I q))
          a.1 a.2.1
          ((a.2.2.take (a.2.2.length - I.length)) ++ [q])
          (q :: (b.1.drop J.length)) b.2.1 b.2.2) := by
  let d := sA (laurentTable s) I
  let t := collapsedTable (endpointTable s) I q
  let inner₀ := (numer (endpointTable s) I J).1
  have hIne : I ≠ [] := by
    intro h
    simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have hl := hJ.length_eq
    simp [h] at hl
    omega
  have hB : (J ++ Y).Nodup := right_word_nodup X I J Y hA hJ hY
  obtain ⟨ha1, ha2, ha3, heqa⟩ := decomp3_spec ha
  have heqa' : (a.1 ++ a.2.1) ++ a.2.2 = X ++ I := by
    simpa only [List.append_assoc] using heqa
  obtain ⟨R₀, hR₀⟩ := marked_suffix_of_length X I
    (a.1 ++ a.2.1) a.2.2 heqa' hamark
  have hIsub : I.Sublist a.2.2 := by
    rw [hR₀]
    exact List.sublist_append_right _ _
  obtain ⟨R, hRX, hR, hXR, hRlt⟩ :=
    decomp3_last_marked_shape X I hA a ha hIsub
  obtain ⟨hb1, hb2, hb3, heqb⟩ := decomp3_spec hb
  have heqb' : b.1 ++ (b.2.1 ++ b.2.2) = J ++ Y := by
    simpa only [List.append_assoc] using heqb
  obtain ⟨V, hV⟩ := marked_first_of_length J Y b.1
    (b.2.1 ++ b.2.2) heqb' hbmark
  have hP : a.1.Sublist X := by
    rw [← hXR]
    simpa only [List.append_assoc] using
      (List.sublist_append_left a.1 (a.2.1 ++ R))
  have hQ : a.2.1.Sublist X := by
    rw [← hXR]
    exact (List.sublist_append_right a.1 a.2.1).trans
      (List.sublist_append_left (a.1 ++ a.2.1) R)
  have hqX : q ∉ X := by
    intro h
    exact hq (List.mem_append.mpr (Or.inl h))
  have hqP : q ∉ a.1 := fun h => hqX (hP.mem h)
  have hqQ : q ∉ a.2.1 := fun h => hqX (hQ.mem h)
  have hqR : q ∉ R := fun h => hqX (hRX.mem h)
  have hk12 : Specializes (kdot (laurentTable s) a.1 a.2.1)
      (kdot t a.1 a.2.1) := by
    simpa only [t, dot_collapsed_external (endpointTable s) I q a.1 a.2.1
      hqP hqQ] using (kdot_specializes s a.1 a.2.1)
  have hk23 : Specializes (kdot (laurentTable s) a.2.1 a.2.2)
      (kdot t a.2.1 (R ++ [q])) := by
    rw [hR]
    simpa only [t, dot_collapsed_right_block (endpointTable s) I q a.2.1 R
      hqQ hqR] using (kdot_specializes s a.2.1 (R ++ I))
  have hPZ := (phi_external_specializes_collapsed s X I a.1 b.2.2 q
    hA hIne hqX hP hother).1
  have hPW := (phi_external_specializes_collapsed s X I a.1 b.2.1 q
    hA hIne hqX hP hother).1
  have hQW := (phi_external_specializes_collapsed s X I a.2.1 b.2.1 q
    hA hIne hqX hQ hother).1
  have hQZ := (phi_external_specializes_collapsed s X I a.2.1 b.2.2 q
    hA hIne hqX hQ hother).1
  have hM := marked_child_leading_cut s X I J q hX hI2 hJ hA hq
    U hU hcutmass hother R hRX hRlt V
  have hspec := cubLastTerm_scaled_specializes d (laurentTable s) t
    a.1 a.2.1 a.2.2 (R ++ [q]) b.1 (q :: V)
    b.2.1 b.2.2 inner₀ hk12 hk23 hPZ hPW hQW hQZ
    (by simpa only [d, hR, hV] using hM)
  have heqterm := cubTerm_marked_eq_last (laurentTable s) I J Y R
    hB hJ hJne a b hR hb
  rw [heqterm]
  simpa only [d, t, inner₀, hR, hV, List.length_append,
    Nat.add_sub_cancel_right, List.take_append_length, List.drop_append_length]
    using hspec

private theorem cubTerm_cut_specializes
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hY : Y.Perm X)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a b : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 (X ++ I)) (hb : b ∈ decomp3 (J ++ Y)) :
    Specializes
      (sA (laurentTable s) I *
        cubTerm (laurentTable s) (phi (laurentTable s)) a b)
      (if I.length ≤ a.2.2.length then
        if J.length ≤ b.1.length then
          (numer (endpointTable s) I J).1 *
            cubLastTerm (collapsedTable (endpointTable s) I q)
              (phi (collapsedTable (endpointTable s) I q))
              a.1 a.2.1
              ((a.2.2.take (a.2.2.length - I.length)) ++ [q])
              (q :: (b.1.drop J.length)) b.2.1 b.2.2
        else 0
      else 0) := by
  by_cases hamark : I.length ≤ a.2.2.length
  · by_cases hbmark : J.length ≤ b.1.length
    · simpa only [hamark, hbmark, ↓reduceIte] using
        cubTerm_marked_specializes s X I J Y q hX hI2 hJ hY
          hA hq U hU hcutmass hother a b ha hb hamark hbmark
    · have hIne : I ≠ [] := by
        intro h
        simp [h] at hI2
      have hB := right_word_nodup X I J Y hA hJ hY
      have hJne : J ≠ [] := by
        intro h
        have hl := hJ.length_eq
        simp [h] at hl
        omega
      obtain ⟨ha1, ha2, ha3, heqa⟩ := decomp3_spec ha
      have heqa' : (a.1 ++ a.2.1) ++ a.2.2 = X ++ I := by
        simpa only [List.append_assoc] using heqa
      obtain ⟨R₀, hR₀⟩ := marked_suffix_of_length X I
        (a.1 ++ a.2.1) a.2.2 heqa' hamark
      have hz := cubTerm_marked_zero_of_first_short
        (laurentTable s) I J Y R₀ hB hJ hJne a b hR₀ hb
        (lt_of_not_ge hbmark)
      rw [hz]
      simpa only [hamark, hbmark, ↓reduceIte, mul_zero]
        using (specializes_zero (K := K))
  · have hshort : a.2.2.length < I.length := lt_of_not_ge hamark
    have hIne : I ≠ [] := by
      intro h
      simp [h] at hI2
    have hreg := cubTerm_regular_of_short s X I hA hIne hother
      a ha hshort b
    have hz := cut_channel_specializes_zero s I U hcutmass
    have hspec := specializes_mul hz hreg
    simpa only [hamark, ↓reduceIte, zero_mul] using hspec

private theorem mul_list_sum_local {R : Type*} [CommRing R]
    (d : R) (l : List R) :
    d * l.sum = (l.map fun x => d * x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem sum_ite_const_local {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : Prop) [Decidable p] (f : α → M) :
    ((l.map fun x => if p then f x else 0).sum) =
      if p then (l.map f).sum else 0 := by
  split_ifs <;> simp [*]

private theorem cubic_cut_to_marked_sum
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hY : Y.Perm X)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        cubPart (laurentTable s) (phi (laurentTable s))
          (X ++ I) (J ++ Y))
      (((decomp3 (X ++ I)).map fun a =>
        ((decomp3 (J ++ Y)).map fun b =>
          if I.length ≤ a.2.2.length then
            if J.length ≤ b.1.length then
              (numer (endpointTable s) I J).1 *
                cubLastTerm (collapsedTable (endpointTable s) I q)
                  (phi (collapsedTable (endpointTable s) I q))
                  a.1 a.2.1
                  ((a.2.2.take (a.2.2.length - I.length)) ++ [q])
                  (q :: (b.1.drop J.length)) b.2.1 b.2.2
            else 0
          else 0).sum).sum) := by
  rw [cubPart_eq_sum_cubTerm]
  simp only [mul_list_sum_local, List.map_map, Function.comp_def]
  apply specializes_sum (decomp3 (X ++ I))
  intro a ha
  apply specializes_sum (decomp3 (J ++ Y))
  intro b hb
  exact cubTerm_cut_specializes s X I J Y q hX hI2 hJ hY
    hA hq U hU hcutmass hother a b ha hb

private theorem marked_cubic_sum_eq_folded_survivor
    (s₀ : ℕ → ℕ → K) (X I J Y : List ℕ) (q : ℕ)
    (hI : I ≠ []) (hJ : J ≠ []) :
    ((decomp3 (X ++ I)).map fun a =>
      ((decomp3 (J ++ Y)).map fun b =>
        if I.length ≤ a.2.2.length then
          if J.length ≤ b.1.length then
            (numer s₀ I J).1 *
              cubLastTerm (collapsedTable s₀ I q)
                (phi (collapsedTable s₀ I q))
                a.1 a.2.1
                ((a.2.2.take (a.2.2.length - I.length)) ++ [q])
                (q :: (b.1.drop J.length)) b.2.1 b.2.2
          else 0
        else 0).sum).sum =
    ((decomp3 (X ++ [q])).map fun a =>
      ((decomp3 (q :: Y)).map fun b =>
        (numer s₀ I J).1 *
          cubLastTerm (collapsedTable s₀ I q)
            (phi (collapsedTable s₀ I q))
            a.1 a.2.1 (a.2.2.dropLast ++ [q])
            (q :: b.1.tail) b.2.1 b.2.2).sum).sum := by
  have h := sum_decomp3_bimarked X I J Y q hI hJ
    (fun P Q R V W Z => (numer s₀ I J).1 *
      cubLastTerm (collapsedTable s₀ I q)
        (phi (collapsedTable s₀ I q))
        P Q (R ++ [q]) (q :: V) W Z)
  simpa only [sum_ite_const_local] using h

theorem collapsed_cubPart_eq_survivor
    (t : ℕ → ℕ → K) (X Y : List ℕ) (q : ℕ)
    (hA : (X ++ [q]).Nodup) (hY : Y.Perm X) :
    cubPart t (phi t) (X ++ [q]) (q :: Y) =
      ((decomp3 (X ++ [q])).map fun a =>
        ((decomp3 (q :: Y)).map fun b =>
          cubLastTerm t (phi t) a.1 a.2.1
            (a.2.2.dropLast ++ [q])
            (q :: b.1.tail) b.2.1 b.2.2).sum).sum := by
  have hB : (q :: Y).Nodup := by
    simpa only [List.singleton_append] using
      (right_word_nodup X [q] [q] Y hA (List.Perm.refl _) hY)
  rw [cubPart_eq_sum_cubTerm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨ha1, ha2, ha3, heqa⟩ := decomp3_spec ha
  have heqa' : (a.1 ++ a.2.1) ++ a.2.2 = X ++ [q] := by
    simpa only [List.append_assoc] using heqa
  obtain ⟨R, hR⟩ := marked_suffix_of_length X [q]
    (a.1 ++ a.2.1) a.2.2 heqa' (by
      have hpos := List.length_pos_of_ne_nil ha3
      simp only [List.length_singleton]
      omega)
  obtain ⟨hb1, hb2, hb3, heqb⟩ := decomp3_spec hb
  have heqb' : b.1 ++ (b.2.1 ++ b.2.2) = [q] ++ Y := by
    simpa only [List.singleton_append, List.append_assoc] using heqb
  obtain ⟨V, hV⟩ := marked_first_of_length [q] Y b.1
    (b.2.1 ++ b.2.2) heqb' (by
      have hpos := List.length_pos_of_ne_nil hb1
      simp only [List.length_singleton]
      omega)
  have hterm := cubTerm_marked_eq_last t [q] [q] Y R hB
    (List.Perm.refl _) (by simp) a b hR hb
  simpa [hR, hV] using hterm

/-- The cubic part of the actual 029 BG numerator factorizes at a single
suffix channel.  The right exterior word is in the physical support sector
`Y.Perm X`; no factorization equality is assumed. -/
theorem cubPart_suffix_cut
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hY : Y.Perm X)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        cubPart (laurentTable s) (phi (laurentTable s))
          (X ++ I) (J ++ Y))
      ((numer (endpointTable s) I J).1 *
        cubPart (collapsedTable (endpointTable s) I q)
          (phi (collapsedTable (endpointTable s) I q))
          (X ++ [q]) (q :: Y)) := by
  let s₀ := endpointTable s
  let t := collapsedTable s₀ I q
  let inner₀ := (numer s₀ I J).1
  have hIne : I ≠ [] := by
    intro h
    simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have hl := hJ.length_eq
    simp [h] at hl
    omega
  have hXnodup : X.Nodup := (List.nodup_append.mp hA).1
  have hqX : q ∉ X := by
    intro h
    exact hq (List.mem_append.mpr (Or.inl h))
  have hAcoll : (X ++ [q]).Nodup := by
    simp only [List.nodup_append]
    refine ⟨hXnodup, by simp, ?_⟩
    intro a ha b hb hab
    have hbq : b = q := by simpa using hb
    exact hqX ((hab.trans hbq) ▸ ha)
  have hcut := cubic_cut_to_marked_sum s X I J Y q hX hI2 hJ hY
    hA hq U hU hcutmass hother
  have hsum := marked_cubic_sum_eq_folded_survivor s₀ X I J Y q hIne hJne
  rw [hsum] at hcut
  have hcollapse := collapsed_cubPart_eq_survivor t X Y q hAcoll hY
  rw [hcollapse]
  simp only [mul_list_sum_local, List.map_map, Function.comp_def]
  simpa only [s₀, t, inner₀] using hcut

private theorem right_perm_implies_exterior_perm
    (X I J Y : List ℕ) (hJ : J.Perm I)
    (h : (J ++ Y).Perm (X ++ I)) : Y.Perm X := by
  have h' : (I ++ Y).Perm (I ++ X) :=
    (hJ.symm.append (List.Perm.refl Y)).trans
      (h.trans List.perm_append_comm)
  exact (List.perm_append_left_iff I).mp h'

/-- The same cubic cut statement for every right exterior word.  Off the
permutation support both actual cubic sources vanish term by term. -/
theorem cubPart_suffix_cut_all_right_words
    (s : ℕ → ℕ → PowerSeries K) (X I J Y : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I)
    (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (sA (laurentTable s) I *
        cubPart (laurentTable s) (phi (laurentTable s))
          (X ++ I) (J ++ Y))
      ((numer (endpointTable s) I J).1 *
        cubPart (collapsedTable (endpointTable s) I q)
          (phi (collapsedTable (endpointTable s) I q))
          (X ++ [q]) (q :: Y)) := by
  by_cases hY : Y.Perm X
  · exact cubPart_suffix_cut s X I J Y q hX hI2 hJ hY
      hA hq U hU hcutmass hother
  · have hbad : ¬ (J ++ Y).Perm (X ++ I) := by
      intro hp
      exact hY (right_perm_implies_exterior_perm X I J Y hJ hp)
    have hbadfold : ¬ (q :: Y).Perm (X ++ [q]) := by
      intro hp
      apply hY
      exact right_perm_implies_exterior_perm X [q] [q] Y
        (List.Perm.refl _) (by simpa only [List.singleton_append] using hp)
    rw [cubPart_zero_of_not_perm (laurentTable s) (X ++ I) (J ++ Y) hbad,
      cubPart_zero_of_not_perm
        (collapsedTable (endpointTable s) I q) (X ++ [q]) (q :: Y)
        hbadfold]
    simpa using (specializes_zero (K := K))

end
end YMEYM.BGCubicCut164

