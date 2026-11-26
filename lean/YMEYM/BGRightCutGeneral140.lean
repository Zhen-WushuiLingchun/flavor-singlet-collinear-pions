import YMEYM.BGRightCut140

/-!
# Regularity of collapsed right-cut channels

The full suffix-cut problem uses the actual double-current recursion.  This module
first transfers the generic non-cut-channel hypothesis to the collapsed word.
-/

set_option autoImplicit false

namespace YMEYM.BGRightCut140

open DiskPeriodBG CayleySoftRegular ChiralSoftRegular

noncomputable section

variable {K : Type*} [Field K]

theorem outer_single_numer (t : ℕ → ℕ → K) (x q : ℕ) (hxq : x ≠ q) :
    numer t [x, q] [q, x] = ((-1 : K), 0) := by
  simp only [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3,
    decomp4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, phi_single]
  norm_num [hxq, Ne.symm hxq]

/-- The complete collapsed numerator formula for one exterior leg.  The
specialization controls both the leading and the order-two component. -/
theorem numer_single_cut_collapsed (s : ℕ → ℕ → PowerSeries K)
    (x q : ℕ) (I J : List ℕ) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hx : x ∉ I) (hq : q ∉ x :: I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) I * (numer (laurentTable s) (x :: I) (J ++ [x])).1,
       sA (laurentTable s) I * (numer (laurentTable s) (x :: I) (J ++ [x])).2)
      ((numer (collapsedTable (endpointTable s) I q) [x, q] [q, x]).1 *
          (numer (endpointTable s) I J).1,
       (numer (collapsedTable (endpointTable s) I q) [x, q] [q, x]).2 *
          (numer (endpointTable s) I J).1 +
       (numer (collapsedTable (endpointTable s) I q) [x, q] [q, x]).1 *
          (numer (endpointTable s) I J).2) := by
  have hxq : x ≠ q := by
    intro h
    exact hq (by simp [h])
  rw [outer_single_numer _ x q hxq]
  simpa using numer_single_cut_specializes s x I J hI2 hJ hx U hU hcut hother

/-- In a word with disjoint exterior and marked labels, the marked set occurs
as a positional sublist only in its original suffix order. -/
theorem unique_cut_sublist_general (X I T : List ℕ) (hA : (X ++ I).Nodup)
    (hT : T.Sublist (X ++ I)) (hp : T.Perm I) : T = I := by
  obtain ⟨T₁, T₂, rfl, hT₁, hT₂⟩ := List.sublist_append_iff.mp hT
  have hT₁nil : T₁ = [] := by
    by_contra hn
    let i := T₁.head hn
    have hiT₁ : i ∈ T₁ := List.head_mem hn
    have hiX : i ∈ X := hT₁.mem hiT₁
    have hiI : i ∈ I := hp.mem_iff.mp (List.mem_append.mpr (Or.inl hiT₁))
    exact (List.nodup_append.mp hA).2.2 i hiX i hiI rfl
  subst T₁
  simp only [List.nil_append] at hp ⊢
  exact hT₂.eq_of_length hp.length_eq

theorem regular_of_no_cut_sublist (s : ℕ → ℕ → PowerSeries K)
    (X I W : List ℕ) (hA : (X ++ I).Nodup)
    (hW : W.Sublist (X ++ I)) (hWproper : W.length < (X ++ I).length)
    (hno : ¬ I.Sublist W)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    RegularOn (endpointTable s) W := by
  intro T hT hT2
  apply hother T (hT.trans hW) hT2
  · exact lt_of_le_of_lt hT.length_le hWproper
  · intro hp
    have heq := unique_cut_sublist_general X I T hA (hT.trans hW) hp
    exact hno (heq ▸ hT)

theorem cut_sublist_suffix_shape (X I W : List ℕ) (hA : (X ++ I).Nodup)
    (hW : W.Sublist (X ++ I)) (hI : I.Sublist W) :
    ∃ Z, Z.Sublist X ∧ W = Z ++ I := by
  obtain ⟨W₁, W₂, rfl, hW₁, hW₂⟩ := List.sublist_append_iff.mp hW
  obtain ⟨I₁, I₂, hIeq, hI₁, hI₂⟩ := List.sublist_append_iff.mp hI
  have hI₁nil : I₁ = [] := by
    by_contra hn
    let i := I₁.head hn
    have hiI₁ : i ∈ I₁ := List.head_mem hn
    have hiI : i ∈ I := hIeq ▸ List.mem_append.mpr (Or.inl hiI₁)
    have hiX : i ∈ X := hW₁.mem (hI₁.mem hiI₁)
    exact (List.nodup_append.mp hA).2.2 i hiX i hiI rfl
  have hI₂eq : I₂ = I := by
    subst I₁
    simpa only [List.nil_append] using hIeq.symm
  have hW₂eq : W₂ = I := by
    subst I₂
    have hlen : W₂.length = I.length := by
      have hl := hW₂.length_le
      have hr := hI₂.length_le
      omega
    exact hW₂.eq_of_length hlen
  exact ⟨W₁, hW₁, by rw [hW₂eq]⟩

theorem cut_sublist_prefix_shape (J Y W : List ℕ) (hB : (J ++ Y).Nodup)
    (hW : W.Sublist (J ++ Y)) (hJ : J.Sublist W) :
    ∃ V, V.Sublist Y ∧ W = J ++ V := by
  obtain ⟨W₁, W₂, rfl, hW₁, hW₂⟩ := List.sublist_append_iff.mp hW
  obtain ⟨J₁, J₂, hJeq, hJ₁, hJ₂⟩ := List.sublist_append_iff.mp hJ
  have hJ₂nil : J₂ = [] := by
    by_contra hn
    let j := J₂.head hn
    have hjJ₂ : j ∈ J₂ := List.head_mem hn
    have hjY : j ∈ Y := hW₂.mem (hJ₂.mem hjJ₂)
    have hjJ : j ∈ J := hJeq ▸ List.mem_append.mpr (Or.inr hjJ₂)
    exact (List.nodup_append.mp hB).2.2 j hjJ j hjY rfl
  have hJ₁eq : J₁ = J := by
    subst J₂
    simpa only [List.append_nil] using hJeq.symm
  have hW₁eq : W₁ = J := by
    subst J₁
    have hlen : W₁.length = J.length := by
      have hl := hW₁.length_le
      have hr := hJ₁.length_le
      omega
    exact hW₁.eq_of_length hlen
  exact ⟨W₂, hW₂, by rw [hW₁eq]⟩

theorem marked_suffix_of_length (X I P W : List ℕ)
    (heq : P ++ W = X ++ I) (hlen : I.length ≤ W.length) :
    ∃ R, W = R ++ I := by
  rcases List.append_eq_append_iff.mp heq with
    ⟨R, _, hW⟩ | ⟨R, _, hI⟩
  · exact ⟨R, hW⟩
  · have hRnil : R = [] := by
      have hl := congrArg List.length hI
      simp only [List.length_append] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    subst R
    simpa only [List.nil_append] using ⟨[], hI.symm⟩

theorem marked_first_of_length (J Y W Q : List ℕ)
    (heq : W ++ Q = J ++ Y) (hlen : J.length ≤ W.length) :
    ∃ V, W = J ++ V := by
  rcases List.append_eq_append_iff.mp heq with
    ⟨R, hJ, _⟩ | ⟨R, hW, _⟩
  · have hRnil : R = [] := by
      have hl := congrArg List.length hJ
      simp only [List.length_append] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    subst R
    have hWJ : W = J := by simpa only [List.append_nil] using hJ.symm
    exact ⟨[], by simp [hWJ]⟩
  · exact ⟨R, hW⟩

theorem no_cut_in_proper_prefix (X I P Q : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ []) (hQ : Q ≠ [])
    (heq : P ++ Q = X ++ I) : ¬ I.Sublist P := by
  intro hcut
  have hPQ : (P ++ Q).Nodup := heq ▸ hA
  have hlast : Q.getLast hQ = I.getLast hI := by
    calc
      Q.getLast hQ = (P ++ Q).getLast (by simp [hQ]) :=
        (List.getLast_append_of_right_ne_nil P Q hQ).symm
      _ = (X ++ I).getLast (by simp [hI]) := by simp only [heq]
      _ = I.getLast hI := List.getLast_append_of_right_ne_nil X I hI
  have hiP : I.getLast hI ∈ P := hcut.mem (List.getLast_mem hI)
  have hiQ : I.getLast hI ∈ Q := hlast ▸ List.getLast_mem hQ
  exact (List.nodup_append.mp hPQ).2.2 _ hiP _ hiQ rfl

theorem regular_proper_prefix (s : ℕ → ℕ → PowerSeries K)
    (X I P Q : List ℕ) (hA : (X ++ I).Nodup)
    (hI : I ≠ []) (hQ : Q ≠ []) (heq : P ++ Q = X ++ I)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    RegularOn (endpointTable s) P := by
  have hP : P.Sublist (X ++ I) := by
    rw [← heq]
    exact List.sublist_append_left _ _
  have hlen : P.length < (X ++ I).length := by
    have hpos := List.length_pos_of_ne_nil hQ
    have hl := congrArg List.length heq
    simp only [List.length_append] at hl ⊢
    omega
  exact regular_of_no_cut_sublist s X I P hA hP hlen
    (no_cut_in_proper_prefix X I P Q hA hI hQ heq) hother

theorem no_first_mark_in_proper_suffix (J Y P Q : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J ≠ []) (hP : P ≠ [])
    (heq : P ++ Q = J ++ Y) : J.head hJ ∉ Q := by
  have hPQ : (P ++ Q).Nodup := heq ▸ hB
  have hhead : P.head hP = J.head hJ := by
    calc
      P.head hP = (P ++ Q).head (by simp [hP]) :=
        (List.head_append_left hP).symm
      _ = (J ++ Y).head (by simp [hJ]) := by simp only [heq]
      _ = J.head hJ := List.head_append_left hJ
  intro hiQ
  have hiP : J.head hJ ∈ P := hhead ▸ List.head_mem hP
  exact (List.nodup_append.mp hPQ).2.2 _ hiP _ hiQ rfl

theorem phi_marked_zero_after_first_right_block
    (t : ℕ → ℕ → K) (I J Y P Q R B : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I) (hJne : J ≠ [])
    (hP : P ≠ []) (heq : P ++ Q = J ++ Y)
    (hBQ : B.Sublist Q) : phi t (R ++ I) B = (0, 0) := by
  apply phi_zero_of_not_perm
  intro hp
  have hiJ : J.head hJne ∈ J := List.head_mem hJne
  have hiI : J.head hJne ∈ I := hJ.mem_iff.mp hiJ
  have hiB : J.head hJne ∈ B := hp.mem_iff.mpr
    (List.mem_append.mpr (Or.inr hiI))
  exact no_first_mark_in_proper_suffix J Y P Q hB hJne hP heq
    (hBQ.mem hiB)

theorem first_right_marked_of_phi_support
    (I J Y R B₁ Btail : List ℕ)
    (hB : (J ++ Y).Nodup) (hJ : J.Perm I)
    (heq : B₁ ++ Btail = J ++ Y)
    (hp : B₁.Perm (R ++ I)) : J.Sublist B₁ := by
  have hJnodup : J.Nodup := (List.nodup_append.mp hB).1
  have hsub : J ⊆ B₁ := by
    intro j hj
    exact hp.mem_iff.mpr (List.mem_append.mpr (Or.inr (hJ.mem_iff.mp hj)))
  have hlen : J.length ≤ B₁.length := hJnodup.length_le_of_subset hsub
  have ht := congrArg (List.take J.length) heq
  rw [List.take_append_of_le_length hlen, List.take_append_length] at ht
  rw [← ht]
  exact List.take_sublist _ _

theorem decomp3_last_marked_shape (X I : List ℕ)
    (hA : (X ++ I).Nodup)
    (a : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 (X ++ I)) (hcut : I.Sublist a.2.2) :
    ∃ R, R.Sublist X ∧ a.2.2 = R ++ I ∧
      a.1 ++ a.2.1 ++ R = X ∧ R.length < X.length := by
  obtain ⟨ha1, ha2, ha3, heq⟩ := decomp3_spec ha
  obtain ⟨_, _, hlast⟩ := sublist_block_three ha
  obtain ⟨R, hRX, hR⟩ := cut_sublist_suffix_shape X I a.2.2 hA hlast hcut
  refine ⟨R, hRX, hR, ?_, ?_⟩
  · rw [hR, ← List.append_assoc] at heq
    exact List.append_cancel_right heq
  · have hlen := congrArg List.length heq
    have hp1 := List.length_pos_of_ne_nil ha1
    have hp2 := List.length_pos_of_ne_nil ha2
    simp only [hR, List.length_append] at hlen
    omega

theorem decomp4_last_marked_shape (X I : List ℕ)
    (hA : (X ++ I).Nodup)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (X ++ I)) (hcut : I.Sublist a.2.2.2) :
    ∃ R, R.Sublist X ∧ a.2.2.2 = R ++ I ∧
      a.1 ++ a.2.1 ++ a.2.2.1 ++ R = X ∧ R.length < X.length := by
  obtain ⟨ha1, ha2, ha3, ha4, heq⟩ := decomp4_spec ha
  obtain ⟨_, _, _, hlast⟩ := sublist_block_four ha
  obtain ⟨R, hRX, hR⟩ := cut_sublist_suffix_shape X I a.2.2.2 hA hlast hcut
  refine ⟨R, hRX, hR, ?_, ?_⟩
  · rw [hR] at heq
    have heq' : (a.1 ++ a.2.1 ++ a.2.2.1 ++ R) ++ I = X ++ I := by
      simpa only [List.append_assoc] using heq
    exact List.append_cancel_right heq'
  · have hlen := congrArg List.length heq
    have hp1 := List.length_pos_of_ne_nil ha1
    have hp2 := List.length_pos_of_ne_nil ha2
    have hp3 := List.length_pos_of_ne_nil ha3
    simp only [hR, List.length_append] at hlen
    omega

theorem decomp3_first_marked_shape (J Y : List ℕ)
    (hB : (J ++ Y).Nodup)
    (b : List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp3 (J ++ Y)) (hmark : J.Sublist b.1) :
    ∃ V, V.Sublist Y ∧ b.1 = J ++ V ∧
      V ++ b.2.1 ++ b.2.2 = Y ∧ V.length < Y.length := by
  obtain ⟨hb1, hb2, hb3, heq⟩ := decomp3_spec hb
  obtain ⟨hfirst, _, _⟩ := sublist_block_three hb
  obtain ⟨V, hVY, hV⟩ := cut_sublist_prefix_shape J Y b.1 hB hfirst hmark
  refine ⟨V, hVY, hV, ?_, ?_⟩
  · rw [hV] at heq
    have heq' : J ++ (V ++ b.2.1 ++ b.2.2) = J ++ Y := by
      simpa only [List.append_assoc] using heq
    exact List.append_cancel_left heq'
  · have hlen := congrArg List.length heq
    have hp2 := List.length_pos_of_ne_nil hb2
    have hp3 := List.length_pos_of_ne_nil hb3
    simp only [hV, List.length_append] at hlen
    omega

theorem decomp4_first_marked_shape (J Y : List ℕ)
    (hB : (J ++ Y).Nodup)
    (b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hb : b ∈ decomp4 (J ++ Y)) (hmark : J.Sublist b.1) :
    ∃ V, V.Sublist Y ∧ b.1 = J ++ V ∧
      V ++ b.2.1 ++ b.2.2.1 ++ b.2.2.2 = Y ∧
      V.length < Y.length := by
  obtain ⟨hb1, hb2, hb3, hb4, heq⟩ := decomp4_spec hb
  obtain ⟨hfirst, _, _, _⟩ := sublist_block_four hb
  obtain ⟨V, hVY, hV⟩ := cut_sublist_prefix_shape J Y b.1 hB hfirst hmark
  refine ⟨V, hVY, hV, ?_, ?_⟩
  · rw [hV] at heq
    have heq' : J ++ (V ++ b.2.1 ++ b.2.2.1 ++ b.2.2.2) = J ++ Y := by
      simpa only [List.append_assoc] using heq
    exact List.append_cancel_left heq'
  · have hlen := congrArg List.length heq
    have hp2 := List.length_pos_of_ne_nil hb2
    have hp3 := List.length_pos_of_ne_nil hb3
    have hp4 := List.length_pos_of_ne_nil hb4
    simp only [hV, List.length_append] at hlen
    omega

/-- Every binary split of `X ++ I` lies before the marked suffix, exactly at
its boundary, or strictly inside it.  This is a list identity, independent of
the double-current recursion. -/
theorem decomp2_append_marked (X I : List ℕ) (hX : X ≠ []) (hI : I ≠ []) :
    decomp2 (X ++ I) =
      (decomp2 X).map (fun p => (p.1, p.2 ++ I)) ++
      (X, I) :: (decomp2 I).map (fun p => (X ++ p.1, p.2)) := by
  induction X with
  | nil => exact (hX rfl).elim
  | cons x X ih =>
    cases X with
    | nil =>
      cases I with
      | nil => exact (hI rfl).elim
      | cons i I => rfl
    | cons y X =>
      have ih' := ih (by simp)
      simp only [List.cons_append] at ih'
      simp only [List.cons_append]
      rw [decomp2, ih']
      simp [decomp2, List.map_append, List.map_map, Function.comp_def]

private def beforeSuffix (I W : List ℕ) : List ℕ :=
  W.take (W.length - I.length)

private theorem beforeSuffix_append (I R : List ℕ) :
    beforeSuffix I (R ++ I) = R := by
  simp [beforeSuffix, List.length_append]

/-- A cut before a marked suffix has exactly the cuts of the word in which
the suffix is replaced by one final letter.  This is a weighted sum identity,
so no ordering choice for the cut enumeration enters its applications. -/
theorem sum_decomp2_suffix_marked (X I : List ℕ) (q : ℕ) (hI : I ≠ [])
    (f : List ℕ → List ℕ → K) :
    ((decomp2 (X ++ I)).map fun p =>
      if I.length ≤ p.2.length then f p.1 (beforeSuffix I p.2) else 0).sum =
    ((decomp2 (X ++ [q])).map fun p => f p.1 p.2.dropLast).sum := by
  by_cases hX : X = []
  · subst X
    simp only [List.nil_append]
    have hz : ((decomp2 I).map fun p =>
        if I.length ≤ p.2.length then f p.1 (beforeSuffix I p.2) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      have hl := (decomp2_len hp).2
      simp [not_le.mpr hl]
    simp [hz, decomp2]
  · rw [decomp2_append_marked X I hX hI,
      decomp2_append_singleton X q hX]
    simp only [List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    have hzero : ((decomp2 I).map fun p =>
        if I.length ≤ p.2.length then
          f (X ++ p.1) (beforeSuffix I p.2) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      simp [not_le.mpr (decomp2_len hp).2]
    rw [hzero]
    simp [beforeSuffix]

private theorem sum_map_flatMap_local {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum =
      (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_decomp3_suffix_marked (X I : List ℕ) (q : ℕ) (hI : I ≠ [])
    (f : List ℕ → List ℕ → List ℕ → K) :
    ((decomp3 (X ++ I)).map fun a =>
      if I.length ≤ a.2.2.length then
        f a.1 a.2.1 (beforeSuffix I a.2.2) else 0).sum =
    ((decomp3 (X ++ [q])).map fun a =>
      f a.1 a.2.1 a.2.2.dropLast).sum := by
  by_cases hX : X = []
  · subst X
    simp only [List.nil_append, decomp3, sum_map_flatMap_local,
      List.map_map, Function.comp_def]
    have hz : ((decomp2 I).map fun p =>
        ((decomp2 p.2).map fun r =>
          if I.length ≤ r.2.length then
            f p.1 r.1 (beforeSuffix I r.2) else 0).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hp2 := (decomp2_len hp).2
      have hr2 := (decomp2_spec p.2 r hr).2.2
      have hlen : r.2.length ≤ p.2.length := by
        rw [← hr2]
        simp only [List.length_append]
        omega
      simp [not_le.mpr (lt_of_le_of_lt hlen hp2)]
    simp [hz, decomp2]
  · simp only [decomp3, sum_map_flatMap_local, List.map_map,
      Function.comp_def]
    rw [decomp2_append_marked X I hX hI,
      decomp2_append_singleton X q hX]
    simp only [List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    have hboundary : ((decomp2 I).map fun r =>
        if I.length ≤ r.2.length then
          f X r.1 (beforeSuffix I r.2) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      simp [not_le.mpr (decomp2_len hr).2]
    have hinside : ((decomp2 I).map fun p =>
        ((decomp2 p.2).map fun r =>
          if I.length ≤ r.2.length then
            f (X ++ p.1) r.1 (beforeSuffix I r.2) else 0).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hp2 := (decomp2_len hp).2
      have hr2 := (decomp2_spec p.2 r hr).2.2
      have hlen : r.2.length ≤ p.2.length := by
        rw [← hr2]
        simp only [List.length_append]
        omega
      simp [not_le.mpr (lt_of_le_of_lt hlen hp2)]
    rw [hboundary, hinside]
    simp only [add_zero, decomp2, List.map_nil, List.sum_nil]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact sum_decomp2_suffix_marked p.2 I q hI (fun U R => f p.1 U R)

private theorem decomp3_last_short {W I : List ℕ}
    (hWI : W.length ≤ I.length)
    {a : List ℕ × List ℕ × List ℕ} (ha : a ∈ decomp3 W) :
    a.2.2.length < I.length := by
  obtain ⟨ha1, ha2, ha3, heq⟩ := decomp3_spec ha
  have hp1 := List.length_pos_of_ne_nil ha1
  have hp2 := List.length_pos_of_ne_nil ha2
  have hl := congrArg List.length heq
  simp only [List.length_append] at hl
  omega

theorem sum_decomp4_suffix_marked (X I : List ℕ) (q : ℕ) (hI : I ≠ [])
    (f : List ℕ → List ℕ → List ℕ → List ℕ → K) :
    ((decomp4 (X ++ I)).map fun a =>
      if I.length ≤ a.2.2.2.length then
        f a.1 a.2.1 a.2.2.1 (beforeSuffix I a.2.2.2) else 0).sum =
    ((decomp4 (X ++ [q])).map fun a =>
      f a.1 a.2.1 a.2.2.1 a.2.2.2.dropLast).sum := by
  by_cases hX : X = []
  · subst X
    simp only [List.nil_append, decomp4, sum_map_flatMap_local,
      List.map_map, Function.comp_def]
    have hz : ((decomp2 I).map fun p =>
        ((decomp3 p.2).map fun r =>
          if I.length ≤ r.2.2.length then
            f p.1 r.1 r.2.1 (beforeSuffix I r.2.2) else 0).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hlen : p.2.length ≤ I.length := Nat.le_of_lt (decomp2_len hp).2
      simp [not_le.mpr (decomp3_last_short hlen hr)]
    simp [hz, decomp2]
  · simp only [decomp4, sum_map_flatMap_local, List.map_map,
      Function.comp_def]
    rw [decomp2_append_marked X I hX hI,
      decomp2_append_singleton X q hX]
    simp only [List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    have hboundary : ((decomp3 I).map fun r =>
        if I.length ≤ r.2.2.length then
          f X r.1 r.2.1 (beforeSuffix I r.2.2) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      simp [not_le.mpr (decomp3_last_short (Nat.le_refl _) hr)]
    have hinside : ((decomp2 I).map fun p =>
        ((decomp3 p.2).map fun r =>
          if I.length ≤ r.2.2.length then
            f (X ++ p.1) r.1 r.2.1 (beforeSuffix I r.2.2) else 0).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hlen : p.2.length ≤ I.length := Nat.le_of_lt (decomp2_len hp).2
      simp [not_le.mpr (decomp3_last_short hlen hr)]
    rw [hboundary, hinside]
    have hqzero : decomp3 [q] = [] := rfl
    simp only [hqzero, List.map_nil, List.sum_nil, add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact sum_decomp3_suffix_marked p.2 I q hI
      (fun U V R => f p.1 U V R)

theorem no_cut_in_X_proper_I (X I P : List ℕ)
    (hA : (X ++ I).Nodup)
    (hPproper : P.length < I.length) : ¬ I.Sublist (X ++ P) := by
  intro hcut
  obtain ⟨U, V, hIeq, hU, hV⟩ := List.sublist_append_iff.mp hcut
  have hUnil : U = [] := by
    by_contra hn
    let i := U.head hn
    have hiU : i ∈ U := List.head_mem hn
    have hiX : i ∈ X := hU.mem hiU
    have hiI : i ∈ I := hIeq ▸ List.mem_append.mpr (Or.inl hiU)
    exact (List.nodup_append.mp hA).2.2 i hiX i hiI rfl
  subst U
  simp only [List.nil_append] at hIeq
  subst V
  have hlen := hV.length_le
  omega

theorem internal_binary_blocks_regular (s : ℕ → ℕ → PowerSeries K)
    (X I : List ℕ) (hA : (X ++ I).Nodup)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (p : List ℕ × List ℕ) (hp : p ∈ decomp2 I) :
    RegularOn (endpointTable s) (X ++ p.1) ∧
      RegularOn (endpointTable s) p.2 := by
  obtain ⟨hp1, hp2, heq⟩ := decomp2_spec I p hp
  have hlen := decomp2_len hp
  have hs1 : p.1.Sublist I := by
    rw [← heq]
    exact List.sublist_append_left _ _
  have hs2 : p.2.Sublist I := by
    rw [← heq]
    exact List.sublist_append_right _ _
  have hsleft : (X ++ p.1).Sublist (X ++ I) :=
    (List.Sublist.refl X).append hs1
  have hsright : p.2.Sublist (X ++ I) :=
    hs2.trans (List.sublist_append_right X I)
  constructor
  · apply regular_of_no_cut_sublist s X I (X ++ p.1) hA hsleft
    · simp only [List.length_append]
      omega
    · exact no_cut_in_X_proper_I X I p.1 hA hlen.1
    · exact hother
  · apply regular_of_no_cut_sublist s X I p.2 hA hsright
    · simp only [List.length_append]
      omega
    · intro hcut
      have hl := hcut.length_le
      omega
    · exact hother

def AgreeOn (s t : ℕ → ℕ → K) (A : List ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, sp s i j = sp t i j

omit [Field K] in theorem agreeOn_sublist (s t : ℕ → ℕ → K) (A U : List ℕ)
    (h : AgreeOn s t A) (hU : U.Sublist A) : AgreeOn s t U := by
  intro i hi j hj
  exact h i (hU.mem hi) j (hU.mem hj)

theorem sA_congr_on (s t : ℕ → ℕ → K) (A : List ℕ)
    (h : AgreeOn s t A) : sA s A = sA t A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have htail : AgreeOn s t A :=
      agreeOn_sublist s t (a :: A) A h (List.sublist_cons_self a A)
    simp only [sA]
    rw [ih htail]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    exact h a (by simp) b (by simp [hb])

theorem kdot_congr_on (s t : ℕ → ℕ → K) (A U V : List ℕ)
    (h : AgreeOn s t A) (hU : U.Sublist A) (hV : V.Sublist A) :
    kdot s U V = kdot t U V := by
  unfold kdot
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact h i (hU.mem hi) j (hV.mem hj)

theorem dot_collapsed_right_block (s₀ : ℕ → ℕ → K)
    (I : List ℕ) (q : ℕ) (A R : List ℕ)
    (hA : q ∉ A) (hR : q ∉ R) :
    kdot (collapsedTable s₀ I q) A (R ++ [q]) =
      kdot s₀ A (R ++ I) := by
  rw [dot_append_right, dot_append_right,
    dot_collapsed_external s₀ I q A R hA hR,
    dot_collapsed_right s₀ I q A hA]

theorem quadPart_congr_on
    (ph ψ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (hph : ∀ U V, U.Sublist A → ph U V = ψ U V) :
    quadPart ph A B = quadPart ψ A B := by
  unfold quadPart
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨hs1, hs2⟩ := sublist_block_two ha
  have h1 : ∀ V, ph a.1 V = ψ a.1 V := fun V => hph a.1 V hs1
  have h2 : ∀ V, ph a.2 V = ψ a.2 V := fun V => hph a.2 V hs2
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp [h1, h2]

theorem cubPart_congr_on
    (s t : ℕ → ℕ → K) (ph ψ : List ℕ → List ℕ → K × K)
    (A B : List ℕ) (h : AgreeOn s t A)
    (hph : ∀ U V, U.Sublist A → ph U V = ψ U V) :
    cubPart s ph A B = cubPart t ψ A B := by
  unfold cubPart
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨hs1, hs2, hs3⟩ := sublist_block_three ha
  have h1 : ∀ V, ph a.1 V = ψ a.1 V := fun V => hph a.1 V hs1
  have h2 : ∀ V, ph a.2.1 V = ψ a.2.1 V := fun V => hph a.2.1 V hs2
  have h3 : ∀ V, ph a.2.2 V = ψ a.2.2 V := fun V => hph a.2.2 V hs3
  have hk12 := kdot_congr_on s t A a.1 a.2.1 h hs1 hs2
  have hk23 := kdot_congr_on s t A a.2.1 a.2.2 h hs2 hs3
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp [h1, h2, h3, hk12, hk23]

theorem quartPart_congr_on
    (ph ψ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (hph : ∀ U V, U.Sublist A → ph U V = ψ U V) :
    quartPart ph A B = quartPart ψ A B := by
  unfold quartPart
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sublist_block_four ha
  have h1 : ∀ V, ph a.1 V = ψ a.1 V := fun V => hph a.1 V hs1
  have h2 : ∀ V, ph a.2.1 V = ψ a.2.1 V := fun V => hph a.2.1 V hs2
  have h3 : ∀ V, ph a.2.2.1 V = ψ a.2.2.1 V := fun V => hph a.2.2.1 V hs3
  have h4 : ∀ V, ph a.2.2.2 V = ψ a.2.2.2 V := fun V => hph a.2.2.2 V hs4
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp [h1, h2, h3, h4]

theorem numerAux_congr_on
    (s t : ℕ → ℕ → K) (ph ψ : List ℕ → List ℕ → K × K)
    (A B : List ℕ) (h : AgreeOn s t A)
    (hph : ∀ U V, U.Sublist A → ph U V = ψ U V) :
    numerAux s ph A B = numerAux t ψ A B := by
  simp only [numerAux, quadPart_congr_on ph ψ A B hph,
    cubPart_congr_on s t ph ψ A B h hph,
    quartPart_congr_on ph ψ A B hph]

theorem phiFuel_congr_on (s t : ℕ → ℕ → K) :
    ∀ f A B, AgreeOn s t A → phiFuel s f A B = phiFuel t f A B := by
  intro f
  induction f with
  | zero => intro A B _; rfl
  | succ f ih =>
    intro A B h
    simp only [phiFuel]
    split_ifs
    · rfl
    · have hph : ∀ U V, U.Sublist A →
          phiFuel s f U V = phiFuel t f U V := by
        intro U V hU
        exact ih U V (agreeOn_sublist s t A U h hU)
      rw [numerAux_congr_on s t _ _ A B h hph, sA_congr_on s t A h]
    · rfl

theorem phi_congr_on (s t : ℕ → ℕ → K) (A B : List ℕ)
    (h : AgreeOn s t A) : phi s A B = phi t A B := by
  exact phiFuel_congr_on s t A.length A B h

private theorem fst_sum_local {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem product_fst_zero_not_perm (s : ℕ → ℕ → K)
    (A₁ A₂ B₁ B₂ : List ℕ)
    (h : ¬ (B₁ ++ B₂).Perm (A₁ ++ A₂)) :
    (phi s A₁ B₁).1 * (phi s A₂ B₂).1 = 0 := by
  by_cases h₁ : B₁.Perm A₁
  · have h₂ : ¬ B₂.Perm A₂ := fun h₂ => h (h₁.append h₂)
    rw [phi_zero_of_not_perm s h₂]
    simp
  · rw [phi_zero_of_not_perm s h₁]
    simp

theorem numer_fst_zero_not_perm (s : ℕ → ℕ → K)
    (A B : List ℕ) (h : ¬ B.Perm A) : (numer s A B).1 = 0 := by
  simp only [numer, numerAux, quadPart, fst_sum_local, List.map_map,
    Function.comp_def]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  have heA := (decomp2_spec A a ha).2.2
  have heB := (decomp2_spec B b hb).2.2
  have hn : ¬ (b.1 ++ b.2).Perm (a.1 ++ a.2) := by
    rwa [heA, heB]
  have hn' : ¬ (b.2 ++ b.1).Perm (a.1 ++ a.2) :=
    fun hp => hn (List.perm_append_comm.trans hp)
  rw [product_fst_zero_not_perm s _ _ _ _ hn,
    product_fst_zero_not_perm s _ _ _ _ hn', sub_self]

theorem phi_fst_ungated (s : ℕ → ℕ → K) (A B : List ℕ)
    (hA : 2 ≤ A.length) :
    (phi s A B).1 = (numer s A B).1 / sA s A := by
  by_cases hp : B.Perm A
  · rw [phi_val s hA hp]
  · rw [phi_zero_of_not_perm s hp,
      numer_fst_zero_not_perm s A B hp, zero_div]

theorem phi_external_collapsed_eq (s₀ : ℕ → ℕ → K)
    (X I P W : List ℕ) (q : ℕ)
    (hq : q ∉ X) (hP : P.Sublist X) :
    phi s₀ P W = phi (collapsedTable s₀ I q) P W := by
  apply phi_congr_on
  intro i hi j hj
  exact (sp_collapsed_external s₀ I q i j
    (by intro h; exact hq (hP.mem (h ▸ hi)))
    (by intro h; exact hq (hP.mem (h ▸ hj)))).symm

theorem no_cut_in_external (X I P : List ℕ)
    (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (hP : P.Sublist X) : ¬ I.Sublist P := by
  intro hcut
  let i := I.head hI
  have hiI : i ∈ I := List.head_mem hI
  have hiX : i ∈ X := hP.mem (hcut.mem hiI)
  exact (List.nodup_append.mp hA).2.2 i hiX i hiI rfl

theorem phi_external_specializes_collapsed
    (s : ℕ → ℕ → PowerSeries K) (X I P W : List ℕ)
    (q : ℕ) (hA : (X ++ I).Nodup) (hI : I ≠ [])
    (hq : q ∉ X) (hP : P.Sublist X)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (phi (laurentTable s) P W)
      (phi (collapsedTable (endpointTable s) I q) P W) := by
  have hPA : P.Sublist (X ++ I) :=
    hP.trans (List.sublist_append_left X I)
  have hPproper : P.length < (X ++ I).length := by
    have hl := hP.length_le
    have hn := List.length_pos_of_ne_nil hI
    simp only [List.length_append]
    omega
  have hreg := regular_of_no_cut_sublist s X I P hA hPA hPproper
    (no_cut_in_external X I P hA hI hP) hother
  rw [← phi_external_collapsed_eq (endpointTable s) X I P W q hq hP]
  exact phi_specializes_of_regular s P W hreg

/-- The induction's empty-exterior base, including off-support right words. -/
def truncatedProduct (a b : K × K) : K × K :=
  (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

def scaledPair (d : LaurentSeries K) (u : LaurentSeries K × LaurentSeries K) :
    LaurentSeries K × LaurentSeries K := (d * u.1, d * u.2)

theorem cut_current_base_all_V
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (X I J : List ℕ) (q : ℕ) (hX : X ≠ [])
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    ∀ V, SpecPair
      (scaledPair (sA (laurentTable s) I)
        (phi (laurentTable s) I (J ++ V)))
      (truncatedProduct (numer (endpointTable s) I J)
        (phi t [q] (q :: V))) := by
  intro V
  by_cases hV : V = []
  · subst V
    obtain ⟨x, Xs, rfl⟩ : ∃ x Xs, X = x :: Xs := by
      cases X with
      | nil => exact (hX rfl).elim
      | cons x Xs => exact ⟨x, Xs, rfl⟩
    have hsub : (x :: I).Sublist ((x :: Xs) ++ I) := by
      simpa only [List.cons_append] using
        ((List.sublist_append_right Xs I).cons_cons x)
    have hother_x : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
        T.length < (x :: I).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0 := by
      intro T hT hT2 hTp hnot
      apply hother T (hT.trans hsub) hT2
      · simp only [List.length_cons, List.length_append] at hTp ⊢
        omega
      · exact hnot
    have hb := cut_block_current_specializes s x I J hI2 hJ U hU
      hcutmass hother_x
    simpa [scaledPair, truncatedProduct, phi_single] using hb
  · have hne : 0 < V.length := List.length_pos_of_ne_nil hV
    have hbad : ¬ (J ++ V).Perm I := by
      intro hp
      have hl := hp.length_eq
      have hjl := hJ.length_eq
      simp only [List.length_append] at hl
      omega
    have hbadq : ¬ (q :: V).Perm [q] := by
      intro hp
      have hl := hp.length_eq
      simp only [List.length_cons, List.length_nil] at hl
      omega
    rw [phi_zero_of_not_perm (laurentTable s) hbad,
      phi_zero_of_not_perm t hbadq]
    exact ⟨by simpa [scaledPair, truncatedProduct] using
        (specializes_zero (K := K)),
      by simpa [scaledPair, truncatedProduct] using
        (specializes_zero (K := K))⟩

/-- The part of the actual quadratic source whose first-word split lies
strictly inside the marked block. -/
def internalQuad (ph : List ℕ → List ℕ → K × K)
    (X I B : List ℕ) : K × K :=
  ((decomp2 I).map fun a =>
    ((decomp2 B).map fun b =>
      ((ph (X ++ a.1) b.1).1 * (ph a.2 b.2).1 -
        (ph (X ++ a.1) b.2).1 * (ph a.2 b.1).1,
       ((ph (X ++ a.1) b.1).1 * (ph a.2 b.2).2 +
        (ph (X ++ a.1) b.1).2 * (ph a.2 b.2).1) -
       ((ph (X ++ a.1) b.2).1 * (ph a.2 b.1).2 +
        (ph (X ++ a.1) b.2).2 * (ph a.2 b.1).1))).sum).sum

private def quadSplit (ph : List ℕ → List ℕ → K × K)
    (a : List ℕ × List ℕ) (B : List ℕ) : K × K :=
  ((decomp2 B).map fun b =>
    ((ph a.1 b.1).1 * (ph a.2 b.2).1 -
      (ph a.1 b.2).1 * (ph a.2 b.1).1,
     ((ph a.1 b.1).1 * (ph a.2 b.2).2 +
      (ph a.1 b.1).2 * (ph a.2 b.2).1) -
     ((ph a.1 b.2).1 * (ph a.2 b.1).2 +
      (ph a.1 b.2).2 * (ph a.2 b.1).1))).sum

def quadTerm (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ) : K × K :=
  truncatedProduct (ph a.1 b.1) (ph a.2 b.2) -
    truncatedProduct (ph a.1 b.2) (ph a.2 b.1)

theorem specPair_add {u v : LaurentSeries K × LaurentSeries K}
    {a b : K × K} (hu : SpecPair u a) (hv : SpecPair v b) :
    SpecPair (u + v) (a + b) :=
  ⟨by simpa only [Prod.fst_add] using specializes_add hu.1 hv.1,
   by simpa only [Prod.snd_add] using specializes_add hu.2 hv.2⟩

theorem specPair_neg {u : LaurentSeries K × LaurentSeries K}
    {a : K × K} (hu : SpecPair u a) : SpecPair (-u) (-a) :=
  ⟨by simpa only [Prod.fst_neg] using specializes_neg hu.1,
   by simpa only [Prod.snd_neg] using specializes_neg hu.2⟩

theorem specPair_truncatedProduct {u v : LaurentSeries K × LaurentSeries K}
    {a b : K × K} (hu : SpecPair u a) (hv : SpecPair v b) :
    SpecPair (truncatedProduct u v) (truncatedProduct a b) := by
  constructor
  · exact specializes_mul hu.1 hv.1
  · exact specializes_add (specializes_mul hu.1 hv.2)
      (specializes_mul hu.2 hv.1)

theorem specPair_scaledProduct (d : LaurentSeries K)
    {u v : LaurentSeries K × LaurentSeries K} {a b : K × K}
    (hu : SpecPair u a)
    (hv : SpecPair (d * v.1, d * v.2) b) :
    SpecPair
      (d * (truncatedProduct u v).1, d * (truncatedProduct u v).2)
      (truncatedProduct a b) := by
  constructor
  · simpa only [truncatedProduct, mul_assoc, mul_left_comm, mul_comm] using
      specializes_mul hu.1 hv.1
  · have h := specializes_add
        (specializes_mul hu.1 hv.2)
        (specializes_mul hu.2 hv.1)
    convert h using 1 <;> simp only [truncatedProduct]
    all_goals ring

theorem truncatedProduct_comm (a b : K × K) :
    truncatedProduct a b = truncatedProduct b a := by
  ext <;> simp only [truncatedProduct] <;> ring

theorem truncatedProduct_assoc (a b c : K × K) :
    truncatedProduct (truncatedProduct a b) c =
      truncatedProduct a (truncatedProduct b c) := by
  ext <;> simp only [truncatedProduct] <;> ring

theorem truncatedProduct_add_right (a b c : K × K) :
    truncatedProduct a (b + c) =
      truncatedProduct a b + truncatedProduct a c := by
  ext <;> simp only [truncatedProduct, Prod.fst_add, Prod.snd_add] <;> ring

theorem truncatedProduct_neg_right (a b : K × K) :
    truncatedProduct a (-b) = -truncatedProduct a b := by
  ext <;> simp only [truncatedProduct, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem truncatedProduct_sum_right (a : K × K) (l : List (K × K)) :
    truncatedProduct a l.sum = (l.map fun b => truncatedProduct a b).sum := by
  induction l with
  | nil => simp [truncatedProduct]
  | cons b bs ih => simp only [List.sum_cons, List.map_cons, ih,
      truncatedProduct_add_right]

theorem scaledPair_add (d : LaurentSeries K)
    (u v : LaurentSeries K × LaurentSeries K) :
    scaledPair d (u + v) = scaledPair d u + scaledPair d v := by
  ext <;> simp [scaledPair, mul_add]

theorem scaledPair_neg (d : LaurentSeries K)
    (u : LaurentSeries K × LaurentSeries K) :
    scaledPair d (-u) = -scaledPair d u := by
  ext <;> simp [scaledPair]

theorem scaledPair_sum (d : LaurentSeries K)
    (l : List (LaurentSeries K × LaurentSeries K)) :
    scaledPair d l.sum = (l.map (scaledPair d)).sum := by
  induction l with
  | nil => simp [scaledPair]
  | cons a l ih => simp only [List.sum_cons, List.map_cons, ih,
      scaledPair_add]

theorem specPair_list_sum {α : Type*} (l : List α)
    (f : α → LaurentSeries K × LaurentSeries K) (g : α → K × K)
    (h : ∀ a ∈ l, SpecPair (f a) (g a)) :
    SpecPair (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact ⟨by simpa using (specializes_zero (K := K)),
      by simpa using (specializes_zero (K := K))⟩
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      specPair_add (h a (by simp))
        (ih (fun b hb => h b (by simp [hb])))

theorem truncatedProduct_factor_neg (a inner b : K × K) :
    -truncatedProduct a (truncatedProduct inner b) =
      truncatedProduct inner (-truncatedProduct a b) := by
  ext <;> simp only [truncatedProduct, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem specPair_scaled_negative_product (d : LaurentSeries K)
    {u v : LaurentSeries K × LaurentSeries K}
    {a inner b : K × K}
    (hu : SpecPair u a)
    (hv : SpecPair (scaledPair d v) (truncatedProduct inner b)) :
    SpecPair (scaledPair d (-truncatedProduct u v))
      (truncatedProduct inner (-truncatedProduct a b)) := by
  have h := specPair_neg (specPair_scaledProduct d hu hv)
  rw [scaledPair_neg]
  simpa only [scaledPair, truncatedProduct_factor_neg] using h

private theorem quadSplit_eq_sum_quadTerm (ph : List ℕ → List ℕ → K × K)
    (a : List ℕ × List ℕ) (B : List ℕ) :
    quadSplit ph a B = ((decomp2 B).map fun b => quadTerm ph a b).sum := rfl

theorem quadTerm_of_first_zero (ph : List ℕ → List ℕ → K × K)
    (P Q B₁ B₂ : List ℕ) (hz : ph P B₁ = (0, 0)) :
    quadTerm ph (P, Q) (B₁, B₂) =
      -truncatedProduct (ph P B₂) (ph Q B₁) := by
  simp [quadTerm, truncatedProduct, hz]

theorem quadTerm_zero_of_both (ph : List ℕ → List ℕ → K × K)
    (P Q B₁ B₂ : List ℕ)
    (hz₁ : ph P B₁ = (0, 0)) (hz₂ : ph P B₂ = (0, 0)) :
    quadTerm ph (P, Q) (B₁, B₂) = (0, 0) := by
  simp [quadTerm, truncatedProduct, hz₁, hz₂]
  rfl

private theorem quadPart_eq_sum_quadSplit (ph : List ℕ → List ℕ → K × K)
    (A B : List ℕ) :
    quadPart ph A B = ((decomp2 A).map fun a => quadSplit ph a B).sum := rfl

private theorem internalQuad_eq_sum_quadSplit (ph : List ℕ → List ℕ → K × K)
    (X I B : List ℕ) :
    internalQuad ph X I B =
      ((decomp2 I).map fun a => quadSplit ph (X ++ a.1, a.2) B).sum := rfl

def markedQuad (ph : List ℕ → List ℕ → K × K)
    (X I B : List ℕ) : K × K :=
  ((decomp2 X).map fun a => quadSplit ph (a.1, a.2 ++ I) B).sum +
    quadSplit ph (X, I) B

theorem quadPart_marked_decomposition (ph : List ℕ → List ℕ → K × K)
    (X I B : List ℕ) (hX : X ≠ []) (hI : I ≠ []) :
    quadPart ph (X ++ I) B = markedQuad ph X I B + internalQuad ph X I B := by
  rw [quadPart_eq_sum_quadSplit, decomp2_append_marked X I hX hI,
    internalQuad_eq_sum_quadSplit]
  simp [markedQuad, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.sum_cons, add_assoc]

private theorem snd_sum_local {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem internal_quad_specializes (s : ℕ → ℕ → PowerSeries K)
    (X I B : List ℕ) (hA : (X ++ I).Nodup)
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (internalQuad (phi (laurentTable s)) X I B)
      (internalQuad (phi (endpointTable s)) X I B) := by
  constructor
  · simp only [internalQuad, fst_sum_local, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hr1, hr2⟩ := internal_binary_blocks_regular s X I hA hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_mul
        (phi_specializes_of_regular s (X ++ a.1) b.1 hr1).1
        (phi_specializes_of_regular s a.2 b.2 hr2).1
    · exact specializes_mul
        (phi_specializes_of_regular s (X ++ a.1) b.2 hr1).1
        (phi_specializes_of_regular s a.2 b.1 hr2).1
  · simp only [internalQuad, snd_sum_local, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hr1, hr2⟩ := internal_binary_blocks_regular s X I hA hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_add
        (specializes_mul
          (phi_specializes_of_regular s (X ++ a.1) b.1 hr1).1
          (phi_specializes_of_regular s a.2 b.2 hr2).2)
        (specializes_mul
          (phi_specializes_of_regular s (X ++ a.1) b.1 hr1).2
          (phi_specializes_of_regular s a.2 b.2 hr2).1)
    · exact specializes_add
        (specializes_mul
          (phi_specializes_of_regular s (X ++ a.1) b.2 hr1).1
          (phi_specializes_of_regular s a.2 b.1 hr2).2)
        (specializes_mul
          (phi_specializes_of_regular s (X ++ a.1) b.2 hr1).2
          (phi_specializes_of_regular s a.2 b.1 hr2).1)

theorem internal_quad_cut_zero (s : ℕ → ℕ → PowerSeries K)
    (X I B : List ℕ) (hA : (X ++ I).Nodup)
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) I * (internalQuad (phi (laurentTable s)) X I B).1,
       sA (laurentTable s) I * (internalQuad (phi (laurentTable s)) X I B).2)
      (0, 0) := by
  have hc := internal_quad_specializes s X I B hA hother
  have hz := cut_channel_specializes_zero s I U hcut
  exact ⟨by simpa using specializes_mul hz hc.1,
    by simpa using specializes_mul hz hc.2⟩

theorem quadPart_cut_of_marked (s : ℕ → ℕ → PowerSeries K)
    (X I B : List ℕ) (hX : X ≠ []) (hI : I ≠ [])
    (hA : (X ++ I).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (target : K × K)
    (hmarked : SpecPair
      (sA (laurentTable s) I * (markedQuad (phi (laurentTable s)) X I B).1,
       sA (laurentTable s) I * (markedQuad (phi (laurentTable s)) X I B).2)
      target) :
    SpecPair
      (sA (laurentTable s) I * (quadPart (phi (laurentTable s)) (X ++ I) B).1,
       sA (laurentTable s) I * (quadPart (phi (laurentTable s)) (X ++ I) B).2)
      target := by
  have hz := internal_quad_cut_zero s X I B hA U hcut hother
  rw [quadPart_marked_decomposition _ X I B hX hI]
  constructor
  · have h := specializes_add hmarked.1 hz.1
    simpa only [Prod.fst_add, mul_add, add_zero] using h
  · have h := specializes_add hmarked.2 hz.2
    simpa only [Prod.snd_add, mul_add, add_zero] using h

theorem phi_zero_external_of_internal_label (t : ℕ → ℕ → K)
    (X I P B : List ℕ) (hA : (X ++ I).Nodup) (hP : P.Sublist X)
    (i : ℕ) (hiI : i ∈ I) (hiB : i ∈ B) :
    phi t P B = (0, 0) := by
  have hiX : i ∉ X := by
    intro h
    exact (List.nodup_append.mp hA).2.2 i h i hiI rfl
  exact phi_zero_of_not_perm t (fun hp => hiX (hP.mem (hp.mem_iff.mp hiB)))

theorem phi_zero_external_of_collapsed_label (t : ℕ → ℕ → K)
    (X P B : List ℕ) (q : ℕ) (hq : q ∉ X) (hP : P.Sublist X)
    (hqB : q ∈ B) : phi t P B = (0, 0) := by
  exact phi_zero_of_not_perm t
    (fun hp => hq (hP.mem (hp.mem_iff.mp hqB)))

theorem phi_zero_external_of_marked_piece (t : ℕ → ℕ → K)
    (X I J P D B : List ℕ) (hA : (X ++ I).Nodup)
    (hJ : J.Perm I) (hP : P.Sublist X)
    (hD : D.Sublist J) (hDne : D ≠ []) (hDB : D.Sublist B) :
    phi t P B = (0, 0) := by
  let i := D.head hDne
  have hiD : i ∈ D := List.head_mem hDne
  exact phi_zero_external_of_internal_label t X I P B hA hP i
    (hJ.mem_iff.mp (hD.mem hiD)) (hDB.mem hiD)

theorem quadTerm_inside_marked_zero (t : ℕ → ℕ → K)
    (X I J P Q Y : List ℕ) (hA : (X ++ I).Nodup)
    (hJ : J.Perm I) (hP : P.Sublist X)
    (b : List ℕ × List ℕ) (hb : b ∈ decomp2 J) :
    quadTerm (phi t) (P, Q) (b.1, b.2 ++ Y) = (0, 0) := by
  obtain ⟨hb1ne, hb2ne, heq⟩ := decomp2_spec J b hb
  have hb1sub : b.1.Sublist J := by
    rw [← heq]
    exact List.sublist_append_left _ _
  have hb2sub : b.2.Sublist J := by
    rw [← heq]
    exact List.sublist_append_right _ _
  apply quadTerm_zero_of_both
  · exact phi_zero_external_of_marked_piece t X I J P b.1 b.1 hA hJ hP
      hb1sub hb1ne (List.Sublist.refl _)
  · exact phi_zero_external_of_marked_piece t X I J P b.2 (b.2 ++ Y) hA hJ hP
      hb2sub hb2ne (List.sublist_append_left _ _)

theorem quadTerm_after_marked (t : ℕ → ℕ → K)
    (X I J P Q V W : List ℕ) (hA : (X ++ I).Nodup)
    (hJ : J.Perm I) (hJne : J ≠ []) (hP : P.Sublist X) :
    quadTerm (phi t) (P, Q) (J ++ V, W) =
      -truncatedProduct (phi t P W) (phi t Q (J ++ V)) := by
  apply quadTerm_of_first_zero
  exact phi_zero_external_of_marked_piece t X I J P J (J ++ V)
    hA hJ hP (List.Sublist.refl J) hJne (List.sublist_append_left _ _)

theorem quadTerm_after_collapsed (t : ℕ → ℕ → K)
    (X P Q V W : List ℕ) (q : ℕ) (hq : q ∉ X) (hP : P.Sublist X) :
    quadTerm (phi t) (P, Q) (q :: V, W) =
      -truncatedProduct (phi t P W) (phi t Q (q :: V)) := by
  apply quadTerm_of_first_zero
  exact phi_zero_external_of_collapsed_label t X P (q :: V) q hq hP (by simp)

theorem decomp2_cons_marked (q : ℕ) (Y : List ℕ) (hY : Y ≠ []) :
    decomp2 (q :: Y) = ([q], Y) ::
      (decomp2 Y).map (fun p => (q :: p.1, p.2)) := by
  cases Y with
  | nil => exact (hY rfl).elim
  | cons y Y => rfl

theorem sum_decomp2_prefix_marked (J Y : List ℕ) (q : ℕ) (hJ : J ≠ [])
    (f : List ℕ → List ℕ → K) :
    ((decomp2 (J ++ Y)).map fun b =>
      if J.length ≤ b.1.length then f (b.1.drop J.length) b.2 else 0).sum =
    ((decomp2 (q :: Y)).map fun b => f b.1.tail b.2).sum := by
  by_cases hY : Y = []
  · subst Y
    simp only [List.append_nil]
    have hz : ((decomp2 J).map fun b =>
        if J.length ≤ b.1.length then f (b.1.drop J.length) b.2 else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      simp [not_le.mpr (decomp2_len hb).1]
    simp [hz, decomp2]
  · rw [decomp2_append_marked J Y hJ hY,
      decomp2_cons_marked q Y hY]
    simp only [List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    have hz : ((decomp2 J).map fun p =>
        if J.length ≤ p.1.length then
          f (p.1.drop J.length) (p.2 ++ Y) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      simp [not_le.mpr (decomp2_len hp).1]
    rw [hz]
    simp

private theorem sum_ite_const_local {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : Prop) [Decidable p] (f : α → M) :
    ((l.map fun x => if p then f x else 0).sum) =
      if p then (l.map f).sum else 0 := by
  split_ifs <;> simp [*]

theorem sum_decomp3_prefix_marked (J Y : List ℕ) (q : ℕ) (hJ : J ≠ [])
    (f : List ℕ → List ℕ → List ℕ → K) :
    ((decomp3 (J ++ Y)).map fun b =>
      if J.length ≤ b.1.length then
        f (b.1.drop J.length) b.2.1 b.2.2 else 0).sum =
    ((decomp3 (q :: Y)).map fun b =>
      f b.1.tail b.2.1 b.2.2).sum := by
  simp only [decomp3, sum_map_flatMap_local, List.map_map, Function.comp_def,
    sum_ite_const_local]
  exact sum_decomp2_prefix_marked J Y q hJ
    (fun V W => ((decomp2 W).map fun p => f V p.1 p.2).sum)

theorem sum_decomp4_prefix_marked (J Y : List ℕ) (q : ℕ) (hJ : J ≠ [])
    (f : List ℕ → List ℕ → List ℕ → List ℕ → K) :
    ((decomp4 (J ++ Y)).map fun b =>
      if J.length ≤ b.1.length then
        f (b.1.drop J.length) b.2.1 b.2.2.1 b.2.2.2 else 0).sum =
    ((decomp4 (q :: Y)).map fun b =>
      f b.1.tail b.2.1 b.2.2.1 b.2.2.2).sum := by
  simp only [decomp4, sum_map_flatMap_local, List.map_map, Function.comp_def,
    sum_ite_const_local]
  exact sum_decomp2_prefix_marked J Y q hJ
    (fun V W => ((decomp3 W).map fun p => f V p.1 p.2.1 p.2.2).sum)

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

def cutBracket (ph : List ℕ → List ℕ → K × K)
    (P Q J Y : List ℕ) : K × K :=
  -truncatedProduct (ph P Y) (ph Q J) +
    ((decomp2 Y).map fun b =>
      -truncatedProduct (ph P b.2) (ph Q (J ++ b.1))).sum

def cutConvolution (f g : List ℕ → K × K) (Y : List ℕ) : K × K :=
  -truncatedProduct (f Y) (g []) +
    ((decomp2 Y).map fun b =>
      -truncatedProduct (f b.2) (g b.1)).sum

def leadConvolution (f g : List ℕ → K) (Y : List ℕ) : K :=
  -(f Y * g []) +
    ((decomp2 Y).map fun b => -(f b.2 * g b.1)).sum

theorem cutConvolution_fst (f g : List ℕ → K × K) (Y : List ℕ) :
    (cutConvolution f g Y).1 =
      leadConvolution (fun W => (f W).1) (fun W => (g W).1) Y := by
  simp only [cutConvolution, leadConvolution, Prod.fst_add, Prod.fst_neg,
    truncatedProduct, fst_sum_local, List.map_map, Function.comp_def]

private theorem mul_list_sum_local {R : Type*} [CommRing R]
    (d : R) (l : List R) :
    d * l.sum = (l.map fun x => d * x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

theorem leadConvolution_scaled_specializes
    (d : LaurentSeries K)
    (f g : List ℕ → LaurentSeries K)
    (f₀ g₀ : List ℕ → K) (Y : List ℕ) (inner : K)
    (hf : ∀ W, Specializes (f W) (f₀ W))
    (hg : ∀ V, Specializes (d * g V) (inner * g₀ V)) :
    Specializes (d * leadConvolution f g Y)
      (inner * leadConvolution f₀ g₀ Y) := by
  have hterm : ∀ W V,
      Specializes (d * -(f W * g V))
        (inner * -(f₀ W * g₀ V)) := by
    intro W V
    have h := specializes_neg (specializes_mul (hf W) (hg V))
    convert h using 1 <;> ring
  have hbase := hterm Y []
  have hsum := specializes_sum (decomp2 Y)
    (fun b => d * -(f b.2 * g b.1))
    (fun b => inner * -(f₀ b.2 * g₀ b.1))
    (fun b _ => hterm b.2 b.1)
  have h := specializes_add hbase hsum
  unfold leadConvolution
  rw [mul_add, mul_list_sum_local, mul_add, mul_list_sum_local]
  simpa only [List.map_map, Function.comp_def] using h

theorem cutBracket_eq_cutConvolution
    (ph : List ℕ → List ℕ → K × K)
    (P Q J Y : List ℕ) :
    cutBracket ph P Q J Y =
      cutConvolution (ph P) (fun V => ph Q (J ++ V)) Y := by
  simp only [cutBracket, cutConvolution, List.append_nil]

theorem cutBracket_fst (ph : List ℕ → List ℕ → K × K)
    (P Q J Y : List ℕ) :
    (cutBracket ph P Q J Y).1 =
      leadConvolution (fun W => (ph P W).1)
        (fun V => (ph Q (J ++ V)).1) Y := by
  rw [cutBracket_eq_cutConvolution, cutConvolution_fst]

theorem cutBracket_leading_specializes
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (I P Q Q' J Y : List ℕ) (q : ℕ) (inner₀ : K)
    (hreg : ∀ W, Specializes (phi (laurentTable s) P W).1
      (phi t P W).1)
    (hmarked : ∀ V,
      Specializes
        (sA (laurentTable s) I * (phi (laurentTable s) Q (J ++ V)).1)
        (inner₀ * (phi t Q' (q :: V)).1)) :
    Specializes
      (sA (laurentTable s) I *
        (cutBracket (phi (laurentTable s)) P Q J Y).1)
      (inner₀ * (cutBracket (phi t) P Q' [q] Y).1) := by
  rw [cutBracket_fst, cutBracket_fst]
  simpa only [List.singleton_append] using
    (leadConvolution_scaled_specializes (sA (laurentTable s) I)
      (fun W => (phi (laurentTable s) P W).1)
      (fun V => (phi (laurentTable s) Q (J ++ V)).1)
      (fun W => (phi t P W).1)
      (fun V => (phi t Q' (q :: V)).1)
      Y inner₀ hreg hmarked)

/-- The order-two residue product rule for the surviving binary source sums.
The two hypotheses are precisely regularity of the exterior current and the
smaller marked-current cut. -/
theorem cutConvolution_scaled_specializes
    (d : LaurentSeries K)
    (f g : List ℕ → LaurentSeries K × LaurentSeries K)
    (f₀ g₀ : List ℕ → K × K) (Y : List ℕ) (inner : K × K)
    (hf : ∀ W, SpecPair (f W) (f₀ W))
    (hg : ∀ V, SpecPair (scaledPair d (g V))
      (truncatedProduct inner (g₀ V))) :
    SpecPair (scaledPair d (cutConvolution f g Y))
      (truncatedProduct inner (cutConvolution f₀ g₀ Y)) := by
  have hbase := specPair_scaled_negative_product d (hf Y) (hg [])
  have hsum := specPair_list_sum (decomp2 Y)
    (fun b => scaledPair d (-truncatedProduct (f b.2) (g b.1)))
    (fun b => truncatedProduct inner
      (-truncatedProduct (f₀ b.2) (g₀ b.1)))
    (fun b _ => specPair_scaled_negative_product d (hf b.2) (hg b.1))
  have h := specPair_add hbase hsum
  unfold cutConvolution
  rw [scaledPair_add, scaledPair_sum, truncatedProduct_add_right,
    truncatedProduct_sum_right]
  simpa only [List.map_map, Function.comp_def] using h

theorem cutBracket_scaled_specializes
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (I P Q Q' J Y : List ℕ) (q : ℕ) (inner : K × K)
    (hreg : ∀ W, SpecPair (phi (laurentTable s) P W) (phi t P W))
    (hmarked : ∀ V,
      SpecPair
        (scaledPair (sA (laurentTable s) I)
          (phi (laurentTable s) Q (J ++ V)))
        (truncatedProduct inner (phi t Q' (q :: V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (cutBracket (phi (laurentTable s)) P Q J Y))
      (truncatedProduct inner (cutBracket (phi t) P Q' [q] Y)) := by
  rw [cutBracket_eq_cutConvolution, cutBracket_eq_cutConvolution]
  simpa only [List.singleton_append] using
    (cutConvolution_scaled_specializes (sA (laurentTable s) I)
      (phi (laurentTable s) P)
      (fun V => phi (laurentTable s) Q (J ++ V))
      (phi t P) (fun V => phi t Q' (q :: V)) Y inner hreg hmarked)

theorem quadSplit_after_marked (t : ℕ → ℕ → K)
    (X I J P Q Y : List ℕ) (hA : (X ++ I).Nodup)
    (hJ : J.Perm I) (hJne : J ≠ []) (hYne : Y ≠ [])
    (hP : P.Sublist X) :
    quadSplit (phi t) (P, Q) (J ++ Y) =
      cutBracket (phi t) P Q J Y := by
  rw [quadSplit_eq_sum_quadTerm, decomp2_append_marked J Y hJne hYne]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def]
  have hz : ((decomp2 J).map fun b =>
      quadTerm (phi t) (P, Q) (b.1, b.2 ++ Y)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact quadTerm_inside_marked_zero t X I J P Q Y hA hJ hP b hb
  have hbound := quadTerm_after_marked t X I J P Q [] Y hA hJ hJne hP
  simp only [List.append_nil] at hbound
  rw [hz, zero_add, hbound]
  unfold cutBracket
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact quadTerm_after_marked t X I J P Q b.1 b.2 hA hJ hJne hP

theorem markedQuad_eq_cutBrackets (t : ℕ → ℕ → K)
    (X I J Y : List ℕ) (hA : (X ++ I).Nodup)
    (hJ : J.Perm I) (hJne : J ≠ []) (hYne : Y ≠ []) :
    markedQuad (phi t) X I (J ++ Y) =
      ((decomp2 X).map fun a =>
        cutBracket (phi t) a.1 (a.2 ++ I) J Y).sum +
      cutBracket (phi t) X I J Y := by
  unfold markedQuad
  rw [quadSplit_after_marked t X I J X I Y hA hJ hJne hYne
    (List.Sublist.refl X)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have ha1 : a.1.Sublist X := by
    rw [← (decomp2_spec X a ha).2.2]
    exact List.sublist_append_left _ _
  exact quadSplit_after_marked t X I J a.1 (a.2 ++ I) Y hA hJ hJne hYne ha1

theorem collapsed_quadPart_eq_cutBrackets (t : ℕ → ℕ → K)
    (X Y : List ℕ) (q : ℕ) (hX : X ≠ []) (hY : Y ≠ [])
    (hXnodup : X.Nodup) (hq : q ∉ X) :
    quadPart (phi t) (X ++ [q]) (q :: Y) =
      ((decomp2 X).map fun a =>
        cutBracket (phi t) a.1 (a.2 ++ [q]) [q] Y).sum +
      cutBracket (phi t) X [q] [q] Y := by
  have hA : (X ++ [q]).Nodup := by
    simp only [List.nodup_append]
    refine ⟨hXnodup, by simp, ?_⟩
    intro a ha b hb hab
    have hbq : b = q := by simpa using hb
    exact hq ((hab.trans hbq) ▸ ha)
  rw [quadPart_eq_sum_quadSplit, decomp2_append_singleton X q hX]
  simp only [List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, List.map_map, Function.comp_def]
  have hbound := quadSplit_after_marked t X [q] [q] X [q] Y hA
    (List.Perm.refl _) (by simp) hY (List.Sublist.refl X)
  simp only [List.singleton_append] at hbound
  rw [hbound]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have ha1 : a.1.Sublist X := by
    rw [← (decomp2_spec X a ha).2.2]
    exact List.sublist_append_left _ _
  simpa only [List.singleton_append] using
    (quadSplit_after_marked t X [q] [q] a.1 (a.2 ++ [q]) Y
      hA (List.Perm.refl _) (by simp) hY ha1)

/-- The full binary-source induction step.  The marked-current premise is
strictly shorter in the exterior word; the remaining premise is ordinary
regular specialization of exterior currents. -/
theorem marked_quad_induction_step
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (X I J Y : List ℕ) (q : ℕ) (inner : K × K)
    (hA : (X ++ I).Nodup) (hX : X ≠ [])
    (hJ : J.Perm I) (hJne : J ≠ []) (hY : Y ≠ [])
    (hq : q ∉ X)
    (hreg : ∀ P, P.Sublist X → ∀ W,
      SpecPair (phi (laurentTable s) P W) (phi t P W))
    (hcut : ∀ R, R.Sublist X → R.length < X.length → ∀ V,
      SpecPair
        (scaledPair (sA (laurentTable s) I)
          (phi (laurentTable s) (R ++ I) (J ++ V)))
        (truncatedProduct inner (phi t (R ++ [q]) (q :: V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (markedQuad (phi (laurentTable s)) X I (J ++ Y)))
      (truncatedProduct inner
        (quadPart (phi t) (X ++ [q]) (q :: Y))) := by
  have hXnodup : X.Nodup := (List.nodup_append.mp hA).1
  rw [markedQuad_eq_cutBrackets _ X I J Y hA hJ hJne hY,
    collapsed_quadPart_eq_cutBrackets t X Y q hX hY hXnodup hq,
    scaledPair_add, scaledPair_sum, truncatedProduct_add_right,
    truncatedProduct_sum_right]
  simp only [List.map_map, Function.comp_def]
  apply specPair_add
  · apply specPair_list_sum
    intro a ha
    have heq := (decomp2_spec X a ha).2.2
    have hP : a.1.Sublist X := by
      rw [← heq]
      exact List.sublist_append_left _ _
    have hR : a.2.Sublist X := by
      rw [← heq]
      exact List.sublist_append_right _ _
    exact cutBracket_scaled_specializes s t I a.1 (a.2 ++ I)
      (a.2 ++ [q]) J Y q inner (hreg a.1 hP)
      (by simpa only [List.append_assoc] using hcut a.2 hR (decomp2_len ha).2)
  · have hzero := hcut [] (List.nil_sublist X)
      (List.length_pos_iff.mpr hX) 
    simpa only [List.nil_append] using
      (cutBracket_scaled_specializes s t I X I [q] J Y q inner
        (hreg X (List.Sublist.refl X)) hzero)

theorem quadPart_cut_induction_step
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (X I J Y : List ℕ) (q : ℕ) (inner : K × K)
    (hA : (X ++ I).Nodup) (hX : X ≠ []) (hI : I ≠ [])
    (hJ : J.Perm I) (hJne : J ≠ []) (hY : Y ≠ [])
    (hq : q ∉ X) (U : PowerSeries K)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (hreg : ∀ P, P.Sublist X → ∀ W,
      SpecPair (phi (laurentTable s) P W) (phi t P W))
    (hcut : ∀ R, R.Sublist X → R.length < X.length → ∀ V,
      SpecPair
        (scaledPair (sA (laurentTable s) I)
          (phi (laurentTable s) (R ++ I) (J ++ V)))
        (truncatedProduct inner (phi t (R ++ [q]) (q :: V)))) :
    SpecPair
      (scaledPair (sA (laurentTable s) I)
        (quadPart (phi (laurentTable s)) (X ++ I) (J ++ Y)))
      (truncatedProduct inner
        (quadPart (phi t) (X ++ [q]) (q :: Y))) := by
  have hm := marked_quad_induction_step s t X I J Y q inner hA hX
    hJ hJne hY hq hreg hcut
  exact quadPart_cut_of_marked s X I (J ++ Y) hX hI hA U
    hcutmass hother _ hm

theorem quadPart_leading_cut_induction_step
    (s : ℕ → ℕ → PowerSeries K) (t : ℕ → ℕ → K)
    (X I J Y : List ℕ) (q : ℕ) (inner₀ : K)
    (hA : (X ++ I).Nodup) (hX : X ≠ []) (hI : I ≠ [])
    (hJ : J.Perm I) (hJne : J ≠ []) (hY : Y ≠ [])
    (hq : q ∉ X) (U : PowerSeries K)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (hreg : ∀ P, P.Sublist X → ∀ W,
      Specializes (phi (laurentTable s) P W).1 (phi t P W).1)
    (hcut : ∀ R, R.Sublist X → R.length < X.length → ∀ V,
      Specializes
        (sA (laurentTable s) I *
          (phi (laurentTable s) (R ++ I) (J ++ V)).1)
        (inner₀ * (phi t (R ++ [q]) (q :: V)).1)) :
    Specializes
      (sA (laurentTable s) I *
        (quadPart (phi (laurentTable s)) (X ++ I) (J ++ Y)).1)
      (inner₀ * (quadPart (phi t) (X ++ [q]) (q :: Y)).1) := by
  have hXnodup : X.Nodup := (List.nodup_append.mp hA).1
  have hinside := (internal_quad_cut_zero s X I (J ++ Y) hA U hcutmass hother).1
  rw [quadPart_marked_decomposition _ X I (J ++ Y) hX hI,
    markedQuad_eq_cutBrackets _ X I J Y hA hJ hJne hY,
    collapsed_quadPart_eq_cutBrackets t X Y q hX hY hXnodup hq]
  simp only [Prod.fst_add, fst_sum_local, List.map_map, Function.comp_def]
  simp only [mul_add, mul_list_sum_local, List.map_map, Function.comp_def]
  have hsum := specializes_sum (decomp2 X)
    (fun a => sA (laurentTable s) I *
      (cutBracket (phi (laurentTable s)) a.1 (a.2 ++ I) J Y).1)
    (fun a => inner₀ *
      (cutBracket (phi t) a.1 (a.2 ++ [q]) [q] Y).1)
    (by
      intro a ha
      have heq := (decomp2_spec X a ha).2.2
      have hP : a.1.Sublist X := by
        rw [← heq]
        exact List.sublist_append_left _ _
      have hR : a.2.Sublist X := by
        rw [← heq]
        exact List.sublist_append_right _ _
      exact cutBracket_leading_specializes s t I a.1 (a.2 ++ I)
        (a.2 ++ [q]) J Y q inner₀ (hreg a.1 hP)
        (by simpa only [List.append_assoc] using hcut a.2 hR (decomp2_len ha).2))
  have hzero := hcut [] (List.nil_sublist X)
    (List.length_pos_iff.mpr hX)
  have hboundary := cutBracket_leading_specializes s t I X I [q] J Y q inner₀
    (hreg X (List.Sublist.refl X))
    (by simpa only [List.nil_append] using hzero)
  have h := specializes_add (specializes_add hsum hboundary) hinside
  simpa only [add_zero, add_assoc] using h

theorem current_cut_of_numer_leading
    (s : ℕ → ℕ → PowerSeries K) (X I R J V : List ℕ)
    (q : ℕ) (inner₀ : K) (hI2 : 2 ≤ I.length)
    (hR : R.Sublist X) (hRne : R ≠ []) (hRlt : R.length < X.length)
    (hq : q ∉ X ++ I) (U : PowerSeries K)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (hnum : Specializes
      (sA (laurentTable s) I *
        (numer (laurentTable s) (R ++ I) (J ++ V)).1)
      (inner₀ *
        (numer (collapsedTable (endpointTable s) I q)
          (R ++ [q]) (q :: V)).1)) :
    Specializes
      (sA (laurentTable s) I *
        (phi (laurentTable s) (R ++ I) (J ++ V)).1)
      (inner₀ *
        (phi (collapsedTable (endpointTable s) I q)
          (R ++ [q]) (q :: V)).1) := by
  let t := collapsedTable (endpointTable s) I q
  have hRA : (R ++ I).Sublist (X ++ I) :=
    hR.append (List.Sublist.refl I)
  have hlen : (R ++ I).length < (X ++ I).length := by
    simp only [List.length_append]
    omega
  have hnot : ¬ (R ++ I).Perm I := by
    intro hp
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    exact hRne (List.length_eq_zero_iff.mp (by omega))
  have hm₀ : sA (endpointTable s) (R ++ I) ≠ 0 :=
    hother (R ++ I) hRA (by simp only [List.length_append]; omega)
      hlen hnot
  have hqR : q ∉ R := by
    intro h
    exact hq (List.mem_append.mpr (Or.inl (hR.mem h)))
  have hmass : sA t (R ++ [q]) = sA (endpointTable s) (R ++ I) :=
    mass_collapsed_suffix_at_cut s I q R hqR U hcutmass
  have hreginv := specializes_inv (sA_specializes s (R ++ I)) hm₀
  have hdiv := specializes_mul hnum hreginv
  have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRne
  have houter2 : 2 ≤ (R ++ [q]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [phi_fst_ungated (laurentTable s) (R ++ I) (J ++ V)
      (by simp only [List.length_append]; omega),
    phi_fst_ungated t (R ++ [q]) (q :: V) houter2]
  rw [hmass]
  convert hdiv using 1 <;> simp only [div_eq_mul_inv] <;> ring

/-- Arbitrary-length leading numerator factorization at one genuine suffix
channel.  The entire proof is induction on the number of exterior legs and
uses only the actual 029 quadratic recursion. -/
theorem numer_leading_suffix_cut
    (s : ℕ → ℕ → PowerSeries K) (I J : List ℕ) (q : ℕ)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcutmass : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    ∀ X, X ≠ [] → (X ++ I).Nodup → q ∉ X ++ I →
      (∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
        T.length < (X ++ I).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ Y, Y ≠ [] →
        Specializes
          (sA (laurentTable s) I *
            (numer (laurentTable s) (X ++ I) (J ++ Y)).1)
          ((numer (endpointTable s) I J).1 *
            (numer (collapsedTable (endpointTable s) I q)
              (X ++ [q]) (q :: Y)).1) := by
  have main : ∀ n (X : List ℕ), X.length = n → X ≠ [] →
      (X ++ I).Nodup → q ∉ X ++ I →
      (∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
        T.length < (X ++ I).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ Y, Y ≠ [] →
        Specializes
          (sA (laurentTable s) I *
            (numer (laurentTable s) (X ++ I) (J ++ Y)).1)
          ((numer (endpointTable s) I J).1 *
            (numer (collapsedTable (endpointTable s) I q)
              (X ++ [q]) (q :: Y)).1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X hXlen hX hA hq hother Y hY
      let t := collapsedTable (endpointTable s) I q
      have hIne : I ≠ [] := by
        intro h
        simp [h] at hI2
      have hJne : J ≠ [] := by
        intro h
        have hl := hJ.length_eq
        simp [h] at hl
        omega
      have hqX : q ∉ X := by
        intro h
        exact hq (List.mem_append.mpr (Or.inl h))
      have hreg : ∀ P, P.Sublist X → ∀ W,
          Specializes (phi (laurentTable s) P W).1 (phi t P W).1 := by
        intro P hP W
        exact (phi_external_specializes_collapsed s X I P W q hA hIne
          hqX hP hother).1
      have hcut : ∀ R, R.Sublist X → R.length < X.length → ∀ V,
          Specializes
            (sA (laurentTable s) I *
              (phi (laurentTable s) (R ++ I) (J ++ V)).1)
            ((numer (endpointTable s) I J).1 *
              (phi t (R ++ [q]) (q :: V)).1) := by
        intro R hR hRlt V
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
        have hqR : q ∉ R ++ I := by
          intro z
          exact hq (hRA.mem z)
        have hotherR : ∀ T, T.Sublist (R ++ I) → 2 ≤ T.length →
            T.length < (R ++ I).length → ¬ T.Perm I →
              sA (endpointTable s) T ≠ 0 := by
          intro T hT hT2 hTp hnot
          apply hother T (hT.trans hRA) hT2
          · simp only [List.length_append] at hTp ⊢
            omega
          · exact hnot
        have hnum := ih R.length (by omega) R rfl hRnil hAnodup
          hqR hotherR V hVnil
        exact current_cut_of_numer_leading s X I R J V q
          (numer (endpointTable s) I J).1 hI2 hR hRnil hRlt
          hq U hcutmass hother hnum
      have hquad := quadPart_leading_cut_induction_step s t X I J Y q
        (numer (endpointTable s) I J).1 hA hX hIne hJ hJne hY
        hqX U hcutmass hother hreg hcut
      simpa only [numer, numerAux] using hquad
  intro X hX hA hq hother Y hY
  exact main X.length X rfl hX hA hq hother Y hY

theorem collapsed_proper_channels_regular (s : ℕ → ℕ → PowerSeries K)
    (X I : List ℕ) (q : ℕ) (hA : (X ++ I).Nodup) (hq : q ∉ X ++ I)
    (hI2 : 2 ≤ I.length) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I) → 2 ≤ T.length →
      T.length < (X ++ I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    ∀ T, T.Sublist (X ++ [q]) → 2 ≤ T.length →
      T.length < (X ++ [q]).length →
        sA (collapsedTable (endpointTable s) I q) T ≠ 0 := by
  intro T hT hT2 hTproper
  obtain ⟨T₁, T₂, rfl, hT₁, hT₂⟩ := List.sublist_append_iff.mp hT
  have hXq : q ∉ X := by
    intro h
    exact hq (List.mem_append.mpr (Or.inl h))
  rcases List.sublist_singleton.mp hT₂ with rfl | rfl
  · simp only [List.append_nil] at hT2 hTproper ⊢
    have hTA : T₁.Sublist (X ++ I) :=
      hT₁.trans (List.sublist_append_left X I)
    have hP : T₁.length < (X ++ I).length := by
      have hlen := hT₁.length_le
      simp only [List.length_append, List.length_singleton] at hTproper ⊢
      omega
    have hnot : ¬ T₁.Perm I := by
      intro hp
      have hIne : I ≠ [] := by
        intro h
        simp [h] at hI2
      let i := I.head hIne
      have hiI : i ∈ I := List.head_mem hIne
      have hiT : i ∈ T₁ := hp.mem_iff.mpr hiI
      have hiX : i ∈ X := hT₁.mem hiT
      exact (List.nodup_append.mp hA).2.2 i hiX i hiI rfl
    rw [mass_collapsed_external (endpointTable s) I q T₁
      (by intro h; exact hXq (hT₁.mem h))]
    exact hother T₁ hTA hT2 hP hnot
  · have hT₁ne : T₁ ≠ [] := by
      intro he
      simp [he] at hT2
    have hTA : (T₁ ++ I).Sublist (X ++ I) :=
      hT₁.append (List.Sublist.refl I)
    have hP : (T₁ ++ I).length < (X ++ I).length := by
      simp only [List.length_append, List.length_singleton] at hTproper ⊢
      omega
    have hnot : ¬ (T₁ ++ I).Perm I := by
      intro hp
      have hlen := hp.length_eq
      simp only [List.length_append] at hlen
      exact hT₁ne (List.length_eq_zero_iff.mp (by omega))
    rw [mass_collapsed_suffix_at_cut s I q T₁
      (by intro h; exact hXq (hT₁.mem h)) U hcut]
    exact hother (T₁ ++ I) hTA (by simp only [List.length_append]; omega) hP hnot

end

end YMEYM.BGRightCut140
