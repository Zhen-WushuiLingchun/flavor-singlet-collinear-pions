import YMEYM.BGRightCutGeneral140

/-! Endpoint specialization of actual BG currents requires only contiguous
first-word channels. The full root is excluded for the amputated numerator. -/
set_option autoImplicit false
namespace YMEYM.BGIntervalLocality172
noncomputable section
open DiskPeriodBG BGRightCut140 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Nonzero endpoint masses for every contiguous channel of length at least two. -/
def IntervalRegular (s₀ : ℕ → ℕ → K) (A : List ℕ) : Prop :=
  ∀ U, U.IsInfix A → 2 ≤ U.length → sA s₀ U ≠ 0

/-- The same condition restricted to strictly shorter contiguous channels. -/
def ProperIntervalRegular (s₀ : ℕ → ℕ → K) (A : List ℕ) : Prop :=
  ∀ U, U.IsInfix A → 2 ≤ U.length → U.length < A.length → sA s₀ U ≠ 0

private theorem interval_regular_infix (s₀ : ℕ → ℕ → K) {A U : List ℕ}
    (h : IntervalRegular s₀ A) (hU : U.IsInfix A) : IntervalRegular s₀ U := by
  intro T hT hlen
  exact h T (hT.trans hU) hlen

private theorem infix_block_two {A : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ decomp2 A) : p.1.IsInfix A ∧ p.2.IsInfix A := by
  have he := (decomp2_spec A p hp).2.2
  constructor
  · exact ⟨[], p.2, by simpa using he⟩
  · exact ⟨p.1, [], by simpa using he⟩

private theorem infix_block_three {A : List ℕ} {p : List ℕ × List ℕ × List ℕ}
    (hp : p ∈ decomp3 A) :
    p.1.IsInfix A ∧ p.2.1.IsInfix A ∧ p.2.2.IsInfix A := by
  have he := (decomp3_spec hp).2.2.2
  refine ⟨⟨[], p.2.1 ++ p.2.2, ?_⟩,
    ⟨p.1, p.2.2, ?_⟩, ⟨p.1 ++ p.2.1, [], ?_⟩⟩
  all_goals simpa only [List.nil_append, List.append_nil, List.append_assoc] using he

private theorem infix_block_four {A : List ℕ}
    {p : List ℕ × List ℕ × List ℕ × List ℕ}
    (hp : p ∈ decomp4 A) :
    p.1.IsInfix A ∧ p.2.1.IsInfix A ∧ p.2.2.1.IsInfix A ∧
    p.2.2.2.IsInfix A := by
  have he := (decomp4_spec hp).2.2.2.2
  refine ⟨⟨[], p.2.1 ++ p.2.2.1 ++ p.2.2.2, ?_⟩,
    ⟨p.1, p.2.2.1 ++ p.2.2.2, ?_⟩,
    ⟨p.1 ++ p.2.1, p.2.2.2, ?_⟩,
    ⟨p.1 ++ p.2.1 ++ p.2.2.1, [], ?_⟩⟩
  all_goals simpa only [List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fst_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem snd_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem quad_specializes_infix
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.IsInfix A → U.length < A.length →
      SpecPair (ph U V) (ph₀ U V)) :
    SpecPair (quadPart ph A B) (quadPart ph₀ A B) := by
  constructor
  · simp only [quadPart, fst_sum, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 A)
    intro a ha
    have ha1 := (decomp2_len ha).1
    have ha2 := (decomp2_len ha).2
    obtain ⟨hs1, hs2⟩ := infix_block_two ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_mul (h a.1 b.1 hs1 ha1).1 (h a.2 b.2 hs2 ha2).1
    · exact specializes_mul (h a.1 b.2 hs1 ha1).1 (h a.2 b.1 hs2 ha2).1
  · simp only [quadPart, snd_sum, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 A)
    intro a ha
    have ha1 := (decomp2_len ha).1
    have ha2 := (decomp2_len ha).2
    obtain ⟨hs1, hs2⟩ := infix_block_two ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_add
        (specializes_mul (h a.1 b.1 hs1 ha1).1 (h a.2 b.2 hs2 ha2).2)
        (specializes_mul (h a.1 b.1 hs1 ha1).2 (h a.2 b.2 hs2 ha2).1)
    · exact specializes_add
        (specializes_mul (h a.1 b.2 hs1 ha1).1 (h a.2 b.1 hs2 ha2).2)
        (specializes_mul (h a.1 b.2 hs1 ha1).2 (h a.2 b.1 hs2 ha2).1)

private theorem cub_specializes_infix (s : ℕ → ℕ → PowerSeries K)
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.IsInfix A → U.length < A.length →
      SpecPair (ph U V) (ph₀ U V)) :
    Specializes (cubPart (laurentTable s) ph A B)
      (cubPart (endpointTable s) ph₀ A B) := by
  unfold cubPart
  apply specializes_sum (decomp3 A)
  intro a ha
  obtain ⟨ha1, ha2, ha3⟩ := decomp3_len ha
  obtain ⟨hs1, hs2, hs3⟩ := infix_block_three ha
  apply specializes_sum (decomp3 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact kdot_specializes s _ _
    | exact (h a.1 _ hs1 ha1).1
    | exact (h a.2.1 _ hs2 ha2).1
    | exact (h a.2.2 _ hs3 ha3).1

private theorem quart_specializes_infix
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.IsInfix A → U.length < A.length →
      SpecPair (ph U V) (ph₀ U V)) :
    Specializes (quartPart ph A B) (quartPart ph₀ A B) := by
  unfold quartPart
  apply specializes_sum (decomp4 A)
  intro a ha
  obtain ⟨ha1, ha2, ha3, ha4⟩ := decomp4_len ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := infix_block_four ha
  apply specializes_sum (decomp4 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact (h a.1 _ hs1 ha1).1
    | exact (h a.2.1 _ hs2 ha2).1
    | exact (h a.2.2.1 _ hs3 ha3).1
    | exact (h a.2.2.2 _ hs4 ha4).1

private theorem numerAux_specializes_infix (s : ℕ → ℕ → PowerSeries K)
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.IsInfix A → U.length < A.length →
      SpecPair (ph U V) (ph₀ U V)) :
    SpecPair (numerAux (laurentTable s) ph A B)
      (numerAux (endpointTable s) ph₀ A B) := by
  constructor
  · exact (quad_specializes_infix ph ph₀ A B h).1
  · exact specializes_add
      (specializes_add (quad_specializes_infix ph ph₀ A B h).2
        (cub_specializes_infix s ph ph₀ A B h))
      (quart_specializes_infix ph ph₀ A B h)

/-- The actual double current specializes when only its contiguous
first-word channels are nonzero at the endpoint. -/
theorem phi_specializes_interval (s : ℕ → ℕ → PowerSeries K) :
    ∀ A B, IntervalRegular (endpointTable s) A →
      SpecPair (phi (laurentTable s) A B) (phi (endpointTable s) A B) := by
  have main : ∀ n (A B : List ℕ), A.length = n →
      IntervalRegular (endpointTable s) A →
      SpecPair (phi (laurentTable s) A B) (phi (endpointTable s) A B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A B hAn hreg
      by_cases hlen : 2 ≤ A.length
      · by_cases hp : B.Perm A
        · have hn := numerAux_specializes_infix s (phi (laurentTable s))
              (phi (endpointTable s)) A B (fun U V hU hlt =>
                ih U.length (by omega) U V rfl
                  (interval_regular_infix _ hreg hU))
          have hmass := sA_specializes s A
          have hmass0 := hreg A ⟨[], [], by simp⟩ hlen
          rw [phi_val (laurentTable s) hlen hp,
            phi_val (endpointTable s) hlen hp]
          constructor
          · simpa only [numer, div_eq_mul_inv] using specializes_mul hn.1
              (specializes_inv hmass hmass0)
          · simpa only [numer, div_eq_mul_inv] using specializes_mul hn.2
              (specializes_inv hmass hmass0)
        · rw [phi_zero_of_not_perm (laurentTable s) hp,
            phi_zero_of_not_perm (endpointTable s) hp]
          exact ⟨specializes_zero, specializes_zero⟩
      · cases A with
        | nil =>
          simp [SpecPair, phi_nil, specializes_zero]
        | cons a A =>
          cases A with
          | nil =>
            cases B with
            | nil =>
              have hp : ¬ ([] : List ℕ).Perm [a] := by
                intro hp
                have := hp.length_eq
                simp at this
              rw [phi_zero_of_not_perm (laurentTable s) hp,
                phi_zero_of_not_perm (endpointTable s) hp]
              exact ⟨specializes_zero, specializes_zero⟩
            | cons b B =>
              cases B with
              | nil =>
                simp only [SpecPair, phi_single]
                constructor
                · by_cases hab : a = b
                  · simpa [hab] using (specializes_one (K := K))
                  · simpa [hab] using (specializes_zero (K := K))
                · exact specializes_zero
              | cons c B =>
                have hp : ¬ (b :: c :: B).Perm [a] := by
                  intro hp
                  have := hp.length_eq
                  simp at this
                rw [phi_zero_of_not_perm (laurentTable s) hp,
                  phi_zero_of_not_perm (endpointTable s) hp]
                exact ⟨specializes_zero, specializes_zero⟩
          | cons b t =>
            simp at hlen
  intro A B hreg
  exact main A.length A B rfl hreg

/-- The full root may vanish: every child of the actual amputated numerator
is a strictly shorter contiguous block. -/
theorem numer_specializes_proper_interval (s : ℕ → ℕ → PowerSeries K)
    (A B : List ℕ) (h : ProperIntervalRegular (endpointTable s) A) :
    SpecPair (numer (laurentTable s) A B)
      (numer (endpointTable s) A B) := by
  exact numerAux_specializes_infix s _ _ A B (fun U V hU hlt =>
    phi_specializes_interval s U V (fun T hT hT2 =>
      h T (hT.trans hU) hT2 (lt_of_le_of_lt hT.length_le hlt)))

/-- If the marked cut is absent from every proper contiguous channel, its
vanishing mass kills both regular coefficients of the actual numerator. -/
theorem scaled_numer_specializes_zero (s : ℕ → ℕ → PowerSeries K)
    (d : LaurentSeries K) (U : PowerSeries K) (I A B : List ℕ)
    (hcut : d = inclusion (PowerSeries.X * U))
    (hnocut : ∀ T : List ℕ, T.IsInfix A → 2 ≤ T.length →
      T.length < A.length → ¬ T.Perm I)
    (hother : ∀ T : List ℕ, T.IsInfix A → 2 ≤ T.length →
      T.length < A.length → ¬ T.Perm I →
      sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair d (numer (laurentTable s) A B)) (0, 0) := by
  have hn : SpecPair (numer (laurentTable s) A B)
      (numer (endpointTable s) A B) :=
    numer_specializes_proper_interval s A B
      (fun T hT hT2 hTp => hother T hT hT2 hTp (hnocut T hT hT2 hTp))
  have hd : Specializes d (0 : K) := by
    refine ⟨PowerSeries.X * U, hcut.symm, ?_⟩
    simp
  constructor
  · simpa only [scaledPair, zero_mul] using specializes_mul hd hn.1
  · simpa only [scaledPair, zero_mul] using specializes_mul hd hn.2

end
end YMEYM.BGIntervalLocality172
