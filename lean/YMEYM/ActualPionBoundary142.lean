import YMEYM.DiskLeadingCollapse
import YMEYM.DiskLeadingEquation
import YMEYM.DiskCorrectionCollapse
import YMEYM.DiskCorrectionEquation
import YMEYM.BGRightCut140

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.BGLeftCut142

open DiskKernelRows
open DiskPeriodBG
open CayleySoftRegular BGRightCut140 ChiralSoftRegular

noncomputable section
variable {K : Type*} [Field K]

/-- Exact root-adjacent leading exchange on the nonzero-root locus.  This is
an identity of the actual 029 Berends--Giele numerator, with the first hard
letter fixed in both words.  The right side remains an amputated numerator
and therefore has no division by the indicated whole-word root. -/
theorem leading_adjacent_root_exchange (s : ℕ → ℕ → K)
    (b x : ℕ) (u v : List ℕ)
    (hu : u ≠ []) (hb : b ∉ u) (hx : x ∉ b :: u)
    (hroot : sA s (b :: u) ≠ 0) :
    sA s (b :: u) *
      (numer s ((b :: u) ++ [x]) (x :: b :: v)).1 =
      -(numer s (b :: u) (b :: v)).1 := by
  rw [DiskLeadingCollapse.numerator_collapse s b x u v hb hx,
    DiskLeadingEquation.phi_fst_recursion s (b :: u) (b :: v) (by
      cases u with
      | nil => exact (hu rfl).elim
      | cons c t => simp)]
  field_simp [hroot]

/-- The complete order-two numerator at the second root-adjacent cut. The
only term besides the lower amputated numerator is the explicit 051 cubic
boundary, which contains currents on strictly shorter hard blocks. -/
theorem correction_adjacent_root_exchange (s : ℕ → ℕ → K)
    (b x : ℕ) (u v : List ℕ)
    (hb : b ∉ u) (hx : x ∉ b :: u)
    (hroot : sA s (b :: u) ≠ 0) :
    sA s (b :: u) *
      (numer s ((b :: u) ++ [x]) (x :: b :: v)).2 =
      -(numer s (b :: u) (b :: v)).2 +
        sA s (b :: u) *
          DiskCorrectionCollapse.cubicBoundary s x (b :: u) (b :: v) := by
  rw [DiskCorrectionCollapse.numerator_correction_boundary s b x u v hb hx]
  have hm := DiskCorrectionEquation.mass_correction s (b :: u) (b :: v)
    (fun _ => hroot)
  linear_combination -hm

/-- The 051 cubic boundary has a finite endpoint whenever all its strictly
shorter hard blocks are regular.  The proof uses the actual leading BG
currents in that boundary, with no root-current substitution. -/
theorem cubic_boundary_specializes (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (H C : List ℕ)
    (hproper : ∀ T, T.Sublist H → 2 ≤ T.length → T.length < H.length →
      sA (endpointTable s) T ≠ 0) :
    Specializes
      (DiskCorrectionCollapse.cubicBoundary (laurentTable s) x H C)
      (DiskCorrectionCollapse.cubicBoundary (endpointTable s) x H C) := by
  unfold DiskCorrectionCollapse.cubicBoundary
  apply specializes_sum (decomp2 H)
  intro p hp
  obtain ⟨hp1, hp2⟩ := BGRightCut140.sublist_block_two hp
  obtain ⟨hne1, hne2, he⟩ := decomp2_spec H p hp
  have hlt1 : p.1.length < H.length := by
    have hpos := List.length_pos_iff.mpr hne2
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    omega
  have hlt2 : p.2.length < H.length := by
    have hpos := List.length_pos_iff.mpr hne1
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    omega
  have hr1 : RegularOn (endpointTable s) p.1 := by
    intro T hT hT2
    exact hproper T (hT.trans hp1) hT2
      (lt_of_le_of_lt hT.length_le hlt1)
  have hr2 : RegularOn (endpointTable s) p.2 := by
    intro T hT hT2
    exact hproper T (hT.trans hp2) hT2
      (lt_of_le_of_lt hT.length_le hlt2)
  apply specializes_sum (decomp2 C)
  intro q _
  apply specializes_mul
  · apply specializes_mul
    · exact BGRightCut140.kdot_specializes s p.2 [x]
    · exact (BGRightCut140.phi_specializes_of_regular s p.1 q.1 hr1).1
  · exact (BGRightCut140.phi_specializes_of_regular s p.2 q.2 hr2).1

/-- The second root-adjacent cut, at both BG orders, on the common-first
minimal-basis words.  The marked whole-word mass is never evaluated by the
totalized current at zero; it is multiplied before specialization. -/
theorem numer_second_cut_specializes (s : ℕ → ℕ → PowerSeries K)
    (b x : ℕ) (u v : List ℕ)
    (hI2 : 2 ≤ (b :: u).length) (hJ : (b :: v).Perm (b :: u))
    (hb : b ∉ u) (hx : x ∉ b :: u)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) (b :: u) = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x :: b :: u) → 2 ≤ T.length →
      T.length < (x :: b :: u).length → ¬ T.Perm (b :: u) →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) (b :: u) *
          (numer (laurentTable s) ((b :: u) ++ [x]) (x :: b :: v)).1,
       sA (laurentTable s) (b :: u) *
          (numer (laurentTable s) ((b :: u) ++ [x]) (x :: b :: v)).2)
      (-(numer (endpointTable s) (b :: u) (b :: v)).1,
       -(numer (endpointTable s) (b :: u) (b :: v)).2) := by
  have hc := BGRightCut140.cut_block_current_specializes s x (b :: u)
    (b :: v) hI2 hJ U hU hcut hother
  have hz := BGRightCut140.cut_channel_specializes_zero s (b :: u) U hcut
  have hproper : ∀ T, T.Sublist (b :: u) → 2 ≤ T.length →
      T.length < (b :: u).length → sA (endpointTable s) T ≠ 0 := by
    intro T hsub hlen hlt
    apply hother T (hsub.trans (List.sublist_cons_self x (b :: u))) hlen
      (by
        have hh : T.length < (b :: u).length := hlt
        exact lt_trans hh (by simp))
    intro hp
    have he := hp.length_eq
    omega
  have hbound := cubic_boundary_specializes s x (b :: u) (b :: v) hproper
  constructor
  · rw [DiskLeadingCollapse.numerator_collapse (laurentTable s) b x u v hb hx]
    simpa only [mul_neg] using specializes_neg hc.1
  · rw [DiskCorrectionCollapse.numerator_correction_boundary
      (laurentTable s) b x u v hb hx]
    have h := specializes_add (specializes_neg hc.2)
      (specializes_mul hz hbound)
    simpa only [mul_add, mul_neg, zero_mul, add_zero] using h

/-! The unrestricted second orientation: the marked hard block is the final
proper prefix of the left word, while its complement is the first letter of
the right word.  The right hard ordering is arbitrary. -/

private def rightQuadVertex {R : Type*} [Field R]
    (ph : List ℕ → List ℕ → R × R)
    (a₁ a₂ b₁ b₂ : List ℕ) : R × R :=
  ((ph a₁ b₁).1 * (ph a₂ b₂).1 - (ph a₁ b₂).1 * (ph a₂ b₁).1,
   ((ph a₁ b₁).1 * (ph a₂ b₂).2 + (ph a₁ b₁).2 * (ph a₂ b₂).1) -
     ((ph a₁ b₂).1 * (ph a₂ b₁).2 + (ph a₁ b₂).2 * (ph a₂ b₁).1))

private def rightQuadRemainder {R : Type*} [Field R]
    (ph : List ℕ → List ℕ → R × R) (I : List ℕ) (x : ℕ) (B : List ℕ) :
    R × R :=
  ((decomp2 I).map fun a =>
    ((decomp2 B).map fun b =>
      rightQuadVertex ph a.1 (a.2 ++ [x]) b.1 b.2).sum).sum

private theorem right_quad_split {R : Type*} [Field R]
    (ph : List ℕ → List ℕ → R × R) (I B : List ℕ) (x : ℕ)
    (hI : I ≠ []) :
    quadPart ph (I ++ [x]) B =
      rightQuadRemainder ph I x B +
        ((decomp2 B).map fun b =>
          rightQuadVertex ph I [x] b.1 b.2).sum := by
  simp [quadPart, rightQuadRemainder, rightQuadVertex,
    BGRightCut140.decomp2_append_singleton I x hI,
    List.map_map, Function.comp_def]

private theorem right_single_vertex (r : ℕ → ℕ → K)
    (I J : List ℕ) (x : ℕ) (hJ : J ≠ []) (hx : x ∉ J) :
    ((decomp2 (x :: J)).map fun b =>
      rightQuadVertex (phi r) I [x] b.1 b.2).sum =
        (-(phi r I J).1, -(phi r I J).2) := by
  cases J with
  | nil => exact (hJ rfl).elim
  | cons j js =>
    simp only [decomp2, List.map_cons, List.sum_cons, List.map_map]
    have hfirst : phi r [x] (j :: js) = (0, 0) := by
      apply phi_zero_of_not_perm
      intro hp
      exact hx (hp.mem_iff.mpr (by simp))
    have hzero : ((decomp2 (j :: js)).map fun p =>
        rightQuadVertex (phi r) I [x] (x :: p.1) p.2).sum = (0, 0) := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      have hp2sub : p.2.Sublist (j :: js) :=
        (BGRightCut140.sublist_block_two hp).2
      have hp2ne : p.2 ≠ [x] := by
        intro he
        exact hx (hp2sub.mem (by simp [he]))
      have h2 : phi r [x] p.2 = (0, 0) := by
        apply phi_zero_of_not_perm
        intro h
        exact hp2ne (List.perm_singleton.mp h)
      have h1 : phi r [x] (x :: p.1) = (0, 0) := by
        apply phi_zero_of_not_perm
        intro h
        have hne := (decomp2_spec (j :: js) p hp).1
        have he := h.length_eq
        simp only [List.length_cons, List.length_singleton, Nat.succ_inj] at he
        exact hne (List.length_eq_zero_iff.mp he)
      simp [rightQuadVertex, h1, h2]
    simp only [Function.comp_def] at *
    rw [hzero]
    simp [rightQuadVertex, hfirst, phi_single]

private theorem right_proper_regular (s₀ : ℕ → ℕ → K) (I U : List ℕ)
    (x : ℕ) (hsub : U.Sublist (I ++ [x]))
    (hlt : U.length < (I ++ [x]).length) (hnot : ¬ U.Perm I)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I → sA s₀ T ≠ 0) :
    RegularOn s₀ U := by
  intro T hT hT2
  have hsubT : T.Sublist (I ++ [x]) := hT.trans hsub
  have hltT : T.length < (I ++ [x]).length :=
    lt_of_le_of_lt hT.length_le hlt
  have hnotT : ¬ T.Perm I := by
    intro hp
    have hTlen := hp.length_eq
    have hUlen : T.length = U.length := by
      have hle := hT.length_le
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    exact hnot ((hT.eq_of_length hUlen) ▸ hp)
  exact hother T hsubT hT2 hltT hnotT

private theorem right_other_split_regular (s₀ : ℕ → ℕ → K)
    (I : List ℕ) (x : ℕ) (hx : x ∉ I)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I → sA s₀ T ≠ 0)
    (a : List ℕ × List ℕ) (ha : a ∈ decomp2 I) :
    RegularOn s₀ a.1 ∧ RegularOn s₀ (a.2 ++ [x]) := by
  have hs := decomp2_spec I a ha
  have hl := decomp2_len ha
  have hsub1 : a.1.Sublist (I ++ [x]) :=
    (BGRightCut140.sublist_block_two ha).1.trans
      (List.sublist_append_left I [x])
  have hsub2 : (a.2 ++ [x]).Sublist (I ++ [x]) := by
    rw [← hs.2.2, List.append_assoc]
    exact List.sublist_append_right _ _
  have hlt1 : a.1.length < (I ++ [x]).length := by
    have := hl.1
    simp only [List.length_append, List.length_singleton]
    omega
  have hlt2 : (a.2 ++ [x]).length < (I ++ [x]).length := by
    have := hl.2
    simp only [List.length_append, List.length_singleton]
    omega
  have hnot1 : ¬ a.1.Perm I := by
    intro hp
    have := hp.length_eq
    omega
  have hnot2 : ¬ (a.2 ++ [x]).Perm I := by
    intro hp
    exact hx (hp.mem_iff.mp (by simp))
  exact ⟨right_proper_regular s₀ I a.1 x hsub1 hlt1 hnot1 hother,
    right_proper_regular s₀ I (a.2 ++ [x]) x hsub2 hlt2 hnot2 hother⟩

private theorem right_quad_vertex_specializes
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K)
    (a₁ a₂ b₁ b₂ : List ℕ)
    (h11 : SpecPair (ph a₁ b₁) (ph₀ a₁ b₁))
    (h12 : SpecPair (ph a₁ b₂) (ph₀ a₁ b₂))
    (h21 : SpecPair (ph a₂ b₁) (ph₀ a₂ b₁))
    (h22 : SpecPair (ph a₂ b₂) (ph₀ a₂ b₂)) :
    SpecPair (rightQuadVertex ph a₁ a₂ b₁ b₂)
      (rightQuadVertex ph₀ a₁ a₂ b₁ b₂) := by
  constructor
  · exact specializes_sub (specializes_mul h11.1 h22.1)
      (specializes_mul h12.1 h21.1)
  · exact specializes_sub
      (specializes_add (specializes_mul h11.1 h22.2)
        (specializes_mul h11.2 h22.1))
      (specializes_add (specializes_mul h12.1 h21.2)
        (specializes_mul h12.2 h21.1))

private theorem right_fst_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem right_snd_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem right_quad_remainder_specializes
    (s : ℕ → ℕ → PowerSeries K) (I : List ℕ) (x : ℕ) (B : List ℕ)
    (hx : x ∉ I)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (rightQuadRemainder (phi (laurentTable s)) I x B)
      (rightQuadRemainder (phi (endpointTable s)) I x B) := by
  constructor
  · simp only [rightQuadRemainder, right_fst_sum, List.map_map,
      Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hr1, hr2⟩ := right_other_split_regular
      (endpointTable s) I x hx hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    exact (right_quad_vertex_specializes
      (phi (laurentTable s)) (phi (endpointTable s))
      a.1 (a.2 ++ [x]) b.1 b.2
      (phi_specializes_of_regular s _ _ hr1)
      (phi_specializes_of_regular s _ _ hr1)
      (phi_specializes_of_regular s _ _ hr2)
      (phi_specializes_of_regular s _ _ hr2)).1
  · simp only [rightQuadRemainder, right_snd_sum, List.map_map,
      Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hr1, hr2⟩ := right_other_split_regular
      (endpointTable s) I x hx hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    exact (right_quad_vertex_specializes
      (phi (laurentTable s)) (phi (endpointTable s))
      a.1 (a.2 ++ [x]) b.1 b.2
      (phi_specializes_of_regular s _ _ hr1)
      (phi_specializes_of_regular s _ _ hr1)
      (phi_specializes_of_regular s _ _ hr2)
      (phi_specializes_of_regular s _ _ hr2)).2

private theorem right_short_regular (s₀ : ℕ → ℕ → K)
    (I V : List ℕ) (x : ℕ)
    (hsub : V.Sublist (I ++ [x])) (hlen : V.length < I.length)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I → sA s₀ T ≠ 0) :
    RegularOn s₀ V := by
  have hnot : ¬ V.Perm I := by
    intro hp
    have := hp.length_eq
    omega
  apply right_proper_regular s₀ I V x hsub
    (by simp only [List.length_append, List.length_singleton]; omega)
    hnot hother

private theorem right_decomp3_short (I : List ℕ) (x : ℕ)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (I ++ [x])) :
    a.1.length < I.length ∧ a.2.1.length < I.length ∧
      a.2.2.length < I.length := by
  obtain ⟨h1, h2, h3, he⟩ := decomp3_spec ha
  have hn1 : 0 < a.1.length := List.length_pos_iff.mpr h1
  have hn2 : 0 < a.2.1.length := List.length_pos_iff.mpr h2
  have hn3 : 0 < a.2.2.length := List.length_pos_iff.mpr h3
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_singleton] at hl
  omega

private theorem right_decomp4_short (I : List ℕ) (x : ℕ)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (I ++ [x])) :
    a.1.length < I.length ∧ a.2.1.length < I.length ∧
      a.2.2.1.length < I.length ∧ a.2.2.2.length < I.length := by
  obtain ⟨h1, h2, h3, h4, he⟩ := decomp4_spec ha
  have hn1 : 0 < a.1.length := List.length_pos_iff.mpr h1
  have hn2 : 0 < a.2.1.length := List.length_pos_iff.mpr h2
  have hn3 : 0 < a.2.2.1.length := List.length_pos_iff.mpr h3
  have hn4 : 0 < a.2.2.2.length := List.length_pos_iff.mpr h4
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_singleton] at hl
  omega

private theorem right_cubic_regular (s : ℕ → ℕ → PowerSeries K)
    (I B : List ℕ) (x : ℕ)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (cubPart (laurentTable s) (phi (laurentTable s)) (I ++ [x]) B)
      (cubPart (endpointTable s) (phi (endpointTable s)) (I ++ [x]) B) := by
  unfold cubPart
  apply specializes_sum (decomp3 (I ++ [x]))
  intro a ha
  obtain ⟨hl1, hl2, hl3⟩ := right_decomp3_short I x a ha
  obtain ⟨hs1, hs2, hs3⟩ := BGRightCut140.sublist_block_three ha
  have hr1 := right_short_regular (endpointTable s) I a.1 x hs1 hl1 hother
  have hr2 := right_short_regular (endpointTable s) I a.2.1 x hs2 hl2 hother
  have hr3 := right_short_regular (endpointTable s) I a.2.2 x hs3 hl3 hother
  apply specializes_sum (decomp3 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact BGRightCut140.kdot_specializes s _ _
    | exact (phi_specializes_of_regular s a.1 _ hr1).1
    | exact (phi_specializes_of_regular s a.2.1 _ hr2).1
    | exact (phi_specializes_of_regular s a.2.2 _ hr3).1

private theorem right_quartic_regular (s : ℕ → ℕ → PowerSeries K)
    (I B : List ℕ) (x : ℕ)
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    Specializes
      (quartPart (phi (laurentTable s)) (I ++ [x]) B)
      (quartPart (phi (endpointTable s)) (I ++ [x]) B) := by
  unfold quartPart
  apply specializes_sum (decomp4 (I ++ [x]))
  intro a ha
  obtain ⟨hl1, hl2, hl3, hl4⟩ := right_decomp4_short I x a ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := BGRightCut140.sublist_block_four ha
  have hr1 := right_short_regular (endpointTable s) I a.1 x hs1 hl1 hother
  have hr2 := right_short_regular (endpointTable s) I a.2.1 x hs2 hl2 hother
  have hr3 := right_short_regular (endpointTable s) I a.2.2.1 x hs3 hl3 hother
  have hr4 := right_short_regular (endpointTable s) I a.2.2.2 x hs4 hl4 hother
  apply specializes_sum (decomp4 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact (phi_specializes_of_regular s a.1 _ hr1).1
    | exact (phi_specializes_of_regular s a.2.1 _ hr2).1
    | exact (phi_specializes_of_regular s a.2.2.1 _ hr3).1
    | exact (phi_specializes_of_regular s a.2.2.2 _ hr4).1

/-- Actual second root-adjacent residue for an arbitrary ordering of the
remaining hard labels on the right.  Both orders of the disk BG numerator
have the same negative sign.  The marked whole-word channel is multiplied
before specialization, so no current is evaluated at a zero denominator. -/
theorem numer_second_cut_all_orders (s : ℕ → ℕ → PowerSeries K)
    (I J : List ℕ) (x : ℕ) (hI2 : 2 ≤ I.length)
    (hJ : J.Perm I) (hx : x ∉ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (I ++ [x]) → 2 ≤ T.length →
      T.length < (I ++ [x]).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) I * (numer (laurentTable s) (I ++ [x]) (x :: J)).1,
       sA (laurentTable s) I * (numer (laurentTable s) (I ++ [x]) (x :: J)).2)
      (-(numer (endpointTable s) I J).1,
       -(numer (endpointTable s) I J).2) := by
  have hIne : I ≠ [] := by
    intro h
    simp [h] at hI2
  have hJne : J ≠ [] := by
    intro h
    have := hJ.length_eq
    simp [h] at this
    omega
  have hxJ : x ∉ J := by
    intro hxj
    exact hx (hJ.mem_iff.mp hxj)
  have hnum : SpecPair (numer (laurentTable s) I J)
      (numer (endpointTable s) I J) := by
    exact BGRightCut140.numerAux_specializes s _ _ I J
      (fun V W hV hlt =>
        phi_specializes_of_regular s V W
          (right_short_regular (endpointTable s) I V x
            (hV.trans (List.sublist_append_left I [x])) hlt hother))
  have hmass : sA (laurentTable s) I ≠ 0 :=
    BGRightCut140.cut_channel_ne_zero s I U hU hcut
  have hphi := phi_val (laurentTable s) hI2 hJ
  have hcur : SpecPair
      (sA (laurentTable s) I * (phi (laurentTable s) I J).1,
       sA (laurentTable s) I * (phi (laurentTable s) I J).2)
      (numer (endpointTable s) I J) := by
    constructor
    · rw [hphi]
      simpa only [mul_div_cancel₀ _ hmass] using hnum.1
    · rw [hphi]
      simpa only [mul_div_cancel₀ _ hmass] using hnum.2
  have hquad : quadPart (phi (laurentTable s)) (I ++ [x]) (x :: J) =
      rightQuadRemainder (phi (laurentTable s)) I x (x :: J) +
        (-(phi (laurentTable s) I J).1,
         -(phi (laurentTable s) I J).2) := by
    rw [right_quad_split _ I (x :: J) x hIne]
    rw [right_single_vertex _ I J x hJne hxJ]
  have hrem := right_quad_remainder_specializes s I x (x :: J) hx hother
  have hzero := BGRightCut140.cut_channel_specializes_zero s I U hcut
  have hcub := right_cubic_regular s I (x :: J) x hother
  have hquart := right_quartic_regular s I (x :: J) x hother
  constructor
  · change Specializes
        (sA (laurentTable s) I *
          (quadPart (phi (laurentTable s)) (I ++ [x]) (x :: J)).1)
        (-(numer (endpointTable s) I J).1)
    rw [hquad]
    simp only [Prod.fst_add]
    have h := specializes_add (specializes_mul hzero hrem.1)
      (specializes_neg hcur.1)
    convert h using 1 <;> ring
  · change Specializes
        (sA (laurentTable s) I *
          ((quadPart (phi (laurentTable s)) (I ++ [x]) (x :: J)).2 +
            cubPart (laurentTable s) (phi (laurentTable s)) (I ++ [x]) (x :: J) +
            quartPart (phi (laurentTable s)) (I ++ [x]) (x :: J)))
        (-(numer (endpointTable s) I J).2)
    rw [hquad]
    simp only [Prod.snd_add]
    have h := specializes_add
      (specializes_add
        (specializes_add (specializes_mul hzero hrem.2)
          (specializes_neg hcur.2))
        (specializes_mul hzero hcub))
      (specializes_mul hzero hquart)
    convert h using 1 <;> ring

end
end YMEYM.BGLeftCut142
