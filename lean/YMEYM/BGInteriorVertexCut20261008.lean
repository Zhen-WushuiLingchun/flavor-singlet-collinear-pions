import YMEYM.BGInteriorExpansion20261008

/-! Direct actual BG vertex reduction at an interior channel. All split-cut
2/3/4-block terms vanish after multiplying the cut mass. No vertex-cut
factorization or residue equality is a hypothesis. -/
noncomputable section
namespace YMEYM.BGInteriorVertexCut20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

def actualCubTerm (s : ℕ → ℕ → K)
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

theorem cubPart_eq_sum_actualCubTerm (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    cubPart s ph A B = ((decomp3 A).map fun a =>
      ((decomp3 B).map fun b => actualCubTerm s ph a b).sum).sum := rfl

def hasCut2 (I : List ℕ) (a : List ℕ × List ℕ) : Prop :=
  I.Sublist a.1 ∨ I.Sublist a.2

def hasCut3 (I : List ℕ) (a : List ℕ × List ℕ × List ℕ) : Prop :=
  I.Sublist a.1 ∨ I.Sublist a.2.1 ∨ I.Sublist a.2.2

def hasCut4 (I : List ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) : Prop :=
  I.Sublist a.1 ∨ I.Sublist a.2.1 ∨ I.Sublist a.2.2.1 ∨ I.Sublist a.2.2.2

/-- The actual cubic source contributes only to the order-two component. -/
def actualVertex3 (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ) : K × K := (0,actualCubTerm s ph a b)

/-- The actual quartic source contributes only to the order-two component. -/
def actualVertex4 (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) : K × K :=
  (0,BGQuarticCut165.quartTerm ph a b)

def selectedSum {α M : Type*} [AddCommMonoid M]
    (P : α → Prop) (l : List α) (f : α → M) : M := by
  classical
  exact (l.map fun a => if P a then f a else 0).sum

theorem selectedSum_complement {α M : Type*} [AddCommMonoid M]
    (P : α → Prop) (l : List α) (f : α → M) :
    selectedSum P l f + selectedSum (fun a => ¬ P a) l f = (l.map f).sum := by
  classical
  unfold selectedSum
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  by_cases h : P a <;> simp [h]

theorem sum_zero_pairs {α : Type*} (l : List α) (f : α → K) :
    (l.map fun a => ((0 : K),f a)).sum = (0,(l.map f).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Prod.mk_add_mk,zero_add]

theorem quadPart_eq_sum_quadTerm (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quadPart ph A B = ((decomp2 A).map fun a =>
      ((decomp2 B).map fun b => quadTerm ph a b).sum).sum := rfl

theorem actualVertex3_sum (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (A B : List ℕ) :
    ((decomp3 A).map fun a => ((decomp3 B).map (actualVertex3 s ph a)).sum).sum =
      (0,cubPart s ph A B) := by
  change ((decomp3 A).map fun a => ((decomp3 B).map
    (fun b => ((0 : K),actualCubTerm s ph a b))).sum).sum = _
  simp only [sum_zero_pairs,cubPart_eq_sum_actualCubTerm]

theorem actualVertex4_sum (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    ((decomp4 A).map fun a => ((decomp4 B).map (actualVertex4 ph a)).sum).sum =
      (0,quartPart ph A B) := by
  change ((decomp4 A).map fun a => ((decomp4 B).map
    (fun b => ((0 : K),BGQuarticCut165.quartTerm ph a b))).sum).sum = _
  simp only [sum_zero_pairs,BGQuarticCut165.quartPart_eq_sum_term]

/-- Same literal quadratic, cubic and quartic source as numerAux. -/
theorem numerAux_vertex_sums (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    numerAux s ph A B =
      ((decomp2 A).map fun a => ((decomp2 B).map (quadTerm ph a)).sum).sum +
      ((decomp3 A).map fun a => ((decomp3 B).map (actualVertex3 s ph a)).sum).sum +
      ((decomp4 A).map fun a => ((decomp4 B).map (actualVertex4 ph a)).sum).sum := by
  rw [actualVertex3_sum,actualVertex4_sum,← quadPart_eq_sum_quadTerm]
  ext <;> simp only [numerAux,Prod.fst_add,Prod.snd_add,add_zero]

theorem quadTerm_regular_specializes (s : ℕ → ℕ → PowerSeries K)
    (a b : List ℕ × List ℕ)
    (h₁ : RegularOn (endpointTable s) a.1) (h₂ : RegularOn (endpointTable s) a.2) :
    SpecPair (quadTerm (phi (laurentTable s)) a b)
      (quadTerm (phi (endpointTable s)) a b) := by
  unfold quadTerm
  simpa only [sub_eq_add_neg] using
    specPair_add
      (specPair_truncatedProduct (phi_specializes_of_regular s _ _ h₁)
        (phi_specializes_of_regular s _ _ h₂))
      (specPair_neg (specPair_truncatedProduct (phi_specializes_of_regular s _ _ h₁)
        (phi_specializes_of_regular s _ _ h₂)))

theorem actualCubTerm_regular_specializes (s : ℕ → ℕ → PowerSeries K)
    (a b : List ℕ × List ℕ × List ℕ)
    (h₁ : RegularOn (endpointTable s) a.1)
    (h₂ : RegularOn (endpointTable s) a.2.1)
    (h₃ : RegularOn (endpointTable s) a.2.2) :
    Specializes (actualCubTerm (laurentTable s) (phi (laurentTable s)) a b)
      (actualCubTerm (endpointTable s) (phi (endpointTable s)) a b) := by
  unfold actualCubTerm
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact kdot_specializes s _ _
    | exact (phi_specializes_of_regular s a.1 _ h₁).1
    | exact (phi_specializes_of_regular s a.2.1 _ h₂).1
    | exact (phi_specializes_of_regular s a.2.2 _ h₃).1

theorem scaledPair_regular_zero (s : ℕ → ℕ → PowerSeries K)
    (I : List ℕ) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (v : LaurentSeries K × LaurentSeries K) (a : K × K) (hv : SpecPair v a) :
    SpecPair (scaledPair (sA (laurentTable s) I) v) (0,0) := by
  have hd := cut_channel_specializes_zero s I U hcut
  exact ⟨by simpa only [scaledPair,zero_mul] using specializes_mul hd hv.1,
    by simpa only [scaledPair,zero_mul] using specializes_mul hd hv.2⟩

/-- Every actual binary partition that splits I contributes zero on the cut. -/
theorem quad_split_cut_zero (s : ℕ → ℕ → PowerSeries K) (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hsplit : ¬ hasCut2 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (quadTerm (phi (laurentTable s)) a b)) (0,0) := by
  have hh : ¬ I.Sublist a.1 ∧ ¬ I.Sublist a.2 := by simpa only [hasCut2,not_or] using hsplit
  have hl := decomp2_len ha
  have hb := sublist_block_two ha
  have h₁ := regular_of_no_cut_context s X I Z a.1 hA hb.1 hl.1 hh.1 hother
  have h₂ := regular_of_no_cut_context s X I Z a.2 hA hb.2 hl.2 hh.2 hother
  exact scaledPair_regular_zero s I U hcut _ _ (quadTerm_regular_specializes s a b h₁ h₂)

theorem cubic_split_cut_zero (s : ℕ → ℕ → PowerSeries K) (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hsplit : ¬ hasCut3 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex3 (laurentTable s) (phi (laurentTable s)) a b)) (0,0) := by
  have hh : ¬ I.Sublist a.1 ∧ ¬ I.Sublist a.2.1 ∧ ¬ I.Sublist a.2.2 := by
    simpa only [hasCut3,not_or] using hsplit
  have hl := decomp3_len ha
  have hb := sublist_block_three ha
  have h₁ := regular_of_no_cut_context s X I Z a.1 hA hb.1 hl.1 hh.1 hother
  have h₂ := regular_of_no_cut_context s X I Z a.2.1 hA hb.2.1 hl.2.1 hh.2.1 hother
  have h₃ := regular_of_no_cut_context s X I Z a.2.2 hA hb.2.2 hl.2.2 hh.2.2 hother
  apply scaledPair_regular_zero s I U hcut _ (actualVertex3 (endpointTable s) (phi (endpointTable s)) a b)
  exact ⟨specializes_zero,actualCubTerm_regular_specializes s a b h₁ h₂ h₃⟩

theorem quartic_split_cut_zero (s : ℕ → ℕ → PowerSeries K) (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hsplit : ¬ hasCut4 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex4 (phi (laurentTable s)) a b)) (0,0) := by
  have hh : ¬ I.Sublist a.1 ∧ ¬ I.Sublist a.2.1 ∧ ¬ I.Sublist a.2.2.1 ∧
      ¬ I.Sublist a.2.2.2 := by simpa only [hasCut4,not_or] using hsplit
  have hl := decomp4_len ha
  have hb := sublist_block_four ha
  have h₁ := regular_of_no_cut_context s X I Z a.1 hA hb.1 hl.1 hh.1 hother
  have h₂ := regular_of_no_cut_context s X I Z a.2.1 hA hb.2.1 hl.2.1 hh.2.1 hother
  have h₃ := regular_of_no_cut_context s X I Z a.2.2.1 hA hb.2.2.1 hl.2.2.1 hh.2.2.1 hother
  have h₄ := regular_of_no_cut_context s X I Z a.2.2.2 hA hb.2.2.2 hl.2.2.2 hh.2.2.2 hother
  apply scaledPair_regular_zero s I U hcut _ (actualVertex4 (phi (endpointTable s)) a b)
  exact ⟨specializes_zero,BGQuarticCut165.quartTerm_regular_specializes s a b h₁ h₂ h₃ h₄⟩


/-- Retain exactly original 2/3/4-block terms whose first-word partition has
one full-cut child. The physical numerator itself is never redefined. -/
def markedNumer (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (I A B : List ℕ) : K × K :=
  selectedSum (hasCut2 I) (decomp2 A) (fun a => ((decomp2 B).map (quadTerm ph a)).sum) +
  selectedSum (hasCut3 I) (decomp3 A) (fun a => ((decomp3 B).map (actualVertex3 s ph a)).sum) +
  selectedSum (hasCut4 I) (decomp4 A) (fun a => ((decomp4 B).map (actualVertex4 ph a)).sum)

/-- The literal complementary source terms, including all signs and both
components. No residue value is supplied to this definition. -/
def splitNumer (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (I A B : List ℕ) : K × K :=
  selectedSum (fun a => ¬ hasCut2 I a) (decomp2 A)
    (fun a => ((decomp2 B).map (quadTerm ph a)).sum) +
  selectedSum (fun a => ¬ hasCut3 I a) (decomp3 A)
    (fun a => ((decomp3 B).map (actualVertex3 s ph a)).sum) +
  selectedSum (fun a => ¬ hasCut4 I a) (decomp4 A)
    (fun a => ((decomp4 B).map (actualVertex4 ph a)).sum)

theorem numerAux_marked_split (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (I A B : List ℕ) :
    numerAux s ph A B = markedNumer s ph I A B + splitNumer s ph I A B := by
  have h₂ := selectedSum_complement (hasCut2 I) (decomp2 A)
    (fun a => ((decomp2 B).map (quadTerm ph a)).sum)
  have h₃ := selectedSum_complement (hasCut3 I) (decomp3 A)
    (fun a => ((decomp3 B).map (actualVertex3 s ph a)).sum)
  have h₄ := selectedSum_complement (hasCut4 I) (decomp4 A)
    (fun a => ((decomp4 B).map (actualVertex4 ph a)).sum)
  rw [numerAux_vertex_sums,← h₂,← h₃,← h₄]
  unfold markedNumer splitNumer
  abel

theorem scaledPair_list_zero {α : Type*} (d : LaurentSeries K)
    (l : List α) (f : α → LaurentSeries K × LaurentSeries K)
    (h : ∀ a ∈ l, SpecPair (scaledPair d (f a)) (0,0)) :
    SpecPair (scaledPair d (l.map f).sum) (0,0) := by
  rw [scaledPair_sum,List.map_map]
  have hz : (l.map (fun _ => ((0 : K),(0 : K)))).sum = ((0 : K),(0 : K)) := by
    clear h
    induction l with
    | nil => exact Prod.zero_eq_mk
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Prod.mk_add_mk,add_zero]
  have hs := specPair_list_sum l (fun a => scaledPair d (f a)) (fun _ => ((0 : K),0)) h
  rw [hz] at hs
  simpa only [Function.comp_def] using hs

theorem selectedSum_cut_zero {α : Type*} (d : LaurentSeries K)
    (P : α → Prop) (l : List α) (f : α → LaurentSeries K × LaurentSeries K)
    (h : ∀ a ∈ l, ¬ P a → SpecPair (scaledPair d (f a)) (0,0)) :
    SpecPair (scaledPair d (selectedSum (fun a => ¬ P a) l f)) (0,0) := by
  classical
  unfold selectedSum
  apply scaledPair_list_zero
  intro a ha
  by_cases hp : P a
  · simp only [ite_eq_right (not_not_intro hp),scaledPair,Prod.zero_eq_mk,mul_zero]
    exact ⟨specializes_zero (K := K),specializes_zero (K := K)⟩
  · simpa only [ite_eq_left hp] using h a ha hp

/-- ALL unmarked actual vertices vanish on the interior cut; the second
word is arbitrary. This is an unconditional recursion reduction under the
original simple-cut and other-mass hypotheses, not a sewing assumption. -/
theorem splitNumer_cut_zero (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (splitNumer (laurentTable s) (phi (laurentTable s)) I (X ++ I ++ Z) B)) (0,0) := by
  let d := sA (laurentTable s) I
  have h₂ : SpecPair (scaledPair d
      (selectedSum (fun a => ¬ hasCut2 I a) (decomp2 (X ++ I ++ Z))
        (fun a => ((decomp2 B).map (quadTerm (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selectedSum_cut_zero
    intro a ha hn
    apply scaledPair_list_zero
    intro b hb
    exact quad_split_cut_zero s X I Z hA U hcut hother a b ha hn
  have h₃ : SpecPair (scaledPair d
      (selectedSum (fun a => ¬ hasCut3 I a) (decomp3 (X ++ I ++ Z))
        (fun a => ((decomp3 B).map (actualVertex3 (laurentTable s) (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selectedSum_cut_zero
    intro a ha hn
    apply scaledPair_list_zero
    intro b hb
    exact cubic_split_cut_zero s X I Z hA U hcut hother a b ha hn
  have h₄ : SpecPair (scaledPair d
      (selectedSum (fun a => ¬ hasCut4 I a) (decomp4 (X ++ I ++ Z))
        (fun a => ((decomp4 B).map (actualVertex4 (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selectedSum_cut_zero
    intro a ha hn
    apply scaledPair_list_zero
    intro b hb
    exact quartic_split_cut_zero s X I Z hA U hcut hother a b ha hn
  simpa only [splitNumer,scaledPair_add,Prod.mk_add_mk,add_zero] using
    specPair_add (specPair_add h₂ h₃) h₄

/-- The actual scaled numerator differs from its unique-marked-child
source by a term with ZERO specialization in BOTH components. -/
theorem numer_cut_marked_reduction (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (numer (laurentTable s) (X ++ I ++ Z) B -
        markedNumer (laurentTable s) (phi (laurentTable s)) I (X ++ I ++ Z) B)) (0,0) := by
  rw [numer,numerAux_marked_split,add_sub_cancel_left]
  exact splitNumer_cut_zero s X I Z B hA U hcut hother

end YMEYM.BGInteriorVertexCut20261008
