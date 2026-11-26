import YMEYM.BGNonconsecutiveVertices20261008
import YMEYM.BGInteriorFactorization20261008

/-! Actual nonconsecutive second-word cut vanishing and a complete two-branch
cut interface. The original finite source and its position multiplicities stay
unchanged. Strict smaller numerator inputs are closed by exterior induction. -/
noncomputable section
namespace YMEYM.BGNonconsecutiveCut20261008
set_option autoImplicit false
set_option maxHeartbeats 8000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorVertexCut20261008 BGInteriorFactorization20261008
  BGSecondWordNonconsecutive20261008 BGSecondWordOffSupport20261008
  BGNonconsecutiveChildren20261008 BGNonconsecutiveVertices20261008
  CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Sum the actual selected positions, preserving their original multiplicity. -/
theorem selected_marked_sum_cut_zero {α : Type*} (d : LaurentSeries K)
    (P : α → Prop) (l : List α) (f : α → LaurentSeries K × LaurentSeries K)
    (h : ∀ a ∈ l, P a → SpecPair (scaledPair d (f a)) (0,0)) :
    SpecPair (scaledPair d (selectedSum P l f)) (0,0) := by
  classical
  unfold selectedSum
  apply scaledPair_list_zero
  intro a ha
  by_cases hp : P a
  · simpa only [ite_eq_left hp] using h a ha hp
  · simp only [ite_eq_right hp,scaledPair,Prod.zero_eq_mk,mul_zero]
    exact ⟨specializes_zero (K := K),specializes_zero (K := K)⟩

/-- Every original marked source position vanishes on a nonconsecutive cut;
the encompassing-child inputs are explicitly strictly smaller. -/
theorem markedNumer_nonconsecutive_zero_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hsecond : ¬ HasSecondCut I B)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (markedNumer (laurentTable s) (phi (laurentTable s)) I (X ++ I ++ Z) B)) (0,0) := by
  let d := sA (laurentTable s) I
  have h₂ : SpecPair (scaledPair d
      (selectedSum (hasCut2 I) (decomp2 (X ++ I ++ Z))
        (fun a => ((decomp2 B).map (quadTerm (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selected_marked_sum_cut_zero
    intro a ha hm
    apply scaledPair_list_zero
    intro b hb
    exact actualVertex2_nonconsecutive_cut_from_strict_data s X I Z B hA hI2
      hsecond hother ih a b ha hb hm
  have h₃ : SpecPair (scaledPair d
      (selectedSum (hasCut3 I) (decomp3 (X ++ I ++ Z))
        (fun a => ((decomp3 B).map (actualVertex3 (laurentTable s) (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selected_marked_sum_cut_zero
    intro a ha hm
    apply scaledPair_list_zero
    intro b hb
    exact actualVertex3_nonconsecutive_cut_from_strict_data s X I Z B hA hI2
      hsecond hother ih a b ha hb hm
  have h₄ : SpecPair (scaledPair d
      (selectedSum (hasCut4 I) (decomp4 (X ++ I ++ Z))
        (fun a => ((decomp4 B).map (actualVertex4 (phi (laurentTable s)) a)).sum))) (0,0) := by
    apply selected_marked_sum_cut_zero
    intro a ha hm
    apply scaledPair_list_zero
    intro b hb
    exact actualVertex4_nonconsecutive_cut_from_strict_data s X I Z B hA hI2
      hsecond hother ih a b ha hb hm
  simpa only [markedNumer,scaledPair_add,Prod.mk_add_mk,add_zero] using
    specPair_add (specPair_add h₂ h₃) h₄

/-- The actual numerator recursion step, including both-component literal
off-permutation support. No parent cut equality is supplied as input. -/
theorem numer_nonconsecutive_cut_step
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (P : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z)
    (hsecond : ¬ HasSecondCut I B) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (numer (laurentTable s) (X ++ I ++ Z) B)) (0,0) := by
  by_cases hp : B.Perm (X ++ I ++ Z)
  · have hm := markedNumer_nonconsecutive_zero_from_strict_data s X I Z B hA hI2
      hsecond hother ih
    have hs := splitNumer_cut_zero s X I Z B hA P hcut hother
    rw [numer,numerAux_marked_split,scaledPair_add]
    simpa only [Prod.mk_add_mk,add_zero] using specPair_add hm hs
  · rw [numer_zero_of_not_perm (laurentTable s) (X ++ I ++ Z) B hp]
    constructor <;> simpa only [scaledPair,mul_zero] using (specializes_zero (K := K))

/-- The COMPLETE actual nonconsecutive two-component cut. Strict exterior
induction is closed. The second word is arbitrary; no Nodup/Perm/fresh-node
input is needed. The zero branch even needs no cut-unit assumption. -/
theorem numer_pair_nonconsecutive_cut
    (s : ℕ → ℕ → PowerSeries K) (I : List ℕ) (hI2 : 2 ≤ I.length)
    (P : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P)) :
    ∀ X Z, (X ++ I ++ Z).Nodup →
      (∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
        T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ B, ¬ HasSecondCut I B → SpecPair
        (scaledPair (sA (laurentTable s) I)
          (numer (laurentTable s) (X ++ I ++ Z) B)) (0,0) := by
  have main : ∀ n (X Z : List ℕ), X.length + Z.length = n →
      (X ++ I ++ Z).Nodup →
      (∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
        T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
          sA (endpointTable s) T ≠ 0) →
      ∀ B, ¬ HasSecondCut I B → SpecPair
        (scaledPair (sA (laurentTable s) I)
          (numer (laurentTable s) (X ++ I ++ Z) B)) (0,0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ind =>
      intro X Z hlen hA hother B hsecond
      have ih : StrictNonconsecutiveCutData s X I Z := by
        intro R S hR hS hlt _ C hno
        have hsub : (R ++ I ++ S).Sublist (X ++ I ++ Z) :=
          (hR.append (List.Sublist.refl I)).append hS
        have hAr : (R ++ I ++ S).Nodup := hA.sublist hsub
        have hotherr : ∀ T, T.Sublist (R ++ I ++ S) → 2 ≤ T.length →
            T.length < (R ++ I ++ S).length → ¬ T.Perm I →
              sA (endpointTable s) T ≠ 0 := by
          intro T hT hT2 hproper hnot
          exact hother T (hT.trans hsub) hT2
            (lt_of_lt_of_le hproper hsub.length_le) hnot
        exact ind (R.length + S.length) (by omega) R S rfl hAr hotherr C hno
      exact numer_nonconsecutive_cut_step s X I Z B hA hI2 P hcut hother ih hsecond
  intro X Z hA hother B hsecond
  exact main (X.length + Z.length) X Z rfl hA hother B hsecond

/-- A single cut interface for every second word. A contiguous marked block
gives the exact original lower numerator product; its absence gives zero.
Any two block witnesses give the same value by proved specialization uniqueness.
All branch identities are CONCLUSIONS, not interface hypotheses. -/
theorem numer_pair_cut_complete
    (s : ℕ → ℕ → PowerSeries K) (I : List ℕ) (q : ℕ)
    (hI2 : 2 ≤ I.length) (P : PowerSeries K)
    (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (X Z : List ℕ) (hA : (X ++ I ++ Z).Nodup) (hq : q ∉ X ++ I ++ Z)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) (B : List ℕ) :
    ∃ a : K × K,
      SpecPair (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (X ++ I ++ Z) B)) a ∧
      (¬ HasSecondCut I B → a = (0,0)) ∧
      (∀ U J V, B = U ++ J ++ V → J.Perm I →
        a = truncatedProduct (numer (endpointTable s) I J)
          (numer (collapsedTable (endpointTable s) I q)
            (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
  by_cases hsecond : HasSecondCut I B
  · obtain ⟨U,J,V,he,hJ⟩ := hsecond
    have hs : SpecPair (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (X ++ I ++ Z) B))
        (truncatedProduct (numer (endpointTable s) I J)
          (numer (collapsedTable (endpointTable s) I q)
            (X ++ [q] ++ Z) (U ++ [q] ++ V))) := by
      rw [he]
      exact numer_pair_interior_cut s I J q hI2 hJ P hP hcut X Z hA hq hother U V
    refine ⟨_,hs,?_,?_⟩
    · intro hn
      exact (hn ⟨U,J,V,he,hJ⟩).elim
    · intro U' J' V' he' hJ'
      have ht := numer_pair_interior_cut s I J' q hI2 hJ' P hP hcut X Z hA hq hother U' V'
      rw [← he'] at ht
      exact Prod.ext (specializes_unique hs.1 ht.1) (specializes_unique hs.2 ht.2)
  · refine ⟨(0,0),numer_pair_nonconsecutive_cut s I hI2 P hcut X Z hA hother B hsecond,
      fun _ => rfl,?_⟩
    intro U J V he hJ
    exact (hsecond ⟨U,J,V,he,hJ⟩).elim

end YMEYM.BGNonconsecutiveCut20261008
