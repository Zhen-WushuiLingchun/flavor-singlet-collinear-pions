import YMEYM.BGInteriorVertexRow20261008

/-! Expansion of genuine proper children. The only recursive input below is
an explicitly STRICT-smaller surrounding context, never the parent cut. -/
noncomputable section
namespace YMEYM.BGInteriorChildCut20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorExpansion20261008 BGInteriorVertexCut20261008
  BGInteriorInsertion20261008 BGInteriorCurrentTransfer20261008
  CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

theorem contracted_context_nodup (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (hq : q ∉ X ++ I ++ Z) :
    (X ++ [q] ++ Z).Nodup := by
  have hs : (X ++ Z).Sublist (X ++ I ++ Z) := by
    simpa only [List.append_assoc] using
      (List.Sublist.refl X).append (List.sublist_append_right I Z)
  have hq' : q ∉ X ++ Z := fun h => hq (hs.mem h)
  apply (perm_middle_front X [q] Z).nodup_iff.mpr
  exact List.nodup_cons.mpr ⟨hq',hn.sublist hs⟩

theorem marked_sublist_inflate (I : List ℕ) (q : ℕ) (L : List ℕ)
    (hq : q ∈ L) : I.Sublist (inflateCut I q L) := by
  obtain ⟨R,S,he,_⟩ := List.eq_append_cons_of_mem hq
  rw [he,inflateCut_append]
  have heq : inflateCut I q (q :: S) = I ++ inflateCut I q S := by
    simp only [inflateCut,List.flatMap_cons,ite_true]
  rw [heq]
  exact (List.sublist_append_left I _).trans (List.sublist_append_right _ _)

theorem contracted_child_disjoint (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (L : List ℕ)
    (hL : L.Sublist (X ++ [q] ++ Z)) (hq : q ∉ L) : L.Disjoint I := by
  apply List.disjoint_left.mpr
  intro a ha hi
  rcases contracted_letter X I Z q a hn (hL.mem ha) with he | hne
  · exact hq (he ▸ ha)
  · exact hne hi

theorem phi_off_node (s : ℕ → ℕ → K) (L R : List ℕ) (q : ℕ)
    (h : (q ∈ L ∧ q ∉ R) ∨ (q ∉ L ∧ q ∈ R)) : phi s L R = (0,0) := by
  apply phi_zero_of_not_perm
  intro hp
  rcases h with h | h
  · exact h.2 (hp.mem_iff.mpr h.1)
  · exact h.1 (hp.mem_iff.mp h.2)

theorem phi_inflated_off_node (s : ℕ → ℕ → K) (I J L R : List ℕ) (q : ℕ)
    (hI : I ≠ []) (hJ : J.Perm I)
    (hL : ∀ a ∈ L, a = q ∨ a ∉ I) (hR : ∀ a ∈ R, a = q ∨ a ∉ J)
    (h : (q ∈ L ∧ q ∉ R) ∨ (q ∉ L ∧ q ∈ R)) :
    phi s (inflateCut I q L) (inflateCut J q R) = (0,0) := by
  apply phi_zero_of_not_perm
  intro hp
  let i := I.head hI
  have hi : i ∈ I := List.head_mem hI
  have hj : i ∈ J := hJ.mem_iff.mpr hi
  rcases h with h | h
  · have hiL : i ∈ inflateCut I q L := (marked_sublist_inflate I q L h.1).mem hi
    have hiR : i ∈ inflateCut J q R := hp.mem_iff.mpr hiL
    rw [inflateCut_external J q R h.2] at hiR
    rcases hR i hiR with he | hne
    · exact h.2 (he ▸ hiR)
    · exact hne hj
  · have hiR : i ∈ inflateCut J q R := (marked_sublist_inflate J q R h.2).mem hj
    have hiL : i ∈ inflateCut I q L := hp.mem_iff.mp hiR
    rw [inflateCut_external I q L h.1] at hiL
    rcases hL i hiL with he | hne
    · exact h.1 (he ▸ hiL)
    · exact hne hi

/-- Every unmarked actual child is regular and agrees with its literal
collapsed child, for all right children including the cross-node zero case. -/
theorem external_inflated_current (s : ℕ → ℕ → PowerSeries K)
    (X I Z U J V L R : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI : I ≠ []) (hJ : J.Perm I)
    (hL : L.Sublist (X ++ [q] ++ Z)) (hR : R.Sublist (U ++ [q] ++ V))
    (hproper : (inflateCut I q L).length < (X ++ I ++ Z).length)
    (hq : q ∉ L)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (phi (laurentTable s) (inflateCut I q L) (inflateCut J q R))
      (phi (collapsedTable (endpointTable s) I q) L R) := by
  have hlletters : ∀ a ∈ L, a = q ∨ a ∉ I := fun a ha =>
    contracted_letter X I Z q a hA (hL.mem ha)
  have hrletters : ∀ a ∈ R, a = q ∨ a ∉ J := fun a ha =>
    contracted_letter U J V q a hB (hR.mem ha)
  by_cases hqR : q ∈ R
  · rw [phi_inflated_off_node (laurentTable s) I J L R q hI hJ hlletters hrletters
      (Or.inr ⟨hq,hqR⟩),phi_off_node _ L R q (Or.inr ⟨hq,hqR⟩)]
    exact ⟨specializes_zero,specializes_zero⟩
  · rw [inflateCut_external I q L hq,inflateCut_external J q R hqR]
    have hL' : L.Sublist (X ++ I ++ Z) := by
      obtain ⟨P,S,rfl,hP,hS⟩ := List.sublist_append_iff.mp hL
      obtain ⟨T,W,rfl,hT,hW⟩ := List.sublist_append_iff.mp hP
      have hWnil : W = [] := by
        cases W with
        | nil => rfl
        | cons w W =>
          have hw : w ∈ [q] := hW.mem (by simp)
          have he : w = q := List.mem_singleton.mp hw
          exact False.elim (hq (by simp [he]))
      subst W
      simpa only [List.append_nil,List.append_assoc] using
        (hT.append (List.sublist_append_right I _ |>.trans
          ((List.Sublist.refl I).append hS)))
    have hd : L.Disjoint I := contracted_child_disjoint X I Z q hA L hL hq
    have hno : ¬ I.Sublist L := by
      intro hi
      let a := I.head hI
      exact List.disjoint_left.mp hd (hi.mem (List.head_mem hI)) (List.head_mem hI)
    have hreg : RegularOn (endpointTable s) L :=
      regular_of_no_cut_context s X I Z L hA hL' (by simpa only [inflateCut_external I q L hq] using hproper) hno hother
    rw [← phi_external_collapsed_eq (endpointTable s) L I L R q hq (List.Sublist.refl L)]
    exact phi_specializes_of_regular s L R hreg


/-- Precisely the STRICT-child induction inputs for one surrounding context.
This is supplied by strong induction in the final theorem, not postulated as
an on-shell BG residue or parent numerator identity. -/
def StrictNumerCutData (s : ℕ → ℕ → PowerSeries K)
    (X I Z J : List ℕ) (q : ℕ) : Prop :=
  ∀ R₁ R₂, R₁.Sublist X → R₂.Sublist Z →
    R₁.length + R₂.length < X.length + Z.length → R₁ ++ R₂ ≠ [] →
    ∀ S₁ S₂, SpecPair
      (scaledPair (sA (laurentTable s) I)
      (numer (laurentTable s) (R₁ ++ I ++ R₂) (S₁ ++ J ++ S₂)))
      (truncatedProduct (numer (endpointTable s) I J)
      (numer (collapsedTable (endpointTable s) I q)
        (R₁ ++ [q] ++ R₂) (S₁ ++ [q] ++ S₂)))

/-- A marked original child is handled by the genuine zero-exterior base or
by a numerator statement with strictly smaller total exterior length. -/
theorem marked_inflated_current (s : ℕ → ℕ → PowerSeries K)
    (X I Z U J V L R : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I) (hqA : q ∉ X ++ I ++ Z)
    (hqB : q ∉ U ++ J ++ V)
    (hL : L.Sublist (X ++ [q] ++ Z)) (hR : R.Sublist (U ++ [q] ++ V))
    (hproper : (inflateCut I q L).length < (X ++ I ++ Z).length)
    (hq : q ∈ L)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (phi (laurentTable s) (inflateCut I q L) (inflateCut J q R)))
      (truncatedProduct (numer (endpointTable s) I J)
        (phi (collapsedTable (endpointTable s) I q) L R)) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hlletters : ∀ a ∈ L, a = q ∨ a ∉ I := fun a ha =>
    contracted_letter X I Z q a hA (hL.mem ha)
  have hrletters : ∀ a ∈ R, a = q ∨ a ∉ J := fun a ha =>
    contracted_letter U J V q a hB (hR.mem ha)
  by_cases hqR : q ∈ R
  · have hconA := contracted_context_nodup X I Z q hA hqA
    have hconB := contracted_context_nodup U J V q hB hqB
    obtain ⟨R₁,R₂,h₁,h₂,heL⟩ := cut_sublist_context_shape X [q] Z L hconA hL
      (List.singleton_sublist.mpr hq)
    obtain ⟨S₁,S₂,hs₁,hs₂,heR⟩ := cut_sublist_context_shape U [q] V R hconB hR
      (List.singleton_sublist.mpr hqR)
    have hq₁ : q ∉ R₁ := fun h => hqA (by simp [h₁.mem h])
    have hq₂ : q ∉ R₂ := fun h => hqA (by simp [h₂.mem h])
    have hqS₁ : q ∉ S₁ := fun h => hqB (by simp [hs₁.mem h])
    have hqS₂ : q ∉ S₂ := fun h => hqB (by simp [hs₂.mem h])
    rw [heL,inflateCut_context R₁ I R₂ q hq₁ hq₂] at hproper
    rw [heL,heR,inflateCut_context R₁ I R₂ q hq₁ hq₂,
      inflateCut_context S₁ J S₂ q hqS₁ hqS₂]
    have hchild : (R₁ ++ I ++ R₂).Sublist (X ++ I ++ Z) :=
      (h₁.append (List.Sublist.refl I)).append h₂
    by_cases hext : R₁ ++ R₂ = []
    · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hext
      simpa only [List.nil_append,List.append_nil] using
        internal_current_context_base_all_outer s X I Z J S₁ S₂
          (collapsedTable (endpointTable s) I q) q hI2 hJ P hP hcut hother
    · have hlt : R₁.length + R₂.length < X.length + Z.length := by
        simp only [List.length_append] at hproper
        omega
      exact current_cut_of_numer_context_all_right s (X ++ I ++ Z) R₁ I R₂ S₁ J S₂
        q (numer (endpointTable s) I J) hI2 hchild hproper hext hqA P hcut hother hJ
        (ih R₁ R₂ h₁ h₂ hlt hext S₁ S₂)
  · rw [phi_inflated_off_node (laurentTable s) I J L R q hI hJ hlletters hrletters
      (Or.inl ⟨hq,hqR⟩),phi_off_node _ L R q (Or.inl ⟨hq,hqR⟩)]
    constructor <;> simpa only [scaledPair,truncatedProduct,mul_zero,add_zero] using
      (specializes_zero (K := K))


/-- Every child of a genuine positive partition with at least two blocks is
strictly shorter than its parent, independently of marked support. -/
theorem valid_child_proper (n : ℕ) (A B : List ℕ) (P : List (List ℕ))
    (hv : ValidParts n A P) (hn : 2 ≤ n) (hB : B ∈ P) : B.length < A.length := by
  cases P with
  | nil => simp at hB
  | cons C P =>
    cases P with
    | nil => have h := hv.1; simp only [List.length_cons,List.length_nil] at h; omega
    | cons D P =>
      have hC : 0 < C.length := List.length_pos_of_ne_nil (hv.2.1 C (by simp))
      have hD : 0 < D.length := List.length_pos_of_ne_nil (hv.2.1 D (by simp))
      have hlen := congrArg List.length hv.2.2
      simp only [List.flatten_cons,List.length_append] at hlen
      rcases List.mem_cons.mp hB with rfl | hb
      · omega
      · have hs : B.Sublist (D :: P).flatten := child_sublist_of_flatten rfl hb
        have hl := hs.length_le
        simp only [List.flatten_cons,List.length_append] at hl
        omega

/-- Actual momentum contractions in two distinct child blocks transport
under the same node replacement. No cyclicity or cut identity is assumed. -/
theorem kdot_inflated_children (s : ℕ → ℕ → PowerSeries K)
    (X I Z L R : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hq : q ∉ X ++ I ++ Z)
    (hL : L.Sublist (X ++ [q] ++ Z)) (hR : R.Sublist (X ++ [q] ++ Z))
    (hd : L.Disjoint R) :
    Specializes (kdot (laurentTable s) (inflateCut I q L) (inflateCut I q R))
      (kdot (collapsedTable (endpointTable s) I q) L R) := by
  have hcon := contracted_context_nodup X I Z q hA hq
  by_cases hqL : q ∈ L
  · have hqR : q ∉ R := fun h => List.disjoint_left.mp hd hqL h
    obtain ⟨P,Q,hP,hQ,he⟩ := cut_sublist_context_shape X [q] Z L hcon hL
      (List.singleton_sublist.mpr hqL)
    have hqP : q ∉ P := fun h => hq (by simp [hP.mem h])
    have hqQ : q ∉ Q := fun h => hq (by simp [hQ.mem h])
    rw [he,inflateCut_context P I Q q hqP hqQ,inflateCut_external I q R hqR,
      dot_collapsed_context_left (endpointTable s) I q P Q R hqP hqQ hqR]
    exact kdot_specializes s _ _
  · by_cases hqR : q ∈ R
    · obtain ⟨P,Q,hP,hQ,he⟩ := cut_sublist_context_shape X [q] Z R hcon hR
        (List.singleton_sublist.mpr hqR)
      have hqP : q ∉ P := fun h => hq (by simp [hP.mem h])
      have hqQ : q ∉ Q := fun h => hq (by simp [hQ.mem h])
      rw [he,inflateCut_context P I Q q hqP hqQ,inflateCut_external I q L hqL,
        dot_collapsed_context_right (endpointTable s) I q P Q L hqP hqQ hqL]
      exact kdot_specializes s _ _
    · rw [inflateCut_external I q L hqL,inflateCut_external I q R hqR,
        dot_collapsed_external (endpointTable s) I q L R hqL hqR]
      exact kdot_specializes s _ _


open BGInteriorVertexRow20261008

/-- All entries of the actual vertex matrix specialize after scaling its
unique marked row. Cross-node entries vanish from literal permutation support. -/
theorem inflated_matrix_row_data {n : ℕ} (s : ℕ → ℕ → PowerSeries K)
    (X I Z U J V : List ℕ) (q : ℕ) (L R : Fin n → List ℕ) (r : Fin n)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (hL : ∀ i, (L i).Sublist (X ++ [q] ++ Z))
    (hR : ∀ j, (R j).Sublist (U ++ [q] ++ V))
    (hproper : ∀ i, (inflateCut I q (L i)).length < (X ++ I ++ Z).length)
    (hr : q ∈ L r) (hno : ∀ i, i ≠ r → q ∉ L i)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q) :
    ∀ i j, SpecPair
      (rowScale (sA (laurentTable s) I) r
        (fun a b => phi (laurentTable s) (inflateCut I q (L a)) (inflateCut J q (R b))) i j)
      (rowProduct (numer (endpointTable s) I J) r
        (fun a b => phi (collapsedTable (endpointTable s) I q) (L a) (R b)) i j) := by
  intro i j
  by_cases he : i = r
  · subst i
    simpa only [rowScale,rowProduct,ite_true,scaledPair] using
      marked_inflated_current s X I Z U J V (L r) (R j) q hA hB hI2 hJ hqA hqB
        (hL r) (hR j) (hproper r) hr P hP hcut hother ih
  · have hI : I ≠ [] := by intro h; simp [h] at hI2
    simpa only [rowScale,rowProduct,ite_eq_right he] using
      external_inflated_current s X I Z U J V (L i) (R j) q hA hB hI hJ
        (hL i) (hR j) (hproper i) (hno i he) hother

end YMEYM.BGInteriorChildCut20261008
