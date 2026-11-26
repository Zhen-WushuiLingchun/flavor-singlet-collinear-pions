import YMEYM.BGNonconsecutiveChildren20261008

/-! Original signed 2/3/4-child vertices with a nonconsecutive second word.
Exactly one first child may contain I. Its scaled current row is zero by the
strict child induction; all remaining rows are genuinely regular. -/
noncomputable section
namespace YMEYM.BGNonconsecutiveVertices20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorVertexCut20261008 BGInteriorInsertion20261008
  BGInteriorChildCut20261008 BGInteriorVertexRow20261008
  BGSecondWordNonconsecutive20261008 BGNonconsecutiveChildren20261008
  CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Every literal arity-2 marked vertex has zero specialization in both
components. The strict induction concerns smaller encompassing numerators. -/
theorem actualVertex2_nonconsecutive_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hsecond : ¬ HasSecondCut I B)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hb : b ∈ decomp2 B) (hmark : hasCut2 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (quadTerm (phi (laurentTable s)) a b)) (0,0) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 2 (X ++ I ++ Z) (pack2 a) :=
    (mem_parts2_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 2 B (pack2 b) :=
    (mem_parts2_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child2 a i).Sublist (X ++ I ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child2_mem a i)
  have hproper : ∀ i, (child2 a i).length < (X ++ I ++ Z).length := fun i =>
    valid_child_proper 2 _ _ _ hva (by decide) (child2_mem a i)
  have hB : ∀ j, ∃ U V, B = U ++ child2 b j ++ V := by
    intro j
    simpa only [hvb.2.2] using block_context_flatten (pack2 b) (child2 b j) (child2_mem b j)
  obtain ⟨r,hr⟩ : ∃ r : Fin 2, I.Sublist (child2 a r) := by
    rcases hmark with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have hno : ∀ i, i ≠ r → ¬ I.Sublist (child2 a i) := by
    intro i hne hi
    exact cut_not_in_two_disjoint I _ _ hI (child2_disjoint _ a ha hA i r hne) ⟨hi,hr⟩
  have hmatrix := nonconsecutive_matrix_row_data s X I Z B (child2 a) (child2 b) r
    hA hI2 hL hproper hr hno hB hsecond hother ih
  have hv := quadMatrix_row_cut (sA (laurentTable s) I) (0,0) r
    (matrix2 (phi (laurentTable s)) a b) (matrix2 (phi (endpointTable s)) a b) hmatrix
  rw [quadTerm_matrix]
  simpa only [truncatedProduct,zero_mul,zero_add] using hv

/-- Every literal arity-3 marked vertex has zero specialization in both
components. The strict induction concerns smaller encompassing numerators. -/
theorem actualVertex3_nonconsecutive_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hsecond : ¬ HasSecondCut I B)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hb : b ∈ decomp3 B) (hmark : hasCut3 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex3 (laurentTable s) (phi (laurentTable s)) a b)) (0,0) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 3 (X ++ I ++ Z) (pack3 a) :=
    (mem_parts3_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 3 B (pack3 b) :=
    (mem_parts3_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child3 a i).Sublist (X ++ I ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child3_mem a i)
  have hproper : ∀ i, (child3 a i).length < (X ++ I ++ Z).length := fun i =>
    valid_child_proper 3 _ _ _ hva (by decide) (child3_mem a i)
  have hB : ∀ j, ∃ U V, B = U ++ child3 b j ++ V := by
    intro j
    simpa only [hvb.2.2] using block_context_flatten (pack3 b) (child3 b j) (child3_mem b j)
  obtain ⟨r,hr⟩ : ∃ r : Fin 3, I.Sublist (child3 a r) := by
    rcases hmark with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have hno : ∀ i, i ≠ r → ¬ I.Sublist (child3 a i) := by
    intro i hne hi
    exact cut_not_in_two_disjoint I _ _ hI (child3_disjoint _ a ha hA i r hne) ⟨hi,hr⟩
  have hmatrix := nonconsecutive_matrix_row_data s X I Z B (child3 a) (child3 b) r
    hA hI2 hL hproper hr hno hB hsecond hother ih
  have hv := cubMatrix_row_cut
    (kdot (laurentTable s) a.1 a.2.1) (kdot (laurentTable s) a.2.1 a.2.2)
    (kdot (endpointTable s) a.1 a.2.1) (kdot (endpointTable s) a.2.1 a.2.2)
    (sA (laurentTable s) I) (0,0) r
    (matrix3 (phi (laurentTable s)) a b) (matrix3 (phi (endpointTable s)) a b)
    (kdot_specializes s _ _) (kdot_specializes s _ _) hmatrix
  rw [actualVertex3_matrix]
  simpa only [truncatedProduct,zero_mul,zero_add] using hv

/-- Every literal arity-4 marked vertex has zero specialization in both
components. The strict induction concerns smaller encompassing numerators. -/
theorem actualVertex4_nonconsecutive_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hsecond : ¬ HasSecondCut I B)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hb : b ∈ decomp4 B) (hmark : hasCut4 I a) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex4 (phi (laurentTable s)) a b)) (0,0) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 4 (X ++ I ++ Z) (pack4 a) :=
    (mem_parts4_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 4 B (pack4 b) :=
    (mem_parts4_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child4 a i).Sublist (X ++ I ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child4_mem a i)
  have hproper : ∀ i, (child4 a i).length < (X ++ I ++ Z).length := fun i =>
    valid_child_proper 4 _ _ _ hva (by decide) (child4_mem a i)
  have hB : ∀ j, ∃ U V, B = U ++ child4 b j ++ V := by
    intro j
    simpa only [hvb.2.2] using block_context_flatten (pack4 b) (child4 b j) (child4_mem b j)
  obtain ⟨r,hr⟩ : ∃ r : Fin 4, I.Sublist (child4 a r) := by
    rcases hmark with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have hno : ∀ i, i ≠ r → ¬ I.Sublist (child4 a i) := by
    intro i hne hi
    exact cut_not_in_two_disjoint I _ _ hI (child4_disjoint _ a ha hA i r hne) ⟨hi,hr⟩
  have hmatrix := nonconsecutive_matrix_row_data s X I Z B (child4 a) (child4 b) r
    hA hI2 hL hproper hr hno hB hsecond hother ih
  have hv := quartMatrix_row_cut (sA (laurentTable s) I) (0,0) r
    (matrix4 (phi (laurentTable s)) a b) (matrix4 (phi (endpointTable s)) a b) hmatrix
  rw [actualVertex4_matrix]
  simpa only [truncatedProduct,zero_mul,zero_add] using hv

end YMEYM.BGNonconsecutiveVertices20261008
