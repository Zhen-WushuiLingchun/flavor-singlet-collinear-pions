import YMEYM.BGInteriorChildCut20261008

/-! The literal quadratic/cubic/quartic source cuts, reassembled from one
strict-child row of the original current. All signs and weights are inherited
from the original BG definitions. -/
noncomputable section
namespace YMEYM.BGInteriorSourceCut20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorExpansion20261008 BGInteriorVertexCut20261008
  BGInteriorInsertion20261008 BGInteriorVertexRow20261008
  BGInteriorChildCut20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Actual arity-2 vertex, using only strictly shorter encompassing-child
numerators and independently proved source polynomial row linearity. -/
theorem actualVertex2_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ [q] ++ Z))
    (hb : b ∈ decomp2 (U ++ [q] ++ V)) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (quadTerm (phi (laurentTable s)) (inflate2 I q a) (inflate2 J q b)))
      (truncatedProduct (numer (endpointTable s) I J) (quadTerm (phi (collapsedTable (endpointTable s) I q)) a b)) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 2 (X ++ [q] ++ Z) (pack2 a) :=
    (mem_parts2_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 2 (U ++ [q] ++ V) (pack2 b) :=
    (mem_parts2_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child2 a i).Sublist (X ++ [q] ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child2_mem a i)
  have hR : ∀ j, (child2 b j).Sublist (U ++ [q] ++ V) := fun j =>
    child_sublist_of_flatten hvb.2.2 (child2_mem b j)
  have hvexpand := (contracted_inflate_valid 2 X I Z q hA hI hqA (pack2 a) hva).1.1
  have hproper : ∀ i, (inflateCut I q (child2 a i)).length < (X ++ I ++ Z).length := by
    intro i
    exact valid_child_proper 2 _ _ _ hvexpand (by decide)
      (List.mem_map.mpr ⟨child2 a i,child2_mem a i,rfl⟩)
  have hcon := contracted_context_nodup X I Z q hA hqA
  obtain ⟨r,hr⟩ := child2_exists_node (X ++ [q] ++ Z) q a ha (by simp)
  have hno : ∀ i, i ≠ r → q ∉ child2 a i := by
    intro i hne hi
    exact List.disjoint_left.mp (child2_disjoint _ a ha hcon i r hne) hi hr
  have hmatrix := inflated_matrix_row_data s X I Z U J V q (child2 a) (child2 b) r
    hA hB hI2 hJ hqA hqB hL hR hproper hr hno P hP hcut hother ih
  have hv := quadMatrix_row_cut (sA (laurentTable s) I) (numer (endpointTable s) I J) r
    (fun i j => phi (laurentTable s) (inflateCut I q (child2 a i)) (inflateCut J q (child2 b j)))
    (matrix2 (phi (collapsedTable (endpointTable s) I q)) a b) hmatrix
  rw [quadTerm_matrix,quadTerm_matrix,matrix2_inflate]
  exact hv

/-- Actual arity-3 vertex, using only strictly shorter encompassing-child
numerators and independently proved source polynomial row linearity. -/
theorem actualVertex3_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ [q] ++ Z))
    (hb : b ∈ decomp3 (U ++ [q] ++ V)) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex3 (laurentTable s) (phi (laurentTable s)) (inflate3 I q a) (inflate3 J q b)))
      (truncatedProduct (numer (endpointTable s) I J) (actualVertex3 (collapsedTable (endpointTable s) I q) (phi (collapsedTable (endpointTable s) I q)) a b)) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 3 (X ++ [q] ++ Z) (pack3 a) :=
    (mem_parts3_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 3 (U ++ [q] ++ V) (pack3 b) :=
    (mem_parts3_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child3 a i).Sublist (X ++ [q] ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child3_mem a i)
  have hR : ∀ j, (child3 b j).Sublist (U ++ [q] ++ V) := fun j =>
    child_sublist_of_flatten hvb.2.2 (child3_mem b j)
  have hvexpand := (contracted_inflate_valid 3 X I Z q hA hI hqA (pack3 a) hva).1.1
  have hproper : ∀ i, (inflateCut I q (child3 a i)).length < (X ++ I ++ Z).length := by
    intro i
    exact valid_child_proper 3 _ _ _ hvexpand (by decide)
      (List.mem_map.mpr ⟨child3 a i,child3_mem a i,rfl⟩)
  have hcon := contracted_context_nodup X I Z q hA hqA
  obtain ⟨r,hr⟩ := child3_exists_node (X ++ [q] ++ Z) q a ha (by simp)
  have hno : ∀ i, i ≠ r → q ∉ child3 a i := by
    intro i hne hi
    exact List.disjoint_left.mp (child3_disjoint _ a ha hcon i r hne) hi hr
  have hmatrix := inflated_matrix_row_data s X I Z U J V q (child3 a) (child3 b) r
    hA hB hI2 hJ hqA hqB hL hR hproper hr hno P hP hcut hother ih
  have hx := kdot_inflated_children s X I Z (child3 a 0) (child3 a 1) q hA hqA
    (hL 0) (hL 1) (child3_disjoint _ a ha hcon 0 1 (by decide))
  have hy := kdot_inflated_children s X I Z (child3 a 1) (child3 a 2) q hA hqA
    (hL 1) (hL 2) (child3_disjoint _ a ha hcon 1 2 (by decide))
  have hv := cubMatrix_row_cut
    (kdot (laurentTable s) (inflateCut I q (child3 a 0)) (inflateCut I q (child3 a 1)))
    (kdot (laurentTable s) (inflateCut I q (child3 a 1)) (inflateCut I q (child3 a 2)))
    (kdot (collapsedTable (endpointTable s) I q) (child3 a 0) (child3 a 1))
    (kdot (collapsedTable (endpointTable s) I q) (child3 a 1) (child3 a 2))
    (sA (laurentTable s) I) (numer (endpointTable s) I J) r
    (fun i j => phi (laurentTable s) (inflateCut I q (child3 a i)) (inflateCut J q (child3 b j)))
    (matrix3 (phi (collapsedTable (endpointTable s) I q)) a b) hx hy hmatrix
  rw [actualVertex3_matrix,actualVertex3_matrix,matrix3_inflate]
  exact hv

/-- Actual arity-4 vertex, using only strictly shorter encompassing-child
numerators and independently proved source polynomial row linearity. -/
theorem actualVertex4_cut_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (P : PowerSeries K) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * P))
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNumerCutData s X I Z J q)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ [q] ++ Z))
    (hb : b ∈ decomp4 (U ++ [q] ++ V)) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (actualVertex4 (phi (laurentTable s)) (inflate4 I q a) (inflate4 J q b)))
      (truncatedProduct (numer (endpointTable s) I J) (actualVertex4 (phi (collapsedTable (endpointTable s) I q)) a b)) := by
  have hI : I ≠ [] := by intro h; simp [h] at hI2
  have hva : ValidParts 4 (X ++ [q] ++ Z) (pack4 a) :=
    (mem_parts4_iff _ _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hvb : ValidParts 4 (U ++ [q] ++ V) (pack4 b) :=
    (mem_parts4_iff _ _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hL : ∀ i, (child4 a i).Sublist (X ++ [q] ++ Z) := fun i =>
    child_sublist_of_flatten hva.2.2 (child4_mem a i)
  have hR : ∀ j, (child4 b j).Sublist (U ++ [q] ++ V) := fun j =>
    child_sublist_of_flatten hvb.2.2 (child4_mem b j)
  have hvexpand := (contracted_inflate_valid 4 X I Z q hA hI hqA (pack4 a) hva).1.1
  have hproper : ∀ i, (inflateCut I q (child4 a i)).length < (X ++ I ++ Z).length := by
    intro i
    exact valid_child_proper 4 _ _ _ hvexpand (by decide)
      (List.mem_map.mpr ⟨child4 a i,child4_mem a i,rfl⟩)
  have hcon := contracted_context_nodup X I Z q hA hqA
  obtain ⟨r,hr⟩ := child4_exists_node (X ++ [q] ++ Z) q a ha (by simp)
  have hno : ∀ i, i ≠ r → q ∉ child4 a i := by
    intro i hne hi
    exact List.disjoint_left.mp (child4_disjoint _ a ha hcon i r hne) hi hr
  have hmatrix := inflated_matrix_row_data s X I Z U J V q (child4 a) (child4 b) r
    hA hB hI2 hJ hqA hqB hL hR hproper hr hno P hP hcut hother ih
  have hv := quartMatrix_row_cut (sA (laurentTable s) I) (numer (endpointTable s) I J) r
    (fun i j => phi (laurentTable s) (inflateCut I q (child4 a i)) (inflateCut J q (child4 b j)))
    (matrix4 (phi (collapsedTable (endpointTable s) I q)) a b) hmatrix
  rw [actualVertex4_matrix,actualVertex4_matrix,matrix4_inflate]
  exact hv


/-- Finite double-sum reassembly after the actual pointwise vertex cut;
this is an algebraic summation lemma and assumes no parent residue. -/
theorem double_sum_cut {α β : Type*} (A : List α) (B : List β)
    (d : LaurentSeries K) (inner : K × K)
    (F : α → β → LaurentSeries K × LaurentSeries K)
    (G : α → β → K × K)
    (h : ∀ a ∈ A, ∀ b ∈ B, SpecPair (scaledPair d (F a b)) (truncatedProduct inner (G a b))) :
    SpecPair (scaledPair d ((A.map fun a => ((B.map (F a)).sum)).sum))
      (truncatedProduct inner ((A.map fun a => ((B.map (G a)).sum)).sum)) := by
  have he : SpecPair
      ((A.map fun a => ((B.map fun b => scaledPair d (F a b)).sum)).sum)
      ((A.map fun a => ((B.map fun b => truncatedProduct inner (G a b)).sum)).sum) := by
    apply specPair_list_sum
    intro a ha
    exact specPair_list_sum B _ _ (fun b hb => h a ha b hb)
  simpa only [scaledPair_sum,truncatedProduct_sum_right,List.map_map,Function.comp_def] using he

end YMEYM.BGInteriorSourceCut20261008
