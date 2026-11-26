import YMEYM.BGCutWordDictionary177

/-! The literal suffix-supported canonical columns form a product of the
permutations of the exterior and marked words. -/
set_option autoImplicit false
namespace YMEYM.SuffixColumnSum178
noncomputable section

private theorem nodup_permutations' (L : List ℕ) (hL : L.Nodup) :
    L.permutations'.Nodup :=
  (List.permutations_perm_permutations' L).nodup
    (List.nodup_permutations L hL)

private theorem nodup_of_subperm {H I : List ℕ} (hH : H.Nodup)
    (hsub : I.Subperm H) : I.Nodup := by
  obtain ⟨J, hJI, hJH⟩ := hsub
  exact hJI.nodup (hJH.nodup hH)

private theorem diff_perm_base {H I : List ℕ} (hsub : I.Subperm H) :
    (I ++ H.diff I).Perm H :=
  List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hsub)

/-- A full permutation with a marked suffix is equivalent to an exterior
permutation of the literal list difference. -/
theorem append_perm_iff_diff_perm {H I X R : List ℕ}
    (hsub : I.Subperm H) (hR : R.Perm I) :
    (X ++ R).Perm H ↔ X.Perm (H.diff I) := by
  have hbase : (I ++ H.diff I).Perm H := diff_perm_base hsub
  constructor
  · intro hB
    have hXIH : (X ++ I).Perm H :=
      (hR.symm.append_left X).trans hB
    have hIX : (I ++ X).Perm (I ++ H.diff I) :=
      (List.perm_append_comm.trans hXIH).trans hbase.symm
    exact (List.perm_append_left_iff I).mp hIX
  · intro hX
    exact ((hX.append hR).trans List.perm_append_comm).trans hbase

/-- The actual `permutations'` sum of supported columns is exactly the
product sum over exterior permutations and marked suffix permutations. -/
theorem suffix_column_sum {K : Type*} [AddCommMonoid K]
    (H I : List ℕ) (hH : H.Nodup) (hsub : I.Subperm H)
    (f : List ℕ → List ℕ → K) :
    ((H.permutations').map fun B =>
      if (B.drop (B.length - I.length)).Perm I then
        f (B.take (B.length - I.length)) (B.drop (B.length - I.length))
      else 0).sum =
    (((H.diff I).permutations').map fun X =>
      ((I.permutations').map fun R => f X R).sum).sum := by
  let S : Finset (List ℕ) :=
    (H.permutations').toFinset.filter
      (fun B => (B.drop (B.length - I.length)).Perm I)
  let E : Finset (List ℕ) := (H.diff I).permutations'.toFinset
  let M : Finset (List ℕ) := I.permutations'.toFinset
  have hI : I.Nodup := nodup_of_subperm hH hsub
  have hE : (H.diff I).Nodup := hH.diff
  have hlen (X R : List ℕ) (hR : R.Perm I) :
      (X ++ R).length - I.length = X.length := by
    have hlenR : R.length = I.length := hR.length_eq
    simp only [List.length_append, hlenR]
    omega
  have hreindex :
      (∑ B ∈ S, f (B.take (B.length - I.length))
        (B.drop (B.length - I.length))) =
      ∑ XR ∈ E ×ˢ M, f XR.1 XR.2 := by
    apply Finset.sum_bij'
      (s := S) (t := E ×ˢ M)
      (f := fun B => f (B.take (B.length - I.length))
        (B.drop (B.length - I.length)))
      (g := fun XR => f XR.1 XR.2)
      (fun B _ => (B.take (B.length - I.length),
        B.drop (B.length - I.length)))
      (fun XR _ => XR.1 ++ XR.2)
    · intro B hB
      have hB' := Finset.mem_filter.mp hB
      have hp : B.Perm H :=
        List.mem_permutations'.mp (List.mem_toFinset.mp hB'.1)
      have hX : (B.take (B.length - I.length)).Perm (H.diff I) :=
        (append_perm_iff_diff_perm hsub hB'.2).mp
          (by simpa only [List.take_append_drop] using hp)
      exact Finset.mem_product.mpr ⟨
        List.mem_toFinset.mpr (List.mem_permutations'.mpr hX),
        List.mem_toFinset.mpr (List.mem_permutations'.mpr hB'.2)⟩
    · rintro ⟨X, R⟩ hXR
      obtain ⟨hX, hR⟩ := Finset.mem_product.mp hXR
      have hXp : X.Perm (H.diff I) :=
        List.mem_permutations'.mp (List.mem_toFinset.mp hX)
      have hRp : R.Perm I :=
        List.mem_permutations'.mp (List.mem_toFinset.mp hR)
      have hB : (X ++ R).Perm H :=
        (append_perm_iff_diff_perm hsub hRp).mpr hXp
      refine Finset.mem_filter.mpr ⟨
        List.mem_toFinset.mpr (List.mem_permutations'.mpr hB), ?_⟩
      rw [hlen X R hRp]
      simpa using hRp
    · intro B hB
      exact List.take_append_drop (B.length - I.length) B
    · rintro ⟨X, R⟩ hXR
      have hRp : R.Perm I :=
        List.mem_permutations'.mp
          (List.mem_toFinset.mp (Finset.mem_product.mp hXR).2)
      simp only [hlen X R hRp]
      simp
    · intro B hB
      rfl
  calc
    ((H.permutations').map fun B =>
      if (B.drop (B.length - I.length)).Perm I then
        f (B.take (B.length - I.length)) (B.drop (B.length - I.length))
      else 0).sum =
      ∑ B ∈ (H.permutations').toFinset,
        if (B.drop (B.length - I.length)).Perm I then
          f (B.take (B.length - I.length)) (B.drop (B.length - I.length))
        else 0 :=
      (List.sum_toFinset _ (nodup_permutations' H hH)).symm
    _ = ∑ B ∈ S, f (B.take (B.length - I.length))
        (B.drop (B.length - I.length)) := by
      simpa only [S] using
        (Finset.sum_filter
          (s := (H.permutations').toFinset)
          (p := fun B => (B.drop (B.length - I.length)).Perm I)
          (f := fun B => f (B.take (B.length - I.length))
            (B.drop (B.length - I.length)))).symm
    _ = ∑ XR ∈ E ×ˢ M, f XR.1 XR.2 := hreindex
    _ = ∑ X ∈ E, ∑ R ∈ M, f X R := Finset.sum_product E M _
    _ = (((H.diff I).permutations').map fun X =>
        ((I.permutations').map fun R => f X R).sum).sum := by
      simp_rw [show ∀ X : List ℕ,
          (∑ R ∈ M, f X R) = ((I.permutations').map fun R => f X R).sum
        from fun X => List.sum_toFinset _ (nodup_permutations' I hI)]
      exact List.sum_toFinset _ (nodup_permutations' (H.diff I) hE)

end
end YMEYM.SuffixColumnSum178
