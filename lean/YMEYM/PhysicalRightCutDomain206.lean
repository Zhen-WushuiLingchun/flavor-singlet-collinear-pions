import YMEYM.PhysicalMassDictionary160

/-!
# Label-level proper regularity controls physical Cayley subwords

The subpermutation of momentum vectors is lifted back to a sublist of labels.
This uses `List.sublist_map_iff` and does not require the label-to-momentum map
to be injective. The mass dictionary of continuation 160 then identifies the
actual Cayley propagator with the corresponding BG label mass.
-/

set_option autoImplicit false

namespace YMEYM.PhysicalRightCutDomain206

noncomputable section

open CayleyTrees DiskPeriodBG DiskAmputatedSine085 PhysicalMassDictionary160

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- Every proper odd physical subword has a nonzero actual Cayley mass when
the full label word is `ProperRegular` for the physical pair table. Repeated
or linearly dependent momentum vectors are allowed. -/
theorem cayley_prop_ne_zero_of_proper_regular
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (H : List ℕ)
    (hs : ∀ v w, B v w = B w v)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hr : ProperRegular (pairTable B k) H) :
    ∀ T : List V, T.Subperm (H.map k) →
      3 ≤ T.length → T.length < H.length → T.length % 2 = 1 →
      CayleyTrees.prop B T ≠ 0 := by
  intro T hT h3 hlen _hodd
  obtain ⟨D, hTD, hD⟩ := hT
  obtain ⟨L, hL, hmap⟩ := List.sublist_map_iff.mp hD
  have hp : T.Perm (L.map k) := by
    simpa [hmap] using hTD.symm
  have hl := hp.length_eq
  simp only [List.length_map] at hl
  have he : CayleyTrees.prop B T = CayleyTrees.prop B (L.map k) := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [hp.sum_eq]
  rw [he, ← mass_pairTable B k hs L (fun i hi => hn i (hL.subset hi))]
  exact hr L hL (by omega) L (List.Sublist.refl L) (by omega)

end

end YMEYM.PhysicalRightCutDomain206
