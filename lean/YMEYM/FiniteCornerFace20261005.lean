import YMEYM.FiniteCornerPoles20261005

/-! Actual face deletion for the finite-corner normalized Mellin integral.
Every surviving remainder is transported by a measure-preserving finite Pi
coordinate equivalence; the numerator and fixed prefactor remain arbitrary. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
open YMEYM.FiniteCornerDifference20261005 YMEYM.FiniteCornerMellin20261005
open YMEYM.FiniteCornerPoles20261005

namespace YMEYM.FiniteCornerFace20261005

variable {ι : Type*} [DecidableEq ι]

abbrev FaceIndex (v : ι) := {i : ι // i ≠ v}

def insertZero (v : ι) (t : FaceIndex v → ℝ) : ι → ℝ :=
  fun i => if hi : i = v then 0 else t ⟨i, hi⟩

def faceNumerator (v : ι) (f : (ι → ℝ) → ℂ) : (FaceIndex v → ℝ) → ℂ :=
  fun t => f (insertZero v t)

def faceExponent (v : ι) (σ : ι → ℂ) : FaceIndex v → ℂ :=
  fun i => σ i

def faceSet (v : ι) (T : Finset (FaceIndex v)) : Finset ι :=
  T.map (Function.Embedding.subtype (fun i : ι => i ≠ v))

omit [DecidableEq ι] in
theorem mem_faceSet (v : ι) (T : Finset (FaceIndex v)) (i : FaceIndex v) :
    i.val ∈ faceSet v T ↔ i ∈ T := by
  simp only [faceSet, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, hji⟩
    have he : j = i := Subtype.ext hji
    simpa only [he] using hj
  · intro hi
    exact ⟨i, hi, rfl⟩

omit [DecidableEq ι] in
theorem not_mem_faceSet (v : ι) (T : Finset (FaceIndex v)) : v ∉ faceSet v T := by
  intro hv
  obtain ⟨i, _hi, hiv⟩ := Finset.mem_map.mp hv
  exact i.property hiv

omit [DecidableEq ι] in
theorem faceSet_injective (v : ι) : Function.Injective (faceSet v) :=
  Finset.map_injective (Function.Embedding.subtype (fun i : ι => i ≠ v))

omit [DecidableEq ι] in
theorem faceSet_empty (v : ι) : faceSet v ∅ = ∅ := by simp [faceSet]

theorem faceSet_insert (v : ι) (i : FaceIndex v) (T : Finset (FaceIndex v)) :
    faceSet v (insert i T) = insert i.val (faceSet v T) := by simp [faceSet]

omit [DecidableEq ι] in
theorem faceSet_card (v : ι) (T : Finset (FaceIndex v)) : (faceSet v T).card = T.card := by
  simp [faceSet]

theorem faceSet_powerset (v : ι) (T : Finset (FaceIndex v)) :
    (faceSet v T).powerset = T.powerset.image (faceSet v) := by
  change (T.map (Function.Embedding.subtype (fun i : ι => i ≠ v))).powerset =
    T.powerset.image (fun B => B.map (Function.Embedding.subtype (fun i : ι => i ≠ v)))
  simp only [Finset.map_eq_image, Finset.powerset_image]

theorem insertZero_apply (v : ι) (t : FaceIndex v → ℝ) (i : FaceIndex v) :
    insertZero v t i.val = t i := by simp [insertZero, i.property]

theorem insertZero_continuous (v : ι) : Continuous (insertZero v) := by
  apply continuous_pi
  intro i
  by_cases hi : i = v
  · simpa [insertZero, hi] using (continuous_const : Continuous (fun _ : FaceIndex v → ℝ => (0 : ℝ)))
  · simpa [insertZero, hi] using (continuous_apply (⟨i, hi⟩ : FaceIndex v))

theorem insertZero_mem_closedCube (v : ι) {t : FaceIndex v → ℝ} (ht : t ∈ closedCube) :
    insertZero v t ∈ closedCube := by
  apply mem_closedCube.mpr
  intro i
  by_cases hi : i = v
  · simp [insertZero, hi]
  · simpa only [insertZero, dite_eq_right hi] using mem_closedCube.mp ht ⟨i, hi⟩

theorem insertZero_reset (v : ι) (T : Finset (FaceIndex v)) (t : FaceIndex v → ℝ) :
    insertZero v (reset T t) = reset (faceSet v T) (insertZero v t) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp [insertZero, reset, not_mem_faceSet]
  · have hm := mem_faceSet v T (⟨i, hi⟩ : FaceIndex v)
    simp only [insertZero, dite_eq_right hi, reset, hm]

theorem insertZero_update (v : ι) (i : FaceIndex v) (t : FaceIndex v → ℝ) (x : ℝ) :
    insertZero v (Function.update t i x) = Function.update (insertZero v t) i.val x := by
  funext j
  by_cases hj : j = v
  · subst j
    simp [insertZero, Function.update_of_ne (Ne.symm i.property)]
  · by_cases hji : j = i.val
    · subst j
      simp [insertZero, i.property]
    · have hn : (⟨j, hj⟩ : FaceIndex v) ≠ i := by
        intro he
        exact hji (congrArg Subtype.val he)
      simp [insertZero, hj, Function.update_of_ne hji, Function.update_of_ne hn]

theorem delta_faceSet (v : ι) (T : Finset (FaceIndex v)) (f : (ι → ℝ) → ℂ)
    (t : FaceIndex v → ℝ) :
    delta (faceSet v T) f (insertZero v t) = delta T (faceNumerator v f) t := by
  unfold delta
  rw [faceSet_powerset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro B _hB
    rw [faceSet_card, ← insertZero_reset]
    rfl
  · exact fun _ _ _ _ he => faceSet_injective v he

def faceDerivatives (v : ι) (D : Finset ι → (ι → ℝ) → ℂ) :
    Finset (FaceIndex v) → (FaceIndex v → ℝ) → ℂ :=
  fun B t => D (faceSet v B) (insertZero v t)

/-- Genuine real mixed derivatives restrict to the face. In particular,
the inherited L1 hypotheses are derived rather than asserted of R_S. -/
theorem finiteCornerControls_face {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (v : ι) :
    FiniteCornerControls (faceNumerator v f) (faceDerivatives v D) (fun B => C (faceSet v B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext t
    simp only [faceDerivatives, faceSet_empty, h.1]
    rfl
  · exact h.2.1.comp (insertZero_continuous v).continuousOn
      (fun _ ht => insertZero_mem_closedCube v ht)
  · intro B i hi t ht
    have hn : i.val ∉ faceSet v B := (mem_faceSet v B i).not.mpr hi
    simpa only [faceDerivatives, faceSet_insert, insertZero_update, insertZero_apply] using
      h.2.2.1 (faceSet v B) i.val hn (insertZero v t) (insertZero_mem_closedCube v ht)
  · intro B t ht
    exact h.2.2.2 (faceSet v B) (insertZero v t) (insertZero_mem_closedCube v ht)

def activeIndexEquiv (v : ι) (T : Finset (FaceIndex v)) : T ≃ faceSet v T :=
  Finset.equivMap (Function.Embedding.subtype (fun i : ι => i ≠ v)) T

omit [DecidableEq ι] in
theorem activeIndexEquiv_val (v : ι) (T : Finset (FaceIndex v)) (i : T) :
    (activeIndexEquiv v T i).val = i.val.val := rfl

def activeCoordinateEquiv (v : ι) (T : Finset (FaceIndex v)) :
    (T → ℝ) ≃ᵐ (faceSet v T → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : faceSet v T => ℝ) (activeIndexEquiv v T)

omit [DecidableEq ι] in
/-- Actual finite Pi measures of restricted Lebesgue factors are preserved. -/
theorem activeCoordinateEquiv_measurePreserving (v : ι) (T : Finset (FaceIndex v)) :
    MeasurePreserving (activeCoordinateEquiv v T)
      (cubeMeasure : Measure (T → ℝ)) (cubeMeasure : Measure (faceSet v T → ℝ)) := by
  simpa only [activeCoordinateEquiv, cubeMeasure] using!
    (measurePreserving_piCongrLeft (fun _ : faceSet v T => unitIntervalMeasure)
      (activeIndexEquiv v T))

theorem faceLift_activeCoordinateEquiv (v : ι) (T : Finset (FaceIndex v)) (u : T → ℝ) :
    faceLift (faceSet v T) (activeCoordinateEquiv v T u) = insertZero v (faceLift T u) := by
  funext j
  by_cases hj : j = v
  · subst j
    simp [faceLift, insertZero, not_mem_faceSet]
  · by_cases ht : (⟨j, hj⟩ : FaceIndex v) ∈ T
    · have hm : j ∈ faceSet v T := (mem_faceSet v T ⟨j, hj⟩).mpr ht
      have he : activeIndexEquiv v T ⟨⟨j, hj⟩, ht⟩ = ⟨j, hm⟩ := Subtype.ext rfl
      have hx := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : faceSet v T => ℝ)
        (activeIndexEquiv v T) u ⟨⟨j, hj⟩, ht⟩
      rw [he] at hx
      simpa only [activeCoordinateEquiv, faceLift, dite_eq_left hm, insertZero, dite_eq_right hj, dite_eq_left ht] using hx
    · have hm : j ∉ faceSet v T := (mem_faceSet v T ⟨j, hj⟩).not.mpr ht
      simp [faceLift, insertZero, hj, ht, hm]

omit [DecidableEq ι] in
theorem powerWeight_activeCoordinateEquiv (v : ι) (T : Finset (FaceIndex v))
    (σ : ι → ℂ) (u : T → ℝ) :
    powerWeight (fun i : faceSet v T => σ i - 1) (activeCoordinateEquiv v T u) =
      powerWeight (fun i : T => faceExponent v σ i - 1) u := by
  unfold powerWeight
  rw [← (activeIndexEquiv v T).prod_comp]
  apply Finset.prod_congr rfl
  intro i _hi
  simp only [activeCoordinateEquiv, MeasurableEquiv.piCongrLeft_apply_apply, faceExponent,
    activeIndexEquiv_val]

/-- Equality of the actual lower-dimensional Mellin remainder integrals,
proved by measure-preserving change of coordinates, not an assumed face rule. -/
theorem subsetMellinIntegral_faceSet (v : ι) (T : Finset (FaceIndex v))
    (f : (ι → ℝ) → ℂ) (σ : ι → ℂ) :
    subsetMellinIntegral (faceSet v T) f σ =
      subsetMellinIntegral T (faceNumerator v f) (faceExponent v σ) := by
  unfold subsetMellinIntegral
  rw [← (activeCoordinateEquiv_measurePreserving v T).integral_comp']
  simp_rw [powerWeight_activeCoordinateEquiv, faceLift_activeCoordinateEquiv, delta_faceSet]

omit [DecidableEq ι] in
theorem coordinateProduct_faceSet (v : ι) (T : Finset (FaceIndex v)) (σ : ι → ℂ) :
    (∏ i ∈ faceSet v T, σ i) = ∏ i ∈ T, faceExponent v σ i := by
  simp only [faceSet, Finset.prod_map, faceExponent, Function.Embedding.subtype_apply]

variable [Fintype ι]

theorem faceSet_univ (v : ι) : faceSet v (Finset.univ : Finset (FaceIndex v)) = Finset.univ.erase v := by
  ext i
  by_cases hi : i = v
  · subst i
    simp [not_mem_faceSet]
  · constructor
    · intro _hm
      exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    · intro _hm
      exact (mem_faceSet v Finset.univ ⟨i, hi⟩).mpr (Finset.mem_univ _)

/-- Setting a radial exponent to zero removes precisely that coordinate
and restricts the genuine arbitrary numerator to its zero face. -/
theorem finiteCornerRenormalized_face (v : ι) (f : (ι → ℝ) → ℂ) {σ : ι → ℂ}
    (hv : σ v = 0) :
    finiteCornerRenormalized f σ =
      finiteCornerRenormalized (faceNumerator v f) (faceExponent v σ) := by
  have hsub : (Finset.univ.erase v).powerset ⊆ (Finset.univ : Finset ι).powerset :=
    Finset.powerset_mono.mpr (Finset.erase_subset _ _)
  have hsum : (∑ S ∈ (Finset.univ : Finset ι).powerset,
      (∏ i ∈ S, σ i) * subsetMellinIntegral S f σ) =
      ∑ S ∈ (Finset.univ.erase v).powerset, (∏ i ∈ S, σ i) * subsetMellinIntegral S f σ := by
    symm
    apply Finset.sum_subset hsub
    intro S _hS hnot
    have hvS : v ∈ S := by
      by_contra hn
      apply hnot
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_erase.mpr ⟨(fun he => hn (he ▸ hi)), Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hvS hv, zero_mul]
  unfold finiteCornerRenormalized
  rw [hsum, ← faceSet_univ v, faceSet_powerset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T _hT
    rw [coordinateProduct_faceSet, subsetMellinIntegral_faceSet]
  · exact fun _ _ _ _ he => faceSet_injective v he

/-- On the remaining coordinates' positive convergence domain this face
identity is an equality with their actual normalized Lebesgue Mellin integral. -/
theorem finiteCornerRenormalized_face_eq_integral {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (v : ι) {σ : ι → ℂ} (hv : σ v = 0)
    (hσ : ∀ i : FaceIndex v, 0 < (faceExponent v σ i).re) :
    finiteCornerRenormalized f σ =
      (∏ i : FaceIndex v, faceExponent v σ i) *
        finiteCornerIntegral (faceNumerator v f) (faceExponent v σ) := by
  rw [finiteCornerRenormalized_face v f hv]
  exact (finiteCornerRenormalized_eq_integral (finiteCornerControls_face h v) hσ).symm

end YMEYM.FiniteCornerFace20261005
