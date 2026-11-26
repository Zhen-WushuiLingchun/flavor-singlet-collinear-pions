/-
# Nonempty conserved null kinematics with complement spanning, for every `N ≥ 6`

This module closes a genuine input of the four-dimensional soft-shift argument
(paper v1.14, Appendix B.2, the hypothesis `ComplementsSpan` of `YMEYM.ConservedShift`):
for **every** `N ≥ 6` there exist `N` nonzero, conserved, null momenta in a
four-dimensional complex (split) quadratic space such that deleting any two still spans.
No "there exists a good configuration" hypothesis is used. The proof constructs
the curve family and obtains its nonzero weights by finite-hyperplane avoidance.

## The model
`V = Fin 4 → K`, `K` a field of characteristic zero (hence infinite; e.g. `ℂ`), with the
split symmetric form `B v w = v₀w₃ + v₃w₀ − v₁w₂ − v₂w₁`, Gram matrix `G` with `G * G = 1`
(`gram_mul_gram`) and `B v w = v ⬝ᵥ (G *ᵥ w)`; `B` is nondegenerate (`B_nondegenerate`).
Over `ℂ` this is a valid model of complex massless momenta; **no** real Minkowski /
positive-energy statement and **no** explicit map to Lorentz coordinates is claimed.

## The construction
* the rational null curve `curve t = (1, t, t², t³)` satisfies `B (curve t) (curve t) = 0`;
* four distinct parameters give a Vandermonde basis (`span_curve_eq_top_of_injective`);
* with `N ≥ 6` distinct parameters, deleting two indices leaves `≥ 4`, so the remaining curve
  vectors span (`complementsSpan_curve`);
* the conservation kernel of the curve family has every coordinate functional nonzero
  (`ConservedShift.exists_mem_conservationKernel_separating`), hence by the finite-hyperplane
  lemma `ConservedShift.exists_forall_ne_zero_of_ne_zero` there is a kernel vector `w` with all
  `w i ≠ 0` (`exists_kernel_weights_ne_zero`);
* `p i := w i • curve (t i)` is nonzero, conserved, null, and still complement-spanning.

## Main theorems
* `exists_null_conserved_spanning (N) (hN : 6 ≤ N) : ∃ p : Fin N → Fin 4 → K,
     (∀ i, p i ≠ 0) ∧ ∑ i, p i = 0 ∧ (∀ i, B (p i) (p i) = 0) ∧ ConservedShift.ComplementsSpan K p`
* `exists_null_conserved_spanning_with_shift`: additionally a conserved shift `a` with all
  `a i ≠ 0`, `a` injective, and `∑ (1 - z * a i) • p i = 0` for all `z`
  (via `ConservedShift.exists_conserved_shift`).

## Not proved here
Genericity of channel-root discriminants, absence of forced coincidences, density on every
kinematic component, and any amplitude factorisation statement; see REPORT-007.md.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharZero.Infinite
import YMEYM.ConservedShift

open Matrix

namespace YMEYM.NullShiftDomain

section Metric

variable {K : Type*} [Field K]

/-- The split symmetric bilinear form on `Fin 4 → K`: `v₀w₃ + v₃w₀ − v₁w₂ − v₂w₁`. -/
def B (v w : Fin 4 → K) : K := v 0 * w 3 + v 3 * w 0 - v 1 * w 2 - v 2 * w 1

/-- The Gram matrix of `B`: antidiagonal with entries `1, -1, -1, 1`. -/
def gram : Matrix (Fin 4) (Fin 4) K :=
  fun i j => if (i : ℕ) + (j : ℕ) = 3 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 3 then 1 else -1) else 0

theorem B_eq_dotProduct_gram_mulVec (v w : Fin 4 → K) : B v w = v ⬝ᵥ (gram *ᵥ w) := by
  simp [B, gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- `B` is symmetric. -/
theorem B_comm (v w : Fin 4 → K) : B v w = B w v := by
  unfold B; ring

theorem B_add_left (u v w : Fin 4 → K) : B (u + v) w = B u w + B v w := by
  simp only [B, Pi.add_apply]; ring

theorem B_smul_left (c : K) (v w : Fin 4 → K) : B (c • v) w = c * B v w := by
  simp only [B, Pi.smul_apply, smul_eq_mul]; ring

theorem B_smul_right (c : K) (v w : Fin 4 → K) : B v (c • w) = c * B v w := by
  simp only [B, Pi.smul_apply, smul_eq_mul]; ring

/-- The Gram matrix is its own inverse: `G * G = 1`, so `B` is nondegenerate with explicit
inverse Gram matrix `G`. -/
theorem gram_mul_gram : (gram : Matrix (Fin 4) (Fin 4) K) * gram = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, gram]

theorem gram_det_ne_zero : (gram : Matrix (Fin 4) (Fin 4) K).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (gram_mul_gram (K := K))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- Nondegeneracy: a vector `B`-orthogonal to everything is zero (test against the four
coordinate vectors). -/
theorem B_nondegenerate (v : Fin 4 → K) (h : ∀ w, B v w = 0) : v = 0 := by
  ext i
  fin_cases i
  · simpa [B, Pi.single_apply] using h (Pi.single 3 1)
  · have := h (Pi.single 2 1); simp [B] at this; simpa using this
  · have := h (Pi.single 1 1); simp [B] at this; simpa using this
  · simpa [B, Pi.single_apply] using h (Pi.single 0 1)

end Metric

section Curve

variable {K : Type*} [Field K]

/-- The rational null curve `t ↦ (1, t, t², t³)`. -/
def curve (t : K) : Fin 4 → K := fun j => t ^ (j : ℕ)

theorem curve_apply (t : K) (j : Fin 4) : curve t j = t ^ (j : ℕ) := rfl

/-- Every point of the curve is null. -/
theorem B_curve_self (t : K) : B (curve t) (curve t) = 0 := by
  simp only [B, curve_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

theorem curve_zero_coord (t : K) : curve t 0 = 1 := by simp [curve_apply]

theorem curve_ne_zero (t : K) : curve t ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [curve_zero_coord] at this
  exact one_ne_zero this

/-- Four curve points with distinct parameters are linearly independent (Vandermonde). -/
theorem linearIndependent_curve {s : Fin 4 → K} (hs : Function.Injective s) :
    LinearIndependent K (fun a => curve (s a)) := by
  have hdet : IsUnit (Matrix.vandermonde s) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hs
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr hdet

/-- Four curve points with distinct parameters span `Fin 4 → K`. -/
theorem span_curve_eq_top_of_injective {s : Fin 4 → K} (hs : Function.Injective s) :
    Submodule.span K (Set.range fun a => curve (s a)) = ⊤ :=
  (linearIndependent_curve hs).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

end Curve

section Spanning

variable {K : Type*} [Field K] {N : ℕ}

/-- Deleting two indices from `Fin N` with `N ≥ 6` leaves at least four. -/
theorem exists_embedding_fin_four (hN : 6 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    Nonempty (Fin 4 ↪ ((Finset.univ.erase i).erase j)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (by simp [hij.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Complement spanning for the curve family.**  For `N ≥ 6` and injective parameters `t`,
deleting any two curve vectors still spans `Fin 4 → K`. -/
theorem complementsSpan_curve (hN : 6 ≤ N) {t : Fin N → K} (ht : Function.Injective t) :
    ConservedShift.ComplementsSpan K (fun i => curve (t i)) := by
  intro i j hij
  obtain ⟨e⟩ := exists_embedding_fin_four hN i j hij
  have hs : Function.Injective fun a : Fin 4 => t (e a : Fin N) :=
    ht.comp (Subtype.val_injective.comp e.injective)
  rw [eq_top_iff, ← span_curve_eq_top_of_injective hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  apply Submodule.subset_span
  refine ⟨(e a : Fin N), ?_, rfl⟩
  have hmem := (e a).2
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
  exact ⟨hmem.2, hmem.1⟩

/-- Two distinct indices exist in `Fin N` when `N ≥ 6`. -/
theorem exists_ne_index (hN : 6 ≤ N) (i : Fin N) : ∃ j : Fin N, i ≠ j := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun heq => by simp [Fin.ext_iff, h] at heq⟩
  · exact ⟨⟨0, by omega⟩, fun heq => h (by simpa [Fin.ext_iff] using heq)⟩

/-- **Nonzero kernel weights.**  For a complement-spanning family `q` on `Fin N`,
`N ≥ 6`, there is a vector `w` in the conservation kernel with every coordinate nonzero
(finite-hyperplane lemma applied to the coordinate functionals, each nonzero on the kernel by
the separating-vector lemma). -/
theorem exists_kernel_weights_ne_zero [Infinite K] (hN : 6 ≤ N) {q : Fin N → Fin 4 → K}
    (hspan : ConservedShift.ComplementsSpan K q) :
    ∃ w : Fin N → K, ∑ i, w i • q i = 0 ∧ ∀ i, w i ≠ 0 := by
  classical
  set W : Submodule K (Fin N → K) := ConservedShift.conservationKernel K q with hW
  let φ : Fin N → W →ₗ[K] K := fun i => (LinearMap.proj i).comp W.subtype
  have hφ : ∀ i, φ i ≠ 0 := by
    intro i h
    obtain ⟨j, hij⟩ := exists_ne_index hN i
    obtain ⟨a, ha, hai, -⟩ := ConservedShift.exists_mem_conservationKernel_separating hspan hij
    have h1 := LinearMap.congr_fun h ⟨a, ha⟩
    simp [φ, hai] at h1
  obtain ⟨w, hw⟩ := ConservedShift.exists_forall_ne_zero_of_ne_zero φ hφ
  refine ⟨(w : Fin N → K), ConservedShift.mem_conservationKernel.mp w.2, fun i => ?_⟩
  simpa [φ] using hw i

/-- Rescaling each vector by a nonzero scalar preserves complement spanning. -/
theorem complementsSpan_smul {q : Fin N → Fin 4 → K} (hspan : ConservedShift.ComplementsSpan K q)
    {w : Fin N → K} (hw : ∀ i, w i ≠ 0) :
    ConservedShift.ComplementsSpan K (fun i => w i • q i) := by
  refine fun i j hij => top_le_iff.mp ?_
  calc (⊤ : Submodule K (Fin 4 → K)) = Submodule.span K (q '' {k | k ≠ i ∧ k ≠ j}) :=
        (hspan i j hij).symm
    _ ≤ Submodule.span K ((fun i => w i • q i) '' {k | k ≠ i ∧ k ≠ j}) := ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  have : q k = (w k)⁻¹ • (w k • q k) := by rw [smul_smul, inv_mul_cancel₀ (hw k), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

end Spanning

section Main

variable (K : Type*) [Field K] [CharZero K]

/-- The explicit parameters `t i = (i : K)`, injective in characteristic zero. -/
theorem natCast_fin_injective {N : ℕ} : Function.Injective fun i : Fin N => ((i : ℕ) : K) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- **Main theorem.**  For every `N ≥ 6` there are `N` nonzero, conserved, `B`-null momenta in
`Fin 4 → K` such that deleting any two still spans: the nonempty spanning domain of the
soft-shift argument, at all multiplicities. -/
theorem exists_null_conserved_spanning (N : ℕ) (hN : 6 ≤ N) :
    ∃ p : Fin N → Fin 4 → K,
      (∀ i, p i ≠ 0) ∧ ∑ i, p i = 0 ∧ (∀ i, B (p i) (p i) = 0) ∧
        ConservedShift.ComplementsSpan K p := by
  -- the curve family with parameters `0, 1, …, N-1`
  set t : Fin N → K := fun i => ((i : ℕ) : K) with ht
  have hspan : ConservedShift.ComplementsSpan K (fun i => curve (t i)) :=
    complementsSpan_curve hN (natCast_fin_injective K)
  obtain ⟨w, hsum, hw⟩ := exists_kernel_weights_ne_zero hN hspan
  refine ⟨fun i => w i • curve (t i), fun i => ?_, hsum, fun i => ?_, complementsSpan_smul hspan hw⟩
  · exact smul_ne_zero (hw i) (curve_ne_zero _)
  · rw [B_smul_left, B_smul_right, B_curve_self, mul_zero, mul_zero]

/-- **Main theorem with soft shift.**  In addition, a conserved shift `a` with all `a i ≠ 0`,
`a` injective, and conserved rescaled momenta `(1 - z * a i) • p i` for every `z`. -/
theorem exists_null_conserved_spanning_with_shift (N : ℕ) (hN : 6 ≤ N) :
    ∃ p : Fin N → Fin 4 → K, ∃ a : Fin N → K,
      (∀ i, p i ≠ 0) ∧ ∑ i, p i = 0 ∧ (∀ i, B (p i) (p i) = 0) ∧
        ConservedShift.ComplementsSpan K p ∧
        ∑ i, a i • p i = 0 ∧ (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
        ∀ z : K, ∑ i, (1 - z * a i) • p i = 0 := by
  obtain ⟨p, hp0, hsum, hnull, hspan⟩ := exists_null_conserved_spanning K N hN
  obtain ⟨a, ha, hne, hinj, hz⟩ := ConservedShift.exists_conserved_shift p hsum hspan
  exact ⟨p, a, hp0, hsum, hnull, hspan, ha, hne, hinj, hz⟩

end Main

end YMEYM.NullShiftDomain
