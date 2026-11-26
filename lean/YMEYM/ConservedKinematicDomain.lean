import YMEYM.ConservedChannelDiscriminant
import YMEYM.NullShiftDomain

/-! Nonempty all-length null conserved kinematics with regular proper channels.
The construction uses a rational null curve and finite quadratic avoidance in
its conservation kernel. This is a kinematic chart, not an amplitude theorem. -/
set_option autoImplicit false
namespace YMEYM.ConservedKinematicDomain
noncomputable section
open ConservedChannelDiscriminant

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [CharZero K] [Fintype I] [DecidableEq I] in
theorem span_smul_top (q : I → V) (w : I → K) (hw : ∀ i, w i ≠ 0)
    (S : Set I) (hs : Submodule.span K (q '' S) = ⊤) :
    Submodule.span K ((fun i => w i • q i) '' S) = ⊤ := by
  rw [eq_top_iff, ← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have he : q i = (w i)⁻¹ • (w i • q i) := by
    rw [smul_smul, inv_mul_cancel₀ (hw i), one_smul]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem exists_conserved_regular_weights [Infinite K] [Nontrivial I]
    {J : Type*} [Fintype J] (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v, g u v = g v u) (q : I → V) (S : J → Finset I)
    (hnull : ∀ i, g (q i) (q i) = 0)
    (hpair : ∀ i j, i ≠ j → g (q i) (q j) ≠ 0)
    (hdelete : ConservedShift.ComplementsSpan K q)
    (hsize : ∀ j, 2 ≤ (S j).card)
    (hspan : ∀ j, Submodule.span K (q '' {i | i ∉ S j}) = ⊤) :
    ∃ w : I → K, (∑ i, w i • q i = 0) ∧ (∀ i, w i ≠ 0) ∧
      ∀ j, g (weightedChannel q (S j) w) (weightedChannel q (S j) w) ≠ 0 := by
  classical
  let W := ConservedShift.conservationKernel K q
  let L : J → W →ₗ[K] V := fun j => (channelMap q (S j)).comp W.subtype
  let Q : J → LinearMap.BilinForm K W := fun j => g.compl₁₂ (L j) (L j)
  let f : I → W →ₗ[K] K := fun i => (LinearMap.proj i).comp W.subtype
  have hQ : ∀ j, ∃ a : W, Q j a a ≠ 0 := by
    intro j
    obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.mp (show 1 < (S j).card by have := hsize j; omega)
    obtain ⟨a, ha, hVa⟩ := exists_conserved_single_channel q (S j) (hspan j) i hi
    obtain ⟨b, hb, hVb⟩ := exists_conserved_single_channel q (S j) (hspan j) k hk
    have hab : ∑ l, (a+b) l • q l = 0 := by
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]
    refine ⟨⟨a+b, ConservedShift.mem_conservationKernel.mpr hab⟩, ?_⟩
    change g (channelMap q (S j) (a+b)) (channelMap q (S j) (a+b)) ≠ 0
    rw [map_add]
    change g (weightedChannel q (S j) a+weightedChannel q (S j) b)
      (weightedChannel q (S j) a+weightedChannel q (S j) b) ≠ 0
    rw [hVa, hVb]
    have he : g (q i+q k) (q i+q k) = 2*g (q i) (q k) := by
      simp only [map_add, LinearMap.add_apply, hnull, hsym (q k) (q i)]
      ring
    rw [he]
    exact mul_ne_zero (by norm_num) (hpair i k hik)
  have hf : ∀ i, ∃ a : W, f i a ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨a, ha, hai, _⟩ := ConservedShift.exists_mem_conservationKernel_separating
      hdelete hj.symm
    refine ⟨⟨a, ha⟩, ?_⟩
    change a i ≠ 0
    rw [hai]
    exact one_ne_zero
  obtain ⟨w, hQw, hfw⟩ := exists_common_quadratic_linear Q f hQ hf
  exact ⟨w, ConservedShift.mem_conservationKernel.mp w.property, hfw, hQw⟩

section Curve
open NullShiftDomain

def metric : LinearMap.BilinForm K (Fin 4 → K) := Matrix.toBilin' gram

omit [CharZero K] in
theorem metric_eq_B (u v : Fin 4 → K) : metric u v = B u v := by
  simp [metric, Matrix.toBilin'_apply, gram, Fin.sum_univ_four, B]
  ring

omit [CharZero K] in
theorem curve_pair (x y : K) : metric (curve x) (curve y) = (x+y)*(x-y)^2 := by
  rw [metric_eq_B]
  simp only [B, curve_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

def parameter {N : ℕ} (i : Fin N) : K := (i.val : K)+1

theorem parameter_injective {N : ℕ} : Function.Injective (parameter (K := K) (N := N)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (add_right_cancel h))

theorem curve_pair_nonzero {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    metric (curve (parameter (K := K) i)) (curve (parameter (K := K) j)) ≠ 0 := by
  rw [curve_pair]
  apply mul_ne_zero
  · have he : parameter (K := K) i+parameter j = ((i.val+j.val+2 : ℕ) : K) := by
      simp [parameter]
      ring
    rw [he]
    exact_mod_cast (show i.val+j.val+2 ≠ 0 by omega)
  · exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hij (parameter_injective h)))

theorem curve_complement_spans {N : ℕ} (S : Finset (Fin N))
    (hsize : 4 ≤ N-S.card) :
    Submodule.span K ((fun i => curve (parameter (K := K) i)) '' {i | i ∉ S}) = ⊤ := by
  classical
  have he : Nonempty (Fin 4 ↪ (Sᶜ : Finset (Fin N))) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl] using hsize
  obtain ⟨e⟩ := he
  have hinj : Function.Injective (fun a : Fin 4 => parameter (K := K) (e a : Fin N)) :=
    parameter_injective.comp (Subtype.val_injective.comp e.injective)
  rw [eq_top_iff, ← span_curve_eq_top_of_injective hinj]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  apply Submodule.subset_span
  exact ⟨(e a : Fin N), Finset.mem_compl.mp (e a).property, rfl⟩

/-- An explicit nonempty all-length four-dimensional chart for every finite
family of subsets with at least two legs inside and at least four outside. -/
theorem exists_null_conserved_regular (N : ℕ) (hN : 6 ≤ N)
    {J : Type*} [Fintype J] (S : J → Finset (Fin N))
    (hmin : ∀ j, 2 ≤ (S j).card) (hmax : ∀ j, 4 ≤ N-(S j).card) :
    ∃ p : Fin N → Fin 4 → K, (∀ i, p i ≠ 0) ∧ (∑ i, p i = 0) ∧
      (∀ i, metric (p i) (p i) = 0) ∧ ConservedShift.ComplementsSpan K p ∧
      (∀ j, metric (channelSum p (S j)) (channelSum p (S j)) ≠ 0) ∧
      ∀ j, Submodule.span K (p '' {i | i ∉ S j}) = ⊤ := by
  classical
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let q : Fin N → Fin 4 → K := fun i => curve (parameter i)
  have hqnull : ∀ i, metric (q i) (q i) = 0 := by
    intro i
    rw [metric_eq_B]
    exact B_curve_self _
  have hqspan : ConservedShift.ComplementsSpan K q :=
    complementsSpan_curve hN parameter_injective
  have hqoutside : ∀ j, Submodule.span K (q '' {i | i ∉ S j}) = ⊤ :=
    fun j => curve_complement_spans (S j) (hmax j)
  have hsym : ∀ u v : Fin 4 → K, metric u v = metric v u := by
    intro u v
    simp only [metric_eq_B, B_comm]
  obtain ⟨w, hwcons, hw, hwreg⟩ := exists_conserved_regular_weights
    metric hsym q S hqnull curve_pair_nonzero hqspan hmin hqoutside
  let p : Fin N → Fin 4 → K := fun i => w i • q i
  refine ⟨p, ?_, hwcons, ?_, complementsSpan_smul hqspan hw, ?_, ?_⟩
  · exact fun i => smul_ne_zero (hw i) (curve_ne_zero _)
  · intro i
    change metric (w i • q i) (w i • q i) = 0
    simp [map_smul, LinearMap.smul_apply, hqnull]
  · exact hwreg
  · exact fun j => span_smul_top q w hw _ (hqoutside j)

/-- The regular null chart admits one conserved shift with distinct nonzero
coefficients, nonzero leading channel norms, and simple channel factors.
Pairwise separation of different factors and soft-point avoidance are not
part of this statement. -/
theorem exists_null_regular_discriminant_shift (N : ℕ) (hN : 6 ≤ N)
    {J : Type*} [Fintype J] (S : J → Finset (Fin N))
    (hmin : ∀ j, 2 ≤ (S j).card) (hmax : ∀ j, 4 ≤ N-(S j).card) :
    ∃ (p : Fin N → Fin 4 → K) (a : Fin N → K),
      (∀ i, p i ≠ 0) ∧ (∑ i, p i = 0) ∧
      (∀ i, metric (p i) (p i) = 0) ∧ ConservedShift.ComplementsSpan K p ∧
      (∀ j, metric (channelSum p (S j)) (channelSum p (S j)) ≠ 0) ∧
      (∀ j, Submodule.span K (p '' {i | i ∉ S j}) = ⊤) ∧
      (∑ i, a i • p i = 0) ∧ (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
      (∀ j, discriminant metric (channelSum p (S j)) (weightedChannel p (S j) a) ≠ 0) ∧
      (∀ j, metric (weightedChannel p (S j) a) (weightedChannel p (S j) a) ≠ 0) ∧
      ∀ z : K, ∑ i, (1-z*a i) • p i = 0 := by
  obtain ⟨p, hp, hcons, hnull, hdelete, hreg, hspan⟩ :=
    exists_null_conserved_regular (K := K) N hN S hmin hmax
  have hsym : ∀ u v : Fin 4 → K, metric u v = metric v u := by
    intro u v
    simp only [metric_eq_B, B_comm]
  obtain ⟨a, ha⟩ := exists_conserved_regular_discriminants metric hsym p S
    hcons hdelete hnull hreg hspan
  exact ⟨p, a, hp, hcons, hnull, hdelete, hreg, hspan, ha⟩

end Curve
end
end YMEYM.ConservedKinematicDomain
