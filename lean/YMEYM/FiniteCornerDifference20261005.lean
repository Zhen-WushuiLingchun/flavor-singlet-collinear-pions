import YMEYM.MellinBoundaryParam20261005
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Finite-coordinate differences from actual square-free mixed derivative
controls. The numerator is arbitrary, including a fixed smooth prefactor. -/

noncomputable section
open Set
open scoped BigOperators

namespace YMEYM.FiniteCornerDifference20261005

variable {ι : Type*} [DecidableEq ι]

def closedCube : Set (ι → ℝ) := Set.univ.pi (fun _ => Icc (0 : ℝ) 1)

def reset (S : Finset ι) (t : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then 0 else t i

def face (S : Finset ι) (t : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then t i else 0

def delta (S : Finset ι) (f : (ι → ℝ) → ℂ) (t : ι → ℝ) : ℂ :=
  ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * f (reset T t)

def faceDelta (S : Finset ι) (f : (ι → ℝ) → ℂ) (t : ι → ℝ) : ℂ :=
  delta S f (face S t)

/-- Actual compatible square-free mixed spatial derivatives on the closed
cube. No difference bound or integral conclusion is an input. -/
def FiniteCornerControls (f : (ι → ℝ) → ℂ)
    (D : Finset ι → (ι → ℝ) → ℂ) (C : Finset ι → ℝ) : Prop :=
  D ∅ = f ∧ ContinuousOn f closedCube ∧
  (∀ (B : Finset ι) (i : ι), i ∉ B → ∀ t ∈ closedCube,
    HasDerivAt (fun u : ℝ => D B (Function.update t i u)) (D (insert i B) t) (t i)) ∧
  (∀ B, ∀ t ∈ closedCube, ‖D B t‖ ≤ C B)

omit [DecidableEq ι] in
theorem mem_closedCube {t : ι → ℝ} : t ∈ closedCube ↔ ∀ i, t i ∈ Icc (0 : ℝ) 1 := by
  simp only [closedCube, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem reset_mem_closedCube (S : Finset ι) {t : ι → ℝ} (ht : t ∈ closedCube) :
    reset S t ∈ closedCube := by
  rw [mem_closedCube] at ht ⊢
  intro i
  by_cases hi : i ∈ S
  · simp [reset, hi]
  · simpa [reset, hi] using ht i

theorem face_mem_closedCube (S : Finset ι) {t : ι → ℝ} (ht : t ∈ closedCube) :
    face S t ∈ closedCube := by
  rw [mem_closedCube] at ht ⊢
  intro i
  by_cases hi : i ∈ S
  · simpa [face, hi] using ht i
  · simp [face, hi]

theorem update_mem_closedCube {t : ι → ℝ} (ht : t ∈ closedCube)
    (i : ι) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Function.update t i u ∈ closedCube := by
  rw [mem_closedCube] at ht ⊢
  intro j
  by_cases hji : j = i
  · simpa [hji] using hu
  · simpa [Function.update_of_ne hji] using ht j

theorem reset_empty (t : ι → ℝ) : reset ∅ t = t := by
  funext i
  simp [reset]

theorem reset_insert (S : Finset ι) (i : ι) (t : ι → ℝ) :
    reset (insert i S) t = reset S (Function.update t i 0) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [reset]
  · simp [reset, hji]

theorem reset_update {S : Finset ι} {i : ι} (hi : i ∉ S) (t : ι → ℝ) (u : ℝ) :
    reset S (Function.update t i u) = Function.update (reset S t) i u := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [reset, hi]
  · simp [reset, hji]

theorem face_insert {S : Finset ι} {i : ι} (t : ι → ℝ) :
    face (insert i S) t = Function.update (face S t) i (t i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [face]
  · simp [face, hji]

theorem face_update_zero {S : Finset ι} {i : ι} (hi : i ∉ S) (t : ι → ℝ) :
    Function.update (face S t) i 0 = face S t := by
  apply Function.update_eq_self_iff.mpr
  simp [face, hi]

theorem delta_empty (f : (ι → ℝ) → ℂ) (t : ι → ℝ) : delta ∅ f t = f t := by
  simp [delta, reset_empty]

theorem delta_insert {S : Finset ι} {i : ι} (hi : i ∉ S)
    (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    delta (insert i S) f t = delta S f t - delta S f (Function.update t i 0) := by
  rw [delta, Finset.sum_powerset_insert hi]
  have he : (∑ T ∈ S.powerset, (-1 : ℂ) ^ (insert i T).card * f (reset (insert i T) t)) =
      -delta S f (Function.update t i 0) := by
    rw [delta, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem hiT, pow_succ, reset_insert]
    ring
  rw [he]
  rfl

theorem delta_update {S : Finset ι} {i : ι} (hi : i ∉ S)
    (f : (ι → ℝ) → ℂ) (t : ι → ℝ) (u : ℝ) :
    delta S (fun v => f (Function.update v i u)) t = delta S f (Function.update t i u) := by
  unfold delta
  apply Finset.sum_congr rfl
  intro T hT
  have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
  rw [reset_update hiT]

theorem delta_hasDerivAt {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (B S : Finset ι) {i : ι}
    (hiB : i ∉ B) (hiS : i ∉ S) {t : ι → ℝ} (ht : t ∈ closedCube) :
    HasDerivAt (fun u : ℝ => delta S (D B) (Function.update t i u))
      (delta S (D (insert i B)) t) (t i) := by
  have hterm : ∀ T ∈ S.powerset,
      HasDerivAt (fun u : ℝ => (-1 : ℂ) ^ T.card * D B (reset T (Function.update t i u)))
        ((-1 : ℂ) ^ T.card * D (insert i B) (reset T t)) (t i) := by
    intro T hT
    have hiT : i ∉ T := fun hm => hiS (Finset.mem_powerset.mp hT hm)
    have hD := h.2.2.1 B i hiB (reset T t) (reset_mem_closedCube T ht)
    have he : reset T t i = t i := by simp [reset, hiT]
    rw [he] at hD
    simpa only [reset_update hiT] using hD.const_mul ((-1 : ℂ) ^ T.card)
  exact HasDerivAt.fun_sum hterm

/-- Repeated actual mean-value estimates give one coordinate factor for each
subtraction. All finite orders, including the empty order, are retained. -/
theorem delta_bound {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S B : Finset ι) (hBS : Disjoint B S)
    {t : ι → ℝ} (ht : t ∈ closedCube) :
    ‖delta S (D B) t‖ ≤ C (B ∪ S) * ∏ i ∈ S, t i := by
  induction S using Finset.induction_on generalizing B t with
  | empty => simpa [delta_empty] using h.2.2.2 B t ht
  | @insert i S hi ih =>
    have hiB : i ∉ B := fun hm => (Finset.disjoint_left.mp hBS) hm (by simp)
    have hdis : Disjoint (insert i B) S := by
      apply Finset.disjoint_left.mpr
      intro j hj hjS
      rcases Finset.mem_insert.mp hj with hji | hjB
      · exact hi (hji ▸ hjS)
      · exact Finset.disjoint_left.mp hBS hjB (Finset.mem_insert_of_mem hjS)
    have hC : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖delta S (D (insert i B)) (Function.update t i u)‖ ≤
          C (B ∪ insert i S) * ∏ j ∈ S, t j := by
      intro u hu
      have hh := ih (insert i B) hdis (update_mem_closedCube ht i hu)
      have he : insert i B ∪ S = B ∪ insert i S := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      have hp : (∏ j ∈ S, Function.update t i u j) = ∏ j ∈ S, t j := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro hji
          subst j
          exact hi hj
        exact Function.update_of_ne hji u t
      simpa only [he, hp] using hh
    have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => delta S (D B) (Function.update t i u))
      (f' := fun u => delta S (D (insert i B)) (Function.update t i u))
      (x := 0) (y := t i)
      (fun u hu => by
        have hdu := delta_hasDerivAt h B S hiB hi (update_mem_closedCube ht i hu)
        simpa only [Function.update_idem, Function.update_self] using hdu.hasDerivWithinAt
          (s := Icc (0 : ℝ) 1))
      hC (convex_Icc 0 1) (by norm_num) (mem_closedCube.mp ht i)
    have he : Function.update t i (t i) = t := Function.update_eq_self i t
    rw [he, ← delta_insert hi] at hd
    rw [Finset.prod_insert hi]
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mem_closedCube.mp ht i).1,
      mul_assoc, mul_left_comm, mul_comm] using hd

theorem numerator_delta_bound {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S : Finset ι) {t : ι → ℝ} (ht : t ∈ closedCube) :
    ‖delta S f t‖ ≤ C S * ∏ i ∈ S, t i := by
  simpa only [h.1, Finset.empty_union] using delta_bound h S ∅ (Finset.disjoint_empty_left _) ht

theorem faceDelta_insert {S : Finset ι} {i : ι} (hi : i ∉ S)
    (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    faceDelta (insert i S) f t =
      faceDelta S (fun v => f (Function.update v i (t i))) t - faceDelta S f t := by
  rw [faceDelta, delta_insert hi, face_insert, Function.update_idem,
    face_update_zero hi]
  rw [← delta_update hi]
  rfl

/-- The finite subset expansion is derived from the actual coordinate
subtractions; it is not an input interface. -/
theorem faceDelta_sum (J : Finset ι) (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    ∑ S ∈ J.powerset, faceDelta S f t = f (face J t) := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp [faceDelta, delta_empty]
  | @insert i J hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have he : (∑ S ∈ J.powerset, faceDelta (insert i S) f t) =
        (∑ S ∈ J.powerset, faceDelta S (fun v => f (Function.update v i (t i))) t) -
          ∑ S ∈ J.powerset, faceDelta S f t := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      apply faceDelta_insert (fun hm => hi (Finset.mem_powerset.mp hS hm))
    rw [he, ih, ih, face_insert]
    ring

theorem numerator_faceDelta_sum [Fintype ι] (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    f t = ∑ S ∈ Finset.univ.powerset, faceDelta S f t := by
  rw [faceDelta_sum]
  congr 1
  funext i
  simp [face]

theorem faceDelta_bound {f : (ι → ℝ) → ℂ}
    {D : Finset ι → (ι → ℝ) → ℂ} {C : Finset ι → ℝ}
    (h : FiniteCornerControls f D C) (S : Finset ι) {t : ι → ℝ} (ht : t ∈ closedCube) :
    ‖faceDelta S f t‖ ≤ C S * ∏ i ∈ S, t i := by
  have hh := numerator_delta_bound h S (face_mem_closedCube S ht)
  have he : (∏ i ∈ S, face S t i) = ∏ i ∈ S, t i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [face, hi]
  simpa only [faceDelta, he] using hh

theorem reset_continuous (S : Finset ι) : Continuous (reset S : (ι → ℝ) → (ι → ℝ)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [reset, hi] using (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))
  · simpa [reset, hi] using (continuous_apply i : Continuous (fun t : ι → ℝ => t i))

theorem face_continuous (S : Finset ι) : Continuous (face S : (ι → ℝ) → (ι → ℝ)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [face, hi] using (continuous_apply i : Continuous (fun t : ι → ℝ => t i))
  · simpa [face, hi] using (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))

theorem delta_continuousOn {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f closedCube) (S : Finset ι) : ContinuousOn (delta S f) closedCube := by
  apply continuousOn_finsetSum
  intro T _hT
  exact continuousOn_const.mul (hf.comp (reset_continuous T).continuousOn
    (fun _ ht => reset_mem_closedCube T ht))

theorem faceDelta_continuousOn {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f closedCube) (S : Finset ι) : ContinuousOn (faceDelta S f) closedCube :=
  (delta_continuousOn hf S).comp (face_continuous S).continuousOn
    (fun _ ht => face_mem_closedCube S ht)

end YMEYM.FiniteCornerDifference20261005
