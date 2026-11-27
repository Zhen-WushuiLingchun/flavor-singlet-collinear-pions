import YMEYM.Round8PointChart
import YMEYM.ActualVectorCyclic283YM

set_option autoImplicit false

namespace PionProjection.Contact.CopySoftModel
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorWardYM282
open scoped BigOperators

variable {F σ : Type*} [Field F] [Fintype σ]

abbrev State (F σ : Type*) := (σ → F) × F

/-- Isotropic-vector part and anchor coefficient of the one-anchor subcurrent. -/
def embed : State F σ →ₗ[F] (DRFrame.DRIndex σ → F) where
  toFun v
    | .inl i => v.1 i
    | .inr (.inl i) => v.1 i
    | .inr (.inr _) => v.2
  map_add' u v := by funext i; rcases i with i | (i | ⟨⟩) <;> rfl
  map_smul' c v := by funext i; rcases i with i | (i | ⟨⟩) <;> rfl

def letter (p : ℕ → σ → F) (a : ℕ) (x : ℕ) : State F σ :=
  if x = a then (0, 1) else (p x, 0)

theorem embed_letter [CharZero F] (p : ℕ → σ → F) (a x : ℕ) :
    embed (letter p a x) =
      if x = a then DRFrame.anchor else DRFrame.phys (p x) + DRFrame.copy (p x) := by
  funext i
  rcases i with i | (i | ⟨⟩) <;>
    by_cases h : x = a <;> simp [letter, h, embed, DRFrame.anchor, DRFrame.phys, DRFrame.copy]

private theorem dot_embed_embed [CharZero F] (G : Matrix σ σ F) (u v : State F σ) :
    dot (DRFrame.drMetric G) (embed u) (embed v) = u.2 * v.2 := by
  rw [DRFrame.dot_dr]
  change dot G u.1 v.1 - dot G u.1 v.1 + u.2 * v.2 = _
  rw [sub_self, zero_add]

private theorem dot_embed_phys [CharZero F] (G : Matrix σ σ F) (u : State F σ) (v : σ → F) :
    dot (DRFrame.drMetric G) (embed u) (DRFrame.phys v) = dot G u.1 v := by
  rw [DRFrame.dot_dr]
  change dot G u.1 v - dot G u.1 0 + u.2 * 0 = _
  rw [dot_zero_right, sub_zero, mul_zero, add_zero]

theorem anchor_pairing [CharZero F] (G : Matrix σ σ F) (u : State F σ) :
    dot (DRFrame.drMetric G) (embed u) DRFrame.anchor = u.2 := by
  rw [DRFrame.dot_dr]
  change dot G u.1 0 - dot G u.1 0 + u.2 * 1 = _
  rw [sub_self, zero_add, mul_one]

def vertex (H : Matrix σ σ F) (p : ℕ → σ → F) (x y : List ℕ)
    (u v : State F σ) : State F σ :=
  dot H u.1 (mom p y) • v - dot H v.1 (mom p x) • u

private theorem dot_double (G : Matrix σ σ F) (a b : σ → F) :
    dot ((2 : F) • G) a b = 2 * dot G a b := by
  simp only [dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem double_momentum_coeff (G : Matrix σ σ F) (a b : σ → F) :
    dot ((2 : F) • G) a b = 2 * dot G a b :=
  dot_double G a b

private theorem embed_vertex [CharZero F] (G : Matrix σ σ F) (p : ℕ → σ → F)
    (x y : List ℕ) (u v : State F σ) (h : u.2 * v.2 = 0) :
    bin (DRFrame.drMetric G) (embed u) (embed v)
      (mom (fun r => DRFrame.phys (p r)) x) (mom (fun r => DRFrame.phys (p r)) y)
      = embed (vertex ((2 : F) • G) p x y u v) := by
  rw [bin, phys_mom, phys_mom, dot_embed_embed, h, zero_smul, zero_add, dot_embed_phys,
    dot_embed_phys, vertex, map_sub, map_smul, map_smul, dot_double, dot_double]

private theorem tri_embed_zero [CharZero F] (G : Matrix σ σ F) (u v w : State F σ)
    (huv : u.2 * v.2 = 0) (huw : u.2 * w.2 = 0) (hvw : v.2 * w.2 = 0) :
    tri (DRFrame.drMetric G) (embed u) (embed v) (embed w) = 0 := by
  simp [tri, dot_embed_embed, huv, huw, hvw]

variable (H : Matrix σ σ F) (p : ℕ → σ → F) (mass : List ℕ → F) (a : ℕ)

def current (w : List ℕ) : State F σ :=
  if w.length = 1 then letter p a (w.headD 0)
  else (mass w)⁻¹ • (((splits2 w).attach).map fun s =>
    vertex H p s.val.1 s.val.2 (current s.val.1) (current s.val.2)).sum
termination_by w.length
decreasing_by
  · exact (length_lt_of_mem_splits2 s.property).1
  · exact (length_lt_of_mem_splits2 s.property).2

def numer (w : List ℕ) : State F σ :=
  ((splits2 w).map fun s => vertex H p s.1 s.2 (current H p mass a s.1) (current H p mass a s.2)).sum

theorem current_eq (w : List ℕ) :
    current H p mass a w =
      if w.length = 1 then letter p a (w.headD 0) else (mass w)⁻¹ • numer H p mass a w := by
  rw [current, numer]
  have hmap := List.attach_map_val (l := splits2 w) (f := fun s =>
    vertex H p s.1 s.2 (current H p mass a s.1) (current H p mass a s.2))
  rw [hmap]

theorem current_single (r : ℕ) : current H p mass a [r] = letter p a r := by
  rw [current_eq]
  rfl

private theorem vertex_anchor_support {x y : List ℕ} {u v : State F σ}
    (hu : (a ∉ x → u.2 = 0) ∧ (a ∈ x → u.1 = 0))
    (hv : (a ∉ y → v.2 = 0) ∧ (a ∈ y → v.1 = 0))
    (hxy : a ∈ x → a ∉ y) :
    (a ∉ x ++ y → (vertex H p x y u v).2 = 0) ∧
      (a ∈ x ++ y → (vertex H p x y u v).1 = 0) := by
  constructor
  · intro hnone
    have hx : a ∉ x := fun hh => hnone (List.mem_append_left _ hh)
    have hy : a ∉ y := fun hh => hnone (List.mem_append_right _ hh)
    change dot H u.1 (mom p y) * v.2 - dot H v.1 (mom p x) * u.2 = 0
    simp [hu.1 hx, hv.1 hy]
  · intro hsome
    change dot H u.1 (mom p y) • v.1 - dot H v.1 (mom p x) • u.1 = 0
    rcases List.mem_append.mp hsome with hx | hy
    · simp [hu.2 hx, dot_zero_left]
    · simp [hv.2 hy, dot_zero_left]

theorem current_anchor_support (w : List ℕ) (hnd : w.Nodup) :
    (a ∉ w → (current H p mass a w).2 = 0) ∧
      (a ∈ w → (current H p mass a w).1 = 0) := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length = 1
    · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [current_single]
      constructor
      · intro ha
        simp [letter, show r ≠ a from fun e => ha (by simp [e])]
      · intro ha
        have he : a = r := List.mem_singleton.mp ha
        simp [letter, he]
    rw [current_eq, if_neg h1]
    have hterm (s : List ℕ × List ℕ) (hs : s ∈ splits2 w) :=
      mem_splits2.mp hs
    have hsupp (s : List ℕ × List ℕ) (hs : s ∈ splits2 w) :
        (a ∉ w → (vertex H p s.1 s.2 (current H p mass a s.1) (current H p mass a s.2)).2 = 0) ∧
        (a ∈ w → (vertex H p s.1 s.2 (current H p mass a s.1) (current H p mass a s.2)).1 = 0) := by
      obtain ⟨h₁, h₂⟩ := length_lt_of_mem_splits2 hs
      rw [← (hterm s hs).1] at hnd
      have hparts := List.nodup_append.mp hnd
      have hv := vertex_anchor_support H p a (ih _ (by omega) _ hparts.1 rfl)
        (ih _ (by omega) _ hparts.2.1 rfl) (fun hx hy => hparts.2.2 a hx a hy rfl)
      rwa [(hterm s hs).1] at hv
    constructor
    · intro ha
      change (mass w)⁻¹ * (numer H p mass a w).2 = 0
      suffices hv : (numer H p mass a w).2 = 0 by rw [hv, mul_zero]
      change (AddMonoidHom.snd (σ → F) F) (((splits2 w).map _).sum) = 0
      rw [map_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      exact (hsupp s hs).1 ha
    · intro ha
      change (mass w)⁻¹ • (numer H p mass a w).1 = 0
      suffices hv : (numer H p mass a w).1 = 0 by rw [hv, smul_zero]
      change (AddMonoidHom.fst (σ → F) F) (((splits2 w).map _).sum) = 0
      rw [map_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      exact (hsupp s hs).2 ha

section Actual

variable [CharZero F] (G : Matrix σ σ F)

def pol (r : ℕ) : DRFrame.DRIndex σ → F := embed (letter p a r)

private theorem no_anchor_pair {x y : List ℕ} (hx : x.Nodup) (hy : y.Nodup)
    (hxy : a ∈ x → a ∉ y) :
    (current H p mass a x).2 * (current H p mass a y).2 = 0 := by
  by_cases ha : a ∈ x
  · rw [(current_anchor_support H p mass a y hy).1 (hxy ha), mul_zero]
  · rw [(current_anchor_support H p mass a x hx).1 ha, zero_mul]

private theorem numer_of_children (w : List ℕ) (hnd : w.Nodup)
    (hJ : ∀ u : List ℕ, u <:+: w → u.length < w.length →
      TensorGenerators275.current (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) u =
        embed (current ((2 : F) • G) p mass a u)) :
    TensorGenerators275.numer (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) w =
      embed (numer ((2 : F) • G) p mass a w) := by
  unfold TensorGenerators275.numer
  rw [numerWith_eq_sums]
  let J := current ((2 : F) • G) p mass a
  have hpair (x y : List ℕ) (hx : x <:+: w) (hy : y <:+: w)
      (hn : a ∈ x → a ∉ y) : (J x).2 * (J y).2 = 0 :=
    no_anchor_pair _ p mass a (hx.sublist.nodup hnd) (hy.sublist.nodup hnd) hn
  have hthree : sum3 w (fun x y z =>
      tri (DRFrame.drMetric G)
        (TensorGenerators275.current (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) x)
        (TensorGenerators275.current (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) y)
        (TensorGenerators275.current (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) z)) = 0 := by
    rw [sum3_congr (g := fun _ _ _ => (0 : DRFrame.DRIndex σ → F)), sum3_zero]
    intro x y z heq hxn hyn hzn
    obtain ⟨⟨hx, hxlt⟩, ⟨hy, hylt⟩, ⟨hz, hzlt⟩⟩ := split3_facts heq hxn hyn hzn
    rw [hJ x hx hxlt, hJ y hy hylt, hJ z hz hzlt]
    apply tri_embed_zero G
    · have hxy : (x ++ y).Nodup := by
        rw [← heq, List.nodup_append] at hnd
        exact hnd.1
      exact hpair x y hx hy fun ha hb => (List.nodup_append.mp hxy).2.2 a ha a hb rfl
    · rw [← heq, List.nodup_append] at hnd
      exact hpair x z hx hz fun ha hb => hnd.2.2 a (List.mem_append_left _ ha) a hb rfl
    · rw [← heq, List.nodup_append] at hnd
      exact hpair y z hy hz fun ha hb => hnd.2.2 a (List.mem_append_right _ ha) a hb rfl
  rw [hthree, add_zero]
  unfold numer
  rw [map_list_sum, List.map_map]
  unfold sum2
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  obtain ⟨heq, _, _⟩ := mem_splits2.mp hs
  obtain ⟨hxi, hyi⟩ := TensorSpecialization281.infix_of_mem_splits2 hs
  obtain ⟨hxl, hyl⟩ := length_lt_of_mem_splits2 hs
  dsimp only [Function.comp_apply]
  rw [hJ _ hxi hxl, hJ _ hyi hyl]
  apply embed_vertex
  rw [← heq, List.nodup_append] at hnd
  exact hpair s.1 s.2 hxi hyi fun ha hb => hnd.2.2 a ha a hb rfl

local notation "M₀" => fun w : List ℕ => dot G (mom p w) (mom p w)

theorem current_eq_actual (w : List ℕ) (hnd : w.Nodup) :
    TensorGenerators275.current (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) w =
      embed (current ((2 : F) • G) p M₀ a w) := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length = 1
    · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [TensorGenerators275.current_singleton, current_single]
      rfl
    by_cases h0 : w = []
    · subst w
      rw [TensorGenerators275.current_nil, current_eq]
      simp [numer, splits2_nil]
    have h2 : 2 ≤ w.length := by have := List.length_pos_of_ne_nil h0; omega
    rw [TensorGenerators275.current_of_two_le _ _ _ h2, current_eq, if_neg h1, map_smul,
      phys_mom, phys_pair]
    rw [numer_of_children p M₀ a G w hnd]
    intro u hu hlu
    exact ih _ (by omega) u (hu.sublist.nodup hnd) rfl

theorem numer_eq_actual (w : List ℕ) (hnd : w.Nodup) :
    TensorGenerators275.numer (DRFrame.drMetric G) (fun r => DRFrame.phys (p r)) (pol p a) w =
      embed (numer ((2 : F) • G) p M₀ a w) :=
  numer_of_children p M₀ a G w hnd (fun u hu _ => current_eq_actual p a G u (hu.sublist.nodup hnd))

end Actual

end
end PionProjection.Contact.CopySoftModel
