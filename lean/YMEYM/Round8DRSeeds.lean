import YMEYM.PionProjection
import YMEYM.TensorNaturality275
import YMEYM.ActualVectorNodeLinear

/-! Reflections in the doubled frame and the rooted four-point vertex. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PionProjection
noncomputable section

open YMEYM Matrix TensorGenerators275 DRFrame
open TensorNaturality275 ActualVectorCutLocal ActualVectorCutSewing ActualVectorNodeLinear

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def drPol (k : ℕ → σ → K) (i j r : ℕ) : DRIndex σ → K :=
  if r = i ∨ r = j then anchor else copy (k r)

private def signs (s : K) : DRIndex σ → K
  | .inl _ => 1
  | .inr (.inl _) => s
  | .inr (.inr _) => -1

private def reflection (s : K) : Matrix (DRIndex σ) (DRIndex σ) K := diagonal (signs s)

private theorem reflection_isometry (G : Matrix σ σ K) {s : K} (hs : s * s = 1) :
    (reflection s)ᵀ * drMetric G * reflection s = drMetric G := by
  ext a b
  simp only [reflection, diagonal_transpose, mul_diagonal, diagonal_mul]
  rcases a with a | a <;> rcases b with b | b
  · simp [signs, drMetric]
  · cases b <;> simp [signs, drMetric]
  · cases a <;> simp [signs, drMetric]
  · cases a <;> cases b <;> simp [signs, drMetric, mul_right_comm s _ s, hs]

private theorem reflection_apply (s : K) (v : DRIndex σ → K) (a : DRIndex σ) :
    ((reflection s) *ᵥ v) a = signs s a * v a := by
  exact Matrix.mulVec_diagonal _ _ _

private theorem reflection_phys (s : K) (v : σ → K) :
    (reflection s) *ᵥ phys v = phys v := by
  funext a
  rw [reflection_apply]
  rcases a with a | (a | a) <;> simp [signs, phys]

private theorem reflection_pol_all (k : ℕ → σ → K) (i j r : ℕ) :
    (reflection (-1 : K)) *ᵥ drPol k i j r = -drPol k i j r := by
  funext a
  rw [reflection_apply]
  rcases a with a | (a | a) <;> by_cases h : r = i ∨ r = j <;>
    simp [signs, drPol, copy, anchor, h]

private theorem reflection_pol_anchor (k : ℕ → σ → K) (i j r : ℕ) (h : r ≠ j) :
    (reflection (1 : K)) *ᵥ drPol k i j r =
      Function.update (drPol k i j) i (-anchor) r := by
  by_cases hri : r = i
  · subst r
    funext a
    rw [reflection_apply, Function.update_self]
    rcases a with a | (a | a) <;> simp [signs, drPol, anchor]
  · funext a
    rw [reflection_apply, Function.update_of_ne hri]
    rcases a with a | (a | a) <;> simp [signs, drPol, copy, hri, h]

private theorem dot_fun_zero_left (G : Matrix σ σ K) (v : σ → K) :
    dot G (fun _ => 0) v = 0 := dot_zero_left G v

private theorem dot_fun_zero_right (G : Matrix σ σ K) (v : σ → K) :
    dot G v (fun _ => 0) = 0 := dot_zero_right G v

theorem dot_anchor_component (G : Matrix σ σ K) (v : DRIndex σ → K) :
    dot (drMetric G) v anchor = v (.inr (.inr ())) := by
  rw [dot_dr]
  simp [anchor, dot_fun_zero_right]

theorem dot_phys_phys (G : Matrix σ σ K) (p q : σ → K) :
    dot (drMetric G) (phys p) (phys q) = dot G p q := by
  rw [dot_dr]
  simp [phys, dot_fun_zero_left]

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
theorem mom_phys (p : ℕ → σ → K) (w : List ℕ) :
    mom (fun r => phys (p r)) w = phys (mom p w) := by
  induction w with
  | nil => funext a; rcases a with a | (a | a) <;> simp [mom_nil, phys]
  | cons a w ih =>
    rw [mom_cons, mom_cons, ih]
    funext b
    rcases b with b | (b | b) <;> simp [phys]

private theorem along_anchor (G : Matrix σ σ K) (v : DRIndex σ → K)
    (h : reflection (1 : K) *ᵥ v = -v) :
    v = dot (drMetric G) v anchor • anchor := by
  rw [dot_anchor_component]
  have hz (a : DRIndex σ) (ha : signs (1 : K) a = 1) : v a = 0 := by
    have he := congrFun h a
    rw [reflection_apply, ha, one_mul, Pi.neg_apply] at he
    apply (mul_eq_zero.mp (show (2 : K) * v a = 0 by linear_combination he)).resolve_left two_ne_zero
  funext a
  rcases a with a | (a | ⟨⟩)
  · rw [hz (.inl a) rfl]
    simp [anchor]
  · rw [hz (.inr (.inl a)) rfl]
    simp [anchor]
  · simp [anchor]

theorem single_anchor_current (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ)
    (I : List ℕ) (hI : I.Nodup) (hi : i ∈ I) (hj : j ∉ I) :
    let M := drMetric G
    let p := fun r => phys (k r)
    let e := drPol k i j
    let v : DRIndex σ → K := anchor
    numer M p e I = dot M (numer M p e I) v • v ∧
    current M p e I = dot M (current M p e I) v • v := by
  let M := drMetric G
  let p := fun r => phys (k r)
  let e := drPol k i j
  let F : Matrix (DRIndex σ) (DRIndex σ) K := reflection 1
  have hF : Fᵀ * M * F = M := reflection_isometry G (one_mul 1)
  have hp : (fun r => F *ᵥ p r) = p := funext (fun r => reflection_phys 1 (k r))
  have he (r : ℕ) (hr : r ∈ I) : F *ᵥ e r = Function.update e i (-anchor) r :=
    reflection_pol_anchor k i j r (fun h => hj (h ▸ hr))
  have he0 : Function.update e i (anchor : DRIndex σ → K) = e := by
    funext r
    by_cases h : r = i
    · subst r; simp [e, drPol]
    · rw [Function.update_of_ne h]
  have hN := numer_map hF p e I
  rw [hp, numer_congr_on_word M p p _ _ I (fun _ _ => rfl) he] at hN
  have hJ := current_map hF p e I
  rw [hp, current_congr_on_word M p p _ _ I (fun _ _ => rfl) he] at hJ
  have h1 := List.count_eq_one_of_mem hI hi
  change _ ∧ _
  constructor <;> apply along_anchor G
  · rw [← hN, ← neg_one_smul K (anchor : DRIndex σ → K),
      (numer_node_linear M p e h1).map_smul, he0, neg_one_smul]
  · rw [← hJ, ← neg_one_smul K (anchor : DRIndex σ → K),
      (current_node_linear M p e h1).map_smul, he0, neg_one_smul]

private theorem numerWith_scale (G : Matrix σ σ K) (p : ℕ → σ → K) (c : K)
    (J J' : List ℕ → σ → K) (h : ∀ w, J' w = c ^ w.length • J w) (w : List ℕ) :
    numerWith G p J' w = c ^ w.length • numerWith G p J w := by
  unfold numerWith
  rw [smul_add, List.smul_sum, List.smul_sum, List.map_map, List.map_map]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro xy hxy
    have hw := congrArg List.length (mem_splits2.mp hxy).1
    simp only [List.length_append] at hw
    rw [h xy.1, h xy.2, bin_smul_left, bin_smul_right, smul_smul, ← pow_add, hw]
    rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro xyz hxyz
    have hw := congrArg List.length (mem_splits3.mp hxyz).1
    simp only [List.length_append] at hw
    rw [h xyz.1, h xyz.2.1, h xyz.2.2, tri_smul_left, tri_smul_middle, tri_smul_right,
      smul_smul, smul_smul, ← pow_add, ← pow_add]
    simp only [Function.comp_apply, ← hw, Nat.add_assoc]

private theorem currentFuel_scale_pol (G : Matrix σ σ K) (p e : ℕ → σ → K) (c : K) :
    ∀ f (w : List ℕ), currentFuel G p (fun r => c • e r) f w =
      c ^ w.length • currentFuel G p e f w
  | 0, w => by simp [currentFuel]
  | f + 1, w => by
    rw [currentFuel, currentFuel]
    split_ifs with h
    · simp [h]
    · rw [numerWith_scale G p c _ _ (currentFuel_scale_pol G p e c f),
        smul_comm (dot G (mom p w) (mom p w))⁻¹]

private theorem amp_scale_pol (G : Matrix σ σ K) (p e : ℕ → σ → K) (c : K)
    (W : List ℕ) (hW : W ≠ []) :
    ymAmp G p (fun r => c • e r) W = c ^ W.length * ymAmp G p e W := by
  unfold ymAmp numer
  rw [numerWith_scale G p c (current G p e) (current G p (fun r => c • e r))
      (fun w => currentFuel_scale_pol G p e c w.length w),
    dot_smul_left, dot_smul_right, ← mul_assoc, ← pow_succ]
  simp only [List.length_dropLast]
  rw [show W.length - 1 + 1 = W.length from by have := List.length_pos_of_ne_nil hW; omega]

theorem projected_odd (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ)
    (hOdd : W.length % 2 = 1) : projectedTree G k i j W = 0 := by
  let M := drMetric G
  let p := fun r => phys (k r)
  let e := drPol k i j
  let F : Matrix (DRIndex σ) (DRIndex σ) K := reflection (-1)
  have hF : Fᵀ * M * F = M := reflection_isometry G (by ring)
  have hW : W ≠ [] := by rintro rfl; simp at hOdd
  have hp : (fun r => F *ᵥ p r) = p := funext (fun r => reflection_phys _ (k r))
  have he : (fun r => F *ᵥ e r) = (fun r => (-1 : K) • e r) :=
    funext (fun r => by simpa only [neg_one_smul] using reflection_pol_all k i j r)
  have h := ymAmp_map hF p e W
  rw [hp, he, amp_scale_pol M p e _ W hW] at h
  have ha : (-1 : K) ^ W.length = -1 := (Nat.odd_iff.mpr hOdd).neg_one_pow
  rw [ha, neg_one_mul] at h
  change ymAmp M p e W = 0
  exact (mul_eq_zero.mp (show (2 : K) * ymAmp M p e W = 0 by linear_combination -h)).resolve_left two_ne_zero

private theorem dr_mixed_bin_zero (G : Matrix σ σ K) (a b p : σ → K) :
    bin (drMetric G) anchor (copy b) (phys a) (phys p) = 0 ∧
    bin (drMetric G) (copy b) anchor (phys a) (phys p) = 0 := by
  constructor <;> simp [bin, dot_dr, anchor, copy, phys, dot_fun_zero_left, dot_fun_zero_right]

private theorem dr_anchor_tri (G : Matrix σ σ K) (b : σ → K) :
    tri (drMetric G) anchor (copy b) anchor = (2 : K) • copy b := by
  simp [tri, dot_dr, anchor, copy, dot_fun_zero_left, dot_fun_zero_right]

private theorem dot_copy_copy (G : Matrix σ σ K) (b d : σ → K) :
    dot (drMetric G) (copy b) (copy d) = - dot G b d := by
  simp [dot_dr, copy, dot_fun_zero_left]

private theorem splits2_triple (a b c : ℕ) : splits2 [a,b,c] = [([a], [b,c]), ([a,b], [c])] := rfl

private theorem splits3_triple (a b c : ℕ) : splits3 [a,b,c] = [([a], [b], [c])] := rfl

theorem projected_four (G : Matrix σ σ K) (k : ℕ → σ → K) (a b c d : ℕ)
    (hab : a ≠ b) (_hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (_hbd : b ≠ d) (hcd : c ≠ d) :
    projectedTree G k a c [a,b,c,d] = -(2 * dot G (k b) (k d)) := by
  let M := drMetric G
  let p := fun r => phys (k r)
  let e := drPol k a c
  have ea : e a = anchor := by simp [e, drPol]
  have eb : e b = copy (k b) := by simp [e, drPol, hab.symm, hbc]
  have ec : e c = anchor := by simp [e, drPol]
  have ed : e d = copy (k d) := by simp [e, drPol, had.symm, hcd.symm]
  have Jab : current M p e [a,b] = 0 := by
    rw [current_of_two_le M p e (by simp : 2 ≤ [a,b].length), numer_pair, ea, eb]
    change _ • bin (drMetric G) anchor (copy (k b)) (phys (k a)) (phys (k b)) = _
    rw [(dr_mixed_bin_zero G (k a) (k b) (k b)).1, smul_zero]
  have Jbc : current M p e [b,c] = 0 := by
    rw [current_of_two_le M p e (by simp : 2 ≤ [b,c].length), numer_pair, eb, ec]
    change _ • bin (drMetric G) (copy (k b)) anchor (phys (k b)) (phys (k c)) = _
    rw [(dr_mixed_bin_zero G (k b) (k b) (k c)).2, smul_zero]
  change ymAmp M p e ([a,b,c] ++ [d]) = _
  rw [ymAmp_append_singleton, numer_eq, splits2_triple, splits3_triple]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    current_singleton, Jab, Jbc, ea, eb, ec, ed, add_zero]
  rw [show M = drMetric G from rfl, dr_anchor_tri]
  simp [bin, dot_zero_left, dot_zero_right, dot_smul_left, dot_copy_copy]

end
end PionProjection
