import YMEYM.Round8Supplement
import YMEYM.Round8PointChart
import YMEYM.ActualVectorNodeLinear
import YMEYM.ActualVectorCutSewing

set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open Matrix YMEYM
open YMEYM.TensorGenerators275

variable {K σ : Type*} [Field K] [Fintype σ]

theorem dot_scaleMetric (c : K) (G : Matrix σ σ K) (a b : σ → K) :
    dot (c • G) a b = c * dot G a b := by
  simp only [dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem bin_scaleMetric (c : K) (G : Matrix σ σ K) (a b pa pb : σ → K) :
    bin (c • G) a b pa pb = c • bin G a b pa pb := by
  simp only [bin, dot_scaleMetric, smul_add, smul_sub, smul_smul]
  rw [mul_left_comm (2 : K), mul_left_comm (2 : K)]

private theorem tri_scaleMetric (c : K) (G : Matrix σ σ K) (a b d : σ → K) :
    tri (c • G) a b d = c • tri G a b d := by
  simp only [tri, dot_scaleMetric, smul_sub, smul_smul]
  rw [mul_left_comm (2 : K)]

private theorem numerWith_scaleMetric (c : K) (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (w : List ℕ) :
    numerWith (c • G) p J w = c • numerWith G p J w := by
  simp only [numerWith, bin_scaleMetric, tri_scaleMetric, smul_add, List.smul_sum, List.map_map,
    Function.comp_def]

private theorem currentFuel_scaleMetric (c : K) (hc : c ≠ 0) (G : Matrix σ σ K) (p e : ℕ → σ → K) :
    ∀ n w, currentFuel (c • G) p e n w = currentFuel G p e n w
  | 0, _ => rfl
  | n + 1, w => by
    rw [currentFuel, currentFuel]
    split_ifs
    · rfl
    · rw [show currentFuel (c • G) p e n = currentFuel G p e n from
        funext (currentFuel_scaleMetric c hc G p e n)]
      rw [numerWith_scaleMetric, dot_scaleMetric, _root_.mul_inv_rev, smul_smul, mul_assoc,
        inv_mul_cancel₀ hc, mul_one]

private theorem ymAmp_scaleMetric (c : K) (hc : c ≠ 0) (G : Matrix σ σ K)
    (p e : ℕ → σ → K) (w : List ℕ) :
    ymAmp (c • G) p e w = c * c * ymAmp G p e w := by
  have hcur : current (c • G) p e = current G p e := by
    funext x
    exact currentFuel_scaleMetric c hc G p e x.length x
  simp only [ymAmp, numer, hcur, numerWith_scaleMetric, dot_scaleMetric, dot_smul_left]
  ring

section Cayley

open CayleyTrees

variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem numerFuel_scaleForm (c : K) (B : LinearMap.BilinForm K V)
    {f : ℕ} (h : ∀ z, currFuel (c • B) f z = currFuel B f z) (w : List V) :
    numerFuel (c • B) f w = c * numerFuel B f w := by
  change numerFuel (c • B) f w = c • numerFuel B f w
  unfold numerFuel
  rw [List.smul_sum, List.map_map]
  rw [show currFuel (c • B) f = currFuel B f from funext h]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, vertex, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem currFuel_scaleForm (c : K) (hc : c ≠ 0) (B : LinearMap.BilinForm K V) :
    ∀ n w, currFuel (c • B) n w = currFuel B n w
  | 0, _ => rfl
  | n + 1, w => by
    rw [currFuel_succ, currFuel_succ]
    split_ifs
    · rfl
    · rw [numerFuel_scaleForm c B (currFuel_scaleForm c hc B n), neg_mul_eq_mul_neg,
        show prop (c • B) w = c * prop B w by rfl, mul_div_mul_left _ _ hc]

private theorem amplitude_scaleForm (c : K) (hc : c ≠ 0) (B : LinearMap.BilinForm K V)
    (w : List V) : amplitude (c • B) w = c * amplitude B w :=
  numerFuel_scaleForm c B (currFuel_scaleForm c hc B w.dropLast.length) _

end Cayley

section ChangeField

variable {L : Type*} [Field L] (f : K →+* L)

private def vecMap : (σ → K) →+ (σ → L) where
  toFun v i := f (v i)
  map_zero' := by funext i; exact map_zero f
  map_add' a b := by funext i; exact map_add f (a i) (b i)

private theorem vecMap_smul (a : K) (v : σ → K) :
    vecMap f (a • v) = f a • vecMap f v := by
  funext i
  exact f.map_mul a (v i)

private theorem map_dot (G : Matrix σ σ K) (a b : σ → K) :
    f (dot G a b) = dot (G.map f) (vecMap f a) (vecMap f b) := by
  rw [dot, dot, f.map_dotProduct]
  congr 1
  funext r
  exact f.map_mulVec G b r

private theorem vecMap_mom (p : ℕ → σ → K) (w : List ℕ) :
    vecMap f (mom p w) = mom (fun r => vecMap f (p r)) w := by
  simp only [mom, map_list_sum, List.map_map, Function.comp_def]

private theorem vecMap_bin (G : Matrix σ σ K) (a b pa pb : σ → K) :
    vecMap f (bin G a b pa pb) =
      bin (G.map f) (vecMap f a) (vecMap f b) (vecMap f pa) (vecMap f pb) := by
  simp only [bin, map_add, map_sub, vecMap_smul, map_dot, map_mul, map_ofNat]

private theorem vecMap_tri (G : Matrix σ σ K) (a b d : σ → K) :
    vecMap f (tri G a b d) =
      tri (G.map f) (vecMap f a) (vecMap f b) (vecMap f d) := by
  simp only [tri, map_sub, vecMap_smul, map_dot, map_mul, map_ofNat]

private theorem vecMap_numerWith (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (w : List ℕ) :
    vecMap f (numerWith G p J w) =
      numerWith (G.map f) (fun r => vecMap f (p r)) (fun v => vecMap f (J v)) w := by
  simp only [numerWith, map_add, map_list_sum, List.map_map, Function.comp_def,
    vecMap_bin, vecMap_tri, vecMap_mom]

private theorem vecMap_currentFuel (G : Matrix σ σ K) (p e : ℕ → σ → K) :
    ∀ n w, vecMap f (currentFuel G p e n w) =
      currentFuel (G.map f) (fun r => vecMap f (p r)) (fun r => vecMap f (e r)) n w
  | 0, _ => by rw [currentFuel, currentFuel, map_zero]
  | n + 1, w => by
    simp only [currentFuel]
    split_ifs
    · rfl
    · simp only [vecMap_smul, map_inv₀, map_dot, vecMap_mom, vecMap_numerWith,
        vecMap_currentFuel G p e n]

private theorem map_ymAmp (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) :
    f (ymAmp G p e w) =
      ymAmp (G.map f) (fun r => vecMap f (p r)) (fun r => vecMap f (e r)) w := by
  simp only [ymAmp, map_dot, numer, vecMap_numerWith, current, vecMap_currentFuel]
  rfl

private theorem map_projectedTree [CharZero K] [CharZero L] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (w : List ℕ) :
    f (projectedTree G k i j w) = projectedTree (G.map f) (fun r => vecMap f (k r)) i j w := by
  have hG : (DRFrame.drMetric G).map f = DRFrame.drMetric (G.map f) := by
    ext a b
    rcases a with a | (a | ⟨⟩) <;> rcases b with b | (b | ⟨⟩) <;>
      simp [DRFrame.drMetric]
  have hphys (x : σ → K) : vecMap f (DRFrame.phys x) = DRFrame.phys (vecMap f x) := by
    funext a
    rcases a with a | (a | ⟨⟩) <;> simp [vecMap, DRFrame.phys]
  have hcopy (x : σ → K) : vecMap f (DRFrame.copy x) = DRFrame.copy (vecMap f x) := by
    funext a
    rcases a with a | (a | ⟨⟩) <;> simp [vecMap, DRFrame.copy]
  have hanchor : vecMap f (DRFrame.anchor : DRFrame.DRIndex σ → K) = DRFrame.anchor := by
    funext a
    rcases a with a | (a | ⟨⟩) <;> simp [vecMap, DRFrame.anchor]
  simp only [projectedTree, map_ymAmp, hG, hphys]
  congr 1
  funext r
  split_ifs <;> simp only [hanchor, hcopy]

end ChangeField

section Polarization

open YMEYM.ActualVectorNodeLinear

theorem ymAmp_update_smul (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ)
    (hnd : w.Nodup) (a : ℕ) (ha : a ∈ w) (c : K) (v : σ → K) :
    ymAmp G p (Function.update e a (c • v)) w =
      c * ymAmp G p (Function.update e a v) w := by
  have hw : w ≠ [] := by intro h; rw [h] at ha; exact List.not_mem_nil ha
  let W := w.dropLast
  let r := w.getLast hw
  have hs : W ++ [r] = w := List.dropLast_concat_getLast hw
  have hWr : W.Nodup ∧ r ∉ W := by
    rw [← hs, List.nodup_append] at hnd
    refine ⟨hnd.1, fun hr => ?_⟩
    exact hnd.2.2 r hr r (by simp) rfl
  by_cases hr : r = a
  · rw [← hs, ymAmp_append_singleton, ymAmp_append_singleton, hr,
      Function.update_self, Function.update_self, dot_smul_right]
    congr 1
    apply congrArg (fun J => dot G J v)
    apply ActualVectorCutSewing.numer_congr_on_word
    · simp
    · intro x hx
      have hne : x ≠ a := by
        intro he
        exact hWr.2 ((hr.trans he.symm) ▸ hx)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · have haW : a ∈ W := by
      rw [← hs, List.mem_append, List.mem_singleton] at ha
      exact ha.resolve_right (Ne.symm hr)
    rw [← hs]
    exact (ymNodeFunctional G p e a r W hWr.1 haW hr).map_smul c v

private theorem projectedTree_scale_square [CharZero K] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (t : K) (ht : t ≠ 0)
    (i j : ℕ) (w : List ℕ) (hnd : w.Nodup) (hi : i ∈ w) (hj : j ∈ w) (hij : i ≠ j) :
    projectedTree ((t ^ 2) • G) k i j w = t ^ 2 * projectedTree G k i j w := by
  let scale : DRFrame.DRIndex σ → K
    | .inr (.inr _) => t⁻¹
    | _ => 1
  let D := Matrix.diagonal scale
  let M := DRFrame.drMetric G
  let p : ℕ → DRFrame.DRIndex σ → K := fun r => DRFrame.phys (k r)
  let e : ℕ → DRFrame.DRIndex σ → K :=
    fun r => if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)
  let e₁ := Function.update e i (t⁻¹ • e i)
  let e₂ := Function.update e₁ j (t⁻¹ • e j)
  have hisom : Dᵀ * (t ^ 2 • M) * D = DRFrame.drMetric (t ^ 2 • G) := by
    rw [Matrix.diagonal_transpose]
    ext a b
    simp only [D, M, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    rcases a with a | (a | ⟨⟩) <;> rcases b with b | (b | ⟨⟩) <;>
      simp [scale, DRFrame.drMetric, Matrix.smul_apply, smul_eq_mul, pow_two, ht,
        ← mul_assoc, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht]
  have hp (r : ℕ) : D *ᵥ p r = p r := by
    funext a
    rw [Matrix.mulVec_diagonal]
    rcases a with a | (a | ⟨⟩) <;> simp [scale, p, DRFrame.phys]
  have he (r : ℕ) : D *ᵥ e r = e₂ r := by
    funext a
    rw [Matrix.mulVec_diagonal]
    by_cases hri : r = i
    · subst r
      rcases a with a | (a | ⟨⟩) <;>
        simp [scale, e₂, e₁, e, hij, DRFrame.anchor, Pi.smul_apply, smul_eq_mul]
    · by_cases hrj : r = j
      · subst r
        rcases a with a | (a | ⟨⟩) <;>
          simp [scale, e₂, e, DRFrame.anchor, Pi.smul_apply, smul_eq_mul]
      · rcases a with a | (a | ⟨⟩) <;>
          simp [scale, e₂, e₁, e, hri, hrj, DRFrame.copy]
  have hmap := TensorNaturality275.ymAmp_map hisom p e w
  simp only [hp, he] at hmap
  change ymAmp (DRFrame.drMetric (t ^ 2 • G)) p e w = t ^ 2 * ymAmp M p e w
  have h₁ : ymAmp M p e₁ w = t⁻¹ * ymAmp M p e w := by
    dsimp only [e₁]
    rw [ymAmp_update_smul M p e w hnd i hi, Function.update_eq_self]
  have h₂ : ymAmp M p e₂ w = t⁻¹ * ymAmp M p e₁ w := by
    dsimp only [e₂]
    rw [ymAmp_update_smul M p e₁ w hnd j hj,
      show e j = e₁ j by simp [e₁, Ne.symm hij], Function.update_eq_self]
  rw [← hmap, ymAmp_scaleMetric _ (pow_ne_zero _ ht), h₂, h₁]
  field_simp

theorem scaling : ScalingContract := by
  intro K _ _ σ _ _ G k c i j W hc hnd hi hj hij
  constructor
  · let f := algebraMap K (AlgebraicClosure K)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (f c) (n := 2) (by decide)
    have ht₀ : t ≠ 0 := by
      rintro rfl
      exact hc (f.injective (by simpa using ht.symm))
    apply f.injective
    rw [map_mul, map_projectedTree f, map_projectedTree f, ← ht]
    have hm : (c • G).map f = t ^ 2 • G.map f := by
      ext a b
      simp [map_mul, ht, smul_eq_mul]
    rw [hm]
    exact projectedTree_scale_square (G.map f) (fun r => vecMap f (k r)) t ht₀ i j W hnd hi hj hij
  · rw [LinearEquiv.map_smul]
    exact amplitude_scaleForm c hc (Matrix.toBilin' G) (W.map k)

#print axioms scaling

end Polarization

end
end PionProjection.Contact
