import YMEYM.HiddenZerosBase
import Mathlib.LinearAlgebra.Span.Defs

/-! The literal quartic currents only use the restriction of the bilinear form to the word. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM CayleyTrees QTDSQuarticAction238 QTDSQuarticRecursion131 QTDSQuarticTreeSum237

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem total_in {Q : Submodule K (ι → K)} {w : List (ι → K)}
    (hw : ∀ x ∈ w, x ∈ Q) : total w ∈ Q := by
  exact Q.toAddSubmonoid.list_sum_mem hw

omit [Fintype ι] [DecidableEq ι] in
private theorem triples_supported {Q : Submodule K (ι → K)} {w : List (ι → K)}
    (hw : ∀ x ∈ w, x ∈ Q) {p : List (ι → K) × List (ι → K) × List (ι → K)} (hp : p ∈ triples w) :
    (∀ x ∈ p.1, x ∈ Q) ∧ (∀ x ∈ p.2.1, x ∈ Q) ∧ (∀ x ∈ p.2.2, x ∈ Q) := by
  have hc := (mem_triples_iff.mp hp).2.2.2
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> apply hw x <;> rw [← hc] <;> simp [hx]

private def AgreeOn (Q : Submodule K (ι → K)) (g g' : Matrix ι ι K) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, Matrix.toBilin' g x y = Matrix.toBilin' g' x y

private theorem quarticFuel_agree {Q : Submodule K (ι → K)} (g g' : Matrix ι ι K)
    (im : K) (hg : AgreeOn Q g g') (d : ℕ) (w : List (ι → K)) (hw : ∀ x ∈ w, x ∈ Q) :
    quarticCurrFuel g im d w = quarticCurrFuel g' im d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    by_cases h1 : w.length = 1
    · simp [quarticCurrFuel, h1]
    apply Prod.ext
    · rw [quarticCurrFuel_fst _ _ _ _ h1, quarticCurrFuel_fst _ _ _ _ h1,
        quarticActionPropagator_eq_general, quarticActionPropagator_eq_general,
        hg (total w) (total_in hw) (total w) (total_in hw)]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨hL, hM, hR⟩ := triples_supported hw hp
      rw [quarticActionVertex_plus, quarticActionVertex_plus,
        hg _ (total_in hL) _ (total_in hR), hg _ (total_in hR) _ (total_in hL),
        ih p.1 hL, ih p.2.1 hM, ih p.2.2 hR]
    · rw [quarticCurrFuel_snd _ _ _ _ h1, quarticCurrFuel_snd _ _ _ _ h1,
        quarticActionPropagator_eq_general, quarticActionPropagator_eq_general,
        hg (total w) (total_in hw) (total w) (total_in hw)]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨hL, hM, hR⟩ := triples_supported hw hp
      have hcat := (mem_triples_iff.mp hp).2.2.2
      rw [quarticActionVertex_minus, quarticActionVertex_minus, hcat,
        hg _ (total_in hM) _ (Q.neg_mem (total_in hw)),
        hg _ (Q.neg_mem (total_in hw)) _ (total_in hM),
        ih p.1 hL, ih p.2.1 hM, ih p.2.2 hR]

theorem quarticCurrents_agree {Q : Submodule K (ι → K)} (g g' : Matrix ι ι K)
    (im : K) (hg : ∀ x ∈ Q, ∀ y ∈ Q, Matrix.toBilin' g x y = Matrix.toBilin' g' x y)
    (w : List (ι → K)) (hw : ∀ x ∈ w, x ∈ Q) :
    quarticCurrents g im w = quarticCurrents g' im w :=
  quarticFuel_agree g g' im hg w.length w hw

theorem quarticSource_agree {Q : Submodule K (ι → K)} (g g' : Matrix ι ι K)
    (im : K) (hg : ∀ x ∈ Q, ∀ y ∈ Q, Matrix.toBilin' g x y = Matrix.toBilin' g' x y)
    (P : ι → K) (hP : P ∈ Q) (a : ℕ) (w : List (ι → K)) (hw : ∀ x ∈ w, x ∈ Q) :
    quarticSourceTreeSum (Matrix.toBilin' g) P (fun b => (quarticCurrents g im b).1)
      (fun b => (quarticCurrents g im b).2) a w =
    quarticSourceTreeSum (Matrix.toBilin' g') P (fun b => (quarticCurrents g' im b).1)
      (fun b => (quarticCurrents g' im b).2) a w := by
  unfold quarticSourceTreeSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hflat := (ChiralAction.mem_srcSplits_iff.mp hp).1
  have hb (b : List (ι → K)) (hb : b ∈ p) (x : ι → K) (hx : x ∈ b) : x ∈ Q := by
    apply hw
    have hm : x ∈ p.flatten := List.mem_flatten.mpr ⟨b, hb, hx⟩
    exact List.mem_rotate.mp (hflat ▸ hm)
  have hcharge : p.map (ChiralAction.tBlock (Matrix.toBilin' g) P) =
      p.map (ChiralAction.tBlock (Matrix.toBilin' g') P) := by
    apply List.map_congr_left
    intro b hm
    unfold ChiralAction.tBlock
    rw [hg (total b) (total_in (hb b hm)) P hP]
  rw [hcharge]
  congr 1
  apply polProd_congr
  intro b hb'
  simp only [quarticCurrents_agree g g' im hg b (hb b hb'), and_self]

end
end PionProjection.HiddenZeros

