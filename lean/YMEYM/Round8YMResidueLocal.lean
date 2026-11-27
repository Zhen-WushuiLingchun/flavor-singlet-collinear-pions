import YMEYM.Round8CutChart
import YMEYM.Round8YMSewing

/-! The cleared YM numerator at one cut in the table function field. -/
set_option autoImplicit false

namespace PionProjection.Residues
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorSpecialization281 DRFrame
open ActualVectorCutCollapsed ActualVectorCutCollapsedWords LocalSpec

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

private theorem projected_update_transport {n : ℕ} (hn : 4 ≤ n) (G : Matrix σ σ K)
    (k : ℕ → σ → K) (hG : G.IsSymm) (hNull : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hCons : mom k (List.range' 1 n) = 0) (i j : ℕ) (w : List ℕ)
    (hw : ∀ r ∈ w, r = 0 ∨ (1 ≤ r ∧ r ≤ n)) (a : Axis n → K) (b : σ → K)
    (hab : pointSlots n k *ᵥ a = b) :
    projectedTree (mappedGram (pointEval n G k)) (Function.update (Contact.chartLeg K n) 0 a) i j w =
    projectedTree G (Function.update k 0 b) i j w := by
  rw [← Contact.projectedTree_map (pointSlots_isometry hn G k hG hNull hCons)]
  apply projectedTree_congr_labels
  intro r hr
  rcases hw r hr with rfl | ⟨h1, h2⟩
  · simpa only [Function.update_self] using hab
  · have hne : r ≠ 0 := by omega
    simp only [Function.update_of_ne hne]
    exact Contact.chartLeg_realize hn k hCons r h1 h2

theorem ymResidue_of_channel_ne_zero (G : Matrix σ σ K) (k : ℕ → σ → K)
    (n i j : ℕ) (pre I post : List ℕ) (hc : CutPoint n G k pre I post)
    (hi : i ∈ I) (hj : j ∈ pre ++ post)
    (hDen : CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (I.map (q n)) ≠ 0) :
    RegularAt (pointEval n G k)
      (CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (I.map (q n)) *
        rawYM n i j (pre ++ I ++ post))
      (projectedTree G (Function.update k 0 (-(mom k I))) i 0 (I ++ [0]) *
        projectedTree G (Function.update k 0 (mom k I)) 0 j (pre ++ [0] ++ post)) := by
  obtain ⟨hW, hpost, hLenI, hLenIn, hG, hNull, hCons, hCut, hReg⟩ := hc
  obtain ⟨post, root, rfl⟩ : ∃ v r, post = v ++ [r] :=
    ⟨post.dropLast, post.getLast hpost, (List.dropLast_concat_getLast hpost).symm⟩
  have hW' : (pre ++ I ++ post ++ [root]).Perm (List.range' 1 n) := by
    simpa only [List.append_assoc] using hW
  have hnd := word_nodup hW'
  have hn : 4 ≤ n := by omega
  have hwordLen := word_length hW'
  have h0 : 0 ∉ pre ++ I ++ post ++ [root] := fun h => by have := (word_range hW' 0 h).1; omega
  have hIrange : ∀ r ∈ I, 1 ≤ r ∧ r ≤ n := fun r h => word_range hW' r (by simp [h])
  let ev := pointEval n G k
  let S := Contact.ringAt ev
  let Q := Contact.chartLeg K n
  let H := mappedGram ev
  let MF := drMetric (PionProjection.gram n)
  let MK := drMetric H
  let pF := fun r => phys (q n r)
  let pK := fun r => phys (Q r)
  let eF := drPol (q n) i j
  let eK := drPol Q i j
  have hM : S.RelM MF MK := by
    intro a b
    apply (Contact.ringAt_iff ev).mpr
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    all_goals first | exact regular_gram_entry ev _ _ | exact (regular_gram_entry ev _ _).neg |
      exact regularAt_zero | exact regularAt_one
  have hp : ∀ r, S.RelV (pF r) (pK r) := by
    intro r a
    apply (Contact.ringAt_iff ev).mpr
    rcases a with a | (a | a)
    all_goals first | exact regular_chartLeg ev r _ | exact regularAt_zero
  have he : ∀ r, S.RelV (eF r) (eK r) := by
    intro r a
    apply (Contact.ringAt_iff ev).mpr
    dsimp only [eF, eK, drPol]
    split_ifs
    · rcases a with a | (a | a)
      all_goals first | exact regularAt_zero | exact regularAt_one
    · rcases a with a | (a | a)
      all_goals first | exact regular_chartLeg ev r _ | exact regularAt_zero
  let T := pre ++ I ++ post
  have hT : T.Nodup := (List.nodup_append'.mp hnd).1
  have h0T : 0 ∉ T := fun h => h0 (List.mem_append_left _ h)
  have hr0 : root ≠ 0 := fun h => h0 (by simp [h])
  have hIT : I <:+: T := ⟨pre, post, by simp [T, List.append_assoc]⟩
  have hmassF : dot MF (mom pF I) (mom pF I) =
      CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (I.map (q n)) := by
    rw [show MF = drMetric (PionProjection.gram n) from rfl]
    simp only [pF, mom_phys, dot_phys_phys, prop_dot]
  have hmassK {X : List ℕ} (hx : X <:+: T) :
      dot MK (mom pK X) (mom pK X) = dot G (mom k X) (mom k X) := by
    simp only [MK, pK, mom_phys, dot_phys_phys]
    exact cutMass_chart hn G k hG hNull hCons X
      (fun r hr => word_range hW' r (List.mem_append_left _ (hx.sublist.subset hr)))
  have hRegK : CutReg MK pK I T := by
    intro X hX h2 hlt hne
    rw [hmassK hX]
    apply hReg X _ h2 _ hne
    · simpa only [← List.append_assoc, List.dropLast_concat] using hX
    · have hw : T.length + 1 = n := by simpa only [T, List.length_append, List.length_singleton] using hwordLen
      omega
  cases I with
  | nil => simp at hLenI
  | cons head tail =>
    have hresult := ym_amp_cut (S := S) hM hp he (node := 0) (k := root) hLenI
      (hmassF.symm ▸ hDen) ((hmassK hIT).symm ▸ hCut) hT h0T hr0 hIT hRegK
    rw [show contract head tail 0 T = pre ++ [0] ++ post from contract_sandwich hT] at hresult
    have hprod := sew_anchor H Q i j root pre (head :: tail) post hnd h0 hi
      (by simpa only [List.append_assoc] using hj)
    rw [hprod, hmassF] at hresult
    have hMom := pointSlots_mom hn k hCons (head :: tail) hIrange
    have hL : ∀ r ∈ (head :: tail) ++ [0], r = 0 ∨ (1 ≤ r ∧ r ≤ n) := by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact Or.inr (hIrange r h)
      · exact Or.inl (List.mem_singleton.mp h)
    have hR : ∀ r ∈ pre ++ [0] ++ post ++ [root], r = 0 ∨ (1 ≤ r ∧ r ≤ n) := by
      intro r hr
      by_cases h : r = 0
      · exact Or.inl h
      · exact Or.inr (word_range hW' r (by simp only [List.mem_append, List.mem_singleton, h, or_false] at hr ⊢; tauto))
    have hMNeg : pointSlots n k *ᵥ (-(mom Q (head :: tail))) = -(mom k (head :: tail)) := by
      rw [Matrix.mulVec_neg]
      exact congrArg Neg.neg hMom
    rw [projected_update_transport hn G k hG hNull hCons i 0 _ hL _ _ hMNeg,
      projected_update_transport hn G k hG hNull hCons 0 j _ hR _ _ hMom] at hresult
    have hgen : ymAmp MF pF eF (T ++ [root]) =
        rawYM n i j (pre ++ (head :: tail) ++ (post ++ [root])) := by
      unfold rawYM projectedTree
      rw [show T ++ [root] = pre ++ (head :: tail) ++ (post ++ [root]) by simp [T, List.append_assoc]]
      rfl
    rw [hgen] at hresult
    simpa only [ev, List.append_assoc] using (Contact.ringAt_iff ev).mp hresult

end
end PionProjection.Residues
