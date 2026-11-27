import YMEYM.Round8CopySoftModel
import YMEYM.ActualVectorNodeLinear
import YMEYM.TensorWardYM282
import YMEYM.ActualVectorCutSewing

set_option autoImplicit false
namespace PionProjection.Contact
noncomputable section
open YMEYM Matrix TensorGenerators275
variable {F σ : Type*} [Field F] [CharZero F] [Fintype σ] [DecidableEq σ]

private theorem metric_symmetric {G : Matrix σ σ F} (hG : G.IsSymm) : (DRFrame.drMetric G).IsSymm := by
  ext a b
  rcases a with a | (a|⟨⟩) <;> rcases b with b | (b|⟨⟩) <;>
    simp [Matrix.transpose_apply,DRFrame.drMetric,hG.apply]

private def gaugePol (k : ℕ → σ → F) (i j : ℕ) (S : Finset ℕ) (r : ℕ) :
    DRFrame.DRIndex σ → F :=
  if r=i ∨ r=j then DRFrame.anchor else if r∈S then DRFrame.phys (k r) + DRFrame.copy (k r) else DRFrame.copy (k r)

private theorem transverse (G : Matrix σ σ F) (k : ℕ → σ → F) (i j r : ℕ) :
    dot (DRFrame.drMetric G) (DRFrame.phys (k r)) (gaugePol k i j ∅ r)=0 := by
  unfold gaugePol
  split <;> simp only [Finset.notMem_empty,ite_false,DRFrame.dot_dr]
  all_goals change dot G _ 0 - dot G 0 _ + 0 * _ = 0
  all_goals rw [dot_zero_right,dot_zero_left,sub_self,zero_mul,zero_add]

theorem projected_eq_rooted_model (G : Matrix σ σ F) (hG : G.IsSymm) (k : ℕ → σ → F)
    (i j : ℕ) (W : List ℕ) (hnd : W.Nodup) (hi : i∈W) (hj : j∈W) (hij : i≠j)
    (hnull : ∀ r ∈ W, dot G (k r) (k r)=0) (hcons : mom k W=0)
    (hreg : ∀ r X, X <:+: W.rotate r → 2≤X.length → X.length+2≤W.length →
      dot G (mom k X) (mom k X)≠0) :
    ∃ w, (W ~r w++[j]) ∧ w.Nodup ∧ i∈w ∧
      projectedTree G k i j W =
        (CopySoftModel.numer ((2:F) • G) k (fun X => dot G (mom k X) (mom k X)) i w).2 := by
  classical
  obtain ⟨l,r,heq⟩ := List.append_of_mem hj
  let w := r++l
  have rot : W ~r w++[j] := by
    rw [heq]
    simpa only [w,List.append_assoc,List.singleton_append] using (List.isRotated_append (l:=l++[j]) (l':=r))
  obtain ⟨z,hz⟩ := rot
  have perm : W.Perm (w++[j]) := (List.rotate_perm W z).symm.trans (hz ▸ List.Perm.refl _)
  have hwfull : (w++[j]).Nodup := perm.nodup_iff.mp hnd
  have hw := (List.nodup_append.mp hwfull).1
  have hjw : j∉w := fun m => (List.nodup_append.mp hwfull).2.2 j m j (by simp) rfl
  have hiw : i∈w := by simpa [hij] using perm.subset hi
  refine ⟨w,⟨z,hz⟩,hw,hiw,?_⟩
  let M := DRFrame.drMetric G
  let p := fun r => DRFrame.phys (k r)
  let e := gaugePol k i j
  have hM : M.IsSymm := metric_symmetric hG
  have hk : ∀ r∈W, dot M (p r) (p r)=0 := fun r h => (phys_pair G _ _).trans (hnull r h)
  have hc : mom p W = 0 := by
    rw [show mom p W = DRFrame.phys (mom k W) from phys_mom k W,hcons]
    funext x; cases x <;> rfl
  have hregM : ∀ r X, X <:+: W.rotate r → 2≤X.length → X.length+2≤W.length →
      dot M (mom p X) (mom p X) ≠ 0 := by
    intro r X h h₂ h₃
    simpa only [M,p,phys_mom,phys_pair] using hreg r X h h₂ h₃
  have hrot := ActualVectorCyclic283.ymAmp_rotate hM p (e ∅) W hk
    (fun r _ => transverse G k i j r) hc hregM z
  rw [hz] at hrot
  have hpcons : mom p (w++[j]) = 0 := by
    rw [← hz,ActualVectorCyclic283.mom_rotate,hc]
  have hr (X : List ℕ) (hx : X <:+: w) (hlen : 2≤X.length) (hshort : X.length<w.length) :
      dot M (mom p X) (mom p X) ≠ 0 := by
    apply hregM z X _ hlen
    · have h := perm.length_eq; simp only [List.length_append,List.length_singleton] at h; omega
    · rw [hz]; exact hx.trans (List.prefix_append _ _).isInfix
  let U := w.toFinset.erase i
  have shift (S : Finset ℕ) (hS : S ⊆ U) :
      ymAmp M p (e S) (w++[j]) = ymAmp M p (e ∅) (w++[j]) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih =>
      have haU := hS (Finset.mem_insert_self a S)
      obtain ⟨hai,haw⟩ := Finset.mem_erase.mp haU
      have haW : a∈w := List.mem_toFinset.mp haw
      have haj : a≠j := fun h => hjw (h ▸ haW)
      have hiS := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      let f := ActualVectorNodeLinear.ymNodeFunctional M p (e S) a j w hw haW (Ne.symm haj)
      have hward : f (p a)=0 := TensorWardYM282.ymAmp_ward_body hM p (e S) w j a
        (List.count_eq_one_of_mem hw haW) haj
        (fun x hx => hk x (perm.symm.subset (List.mem_append_left _ hx))) (hk j hj)
        (by simpa only [e,gaugePol,or_true,ite_true] using transverse G k i j j) hpcons hr
      have heqS : e (insert a S) = Function.update (e S) a (p a+e S a) := by
        funext x
        by_cases hx : x=a
        · subst x; simp [e,p,gaugePol,hai,haj,ha]
        · simp [e,gaugePol,hx]
      rw [heqS]
      change f (p a+e S a) = _
      rw [f.map_add,hward,zero_add]
      simpa [f,ActualVectorNodeLinear.ymNodeFunctional_apply,Function.update_eq_self] using hiS
  have hproj : projectedTree G k i j W = ymAmp M p (e ∅) W := by
    unfold projectedTree
    congr 1
  rw [hproj,← hrot,← shift U (Finset.Subset.refl U),ymAmp_append_singleton]
  have ej : e U j = DRFrame.anchor := by simp [e,gaugePol]
  have hb : numer M p (e U) w = numer M p (CopySoftModel.pol k i) w := by
    apply ActualVectorCutSewing.numer_congr_on_word _ _ _ _ _ _ (fun _ _ => rfl)
    intro x hx
    have hxj : x≠j := fun h => hjw (h ▸ hx)
    by_cases hxi : x=i <;> simp [e,gaugePol,CopySoftModel.pol,CopySoftModel.embed_letter,hxi,hxj,U,hx]
  rw [ej,hb,CopySoftModel.numer_eq_actual k i G w hw,CopySoftModel.anchor_pairing]

end
end PionProjection.Contact
