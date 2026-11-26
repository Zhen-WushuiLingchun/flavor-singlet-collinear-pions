import YMEYM.TensorWardYM282
import YMEYM.ActualVectorNodeLinear

/-! Gauge shifts of the actual rooted YM amplitude. Ward is applied to
the complete external word, retaining its actual proper denominators and
the last-leg transversality. No DR or target amplitude identity is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.WardShifts
noncomputable section
open Matrix TensorGenerators275 TensorWardYM282 ActualVectorNodeLinear
variable {K σ : Type*} [Field K] [Fintype σ]

theorem ymAmp_add_longitudinal {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (w : List ℕ) (l j : ℕ)
    (hnd : w.Nodup) (hj : j∈w) (hjl : j≠l)
    (hk : ∀ i∈w,dot G (p i) (p i)=0) (hkl : dot G (p l) (p l)=0)
    (hel : dot G (p l) (e l)=0) (hc : mom p (w++[l])=0)
    (hr : ∀ v : List ℕ,v <:+: w → 2≤v.length → v.length<w.length → dot G (mom p v) (mom p v)≠0) :
    ymAmp G p (Function.update e j (e j+p j)) (w++[l])=ymAmp G p e (w++[l]) := by
  let F := ymNodeFunctional G p e j l w hnd hj (Ne.symm hjl)
  have hw := ymAmp_ward_body hG p e w l j (List.count_eq_one_of_mem hnd hj) hjl hk hkl hel hc hr
  calc
    _ = F (e j+p j) := rfl
    _ = F (e j)+F (p j) := F.map_add _ _
    _ = ymAmp G p (Function.update e j (e j)) (w++[l])+0 := by rw [show F (p j)=0 from hw]; rfl
    _ = _ := by simp [Function.update_eq_self]

def along (p e : ℕ → σ → K) : List ℕ → ℕ → σ → K
  | [] => e
  | j::L => Function.update (along p e L) j (along p e L j+p j)

theorem along_apply (p e : ℕ → σ → K) (L : List ℕ) (i : ℕ) :
    along p e L i=e i+(L.count i : K) • p i := by
  induction L with
  | nil => simp [along]
  | cons j L ih =>
    by_cases h : i=j
    · subst j
      simp only [along,Function.update_self,ih,List.count_cons_self,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      abel
    · rw [along,Function.update_of_ne h,ih]
      simp [List.count_cons,h,Ne.symm h]

theorem along_last (p e : ℕ → σ → K) (L : List ℕ) (l : ℕ)
    (hL : ∀ j∈L,j≠l) : along p e L l=e l := by
  rw [along_apply,List.count_eq_zero.mpr (by
    intro hl
    exact hL l hl rfl),Nat.cast_zero,zero_smul,add_zero]

/-- An arbitrary finite collection of body-leg shifts. Their momenta are
those of the actual complete external word, not a reduced auxiliary word. -/
theorem ymAmp_along {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (w : List ℕ) (l : ℕ) (L : List ℕ)
    (hnd : w.Nodup) (hL : ∀ j∈L,j∈w ∧ j≠l)
    (hk : ∀ i∈w,dot G (p i) (p i)=0) (hkl : dot G (p l) (p l)=0)
    (hel : dot G (p l) (e l)=0) (hc : mom p (w++[l])=0)
    (hr : ∀ v : List ℕ,v <:+: w → 2≤v.length → v.length<w.length → dot G (mom p v) (mom p v)≠0) :
    ymAmp G p (along p e L) (w++[l])=ymAmp G p e (w++[l]) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have hj := hL j (by simp)
    have htail : ∀ j∈L,j∈w ∧ j≠l := fun j hj => hL j (List.mem_cons_of_mem _ hj)
    have hel' : dot G (p l) (along p e L l)=0 := by
      rw [along_last p e L l (fun j hj => (htail j hj).2)]
      exact hel
    rw [along,ymAmp_add_longitudinal hG p (along p e L) w l j hnd hj.1 hj.2 hk hkl hel' hc hr]
    exact ih htail

end
end YMEYM.PureYMDR20261018.WardShifts
