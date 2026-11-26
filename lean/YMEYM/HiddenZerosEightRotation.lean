import YMEYM.HiddenZerosBase
import YMEYM.SourceCutCyclic

namespace PionProjection.HiddenZeros.Eight
open YMEYM
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def shifted (s : Fin 8 → Fin 8 → K) (d : Fin 8) (i j : Fin 8) := s (d+i) (d+j)

private theorem word (d : Fin 8) :
    (List.finRange 8).map (fun i => d+i) = (List.finRange 8).rotate d.val := by
  fin_cases d <;> decide

private theorem vecWord (d : Fin 8) :
    (List.finRange 8).map (fun i => leg K 8 (d+i)) =
    (vec K 8 (List.finRange 8)).rotate d.val := by
  rw [vec, ←List.map_rotate, ←word]
  rfl

theorem shiftedCharge (s : Fin 8 → Fin 8 → K) (d i : Fin 8) :
    charge 8 (shifted s d) i = charge 8 s (d+i) := by
  unfold charge shifted
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft d) (s (d+i))

theorem shiftData (s : Fin 8 → Fin 8 → K) (d : Fin 8) (hs : IsTable 8 s)
    (hr : Regular 8 s) :
    F 8 s = F 8 (shifted s d) ∧ IsTable 8 (shifted s d) ∧ Regular 8 (shifted s d) := by
  let f (i : Fin 8) := leg K 8 (d+i)
  have gram : ∀ i ∈ (Set.univ : Set (Fin 8)), ∀ j ∈ (Set.univ : Set (Fin 8)),
      form 8 s (f i) (f j) = form 8 (shifted s d) (leg K 8 i) (leg K 8 j) := by
    intro i _ j _
    simp only [f, form_leg, shifted]
  have root (i : Fin 8) : form 8 s (f i) (src K 8) =
      form 8 (shifted s d) (leg K 8 i) (src K 8) := by
    have z := shiftedCharge s d i
    rw [←tBlock_leg_eq_charge _ _, ←tBlock_leg_eq_charge _ _] at z
    simp only [ChiralAction.tBlock, CayleyTrees.total, List.sum_singleton] at z
    dsimp only [f]
    exact mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) z.symm
  have eq := GramTableDeterminacy256.treeSum_gram (form 8 s) (form 8 (shifted s d))
    f (leg K 8) Set.univ gram (src K 8) (src K 8) (fun i _ => root i)
    (List.finRange 8) (fun _ _ => Set.mem_univ _)
  change ChiralAction.treeSum _ _ ((List.finRange 8).map (fun i => leg K 8 (d+i))) = _ at eq
  rw [vecWord, SourceCutCyclic.treeSum_rotate] at eq
  refine ⟨eq, ⟨fun i j => hs.1 _ _, fun i => hs.2 _⟩, ?_⟩
  intro j hj
  have trans := GramTableDeterminacy256.regularWord_gram (form 8 s) (form 8 (shifted s d))
    f (leg K 8) Set.univ gram (cyc 8 j) (fun _ _ => Set.mem_univ _)
  apply trans.mp
  change DiskSource.RegularWord _ (((List.finRange 8).rotate j).map (fun i => leg K 8 (d+i)))
  rw [List.map_rotate, vecWord, List.rotate_rotate]
  have regular := hr ((d.val+j)%8) (Nat.mod_lt _ (by decide))
  have len : (vec K 8 (List.finRange 8)).length = 8 := by simp [vec]
  rw [← List.rotate_mod, len]
  simpa only [vec, cyc, List.map_rotate] using regular

theorem shiftRectangle (s : Fin 8 → Fin 8 → K) (c a : ℕ) (ha : a=3 ∨ a=4)
    (hr : Rectangle 8 s c a) : Rectangle 8 (shifted s (Fin.ofNat 8 c)) 0 a := by
  have e (i : Fin 8) : inArc 8 c a ((Fin.ofNat 8 c)+i) ↔ inArc 8 0 a i := by
    unfold inArc
    simp only [Fin.val_add, Fin.ofNat]
    have hi := i.isLt
    omega
  have f (i : Fin 8) : inArc 8 (c+a+1) (8-a-2) ((Fin.ofNat 8 c)+i) ↔
      inArc 8 (0+a+1) (8-a-2) i := by
    unfold inArc
    simp only [Fin.val_add, Fin.ofNat]
    obtain rfl | rfl := ha <;> have hi := i.isLt <;> omega
  exact ⟨fun i hi => (shiftedCharge s _ _).trans (hr.1 _ ((e i).2 hi)),
    fun i j hi hj => hr.2 _ _ ((e i).2 hi) ((f j).2 hj)⟩

end
end PionProjection.HiddenZeros.Eight
