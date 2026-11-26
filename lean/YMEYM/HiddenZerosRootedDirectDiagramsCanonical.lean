import YMEYM.HiddenZerosRootedCuts

/-! Canonical cyclic source cuts bearing a marked singleton. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM SourceCyclicTrees QTDSQuarticTreeSum237 QTDSQuarticRecursion131
open scoped Classical

noncomputable section

def directCutValue {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (B : LinearMap.BilinForm K V) (P tip : V) (A M : List V → K)
    (j : ℕ) (p : List (List V)) : K :=
  if [tip] ∈ p then
    let pos := altPattern (decide (j % 2 = 0)) p.length
    wVertex (p.map (ChiralAction.tBlock B P)) pos * polProd A M p pos
  else 0

private theorem canonical_direct_cuts {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [DecidableEq V]
    (B : LinearMap.BilinForm K V) (P tip : V) (A M : List V → K) (w : List V) :
    ((List.range w.length).map fun j =>
      ((ChiralAction.srcSplits (w.rotate j)).map fun p =>
        (1 / (p.length : K)) * directCutValue B P tip A M j p).sum).sum =
      ∑ c ∈ canonSet w, directCutValue B P tip A M c.1 c.2 := by
  refine (sum_presentations w _).trans (Finset.sum_congr rfl fun c hc => ?_)
  obtain ⟨odd, even, enough⟩ := canon_blocks hc
  have nz : (c.2.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have rotations (j : ℕ) (hj : j ∈ Finset.range c.2.length) :
      (1 / ((c.2.rotate j).length : K)) *
        directCutValue B P tip A M (c.1 + off c.2 j) (c.2.rotate j) =
      (1 / (c.2.length : K)) * directCutValue B P tip A M c.1 c.2 := by
    have hm : [tip] ∈ c.2.rotate j ↔ [tip] ∈ c.2 := (List.rotate_perm _ _).mem_iff
    by_cases mark : [tip] ∈ c.2
    · have hrot := hm.mpr mark
      have hoff := off_mod_two c.2 odd (Finset.mem_range.mp hj).le
      have hpar : decide ((c.1 + off c.2 j) % 2 = 0) =
          altBit (decide (c.1 % 2 = 0)) j := by
        rw [show (c.1 + off c.2 j) % 2 = (c.1 + j) % 2 by omega]
        exact decide_parity c.1 0 (by decide) j
      simp only [directCutValue, mark, hrot, ite_true]
      rw [hpar, List.length_rotate, ← altPattern_rotate _ even, List.map_rotate,
        wVertex_rotate _ _ (by rw [List.length_map, length_altPattern]),
        polProd_rotate _ _ _ _ (by rw [length_altPattern])]
    · simp [directCutValue, mark]
  refine (Finset.sum_congr rfl rotations).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel nz,
    one_mul]

private theorem basis_leg_inj (K : Type*) [Field K] (r : ℕ) :
    Function.Injective (leg K r) := by
  intro a b eq
  by_contra h
  have e := congrFun eq a
  simp [leg, h] at e

private theorem marked_mem_mapped {K : Type*} [Field K] {r : ℕ} (i : Fin r)
    (p : List (List (Fin r))) :
    [leg K r i] ∈ p.map (vec K r) ↔ [i] ∈ p := by
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    have hl : b.length = 1 := by
      simpa only [vec, List.length_map, List.length_singleton] using congrArg List.length e
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    have eq : leg K r a = leg K r i := (List.cons.inj e).1
    simpa only [basis_leg_inj K r eq] using hb
  · intro h
    exact List.mem_map.mpr ⟨[i], h, rfl⟩

private theorem marked_cyclic_word (r : ℕ) (i : Fin r) :
    cyc r i.val = i :: (cyc r i.val).tail := by
  have h0 : 0 < (cyc r i.val).length := by
    have := i.isLt
    simp [cyc]
    omega
  have hd : ((cyc r i.val)[0]'h0).val = i.val := by
    simp [cyc, List.getElem_rotate, Nat.mod_eq_of_lt i.isLt]
  rcases e : cyc r i.val with _ | ⟨a, w⟩
  · simp [e] at h0
  · have ha : a = i := Fin.ext (by simpa only [e, List.getElem_cons_zero] using hd)
    simp [ha]

theorem marked_cyclic_vectors {K : Type*} [Field K] (r : ℕ) (i : Fin r) :
    vec K r (cyc r i.val) = leg K r i :: vec K r (cyc r i.val).tail :=
  congrArg (vec K r) (marked_cyclic_word r i)

theorem mark_not_mem_cyclic_vectors {K : Type*} [Field K] (r : ℕ) (i : Fin r) :
    leg K r i ∉ vec K r (cyc r i.val).tail := by
  have nd : (cyc r i.val).Nodup := (List.rotate_perm _ _).nodup_iff.mpr (List.nodup_finRange r)
  have hd := marked_cyclic_word r i
  have notin := (List.nodup_cons.mp (hd ▸ nd)).1
  intro h
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
  exact notin (basis_leg_inj K r eq ▸ ha)

/-- Keep just the cuts with the marked pion alone on the source vertex, and
then use each cyclic source cut once. This directly uses the frozen `directSum`. -/
theorem directSum_eq_canonical {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (i : Fin r) :
    directSum r s im i false =
      ∑ c ∈ canonSet (vec K r (cyc r i.val)),
        directCutValue (form r s) (src K r) (leg K r i)
          (fun w => (QTDSQuarticAction238.quarticCurrents (gmat r s) im w).1)
          (fun w => (QTDSQuarticAction238.quarticCurrents (gmat r s) im w).2) c.1 c.2 := by
  classical
  rw [← canonical_direct_cuts]
  have len : (vec K r (cyc r i.val)).length = r := by simp [vec, cyc]
  rw [len]
  unfold directSum
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have hmap : ChiralAction.srcSplits ((vec K r (cyc r i.val)).rotate j) =
      (ChiralAction.srcSplits ((cyc r i.val).rotate j)).map (List.map (vec K r)) := by
    unfold vec
    rw [← List.map_rotate, ChiralAction.srcSplits_map]
  rw [hmap, List.map_map, sum_filter_eq_sum_ite]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have hit := marked_mem_mapped (K := K) i p
  by_cases h : [i] ∈ p
  · have hh := hit.mpr h
    simp only [directCutValue, Function.comp_def, List.length_map, List.map_map, polProd_map,
      Bool.false_and, Bool.false_eq_true, ite_false, ite_true, h, hh, decide_true]
    rw [mul_assoc] <;> rfl
  · have hh : [leg K r i] ∉ p.map (vec K r) := fun hb => h (hit.mp hb)
    simp [directCutValue, h, hh]

end
end PionProjection.HiddenZeros.Spine
