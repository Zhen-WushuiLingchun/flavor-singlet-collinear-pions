import YMEYM.HiddenZerosFrozen
import YMEYM.PionProjectionRational
import YMEYM.PionProjectionWords
import YMEYM.ChiralDegree

/-! Regular evaluation of the chiral source from the pairings and the proper hard channels. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM ChiralAction CayleyTrees
open scoped BigOperators

noncomputable section

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [CharZero K]

omit [CharZero K] in
private theorem regularNatural (ev : R →+* K) (n : ℕ) :
    RegularAt ev (n : FractionRing R) (n : K) := by
  simpa only [map_natCast] using regularAt_of_base (ev := ev) (n : R)

omit [CharZero K] in
private theorem regularFinsetSum {α : Type*} (ev : R →+* K) (s : Finset α)
    (x : α → FractionRing R) (a : α → K) (h : ∀ i ∈ s, RegularAt ev (x i) (a i)) :
    RegularAt ev (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using regularAt_zero (ev := ev)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem regularVertex (ev : R →+* K) (n : ℕ)
    (f : Fin n → FractionRing R) (g : Fin n → K) (h : ∀ i, RegularAt ev (f i) (g i)) :
    RegularAt ev (Vphi n f) (Vphi n g) := by
  unfold Vphi
  refine (((regularAt_one (ev := ev)).neg.pow _).div (regularNatural ev 12)
    (by norm_num)).mul ?_
  rw [oddGapSum_eq, oddGapSum_eq]
  apply regularFinsetSum
  intro p _
  exact (((h p.1).mul (h p.2.1)).mul (h p.2.2.1)).mul (h p.2.2.2)

variable {U V α : Type*} [AddCommGroup U] [Module (FractionRing R) U]
  [AddCommGroup V] [Module K V]

variable (ev : R →+* K) (G : LinearMap.BilinForm (FractionRing R) U) (B : LinearMap.BilinForm K V)
  (y : α → U) (x : α → V)
  (hpair : ∀ i j, RegularAt ev (G (y i) (y j)) (B (x i) (x j)))

include hpair

omit [CharZero K] in
theorem regularPairSum (a b : List α) :
    RegularAt ev (G (a.map y).sum (b.map y).sum) (B (a.map x).sum (b.map x).sum) := by
  induction a with
  | nil => simpa using (regularAt_zero (ev := ev))
  | cons i a ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    refine RegularAt.add ?_ ih
    clear ih
    induction b with
    | nil => simpa using (regularAt_zero (ev := ev))
    | cons j b ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using (hpair i j).add ih

omit [CharZero K] in
private theorem regularCharge (root : α) (a : List α) :
    RegularAt ev (tBlock G (y root) (a.map y)) (tBlock B (x root) (a.map x)) := by
  exact (regularNatural ev 2).mul (by
    simpa only [List.map_singleton, List.sum_singleton, total] using
      regularPairSum ev G B y x hpair a [root])

private theorem regularWeightedVertex (root : α) (p : List (List α)) :
    RegularAt ev (Vlist ((p.map (List.map y)).map (tBlock G (y root))))
      (Vlist ((p.map (List.map x)).map (tBlock B (x root)))) := by
  let Y := (p.map (List.map y)).map (tBlock G (y root))
  let X := (p.map (List.map x)).map (tBlock B (x root))
  have hY : p.length = Y.length := by simp [Y]
  have hX : p.length = X.length := by simp [X]
  change RegularAt ev (Vphi Y.length fun i => Y.getD i 0) (Vphi X.length fun i => X.getD i 0)
  rw [Vphi_cast hY, Vphi_cast hX]
  apply regularVertex
  intro i
  simp only [Fin.val_cast]
  dsimp only [Y, X]
  have hy : i.val < ((p.map (List.map y)).map (tBlock G (y root))).length := by simpa using i.isLt
  have hx : i.val < ((p.map (List.map x)).map (tBlock B (x root))).length := by simpa using i.isLt
  rw [List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hx]
  simp only [List.getElem_map]
  exact regularCharge ev G B y x hpair root p[i]

omit [CharZero K] in
private theorem regularCurrent (w : List α) (h3 : 3 ≤ w.length)
    (hnorm : prop B (w.map x) ≠ 0)
    (hreg : ∀ c : List α, c <:+: w → 3 ≤ c.length → c.length + 2 ≤ w.length →
      c.length % 2 = 1 → prop B (c.map x) ≠ 0) :
    RegularAt ev (curr G (w.map y)) (curr B (w.map x)) := by
  have hY : (w.map y).length ≠ 1 := by simpa only [List.length_map] using (show w.length ≠ 1 by omega)
  have hX : (w.map x).length ≠ 1 := by simpa only [List.length_map] using (show w.length ≠ 1 by omega)
  rw [curr_of_length_ne_one _ hY, curr_of_length_ne_one _ hX]
  exact (cayleyNumer_regular ev G B y x hpair w hreg).neg.div
    (regularPairSum ev G B y x hpair w w) hnorm

theorem regularSourceTree (root : α) (w : List α)
    (hreg : ∀ j < w.length, DiskSource.RegularWord B ((w.rotate j).map x)) :
    RegularAt ev (treeSum G (y root) (w.map y)) (treeSum B (x root) (w.map x)) := by
  classical
  unfold treeSum
  simp only [List.length_map, ← List.map_rotate, srcSplits_map, List.map_map]
  apply regularAt_list_sum
  intro j hj
  apply regularAt_list_sum
  intro p hp
  have hr := properOdd_of_regularWord B x _ (hreg j (List.mem_range.mp hj))
  obtain ⟨hflat, _, _, _, hodd⟩ := mem_srcSplits_iff.mp hp
  have hwgt : RegularAt ev (1 / (p.length : FractionRing R)) (1 / (p.length : K)) := by
    have h4 := (mem_srcSplits_iff.mp hp).2.2.1
    exact (regularAt_one (ev := ev)).div (regularNatural ev p.length)
      (Nat.cast_ne_zero.mpr (by omega))
  have hv := regularWeightedVertex ev G B y x hpair root p
  simp only [List.length_map, List.map_map, Function.comp_apply] at hv ⊢
  refine (hwgt.mul hv).mul (regularAt_list_prod _ _ _ ?_)
  intro b hb
  simp only [Function.comp_apply]
  have hbI : b <:+: w.rotate j := hflat ▸ List.infix_of_mem_flatten hb
  have hlen : b.length + 3 ≤ (w.rotate j).length := ChiralDegree.source_block_length hp hb
  by_cases h1 : b.length = 1
  · rw [curr_eq, curr_eq, ite_eq_left (by simpa using h1), ite_eq_left (by simpa using h1)]
    exact regularAt_one
  · have hO := hodd b hb
    have h3 : 3 ≤ b.length := by omega
    exact regularCurrent ev G B y x hpair b h3 (hr b hbI h3 (by omega) hO) fun c hc h3' hlen' hO' =>
      hr c (hc.trans hbI) h3' (by omega) hO'

end
end PionProjection.HiddenZeros

