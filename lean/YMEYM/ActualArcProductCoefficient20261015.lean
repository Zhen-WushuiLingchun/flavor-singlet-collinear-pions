import YMEYM.ActualJetTraceWords20261014
import YMEYM.ArcWordVertex20261015
import YMEYM.ActualFourierArcCoefficients20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.ArcTraceAssembly20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CurrentPositionDictionary20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.CyclicPositionDerivation20261014
import YMEYM.JetFourierEvaluation20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.SquarefreeTraceCongruence20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualArcProductCoefficient20261015.lean`.
Original SHA-256 `72a6aa0b83dc70774f2c7f76316c2ca180afdb9efcb09ecaf3b12f53218252a6`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ActualArcProductCoefficient20261015

open MvPolynomial
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.CyclicPositionDerivation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.JetFourierEvaluation20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.ActualCurrentTraceBridge20261014
open YMEYM.ArcOddSplits20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.CyclicCurrentTraceAssembly20261014 (Choices ProperLen SlotCoeff choiceTotal choiceWeight
  slotProduct currentProduct arcSlot MatrixCoeffBelow choiceTotal_cons sum_choices_succ
  currentProduct_coeffBelow matrixCoeffBelow_of_proper arcSlot_zero_constant slotProduct_entry
  topDegree)

noncomputable section

variable {R ι : Type*} [CommRing R] {h : ℕ} [NeZero h]

section Arc

theorem pathWord_add {α : Type*} (label : Fin h → α) (i : Fin h) (a b : ℕ) :
    pathWord label i (a + b) = pathWord label i a ++ pathWord label (advance i a) b := by
  induction a generalizing i with
  | zero => simp [advance_zero]
  | succ a ih =>
    have hadv : advance (advance i 1) a = advance i (a + 1) := by
      rw [← advance_add, Nat.add_comm]
    rw [Nat.add_right_comm, pathWord_succ, ih, pathWord_succ, List.cons_append, hadv]

theorem pathWord_take {α : Type*} (label : Fin h → α) (i : Fin h) {ell m : ℕ} (hle : ell ≤ m) :
    (pathWord label i m).take ell = pathWord label i ell := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pathWord_add]
  exact List.take_left' (pathWord_length _ _ _)

theorem pathWord_drop {α : Type*} (label : Fin h → α) (i : Fin h) {ell m : ℕ} (hle : ell ≤ m) :
    (pathWord label i m).drop ell = pathWord label (advance i ell) (m - ell) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pathWord_add, List.drop_left' (pathWord_length _ _ _), Nat.add_sub_cancel_left]

theorem pathWord_ne_nil {α : Type*} (label : Fin h → α) (i : Fin h) {m : ℕ} (hm : 0 < m) :
    pathWord label i m ≠ [] := by
  intro he
  have := congrArg List.length he
  simp only [pathWord_length, List.length_nil] at this
  omega

theorem arc_block_of_mem_splits {i : Fin h} {m : ℕ} {p : List (List (Fin h))}
    (hp : p ∈ splits (pathWord id i m)) {u : List (Fin h)} (hu : u ∈ p) :
    ∃ s : Fin h, u = pathWord id s u.length := by
  have hinf : u <:+: pathWord id i m := (flatten_of_mem_splits hp).1 ▸ List.infix_of_mem_flatten hu
  obtain ⟨pre, suf, he⟩ := hinf
  have hlen := congrArg List.length he
  simp only [List.length_append, pathWord_length] at hlen
  have hd := congrArg (List.drop pre.length) he
  rw [List.append_assoc, List.drop_left' rfl, pathWord_drop id i (by omega)] at hd
  refine ⟨advance i pre.length, ?_⟩
  have ht := congrArg (List.take u.length) hd
  rw [List.take_left' rfl, pathWord_take id _ (by omega)] at ht
  exact ht

end Arc

section Weights

theorem positionWeight_add (q : Fin h → R) (d e : Fin h →₀ ℕ) :
    positionWeight q (d + e) = positionWeight q d + positionWeight q e := by
  simp only [positionWeight, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem positionWeight_single (q : Fin h → R) (j : Fin h) :
    positionWeight q (Finsupp.single j 1) = q j := by
  simp [positionWeight, Finsupp.single_apply]

theorem positionWeight_pathDegree (q : Fin h → R) (i : Fin h) (m : ℕ) :
    positionWeight q (pathDegree i m) = ((pathWord id i m).map q).sum := by
  induction m generalizing i with
  | zero => simp [positionWeight]
  | succ m ih =>
    rw [pathDegree_succ, positionWeight_add, positionWeight_single, ih, pathWord_succ,
      List.map_cons, List.sum_cons]
    rfl

theorem blockMomentum_arc (omega : ι → Fin h → R) (i : Fin h) (m : ℕ) :
    blockMomentum omega (pathWord id i m) = fun mu => positionWeight (omega mu) (pathDegree i m) := by
  funext mu
  exact (positionWeight_pathDegree (omega mu) i m).symm

variable [Fintype ι]

theorem jetMultiplier_slotIndex (omega : ι → Fin h → R) (s : Slot ι) (d : Fin h →₀ ℕ) :
    jetMultiplier omega (slotIndex s) d = slotFreq s (fun mu => positionWeight (omega mu) d) := by
  cases s with
  | field => rw [slotIndex, jetMultiplier_zero]; rfl
  | first mu => rw [slotIndex, jetMultiplier_single]; rfl
  | second mu nu => rw [slotIndex, jetMultiplier_add, jetMultiplier_single, jetMultiplier_single]; rfl

end Weights

def endpointCoefficient (x : Fin h × Fin h → MvPolynomial (Fin h) R) : List (Fin h) → R
  | [] => 0
  | a :: w => (x (a, advance a (w.length + 1))).coeff (pathDegree a (w.length + 1))

theorem endpointCoefficient_arc (x : Fin h × Fin h → MvPolynomial (Fin h) R) (i : Fin h) {m : ℕ}
    (hm : 0 < m) : endpointCoefficient x (pathWord id i m) = (x (i, advance i m)).coeff (pathDegree i m) := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  rw [pathWord_succ, endpointCoefficient, pathWord_length]
  rfl

def blockProduct (Ω : List (Fin h) → ι → R) (j : List (Fin h) → R) (ss : List (Slot ι))
    (p : List (List (Fin h))) : R :=
  if p.length = ss.length then (List.zipWith (fun s w => slotFreq s (Ω w) * j w) ss p).prod else 0

section BlockProduct

variable (Ω : List (Fin h) → ι → R) (j : List (Fin h) → R)

theorem blockProduct_nil_nil : blockProduct Ω j [] [] = 1 := by simp [blockProduct]

theorem blockProduct_nil_cons (w : List (Fin h)) (p : List (List (Fin h))) :
    blockProduct Ω j [] (w :: p) = 0 := by simp [blockProduct]

theorem blockProduct_cons_nil (s : Slot ι) (ss : List (Slot ι)) :
    blockProduct Ω j (s :: ss) [] = 0 := by simp [blockProduct]

theorem blockProduct_cons_cons (s : Slot ι) (ss : List (Slot ι)) (w : List (Fin h))
    (p : List (List (Fin h))) :
    blockProduct Ω j (s :: ss) (w :: p) = slotFreq s (Ω w) * j w * blockProduct Ω j ss p := by
  unfold blockProduct
  by_cases hp : p.length = ss.length
  · simp [hp, List.zipWith_cons_cons, List.prod_cons]
  · simp [hp]

theorem splitSum_nil (i : Fin h) (m : ℕ) :
    ((splits (pathWord id i m)).map (blockProduct Ω j [])).sum = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [splits_nil, blockProduct_nil_nil]
  · rw [ite_eq_right hm]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hne := ne_nil_of_mem_splits (pathWord_ne_nil id i (Nat.pos_of_ne_zero hm)) hp
    obtain ⟨w, p, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact blockProduct_nil_cons Ω j w p

theorem splitSum_cons (s : Slot ι) (ss : List (Slot ι)) (i : Fin h) (m : ℕ) :
    ((splits (pathWord id i m)).map (blockProduct Ω j (s :: ss))).sum =
      ∑ ell ∈ Finset.range m, slotFreq s (Ω (pathWord id i (ell + 1))) * j (pathWord id i (ell + 1)) *
        ((splits (pathWord id (advance i (ell + 1)) (m - (ell + 1)))).map (blockProduct Ω j ss)).sum := by
  by_cases hm : m = 0
  · subst hm
    simp [splits_nil, blockProduct_cons_nil]
  rw [sum_splits_first_block _ _ (pathWord_ne_nil id i (Nat.pos_of_ne_zero hm)), pathWord_length]
  apply Finset.sum_congr rfl
  intro ell hell
  have hl := Finset.mem_range.mp hell
  rw [pathWord_take id i (by omega), pathWord_drop id i (by omega), ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  exact blockProduct_cons_cons Ω j s ss _ p

end BlockProduct

section Choices

def choiceSum {b : ℕ} (c : Fin b → SlotCoeff R h) (s : ZMod h) (m : ℕ) : R :=
  ∑ q : Choices h b, if choiceTotal q = m then choiceWeight c s q else 0

theorem choiceSum_zero (c : Fin 0 → SlotCoeff R h) (s : ZMod h) (m : ℕ) :
    choiceSum c s m = if m = 0 then 1 else 0 := by
  unfold choiceSum
  rw [Fintype.sum_unique]
  simp [choiceTotal, YMEYM.CyclicCurrentTraceAssembly20261014.choiceList, choiceWeight, eq_comm]

theorem choiceSum_succ {b : ℕ} (c : Fin (b + 1) → SlotCoeff R h) (s : ZMod h) (m : ℕ) :
    choiceSum c s m = ∑ n : ProperLen h, if n.val.val ≤ m then
      c 0 s n.val.val * choiceSum (fun a => c a.succ) (s + (n.val.val : ZMod h)) (m - n.val.val) else 0 := by
  unfold choiceSum
  rw [sum_choices_succ]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs with hn
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [choiceTotal_cons, choiceWeight, Fin.cons_zero, Fin.cons_succ]
    by_cases hq : choiceTotal q = m - n.val.val
    · rw [ite_eq_left (by omega), ite_eq_left hq]
    · rw [ite_eq_right (by omega), ite_eq_right hq, mul_zero]
  · apply Finset.sum_eq_zero
    intro q _
    rw [choiceTotal_cons, ite_eq_right (by omega)]

theorem sum_properLen (m : ℕ) (hm : m < h) (F : ℕ → R) :
    ∑ n : ProperLen h, (if n.val.val ≤ m then F n.val.val else 0) = ∑ ell ∈ Finset.range m, F (ell + 1) := by
  calc ∑ n : ProperLen h, (if n.val.val ≤ m then F n.val.val else 0)
      = ∑ n ∈ Finset.univ.filter (fun n : Fin h => 0 < n.val), (if n.val ≤ m then F n.val else 0) :=
        (Finset.sum_subtype (p := fun n : Fin h => 0 < n.val)
          (Finset.univ.filter (fun n : Fin h => 0 < n.val)) (fun x => by simp)
          (fun n : Fin h => if n.val ≤ m then F n.val else 0)).symm
    _ = ∑ n : Fin h, (if 0 < n.val ∧ n.val ≤ m then F n.val else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases h0 : 0 < n.val <;> simp [h0]
    _ = ∑ k ∈ Finset.range h, (if 0 < k ∧ k ≤ m then F k else 0) :=
        Fin.sum_univ_eq_sum_range (fun k => if 0 < k ∧ k ≤ m then F k else 0) h
    _ = ∑ ell ∈ Finset.range m, F (ell + 1) := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range h).filter (fun k => 0 < k ∧ k ≤ m) = Finset.Ico 1 (m + 1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [hf, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro ell _
        rw [Nat.add_comm]

theorem choiceSum_succ_range {b : ℕ} (c : Fin (b + 1) → SlotCoeff R h) (s : ZMod h) {m : ℕ}
    (hm : m < h) :
    choiceSum c s m = ∑ ell ∈ Finset.range m,
      c 0 s (ell + 1) * choiceSum (fun a => c a.succ) (s + ((ell + 1 : ℕ) : ZMod h)) (m - (ell + 1)) := by
  rw [choiceSum_succ]
  exact sum_properLen m hm (fun k => c 0 s k * choiceSum (fun a => c a.succ) (s + (k : ZMod h)) (m - k))

end Choices

section ZPathLemmas

local notation "ZPath" => YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree

theorem zpath_le_top (s : ZMod h) {m : ℕ} (hm : m ≤ h) : ZPath s m ≤ topDegree h := by
  have hadd := YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree_add s m (h - m)
  rw [Nat.add_sub_cancel' hm, YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree_full] at hadd
  rw [hadd]
  exact Finsupp.le_def.mpr (fun z => by simp [Finsupp.add_apply])

theorem zpath_inj (s : ZMod h) {a b : ℕ} (he : ZPath s a = ZPath s b) : a = b := by
  have := congrArg (fun d : ZMod h →₀ ℕ => ∑ z : ZMod h, d z) he
  simpa only [YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree_total] using this

end ZPathLemmas

section Actual

variable [Fintype ι]

variable (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))

local notation "current" => actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave

local notation "ZPath" => YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree

theorem actualSlotCoeff_arc (s : Slot ι) (i : Fin h) {ell : ℕ} (hell : 0 < ell) :
    actualSlotCoeff g ii half third coupling cutoff omega hreg (slotIndex s) (cycleEquiv h i) ell =
      slotFreq s (blockMomentum omega (pathWord id i ell)) *
        endpointCoefficient current (pathWord id i ell) := by
  rw [endpointCoefficient_arc _ i hell, blockMomentum_arc]
  simp only [actualSlotCoeff, Equiv.symm_apply_apply, jetMultiplier_slotIndex]

theorem actual_fourier_product_choiceSum (hhalf : 2 * half = 1) (ss : List (Slot ι))
    (i : Fin h) (m : ℕ) (hm : m < h) :
    (((ss.map fun s => actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s)).prod)
        i (advance i m)).coeff (pathDegree i m) =
      choiceSum (fun a : Fin ss.length =>
        actualSlotCoeff g ii half third coupling cutoff omega hreg (slotIndex (ss.get a))) (cycleEquiv h i) m := by
  set F := fun s => actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s) with hF
  set c := fun a : Fin ss.length =>
    actualSlotCoeff g ii half third coupling cutoff omega hreg (slotIndex (ss.get a)) with hc
  have hlist : ss.map F = List.ofFn (fun a => F (ss.get a)) := by
    calc ss.map F = (List.ofFn ss.get).map F := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn]; rfl
  have hcyc : cycleMatrix ((List.ofFn fun a => F (ss.get a)).prod) =
      currentProduct (fun a => cycleMatrix (F (ss.get a))) := by
    rw [YMEYM.CyclicCurrentTraceAssembly20261014.currentProduct, cycleMatrix_list_product, List.map_ofFn]
    rfl
  have hbelow : MatrixCoeffBelow (currentProduct fun a => cycleMatrix (F (ss.get a))) (slotProduct c) :=
    currentProduct_coeffBelow _ (fun a => arcSlot (c a)) (fun a => matrixCoeffBelow_of_proper
      (actual_fourier_proper_coefficients g ii half third coupling cutoff omega hreg hhalf _)
      (actual_fourier_zero_constant g ii half third coupling cutoff omega hreg _) (arcSlot_zero_constant _))
  rw [hlist]
  have key : (((List.ofFn fun a => F (ss.get a)).prod) i (advance i m)).coeff (pathDegree i m) =
      ((cycleMatrix ((List.ofFn fun a => F (ss.get a)).prod)) (cycleEquiv h i)
        (cycleEquiv h (advance i m))).coeff (pushDegree (pathDegree i m)) := by
    rw [cycleMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      cycleRename_coefficient]
  rw [key, hcyc, push_path,
    hbelow (cycleEquiv h i) (cycleEquiv h (advance i m)) _ (zpath_le_top _ (by omega))
      ((YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree_eq_top_iff _ m).not.mpr (by omega)),
    slotProduct_entry, MvPolynomial.coeff_sum]
  unfold choiceSum
  apply Finset.sum_congr rfl
  intro q _
  rw [cycle_advance]
  by_cases hq : choiceTotal q = m
  · rw [ite_eq_left hq, hq, ite_eq_left rfl, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · rw [ite_eq_right hq]
    split_ifs
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro he
      exact hq (zpath_inj _ he)
    · simp

theorem choiceSum_eq_splits (ss : List (Slot ι)) : ∀ (i : Fin h) (m : ℕ), m < h →
    choiceSum (fun a : Fin ss.length =>
        actualSlotCoeff g ii half third coupling cutoff omega hreg (slotIndex (ss.get a))) (cycleEquiv h i) m =
      ((splits (pathWord id i m)).map
        (blockProduct (blockMomentum omega) (endpointCoefficient current) ss)).sum := by
  induction ss with
  | nil =>
    intro i m _
    rw [choiceSum_zero, splitSum_nil]
  | cons s ss ih =>
    intro i m hm
    rw [choiceSum_succ_range _ _ hm, splitSum_cons]
    apply Finset.sum_congr rfl
    intro ell hell
    have hl := Finset.mem_range.mp hell
    rw [← cycle_advance]
    congr 1
    · exact actualSlotCoeff_arc g ii half third coupling cutoff omega hreg s i (by omega)
    · exact ih (advance i (ell + 1)) (m - (ell + 1)) (by omega)

theorem actual_fourier_product_splits (hhalf : 2 * half = 1) (ss : List (Slot ι))
    (i : Fin h) (m : ℕ) (hm : m < h) :
    (((ss.map fun s => actualFourierMatrix g ii half third coupling cutoff omega hreg (slotIndex s)).prod)
        i (advance i m)).coeff (pathDegree i m) =
      ((splits (pathWord id i m)).map
        (blockProduct (blockMomentum omega) (endpointCoefficient current) ss)).sum :=
  (actual_fourier_product_choiceSum g ii half third coupling cutoff omega hreg hhalf ss i m hm).trans
    (choiceSum_eq_splits g ii half third coupling cutoff omega hreg ss i m hm)

end Actual

end

end YMEYM.ActualArcProductCoefficient20261015

