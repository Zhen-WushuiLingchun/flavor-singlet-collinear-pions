import YMEYM.SubtreeFaceSupport20261005
import Mathlib.Data.List.TakeDrop

/-! Literal inclusive interval blocks of List.ofFn Q. -/
namespace YMEYM.HamiltonBlockDecomposition20261007

set_option autoImplicit false
noncomputable section
open YMEYM.HamiltonIntervalCriterion20261005

def intervalWidth {n : ℕ} (lo hi : Fin (n + 1)) : ℕ := hi.val - lo.val

def intervalPosition {n : ℕ} (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (i : Fin (intervalWidth lo hi + 1)) : Fin (n + 1) :=
  ⟨lo.val + i.val, by
    have hh := hi.isLt
    have hle : lo.val ≤ hi.val := hlohi
    have ii := i.isLt
    dsimp [intervalWidth] at ii
    omega⟩

def intervalPrefix {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A) (lo : Fin (n + 1)) : List A :=
  (List.ofFn Q).take lo.val

def intervalBlock {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) : List A :=
  List.ofFn (fun i => Q (intervalPosition lo hi hlohi i))

def intervalPostfix {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A) (hi : Fin (n + 1)) : List A :=
  (List.ofFn Q).drop (hi.val + 1)

theorem intervalBlock_eq_take_drop {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    intervalBlock Q lo hi hlohi =
      ((List.ofFn Q).drop lo.val).take (intervalWidth lo hi + 1) := by
  apply List.ext_getElem
  · simp only [intervalBlock, List.length_ofFn, List.length_take, List.length_drop]
    symm
    apply Nat.min_eq_left
    have hh := hi.isLt
    have hle : lo.val ≤ hi.val := hlohi
    dsimp [intervalWidth]
    omega
  · intro i hi₁ hi₂
    simp only [intervalBlock, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    congr 1

theorem ofFn_interval_decomposition {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    List.ofFn Q = intervalPrefix Q lo ++ intervalBlock Q lo hi hlohi ++ intervalPostfix Q hi := by
  rw [intervalBlock_eq_take_drop]
  unfold intervalPrefix intervalPostfix
  have hsum : lo.val + (intervalWidth lo hi + 1) = hi.val + 1 := by
    have hh : lo.val ≤ hi.val := hlohi
    dsimp [intervalWidth]
    omega
  rw [List.append_assoc, ← hsum, List.drop_take_append_drop, List.take_append_drop]

theorem intervalBlock_length {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    (intervalBlock Q lo hi hlohi).length = intervalWidth lo hi + 1 := by
  simp [intervalBlock]

theorem intervalBlock_nonempty {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) : intervalBlock Q lo hi hlohi ≠ [] := by
  intro h
  have hh := intervalBlock_length Q lo hi hlohi
  rw [h] at hh
  simp at hh

theorem mem_intervalBlock_iff {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) (a : A) :
    a ∈ intervalBlock Q lo hi hlohi ↔ ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q j = a := by
  rw [intervalBlock, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨intervalPosition lo hi hlohi i, ?_, ?_, rfl⟩
    · change lo.val ≤ lo.val + i.val
      omega
    · change lo.val + i.val ≤ hi.val
      have hh : lo.val ≤ hi.val := hlohi
      have ii := i.isLt
      dsimp [intervalWidth] at ii
      omega
  · rintro ⟨j, hjlo, hjhi, rfl⟩
    have jlo : lo.val ≤ j.val := hjlo
    have jhi : j.val ≤ hi.val := hjhi
    let i : Fin (intervalWidth lo hi + 1) := ⟨j.val - lo.val, by dsimp [intervalWidth]; omega⟩
    refine ⟨i, congrArg Q ?_⟩
    apply Fin.ext
    dsimp [intervalPosition, i]
    omega

theorem intervalBlock_pointSet {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a) :
    (intervalBlock Q lo hi hlohi).toFinset = V := by
  ext a
  rw [List.mem_toFinset, mem_intervalBlock_iff]
  constructor
  · rintro ⟨j, hjlo, hjhi, rfl⟩
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  · intro ha
    obtain ⟨j, rfl⟩ := hcover a ha
    obtain ⟨hjlo, hjhi⟩ := (hmem j).mp ha
    exact ⟨j, hjlo, hjhi, rfl⟩

theorem occupiesInterval_actual_block {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (hinterval : occupiesInterval Q V)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a) :
    ∃ lo hi : Fin (n + 1), ∃ hlohi : lo ≤ hi,
      List.ofFn Q = intervalPrefix Q lo ++ intervalBlock Q lo hi hlohi ++ intervalPostfix Q hi ∧
      intervalBlock Q lo hi hlohi ≠ [] ∧ (intervalBlock Q lo hi hlohi).toFinset = V := by
  obtain ⟨lo, hi, hlohi, hmem⟩ := hinterval
  exact ⟨lo, hi, hlohi, ofFn_interval_decomposition Q lo hi hlohi,
    intervalBlock_nonempty Q lo hi hlohi, intervalBlock_pointSet Q V lo hi hlohi hmem hcover⟩

theorem ofFn_coordinate_decomposition {A R : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (z : A → R) (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    List.ofFn (fun j => z (Q j)) =
      (intervalPrefix Q lo).map z ++ (intervalBlock Q lo hi hlohi).map z ++
        (intervalPostfix Q hi).map z := by
  simpa only [List.map_ofFn, Function.comp_def, List.map_append] using
    congrArg (List.map z) (ofFn_interval_decomposition Q lo hi hlohi)

def intervalTail {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) : List A :=
  List.ofFn (fun i : Fin (intervalWidth lo hi) => Q (intervalPosition lo hi hlohi i.succ))

theorem intervalPosition_zero {n : ℕ} (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    intervalPosition lo hi hlohi 0 = lo := by
  apply Fin.ext
  simp [intervalPosition]

theorem intervalBlock_cons_tail {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    intervalBlock Q lo hi hlohi = Q lo :: intervalTail Q lo hi hlohi := by
  simp only [intervalBlock, List.ofFn_succ, intervalPosition_zero, intervalTail]

theorem intervalTail_length {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    (intervalTail Q lo hi hlohi).length = intervalWidth lo hi := by
  simp [intervalTail]

theorem intervalPosition_injective {n : ℕ} (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    Function.Injective (intervalPosition lo hi hlohi) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change lo.val + i.val = lo.val + j.val at hh
  omega

theorem intervalBlock_nodup {A : Type*} {n : ℕ} (Q : Fin (n + 1) → A)
    (hQ : Function.Injective Q) (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi) :
    (intervalBlock Q lo hi hlohi).Nodup := by
  change (List.ofFn (fun i => Q (intervalPosition lo hi hlohi i))).Pairwise (· ≠ ·)
  apply List.pairwise_ofFn.mpr
  intro i j hij he
  have hh := intervalPosition_injective lo hi hlohi (hQ he)
  exact (ne_of_lt hij) hh

theorem intervalWidth_eq_card_sub_one {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a) :
    intervalWidth lo hi = V.card - 1 := by
  have hcard : V.card = intervalWidth lo hi + 1 := by
    rw [← intervalBlock_pointSet Q V lo hi hlohi hmem hcover,
      List.toFinset_card_of_nodup (intervalBlock_nodup Q hQ lo hi hlohi),
      intervalBlock_length]
  omega

theorem intervalPrefix_not_mem {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (lo hi : Fin (n + 1))
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi) :
    ∀ a ∈ intervalPrefix Q lo, a ∉ V := by
  intro a ha hva
  obtain ⟨i, hbound, he⟩ := List.mem_take_iff_getElem.mp ha
  have hil : i < lo.val := lt_of_lt_of_le hbound (Nat.min_le_left _ _)
  have hin : i < n + 1 := by
    have hh := lo.isLt
    omega
  let j : Fin (n + 1) := ⟨i, hin⟩
  have hqa : Q j = a := by simpa only [List.getElem_ofFn] using he
  have hleft := ((hmem j).mp (hqa.symm ▸ hva)).1
  change lo.val ≤ i at hleft
  omega

theorem intervalPostfix_not_mem {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (lo hi : Fin (n + 1))
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi) :
    ∀ a ∈ intervalPostfix Q hi, a ∉ V := by
  intro a ha hva
  obtain ⟨i, hbound, he⟩ := List.mem_drop_iff_getElem.mp ha
  have hin : hi.val + 1 + i < n + 1 := by
    simpa only [List.length_ofFn, Nat.add_comm] using hbound
  let j : Fin (n + 1) := ⟨hi.val + 1 + i, hin⟩
  have hqa : Q j = a := by simpa only [List.getElem_ofFn] using he
  have hright := ((hmem j).mp (hqa.symm ▸ hva)).2
  change hi.val + 1 + i ≤ hi.val at hright
  omega
/-- The literal inclusive block for the actual Cartesian subtree vertex set.
Its length minus one is exactly the subtree gap count. -/
theorem consecutive_subtree_actual_block
    (S : YMEYM.CartesianGapSectors20261005.GapShape) (hS : 0 < S.size)
    (Q : YMEYM.HamiltonPathDensity20261005.HamiltonPath S) (v : Fin (S.size - 1))
    (hconsecutive : YMEYM.SubtreeFaceSupport20261005.subtreeConsecutive S hS Q v) :
    let V := YMEYM.CartesianSubtreeIncidence20261005.subtreePointSet S hS
      (YMEYM.CartesianJacobian20261005.coordinatePath S v)
      ((YMEYM.CartesianIntervalUnits20261005.nonrootPaths_mem_iff S _).mp
        (YMEYM.CartesianJacobian20261005.coordinatePath_mem S v)).1
    ∃ lo hi : YMEYM.CartesianPairUnits20261005.PointIndex S, ∃ hlohi : lo ≤ hi,
      (∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi) ∧
      List.ofFn (fun j => Q j) =
        intervalPrefix (fun j => Q j) lo ++ intervalBlock (fun j => Q j) lo hi hlohi ++
          intervalPostfix (fun j => Q j) hi ∧
      intervalBlock (fun j => Q j) lo hi hlohi ≠ [] ∧
      (intervalBlock (fun j => Q j) lo hi hlohi).toFinset = V ∧
      intervalWidth lo hi =
        (YMEYM.CartesianJacobian20261005.subtreeShape S
          (YMEYM.CartesianJacobian20261005.coordinatePath S v)).size := by
  dsimp only
  obtain ⟨lo, hi, hlohi, hmem⟩ := hconsecutive
  refine ⟨lo, hi, hlohi, hmem, ofFn_interval_decomposition (fun j => Q j) lo hi hlohi,
    intervalBlock_nonempty (fun j => Q j) lo hi hlohi,
    intervalBlock_pointSet (fun j => Q j) _ lo hi hlohi hmem (fun a _ => Q.surjective a), ?_⟩
  rw [intervalWidth_eq_card_sub_one (fun j => Q j) Q.injective _ lo hi hlohi hmem
    (fun a _ => Q.surjective a),
    YMEYM.CartesianSubtreeIncidence20261005.subtreePointSet_card]
  simp only [YMEYM.CartesianSubtreeIncidence20261005.subtreePointCount,
    YMEYM.CartesianSubtreeIncidence20261005.subtreeGapCount, Nat.add_sub_cancel]
end
end YMEYM.HamiltonBlockDecomposition20261007