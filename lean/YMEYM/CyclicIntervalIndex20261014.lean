import Mathlib

/-! Explicit finite cyclic interval indices. Repeated labels and momenta are not
part of the index and hence can never collapse position multiplicities. -/
set_option maxHeartbeats 0
set_option autoImplicit false

namespace YMEYM.CyclicSourceCounting20261014

/-- Ordered positive lengths with total h and exactly b entries. -/
abbrev Lengths (h b : ℕ) := {c : Composition h // c.length = b}

/-- A start in the position cycle, together with ordered positive lengths. -/
abbrev Index (h b : ℕ) := ZMod h × Lengths h b

def rotateComposition {h : ℕ} (n : ℕ) (c : Composition h) : Composition h where
  blocks := c.blocks.rotate n
  blocks_pos := by
    intro i hi
    exact c.blocks_pos ((List.mem_rotate).mp hi)
  blocks_sum := by
    rw [(List.rotate_perm _ _).sum_eq]
    exact c.blocks_sum

@[simp] theorem rotateComposition_blocks {h : ℕ} (n : ℕ) (c : Composition h) :
    (rotateComposition n c).blocks = c.blocks.rotate n := rfl

@[simp] theorem rotateComposition_length {h : ℕ} (n : ℕ) (c : Composition h) :
    (rotateComposition n c).length = c.length := List.length_rotate _ _

def rotateLengths {h b : ℕ} (n : ℕ) (c : Lengths h b) : Lengths h b :=
  ⟨rotateComposition n c.val, by simpa using c.property⟩

@[simp] theorem rotateLengths_blocks {h b : ℕ} (n : ℕ) (c : Lengths h b) :
    (rotateLengths n c).val.blocks = c.val.blocks.rotate n := rfl

theorem rotateLengths_add {h b : ℕ} (m n : ℕ) (c : Lengths h b) :
    rotateLengths n (rotateLengths m c) = rotateLengths (m + n) c := by
  apply Subtype.ext
  apply Composition.ext
  simp [List.rotate_rotate]

theorem rotateLengths_period {h b : ℕ} (c : Lengths h b) :
    rotateLengths b c = c := by
  apply Subtype.ext
  apply Composition.ext
  simpa [← c.property] using List.rotate_length c.val.blocks

/-- Length rotation with its explicit inverse. -/
def lengthRotation {h b : ℕ} (hb : 0 < b) : Lengths h b ≃ Lengths h b where
  toFun := rotateLengths 1
  invFun := rotateLengths (b - 1)
  left_inv c := by
    rw [rotateLengths_add, Nat.add_sub_of_le (by omega : 1 ≤ b)]
    exact rotateLengths_period c
  right_inv c := by
    rw [rotateLengths_add, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    exact rotateLengths_period c

/-- The length of the first block. It is positive for b>0. -/
def firstLength {h b : ℕ} (c : Lengths h b) : ℕ := c.val.blocks.headD 0

theorem lengths_nonempty {h b : ℕ} (hb : 0 < b) (c : Lengths h b) :
    c.val.blocks ≠ [] := by
  intro he
  have := c.property
  simp [Composition.length, he] at this
  omega

theorem firstLength_pos {h b : ℕ} (hb : 0 < b) (c : Lengths h b) :
    0 < firstLength c := by
  rcases List.exists_cons_of_ne_nil (lengths_nonempty hb c) with ⟨n, ns, he⟩
  simpa [firstLength, he] using c.val.blocks_pos (by simp [he] : n ∈ c.val.blocks)

/-- Rho shifts the start by the original first length and left-rotates lengths.
The inverse first restores lengths, then subtracts their restored first length. -/
def rho {h b : ℕ} (hb : 0 < b) : Index h b ≃ Index h b where
  toFun x := (x.1 + (firstLength x.2 : ZMod h), lengthRotation hb x.2)
  invFun x :=
    (x.1 - (firstLength ((lengthRotation hb).symm x.2) : ZMod h),
      (lengthRotation hb).symm x.2)
  left_inv x := by
    apply Prod.ext
    · simp
    · simp
  right_inv x := by
    apply Prod.ext
    · simp
    · simp

@[simp] theorem rho_start {h b : ℕ} (hb : 0 < b) (x : Index h b) :
    (rho hb x).1 = x.1 + (firstLength x.2 : ZMod h) := rfl

@[simp] theorem rho_lengths {h b : ℕ} (hb : 0 < b) (x : Index h b) :
    (rho hb x).2 = rotateLengths 1 x.2 := rfl

/-- The actual list of n consecutive cyclic positions beginning at s. -/
def consecutive {h : ℕ} (s : ZMod h) (n : ℕ) : List (ZMod h) :=
  (List.range n).map (fun a => s + (a : ZMod h))

/-- Actual interval lists. The next interval starts after the entire first one. -/
def intervalLists {h : ℕ} (s : ZMod h) : List ℕ → List (List (ZMod h))
  | [] => []
  | n :: ns => consecutive s n :: intervalLists (s + (n : ZMod h)) ns

@[simp] theorem intervalLists_length {h : ℕ} (s : ZMod h) (ns : List ℕ) :
    (intervalLists s ns).length = ns.length := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih => simp [intervalLists, ih]

@[simp] theorem consecutive_length {h : ℕ} (s : ZMod h) (n : ℕ) :
    (consecutive s n).length = n := by simp [consecutive]

theorem intervalLists_append {h : ℕ} (s : ZMod h) (ns ms : List ℕ) :
    intervalLists s (ns ++ ms) =
      intervalLists s ns ++ intervalLists (s + (ns.sum : ZMod h)) ms := by
  induction ns generalizing s with
  | nil => simp [intervalLists]
  | cons n ns ih => simp [intervalLists, ih, Nat.cast_add, add_assoc]

/-- The block list of the concrete finite start/composition index. -/
def blocks {h b : ℕ} (x : Index h b) : List (List (ZMod h)) :=
  intervalLists x.1 x.2.val.blocks

@[simp] theorem blocks_length {h b : ℕ} (x : Index h b) :
    (blocks x).length = b := by
  simpa [blocks, Composition.length] using x.2.property

/-- The total step of any length composition closes the actual position cycle. -/
theorem total_step_zero {h b : ℕ} (c : Lengths h b) :
    (c.val.blocks.sum : ZMod h) = 0 := by
  rw [c.val.blocks_sum]
  exact ZMod.natCast_self h

theorem blocks_rho {h b : ℕ} (hb : 0 < b) (x : Index h b) :
    blocks (rho hb x) = (blocks x).rotate 1 := by
  rcases List.exists_cons_of_ne_nil (lengths_nonempty hb x.2) with ⟨n, ns, he⟩
  have hsum : (n : ZMod h) + (ns.sum : ZMod h) = 0 := by
    simpa [he, Nat.cast_add] using total_step_zero x.2
  have hstart : x.1 + (n : ZMod h) + (ns.sum : ZMod h) = x.1 := by
    rw [add_assoc, hsum, add_zero]
  simp only [blocks, rho_start, rho_lengths, rotateLengths_blocks]
  rw [he]
  simp only [firstLength, he, List.headD_cons, List.rotate_cons_succ,
    List.rotate_zero]
  rw [intervalLists_append, hstart]
  simp [intervalLists]

/-- Iterated concrete rho equivalences, for finite sum reindexing. -/
def rhoPower {h b : ℕ} (hb : 0 < b) : ℕ → Index h b ≃ Index h b
  | 0 => Equiv.refl _
  | n + 1 => (rhoPower hb n).trans (rho hb)

theorem blocks_rhoPower {h b : ℕ} (hb : 0 < b) (a : ℕ) (x : Index h b) :
    blocks (rhoPower hb a x) = (blocks x).rotate a := by
  induction a with
  | zero => simp [rhoPower]
  | succ a ih =>
    change blocks (rho hb (rhoPower hb a x)) = (blocks x).rotate (a + 1)
    rw [blocks_rho, ih, List.rotate_rotate]

end YMEYM.CyclicSourceCounting20261014
