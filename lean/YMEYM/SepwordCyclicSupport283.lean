/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/sepword-half-parent-cut-283-20261002/SepwordCyclicSupport283.lean`.
Original SHA-256 `78481c20586c29146d92132a11cbeffd6e57a443325d41edc404ee83a26f41f4`. -/
import YMEYM.TensorGenerators275

/-!
Position based cyclic support.  A support is a nonempty single interval of
the actual cyclic word precisely when a rotation has one true run followed
by one nonempty false run.  No momentum map, distinct momentum premise, or
amplitude factorization enters these definitions or proofs.
-/
set_option autoImplicit false

namespace YMEYM.SepwordCyclicSupport283

def edge (x y : Bool) : ℕ := if x = y then 0 else 1

def walk (x : Bool) : List Bool → ℕ
  | [] => 0
  | y :: ys => edge x y + walk y ys

def endValue (x : Bool) : List Bool → Bool
  | [] => x
  | y :: ys => endValue y ys

def cyclicChanges : List Bool → ℕ
  | [] => 0
  | x :: xs => walk x (xs ++ [x])

/-- Actual cyclic contiguity, expressed by the membership tags of a word. -/
def CyclicBlock {α : Type*} (f : α → Bool) (W : List α) : Prop :=
  ∃ n m k : ℕ, 0 < m ∧ 0 < k ∧
    (W.rotate n).map f = List.replicate m true ++ List.replicate k false

@[simp] theorem edge_self (x : Bool) : edge x x = 0 := by simp [edge]

theorem walk_append (x : Bool) (U V : List Bool) :
    walk x (U ++ V) = walk x U + walk (endValue x U) V := by
  induction U generalizing x with
  | nil => simp [walk, endValue]
  | cons y U ih => simp [walk, endValue, ih, Nat.add_assoc]

theorem endValue_append (x : Bool) (U V : List Bool) :
    endValue x (U ++ V) = endValue (endValue x U) V := by
  induction U generalizing x with
  | nil => rfl
  | cons y U ih => exact ih y

theorem cyclicChanges_cons_append (x y : Bool) (U V : List Bool) :
    cyclicChanges ((x :: U) ++ (y :: V)) =
      walk x U + edge (endValue x U) y + walk y V + edge (endValue y V) x := by
  simp [cyclicChanges, walk_append, walk, Nat.add_assoc]

theorem cyclicChanges_append_comm (U V : List Bool) :
    cyclicChanges (U ++ V) = cyclicChanges (V ++ U) := by
  cases U with
  | nil => simp
  | cons x U =>
    cases V with
    | nil => simp
    | cons y V =>
      rw [cyclicChanges_cons_append, cyclicChanges_cons_append]
      omega

theorem cyclicChanges_rotate (W : List Bool) (n : ℕ) :
    cyclicChanges (W.rotate n) = cyclicChanges W := by
  induction n generalizing W with
  | zero => simp
  | succ n ih =>
    cases W with
    | nil => simp
    | cons x W =>
      rw [List.rotate_cons_succ, ih]
      simpa using cyclicChanges_append_comm W [x]

theorem walk_same_replicate_append (x : Bool) (n : ℕ) (V : List Bool) :
    walk x (List.replicate n x ++ V) = walk x V := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, walk, ih]

theorem walk_replicate_append (x y : Bool) (n : ℕ) (V : List Bool) :
    walk x (List.replicate (n + 1) y ++ V) = edge x y + walk y V := by
  simp [List.replicate_succ, walk, walk_same_replicate_append]

theorem cyclicChanges_two_runs (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    cyclicChanges (List.replicate m true ++ List.replicate k false) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change walk true ((List.replicate m true ++ List.replicate (k + 1) false) ++ [true]) = 2
  rw [List.append_assoc, walk_same_replicate_append, walk_replicate_append]
  simp [walk, edge]

theorem cyclicChanges_four_runs (m k n l : ℕ)
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (hl : 0 < l) :
    cyclicChanges (List.replicate m true ++ List.replicate k false ++
      List.replicate n true ++ List.replicate l false) = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  change walk true ((((List.replicate m true ++ List.replicate (k + 1) false) ++
    List.replicate (n + 1) true) ++ List.replicate (l + 1) false) ++ [true]) = 4
  simp only [List.append_assoc, walk_same_replicate_append, walk_replicate_append]
  simp [walk, edge]

theorem CyclicBlock.changes {α : Type*} {f : α → Bool} {W : List α}
    (h : CyclicBlock f W) : cyclicChanges (W.map f) = 2 := by
  obtain ⟨n, m, k, hm, hk, heq⟩ := h
  rw [List.map_rotate] at heq
  have hc := congrArg cyclicChanges heq
  rw [cyclicChanges_rotate, cyclicChanges_two_runs m k hm hk] at hc
  exact hc

theorem cyclicBlock_of_tags {α : Type*} (f : α → Bool) (U V : List α)
    (hm : 0 < U.length) (hk : 0 < V.length)
    (hU : U.map f = List.replicate U.length true)
    (hV : V.map f = List.replicate V.length false) : CyclicBlock f (U ++ V) := by
  exact ⟨0, U.length, V.length, hm, hk, by simp [hU, hV]⟩

end YMEYM.SepwordCyclicSupport283
