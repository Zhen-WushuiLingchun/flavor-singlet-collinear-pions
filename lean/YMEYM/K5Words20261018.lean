import Mathlib

/-! Literal K5 word enumeration: four special permutations and the recursive
ordered shuffles of the unchanged hard tail. Sum separates POSITION labels;
no momentum, amplitude, phase weight or sewing identity is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.K5RetainedReference20261018

abbrev Special := Fin 4
abbrev Token (α : Type*) := Sum α Special

def hardTrace {α : Type*} : List (Token α) → List α
  | [] => []
  | .inl a :: w => a :: hardTrace w
  | .inr _ :: w => hardTrace w

def specialTrace {α : Type*} : List (Token α) → List Special
  | [] => []
  | .inl _ :: w => specialTrace w
  | .inr s :: w => s :: specialTrace w

def orderedShuffles {α : Type*} : List α → List Special → List (List (Token α))
  | [], S => [S.map Sum.inr]
  | h :: H, [] => [(h :: H).map Sum.inl]
  | h :: H, s :: S =>
      ((orderedShuffles H (s :: S)).map (Sum.inl h :: ·)) ++
      ((orderedShuffles (h :: H) S).map (Sum.inr s :: ·))
termination_by H S => H.length + S.length

def specialOrders : List (List Special) := ([0, 1, 2, 3] : List Special).permutations

/-- With H=[1,...,h-1], r=0 and inr s ↦ h+s, this is kernel.py words(h),
including its multiplicities. The h≥2 picture condition is external. -/
def k5Words {α : Type*} (r : α) (H : List α) : List (List (Token α)) :=
  specialOrders.flatMap fun S => (orderedShuffles H S).map (Sum.inl r :: ·)

theorem hardTrace_append {α : Type*} (v w : List (Token α)) :
    hardTrace (v ++ w) = hardTrace v ++ hardTrace w := by
  induction v with
  | nil => rfl
  | cons t v ih => cases t <;> simp only [List.cons_append, hardTrace, ih, List.cons_append]

theorem specialTrace_append {α : Type*} (v w : List (Token α)) :
    specialTrace (v ++ w) = specialTrace v ++ specialTrace w := by
  induction v with
  | nil => rfl
  | cons t v ih => cases t <;> simp only [List.cons_append, specialTrace, ih, List.cons_append]

@[simp] theorem hardTrace_map_hard {α : Type*} (H : List α) :
    hardTrace (H.map Sum.inl) = H := by induction H <;> simp_all [hardTrace]

@[simp] theorem specialTrace_map_hard {α : Type*} (H : List α) :
    specialTrace (H.map Sum.inl) = [] := by induction H <;> simp_all [specialTrace]

@[simp] theorem hardTrace_map_special {α : Type*} (S : List Special) :
    hardTrace (S.map (Sum.inr : Special → Token α)) = [] := by
  induction S <;> simp_all [hardTrace]

@[simp] theorem specialTrace_map_special {α : Type*} (S : List Special) :
    specialTrace (S.map (Sum.inr : Special → Token α)) = S := by
  induction S <;> simp_all [specialTrace]

theorem eq_map_special_of_hardTrace_nil {α : Type*} (w : List (Token α))
    (hw : hardTrace w = []) : w = (specialTrace w).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases t with
    | inl a => simp [hardTrace] at hw
    | inr s => simpa only [specialTrace, List.map_cons, List.cons.injEq, true_and] using ih hw

theorem eq_map_hard_of_specialTrace_nil {α : Type*} (w : List (Token α))
    (hw : specialTrace w = []) : w = (hardTrace w).map Sum.inl := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases t with
    | inl a => simpa only [hardTrace, List.map_cons, List.cons.injEq, true_and] using ih hw
    | inr s => simp [specialTrace] at hw

/-- Completeness, with no distinct-momentum or amplitude premise. -/
theorem mem_orderedShuffles {α : Type*} (H : List α) (S : List Special)
    (w : List (Token α)) :
    w ∈ orderedShuffles H S ↔ hardTrace w = H ∧ specialTrace w = S := by
  induction H generalizing S w with
  | nil =>
    simp only [orderedShuffles, List.mem_singleton]
    constructor
    · intro hw; subst w; simp
    · rintro ⟨hH, hS⟩
      rw [eq_map_special_of_hardTrace_nil w hH, hS]
  | cons a H ih =>
    induction S generalizing w with
    | nil =>
      simp only [orderedShuffles, List.mem_singleton]
      constructor
      · intro hw; subst w; simp [hardTrace, specialTrace]
      · rintro ⟨hH, hS⟩
        rw [eq_map_hard_of_specialTrace_nil w hS, hH]
    | cons s S ihS =>
      cases w with
      | nil => simp [orderedShuffles, hardTrace]
      | cons t w =>
        cases t <;>
          simp [orderedShuffles, List.mem_map, hardTrace, specialTrace, ih, ihS, and_assoc] <;>
          tauto

theorem mem_k5Words {α : Type*} (r : α) (H : List α) (w : List (Token α)) :
    w ∈ k5Words r H ↔ ∃ t, w = Sum.inl r :: t ∧
      hardTrace t = H ∧ (specialTrace t).Perm [0, 1, 2, 3] := by
  simp only [k5Words, List.mem_flatMap, specialOrders, List.mem_permutations,
    List.mem_map, mem_orderedShuffles]
  constructor
  · rintro ⟨S, hS, t, ⟨hH, htS⟩, rfl⟩
    exact ⟨t, rfl, hH, htS ▸ hS⟩
  · rintro ⟨t, rfl, hH, hS⟩
    exact ⟨specialTrace t, hS, t, ⟨hH, rfl⟩, rfl⟩

theorem orderedShuffles_nodup {α : Type*} (H : List α) (S : List Special) :
    (orderedShuffles H S).Nodup := by
  induction H generalizing S with
  | nil => simp [orderedShuffles]
  | cons a H ih =>
    induction S with
    | nil => simp [orderedShuffles]
    | cons s S ihS =>
      rw [orderedShuffles]
      apply List.Nodup.append
      · exact (ih (s :: S)).map (by intro v w h; exact List.cons.inj h |>.2)
      · exact ihS.map (by intro v w h; exact List.cons.inj h |>.2)
      · apply List.disjoint_left.mpr
        intro w hw hw'
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hw
        obtain ⟨z, _, hz⟩ := List.mem_map.mp hw'
        have he := hv.trans hz.symm
        cases List.cons.inj he |>.1

/-- Every raw K5 word is enumerated ONCE, even without a hard-label Nodup
assumption. Branches have distinct hard/special heads and special traces. -/
theorem k5Words_nodup {α : Type*} (r : α) (H : List α) : (k5Words r H).Nodup := by
  unfold k5Words
  apply List.nodup_flatMap.mpr
  constructor
  · intro S _
    exact (orderedShuffles_nodup H S).map (by intro v w h; exact List.cons.inj h |>.2)
  · have hp : specialOrders.Nodup := List.nodup_permutations _ (by decide)
    apply hp.imp
    intro S T hST
    apply List.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hw'
    have hzv : z = v := List.cons.inj he |>.2
    have hSv := (mem_orderedShuffles H S v).mp hv |>.2
    have hTz := (mem_orderedShuffles H T z).mp hz |>.2
    exact hST (hSv.symm.trans (hzv ▸ hTz))

/-- The exact hard-only interval is visible at a list position; it cannot
contain a special token. No target phase equality is encoded here. -/
def LinearBlock {α : Type*} (B : List α) (w : List (Token α)) : Prop :=
  ∃ pre post, w = pre ++ B.map Sum.inl ++ post

theorem hardTrace_linearBlock {α : Type*} (pre post : List (Token α)) (B : List α) :
    hardTrace (pre ++ B.map Sum.inl ++ post) =
      hardTrace pre ++ B ++ hardTrace post := by
  simp only [hardTrace_append, hardTrace_map_hard]

theorem specialTrace_linearBlock {α : Type*} (pre post : List (Token α)) (B : List α) :
    specialTrace (pre ++ B.map Sum.inl ++ post) = specialTrace pre ++ specialTrace post := by
  simp only [specialTrace_append, specialTrace_map_hard, List.append_nil]

end YMEYM.K5RetainedReference20261018
