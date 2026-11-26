import YMEYM.PlanarPartition20261015

/-! Independent inductive ordered trees and forests. Their validity, word,
height, and parity are defined without BG, vertices, or momenta. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical

namespace YMEYM.PlanarTreeCore20261015
open YMEYM.ArcOddSplits20261015
open YMEYM.PlanarPartition20261015
variable {α : Type*}
universe u

mutual
inductive PlanarTree (α : Type u) : Type u where
  | leaf (label : α)
  | node (children : PlanarForest α)
inductive PlanarForest (α : Type u) : Type u where
  | nil
  | cons (first : PlanarTree α) (rest : PlanarForest α)
end

mutual
def leafWord : PlanarTree α → List α
  | .leaf a => [a]
  | .node f => forestWord f
def forestWord : PlanarForest α → List α
  | .nil => []
  | .cons t f => leafWord t ++ forestWord f
end

def children : PlanarForest α → List (PlanarTree α)
  | .nil => []
  | .cons t f => t :: children f

def childWords : PlanarForest α → List (List α)
  | .nil => []
  | .cons t f => leafWord t :: childWords f

def arity : PlanarForest α → ℕ
  | .nil => 0
  | .cons _ f => arity f+1

mutual
def height : PlanarTree α → ℕ
  | .leaf _ => 1
  | .node f => forestHeight f+1
def forestHeight : PlanarForest α → ℕ
  | .nil => 0
  | .cons t f => max (height t) (forestHeight f)
end

mutual
def Admissible : PlanarTree α → Prop
  | .leaf _ => True
  | .node f => arity f%2=1 ∧ 3≤arity f ∧ AdmissibleForest f
def AdmissibleForest : PlanarForest α → Prop
  | .nil => True
  | .cons t f => Admissible t ∧ AdmissibleForest f
end

theorem childWords_map : ∀ (f : PlanarForest α), childWords f=(children f).map leafWord
  | .nil => rfl
  | .cons t f => by simp only [childWords,children,List.map_cons,childWords_map f]

theorem childWords_length : ∀ (f : PlanarForest α), (childWords f).length=arity f
  | .nil => rfl
  | .cons t f => by simp only [childWords,arity,List.length_cons,childWords_length f]

theorem forestWord_flatten : ∀ (f : PlanarForest α), (childWords f).flatten=forestWord f
  | .nil => rfl
  | .cons t f => by simp only [childWords,forestWord,List.flatten_cons,forestWord_flatten f]

theorem admissibleForest_iff : ∀ (f : PlanarForest α),
    AdmissibleForest f ↔ ∀ t ∈ children f, Admissible t
  | .nil => by simp [AdmissibleForest,children]
  | .cons t f => by simp [AdmissibleForest,children,admissibleForest_iff f]

theorem forestHeight_le_iff : ∀ (f : PlanarForest α) (n : ℕ),
    forestHeight f≤n ↔ ∀ t ∈ children f, height t≤n
  | .nil,n => by simp [forestHeight,children]
  | .cons t f,n => by simp [forestHeight,children,forestHeight_le_iff f n]

mutual
theorem tree_bounds : ∀ (t : PlanarTree α), Admissible t →
    1≤(leafWord t).length ∧ height t≤(leafWord t).length
  | .leaf a,_ => by simp [leafWord,height]
  | .node f,ht => by
    obtain ⟨ho,h3,hf⟩ := ht
    obtain ⟨hc,hh⟩ := forest_bounds f hf
    simp only [leafWord,height]
    constructor <;> omega
theorem forest_bounds : ∀ (f : PlanarForest α), AdmissibleForest f →
    arity f≤(forestWord f).length ∧ forestHeight f+arity f≤(forestWord f).length+1
  | .nil,_ => by simp [arity,forestWord,forestHeight]
  | .cons t f,hf => by
    obtain ⟨ht,hh⟩ := hf
    obtain ⟨hp,hs⟩ := tree_bounds t ht
    obtain ⟨hc,hm⟩ := forest_bounds f hh
    simp only [arity,forestWord,List.length_append,forestHeight]
    constructor
    · omega
    · rw [Nat.max_def]
      split <;> omega
end

mutual
theorem tree_parity : ∀ (t : PlanarTree α), Admissible t → (leafWord t).length%2=1
  | .leaf a,_ => by simp [leafWord]
  | .node f,ht => by
    obtain ⟨ho,h3,hf⟩ := ht
    exact (forest_parity f hf).trans ho
theorem forest_parity : ∀ (f : PlanarForest α), AdmissibleForest f →
    (forestWord f).length%2=arity f%2
  | .nil,_ => by simp [forestWord,arity]
  | .cons t f,hf => by
    have ht := tree_parity t hf.1
    have hh := forest_parity f hf.2
    simp only [forestWord,List.length_append,arity]
    omega
end

theorem childWords_nonempty (f : PlanarForest α) (hf : AdmissibleForest f) :
    ∀ b ∈ childWords f, b≠[] := by
  intro b hb
  rw [childWords_map] at hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  have hp := (tree_bounds t ((admissibleForest_iff f).mp hf t ht)).1
  exact List.ne_nil_of_length_pos (by omega)

theorem childWords_odd (f : PlanarForest α) (hf : AdmissibleForest f) :
    ∀ b ∈ childWords f, b.length%2=1 := by
  intro b hb
  rw [childWords_map] at hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  exact tree_parity t ((admissibleForest_iff f).mp hf t ht)

theorem root_partition (f : PlanarForest α) (hf : Admissible (.node f)) :
    childWords f ∈ oddSplits (forestWord f) := by
  obtain ⟨ho,h3,hv⟩ := hf
  apply mem_oddSplits.mpr
  exact ⟨mem_splits_of_flatten _ _ (forestWord_flatten f) (childWords_nonempty f hv),
    by simpa only [childWords_length] using ho,
    by simpa only [childWords_length] using h3,childWords_odd f hv⟩

end YMEYM.PlanarTreeCore20261015
