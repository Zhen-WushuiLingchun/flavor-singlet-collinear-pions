import YMEYM.HiddenZerosMarkedLeaf
import YMEYM.HiddenZerosMarkedCut

namespace PionProjection.HiddenZeros.Spine

def Corner.before {A : Type*} : Corner (Tree A) → List A
  | .left .. => []
  | .middle l _ => l.word
  | .right l m => l.word ++ m.word

def Corner.afterMark {A : Type*} : Corner (Tree A) → List A
  | .left m r => m.word ++ r.word
  | .middle _ r => r.word
  | .right .. => []

def beforePath {A : Type*} (path : List (Corner (Tree A))) : List A :=
  (path.map Corner.before).reverse.flatten

def afterPath {A : Type*} (path : List (Corner (Tree A))) : List A :=
  (path.map Corner.afterMark).flatten

@[simp] theorem beforePath_cons {A : Type*} (c : Corner (Tree A)) (p) :
    beforePath (c :: p) = beforePath p ++ c.before := by simp [beforePath]

@[simp] theorem afterPath_cons {A : Type*} (c : Corner (Tree A)) (p) :
    afterPath (c :: p) = c.afterMark ++ afterPath p := by simp [afterPath]

private theorem prefix_pack {A : Type*} (i : A) (p : List (Corner (Tree A))) :
    (pack i p).prefix = (p.map Corner.before).flatten := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (climb c (pack i p)).prefix = c.before ++ (p.map Corner.before).flatten
    cases c <;> simp [climb,Corner.before,Marked.prefix,ih]

private theorem suffix_pack {A : Type*} (i : A) (p : List (Corner (Tree A))) :
    (pack i p).suffix = (p.map Corner.afterMark).reverse.flatten := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (climb c (pack i p)).suffix = ((c.afterMark :: p.map Corner.afterMark).reverse).flatten
    cases c <;> simp [climb,Corner.afterMark,Marked.suffix,ih,List.append_assoc]

structure Diagram (A : Type*) where
  path : List (Corner (Tree A))
  branches : List (Tree A)
  deriving DecidableEq

def Diagram.cut {A : Type*} (d : Diagram A) : Cut A :=
  ⟨beforePath d.path, afterPath d.path, d.branches.map Tree.word⟩

def Valid {A : Type*} (w : List A) (d : Diagram A) : Prop :=
  3 ≤ d.branches.length ∧ d.branches.length % 2 = 1 ∧ d.cut.tail = w

def Diagram.mark {A : Type*} (d : Diagram A) (i : A) : Marked A := markedPath.symm (i,d.path)

@[simp] theorem mark_prefix {A : Type*} (d : Diagram A) (i : A) :
    (d.mark i).prefix = d.cut.before := by
  change (pack i d.path.reverse).prefix = beforePath d.path
  simp [prefix_pack,beforePath,List.map_reverse]

@[simp] theorem mark_suffix {A : Type*} (d : Diagram A) (i : A) :
    (d.mark i).suffix = d.cut.afterMark := by
  change (pack i d.path.reverse).suffix = afterPath d.path
  simp [suffix_pack,afterPath,List.map_reverse]

@[simp] theorem mark_point {A : Type*} (d : Diagram A) (i : A) : (d.mark i).point = i := by
  change (unpack (pack i d.path.reverse)).1 = i
  simp

theorem mark_erase {A : Type*} (d : Diagram A) (i : A) :
    (d.mark i).erase = attach d.path (.leaf i) := by
  change (pack i d.path.reverse).erase = _
  simp [erase_pack]

theorem marked_branch_word {A : Type*} (d : Diagram A) (i : A) :
    (d.mark i).erase.word = d.cut.around i := by simp [marked_word,Cut.around]

/-- The external ordering after detaching the unique quartic vertex incident to
the mark. Its other three edges are in the frozen left/middle/right order. -/
theorem boundary_step {A : Type*} (c : Corner (Tree A)) (d : Diagram A) :
    (Diagram.mk (c :: d.path) d.branches).cut.tail =
      c.afterMark ++ d.cut.tail ++ c.before := by
  simp [Diagram.cut,Cut.tail,List.append_assoc]

def Diagram.branchPol {A : Type*} (d : Diagram A) (tipPol : Bool) : Bool :=
  if d.cut.before.length % 2 = 0 then tipPol else !tipPol

end PionProjection.HiddenZeros.Spine
