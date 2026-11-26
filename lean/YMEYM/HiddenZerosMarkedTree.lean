import YMEYM.HiddenZerosSpine

namespace PionProjection.HiddenZeros.Spine

inductive Tree (A : Type*) where
  | leaf (x : A)
  | node (left middle right : Tree A)
  deriving DecidableEq

def Tree.word {A : Type*} : Tree A → List A
  | .leaf a => [a]
  | .node l m r => l.word ++ m.word ++ r.word

def graft {A : Type*} (c : Corner (Tree A)) (tip : Tree A) : Tree A :=
  let p := c.slots tip
  .node p.1 p.2.1 p.2.2

def attach {A : Type*} (outer : List (Corner (Tree A))) (tip : Tree A) : Tree A :=
  outer.foldl (fun b c => graft c b) tip

inductive Marked (A : Type*) where
  | leaf (x : A)
  | left (marked : Marked A) (m r : Tree A)
  | middle (l : Tree A) (marked : Marked A) (r : Tree A)
  | right (l m : Tree A) (marked : Marked A)
  deriving DecidableEq

def climb {A : Type*} : Corner (Tree A) → Marked A → Marked A
  | .left m r, t => .left t m r
  | .middle l r, t => .middle l t r
  | .right l m, t => .right l m t

def unpack {A : Type*} (t : Marked A) : A × List (Corner (Tree A)) :=
  match t with
  | .leaf i => (i,[])
  | .left t m r => let (i,p) := unpack t; (i,.left m r :: p)
  | .middle l t r => let (i,p) := unpack t; (i,.middle l r :: p)
  | .right l m t => let (i,p) := unpack t; (i,.right l m :: p)

def pack {A : Type*} (i : A) (p : List (Corner (Tree A))) : Marked A :=
  p.foldr climb (.leaf i)

@[simp] theorem unpack_climb {A : Type*} (c : Corner (Tree A)) (t : Marked A) :
    unpack (climb c t) = ((unpack t).1, c :: (unpack t).2) := by cases c <;> rfl

@[simp] theorem unpack_pack {A : Type*} (i : A) (p : List (Corner (Tree A))) :
    unpack (pack i p) = (i,p) := by
  induction p with
  | nil => rfl
  | cons c p ih => change unpack (climb c (pack i p)) = _; simp [ih]

@[simp] theorem pack_unpack {A : Type*} (t : Marked A) :
    pack (unpack t).1 (unpack t).2 = t := by
  induction t with
  | leaf i => rfl
  | left t m r ih => exact congrArg (fun h => Marked.left h m r) ih
  | middle l t r ih => exact congrArg (fun h => Marked.middle l h r) ih
  | right l m t ih => exact congrArg (fun h => Marked.right l m h) ih

/-- A path is recorded from the marked leaf out to the source. Its first element, when
present, is the unique pure vertex adjacent to the marked external leg. -/
def markedPath {A : Type*} : Marked A ≃ A × List (Corner (Tree A)) where
  toFun t := ((unpack t).1, (unpack t).2.reverse)
  invFun p := pack p.1 p.2.reverse
  left_inv t := by simp
  right_inv p := by cases p; simp

def Marked.erase {A : Type*} : Marked A → Tree A
  | .leaf i => .leaf i
  | .left t m r => .node t.erase m r
  | .middle l t r => .node l t.erase r
  | .right l m t => .node l m t.erase

theorem erase_climb {A : Type*} (c : Corner (Tree A)) (t : Marked A) :
    (climb c t).erase = graft c t.erase := by cases c <;> rfl

theorem erase_pack {A : Type*} (i : A) (p : List (Corner (Tree A))) :
    (pack i p).erase = attach p.reverse (.leaf i) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (climb c (pack i p)).erase = _
    simp only [erase_climb, ih, List.reverse_cons, attach, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

section Weight
variable {A K V : Type*} [CommMonoid K] [AddCommMonoid V]
variable (k : A → V) (vertexWeight : Bool → V → V → V → K)

def momentum (t : Tree A) : V := (t.word.map k).sum

@[simp] theorem momentum_node (l m r : Tree A) :
    momentum k (.node l m r) = momentum k l + momentum k m + momentum k r := by
  simp [momentum,Tree.word,List.map_append,List.sum_append,add_assoc]

def weight (b : Bool) : Tree A → K
  | .leaf _ => 1
  | .node l m r =>
    vertexWeight b (momentum k l) (momentum k m) (momentum k r) *
      weight b l * weight (!b) m * weight b r

def Corner.childPol {A : Type*} (c : Corner A) (b : Bool) : Bool :=
  match c with
  | .middle .. => !b
  | _ => b

/-- Substituting a subtree with the same total momentum preserves every ancestor
vertex; its weight is transported with the polarity of its actual slot. -/
theorem graft_substitution (c : Corner (Tree A)) (b : Bool) (t t' : Tree A) (w : K)
    (mom : momentum k t = momentum k t')
    (factor : weight k vertexWeight (c.childPol b) t = w * weight k vertexWeight (c.childPol b) t') :
    momentum k (graft c t) = momentum k (graft c t') ∧
    weight k vertexWeight b (graft c t) = w * weight k vertexWeight b (graft c t') := by
  cases c <;> simp only [graft, Corner.slots, Corner.childPol, momentum_node, weight] at * <;>
    rw [mom, factor] <;> constructor <;> first | rfl | ac_rfl

def finalPol {A : Type*} (outer : List (Corner A)) (root : Bool) : Bool :=
  outer.foldr (fun c b => c.childPol b) root

theorem attach_substitution (p : List (Corner (Tree A))) (b : Bool) (t t' : Tree A) (w : K)
    (mom : momentum k t = momentum k t')
    (factor : weight k vertexWeight (finalPol p b) t = w * weight k vertexWeight (finalPol p b) t') :
    momentum k (attach p t) = momentum k (attach p t') ∧
    weight k vertexWeight b (attach p t) = w * weight k vertexWeight b (attach p t') := by
  induction p generalizing t t' with
  | nil => exact ⟨mom,factor⟩
  | cons c p ih =>
    have step := graft_substitution k vertexWeight c (finalPol p b) t t' w mom factor
    exact ih _ _ step.1 step.2
end Weight

end PionProjection.HiddenZeros.Spine
