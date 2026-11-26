import YMEYM.PureL6VertexCyclic20261019
import YMEYM.PlanarTreeCore20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-reroot-20261019/PureL6TreeRotation20261019.lean`.
Original SHA-256 `9c9ddfff80d0ab641f638919e42d26af0c2ef0877087dd228e7d4a8f2f6b56a2`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureL6Reroot20261019

open PlanarTreeCore20261015

noncomputable section

open scoped Classical BigOperators

variable {α : Type*}

def forestAppend : PlanarForest α→PlanarForest α→PlanarForest α
  | .nil,g => g
  | .cons t f,g => .cons t (forestAppend f g)

theorem forestAppend_nil : ∀f : PlanarForest α,forestAppend f .nil=f
  | .nil => rfl
  | .cons t f => congrArg (PlanarForest.cons t) (forestAppend_nil f)

theorem forestAppend_assoc : ∀f g h : PlanarForest α,
    forestAppend (forestAppend f g) h=forestAppend f (forestAppend g h)
  | .nil,_,_ => rfl
  | .cons t f,g,h => congrArg (PlanarForest.cons t) (forestAppend_assoc f g h)

theorem arity_forestAppend : ∀f g : PlanarForest α,arity (forestAppend f g)=arity f+arity g
  | .nil,_ => by simp [forestAppend,arity]
  | .cons t f,g => by simp only [forestAppend,arity,arity_forestAppend f g]; omega

theorem word_forestAppend : ∀f g : PlanarForest α,
    forestWord (forestAppend f g)=forestWord f++forestWord g
  | .nil,_ => rfl
  | .cons t f,g => by simp only [forestAppend,forestWord,word_forestAppend f g,List.append_assoc]

theorem blocks_forestAppend : ∀f g : PlanarForest α,
    childWords (forestAppend f g)=childWords f++childWords g
  | .nil,_ => rfl
  | .cons t f,g => by simp only [forestAppend,childWords,blocks_forestAppend f g,List.cons_append]

theorem admissible_forestAppend : ∀f g : PlanarForest α,
    AdmissibleForest f→AdmissibleForest g→AdmissibleForest (forestAppend f g)
  | .nil,_,_,hg => hg
  | .cons t f,g,hf,hg => ⟨hf.1,admissible_forestAppend f g hf.2 hg⟩

mutual

def mirrorTree : PlanarTree α→PlanarTree α
  | .leaf a => .leaf a
  | .node f => .node (mirrorForest f)

def mirrorForest : PlanarForest α→PlanarForest α
  | .nil => .nil
  | .cons t f => forestAppend (mirrorForest f) (.cons (mirrorTree t) .nil)

end

theorem mirrorForest_append : ∀f g : PlanarForest α,
    mirrorForest (forestAppend f g)=forestAppend (mirrorForest g) (mirrorForest f)
  | .nil,g => by simp only [forestAppend,mirrorForest,forestAppend_nil]
  | .cons t f,g => by simp only [forestAppend,mirrorForest,mirrorForest_append f g,forestAppend_assoc]

mutual

theorem mirrorTree_twice : ∀t : PlanarTree α,mirrorTree (mirrorTree t)=t
  | .leaf _ => rfl
  | .node f => by simp only [mirrorTree,mirrorForest_twice f]

theorem mirrorForest_twice : ∀f : PlanarForest α,mirrorForest (mirrorForest f)=f
  | .nil => rfl
  | .cons t f => by simp only [mirrorForest,mirrorForest_append,mirrorForest,forestAppend,
      mirrorTree_twice t,mirrorForest_twice f]

end

theorem mirrorTree_injective : Function.Injective (@mirrorTree α) :=
  fun _ _ eq => by simpa only [mirrorTree_twice] using congrArg mirrorTree eq

theorem mirrorForest_arity : ∀f : PlanarForest α,arity (mirrorForest f)=arity f
  | .nil => rfl
  | .cons t f => by simp only [mirrorForest,arity_forestAppend,arity,mirrorForest_arity f]

mutual

theorem mirrorTree_word : ∀t : PlanarTree α,leafWord (mirrorTree t)=(leafWord t).reverse
  | .leaf _ => by simp [mirrorTree,leafWord]
  | .node f => mirrorForest_word f

theorem mirrorForest_word : ∀f : PlanarForest α,forestWord (mirrorForest f)=(forestWord f).reverse
  | .nil => rfl
  | .cons t f => by simp only [mirrorForest,word_forestAppend,forestWord,List.append_nil,
      mirrorTree_word t,mirrorForest_word f,List.reverse_append]

end

mutual

theorem mirrorTree_admissible : ∀t : PlanarTree α,Admissible t→Admissible (mirrorTree t)
  | .leaf _,_ => trivial
  | .node f,ht => ⟨by simpa only [mirrorForest_arity] using ht.1,
      by simpa only [mirrorForest_arity] using ht.2.1,mirrorForest_admissible f ht.2.2⟩

theorem mirrorForest_admissible : ∀f : PlanarForest α,AdmissibleForest f→AdmissibleForest (mirrorForest f)
  | .nil,_ => trivial
  | .cons t f,hf => admissible_forestAppend _ _ (mirrorForest_admissible f hf.2)
      ⟨mirrorTree_admissible t hf.1,trivial⟩

end

def leftTurn (t c : PlanarTree α) : PlanarTree α := match t with
  | .leaf _ => c
  | .node .nil => c
  | .node (.cons u f) => leftTurn u (.node (forestAppend f (.cons c .nil)))

def rightTurn (t c : PlanarTree α) : PlanarTree α :=
  mirrorTree (leftTurn (mirrorTree t) (mirrorTree c))

theorem rightTurn_leaf (a : α) (c : PlanarTree α) : rightTurn (.leaf a) c=c := by
  simp only [rightTurn,mirrorTree,leftTurn,mirrorTree_twice]

theorem rightTurn_node_append (f : PlanarForest α) (c t : PlanarTree α) :
    rightTurn (.node (forestAppend f (.cons c .nil))) t=rightTurn c (.node (.cons t f)) := by
  simp only [rightTurn,mirrorTree,mirrorForest_append,mirrorForest,forestAppend,leftTurn]

theorem mirror_leftTurn (t c : PlanarTree α) :
    mirrorTree (leftTurn t c)=rightTurn (mirrorTree t) (mirrorTree c) := by
  simp only [rightTurn,mirrorTree_twice]

theorem mirror_rightTurn (t c : PlanarTree α) :
    mirrorTree (rightTurn t c)=leftTurn (mirrorTree t) (mirrorTree c) := by
  simp only [rightTurn,mirrorTree_twice]

theorem leftTurn_admissible : ∀t c : PlanarTree α,Admissible t→Admissible c→Admissible (leftTurn t c)
  | .leaf _,c,_,hc => by simpa only [leftTurn] using hc
  | .node .nil,c,_,hc => by simpa only [leftTurn] using hc
  | .node (.cons u f),c,ht,hc => by
    rw [leftTurn]
    apply leftTurn_admissible u _ ht.2.2.1
    refine ⟨?_,?_,admissible_forestAppend _ _ ht.2.2.2 ⟨hc,trivial⟩⟩
    · simpa only [arity_forestAppend,arity] using ht.1
    · simpa only [arity_forestAppend,arity] using ht.2.1

theorem leftTurn_word : ∀(t c : PlanarTree α) (ht : Admissible t) (b : α) (u : List α),
    leafWord t=b::u→leafWord (leftTurn t c)=u++leafWord c
  | .leaf a,c,_,b,u,hw => by
    simp only [leafWord,List.cons.injEq,List.nil_eq] at hw
    rcases hw with ⟨rfl,rfl⟩
    simp [leftTurn]
  | .node .nil,_,ht,_,_,_ => by have := ht.2.1; simp only [arity] at this; omega
  | .node (.cons t f),c,ht,b,u,hw => by
    have hp := (tree_bounds t ht.2.2.1).1
    obtain ⟨d,v,hv⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (show 0<(leafWord t).length by omega))
    have he : d=b ∧ v++forestWord f=u := by simpa only [leafWord,forestWord,hv,List.cons_append,List.cons.injEq] using hw
    rcases he with ⟨rfl,rfl⟩
    rw [leftTurn,leftTurn_word t _ ht.2.2.1 d v hv]
    simp only [leafWord,word_forestAppend,forestWord,List.append_nil,List.append_assoc]

theorem leftTurn_inverse : ∀(t c : PlanarTree α) (ht : Admissible t) (b : α) (u : List α),
    leafWord t=b::u→ rightTurn (leftTurn t c) (.leaf b)=rightTurn c t
  | .leaf a,c,_,b,u,hw => by
    simp only [leafWord,List.cons.injEq,List.nil_eq] at hw
    rcases hw with ⟨rfl,rfl⟩
    rw [leftTurn]
  | .node .nil,_,ht,_,_,_ => by have := ht.2.1; simp only [arity] at this; omega
  | .node (.cons t f),c,ht,b,u,hw => by
    have hp := (tree_bounds t ht.2.2.1).1
    obtain ⟨d,v,hv⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (show 0<(leafWord t).length by omega))
    have he : d=b ∧ v++forestWord f=u := by simpa only [leafWord,forestWord,hv,List.cons_append,List.cons.injEq] using hw
    rcases he with ⟨rfl,rfl⟩
    rw [leftTurn,leftTurn_inverse t _ ht.2.2.1 d v hv,rightTurn_node_append]

end

end YMEYM.PureL6Reroot20261019

