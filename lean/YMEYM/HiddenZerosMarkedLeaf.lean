import YMEYM.HiddenZerosMarkedTree

namespace PionProjection.HiddenZeros.Spine

def Marked.point {A : Type*} (t : Marked A) : A := (unpack t).1

def Marked.prefix {A : Type*} : Marked A → List A
  | .leaf _ => []
  | .left t _ _ => t.prefix
  | .middle l t _ => l.word ++ t.prefix
  | .right l m t => l.word ++ m.word ++ t.prefix

def Marked.suffix {A : Type*} : Marked A → List A
  | .leaf _ => []
  | .left t m r => t.suffix ++ m.word ++ r.word
  | .middle _ t r => t.suffix ++ r.word
  | .right _ _ t => t.suffix

theorem marked_word {A : Type*} (t : Marked A) :
    t.erase.word = t.prefix ++ t.point :: t.suffix := by
  induction t <;> simp_all [Marked.erase,Marked.prefix,Marked.suffix,Marked.point,
    unpack,Tree.word,List.append_assoc]

def selectLeaf {A : Type*} (t : Tree A) (i : Fin t.word.length) : Marked A :=
  match t with
  | .leaf a => .leaf a
  | .node l m r =>
    if hl : i.val < l.word.length then .left (selectLeaf l ⟨i,hl⟩) m r
    else if hm : i.val < l.word.length+m.word.length then
      .middle l (selectLeaf m ⟨i.val-l.word.length, by omega⟩) r
    else
      .right l m (selectLeaf r ⟨i.val-(l.word.length+m.word.length), by
        have := i.isLt; simp [Tree.word] at this; omega⟩)

theorem select_correct {A : Type*} (t : Tree A) (i : Fin t.word.length) :
    (selectLeaf t i).erase = t ∧ (selectLeaf t i).prefix.length = i.val := by
  induction t with
  | leaf a => have := i.isLt; simp [Tree.word] at this; simp [selectLeaf,Marked.erase,Marked.prefix]; omega
  | node l m r hl hm hr =>
    simp only [selectLeaf]
    split
    next h =>
      obtain ⟨he,hp⟩ := hl ⟨i,h⟩
      simp [Marked.erase,Marked.prefix,he,hp]
    next h =>
      split
      next h' =>
        obtain ⟨he,hp⟩ := hm ⟨i.val-l.word.length,by omega⟩
        simp [Marked.erase,Marked.prefix,he,hp]; omega
      next h' =>
        have hi := i.isLt
        simp [Tree.word] at hi
        obtain ⟨he,hp⟩ := hr ⟨i.val-(l.word.length+m.word.length),by omega⟩
        simp [Marked.erase,Marked.prefix,he,hp]; omega

theorem select_unique {A : Type*} (t : Marked A) (i : Fin t.erase.word.length)
    (hi : t.prefix.length = i.val) : selectLeaf t.erase i = t := by
  induction t with
  | leaf _ => rfl
  | left t m r ih =>
    have ht : t.prefix.length < t.erase.word.length := by rw [marked_word]; simp
    have h : i.val < t.erase.word.length := by simpa [Marked.prefix] using hi ▸ ht
    simp only [Marked.erase,selectLeaf,dif_pos h]
    exact congrArg (fun v => Marked.left v m r) (ih _ hi)
  | middle l t r ih =>
    have ht : t.prefix.length < t.erase.word.length := by rw [marked_word]; simp
    simp only [Marked.prefix,List.length_append] at hi
    have h : ¬i.val < l.word.length := by omega
    have h' : i.val < l.word.length+t.erase.word.length := by omega
    simp only [Marked.erase,selectLeaf,dif_neg h,dif_pos h']
    exact congrArg (fun v => Marked.middle l v r) (ih _ (by simp; omega))
  | right l m t ih =>
    simp only [Marked.prefix,List.length_append] at hi
    have h : ¬i.val < l.word.length := by omega
    have h' : ¬i.val < l.word.length+m.word.length := by omega
    simp only [Marked.erase,selectLeaf,dif_neg h,dif_neg h']
    exact congrArg (fun v => Marked.right l m v) (ih _ (by simp; omega))

end PionProjection.HiddenZeros.Spine
