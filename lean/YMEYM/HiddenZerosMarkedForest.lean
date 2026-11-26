import YMEYM.HiddenZerosSourceZipper

namespace PionProjection.HiddenZeros.Spine
open YMEYM.SourceCyclicTrees

def Diagram.forest {A : Type*} (d : Diagram A) (i : A) : List (Tree A) :=
  if d.cut.before.isEmpty then (d.mark i).erase :: d.branches
  else d.branches ++ [(d.mark i).erase]

theorem forest_words {A : Type*} (d : Diagram A) (i : A) :
    (d.forest i).map Tree.word = (d.cut.presentation i).2 := by
  unfold Diagram.forest Cut.presentation
  split <;> simp [marked_branch_word,Diagram.cut]

theorem of_marked {A : Type*} (m : Marked A) (sides : List (Tree A)) :
    (Diagram.mk (markedPath m).2 sides).mark m.point = m := by
  exact markedPath.symm_apply_apply m

def locateTree {A : Type*} (t : Tree A) (idx : ℕ) (rest : List (Tree A)) : Diagram A :=
  if h : idx < t.word.length then ⟨(markedPath (selectLeaf t ⟨idx,h⟩)).2,rest⟩ else ⟨[],rest⟩

def decodeForest {A : Type*} (i : A) (j : ℕ) (f : List (Tree A)) : Diagram A :=
  if j = 0 then locateTree (f.headD (.leaf i)) 0 f.tail
  else
    let t := f.getLastD (.leaf i)
    locateTree t (t.word.length-j) f.dropLast

theorem decode_forest {A : Type*} (i : A) (d : Diagram A) :
    decodeForest i (d.cut.presentation i).1 (d.forest i) = d := by
  have hp : ((d.mark i).erase.word).length =
      d.cut.before.length + 1 + d.cut.afterMark.length := by
    rw [marked_branch_word]; simp [Cut.around]; omega
  have hbound : d.cut.before.length < (d.mark i).erase.word.length := by omega
  have pick := select_unique (d.mark i) ⟨d.cut.before.length,hbound⟩ (by simp)
  have path : (markedPath (d.mark i)).2 = d.path := by simp [Diagram.mark]
  have recover (k : ℕ) (e : k = d.cut.before.length) :
      ∀ hk : k < (d.mark i).erase.word.length,
        (markedPath (selectLeaf (d.mark i).erase ⟨k,hk⟩)).2 = d.path := by
    subst k; intro hk; rw [pick]; exact path
  unfold Diagram.forest Cut.presentation
  split
  next he =>
    have ez : d.cut.before = [] := List.isEmpty_iff.mp he
    have ek : 0 = d.cut.before.length := by simp [ez]
    simp only [decodeForest,ite_true,List.headD_cons,List.tail_cons]
    unfold locateTree
    have h0 : 0 < (d.mark i).erase.word.length := ek ▸ hbound
    rw [dif_pos h0]
    exact congrArg (fun p => Diagram.mk p d.branches) (recover _ ek _)
  next he =>
    have ek : (d.mark i).erase.word.length - (1 + d.cut.afterMark.length) =
        d.cut.before.length := by omega
    have hj : 1+d.cut.afterMark.length ≠ 0 := by omega
    simp only [decodeForest,if_neg hj,List.getLastD_concat,List.dropLast_concat]
    unfold locateTree
    rw [dif_pos (by simpa only [ek] using hbound)]
    exact congrArg (fun p => Diagram.mk p d.branches) (recover _ ek _)

theorem exists_mark_at {A : Type*} (t : Tree A) (i : A) (a b : List A) (h : t.word = a ++ i :: b) :
    ∃ m : Marked A, m.erase=t ∧ m.prefix=a ∧ m.point=i ∧ m.suffix=b := by
  let idx : Fin t.word.length := ⟨a.length, by simp [h]⟩
  let m := selectLeaf t idx
  obtain ⟨hm,hp⟩ := select_correct t idx
  change m.erase=t at hm
  change m.prefix.length = a.length at hp
  have whole : m.prefix ++ m.point :: m.suffix = a ++ i :: b := by rw [← marked_word,hm,h]
  obtain ⟨peq,rest⟩ := List.append_inj whole hp
  exact ⟨m,hm,peq,(List.cons.inj rest).1,(List.cons.inj rest).2⟩

private theorem cut_ext {A : Type*} {a b : Cut A} (p : a.before=b.before)
    (q : a.afterMark=b.afterMark) (r : a.sides=b.sides) : a=b := by
  cases a; cases b; congr

theorem forest_surjective {A : Type*} [DecidableEq A] (i : A) (w : List A)
    (c : Pres A) (hc : c ∈ canonSet (i :: w)) (f : List (Tree A))
    (hf : f.map Tree.word = c.2) :
    ∃ d : Diagram A, Valid w d ∧ d.cut.presentation i = c ∧ d.forest i = f := by
  obtain ⟨wire,hw,hshape,hpres⟩ := cut_surjective i w c hc
  subst c
  have make (t : Tree A) (sides : List (Tree A)) (ht : t.word = wire.around i)
      (ss : sides.map Tree.word = wire.sides) :
      ∃ d : Diagram A, Valid w d ∧ d.cut = wire ∧ (d.mark i).erase = t ∧ d.branches=sides := by
    obtain ⟨m,me,mp,mi,ms⟩ := exists_mark_at t i wire.before wire.afterMark ht
    let d := Diagram.mk (markedPath m).2 sides
    have md : d.mark i = m := by rw [← mi]; exact of_marked m sides
    have cut : d.cut = wire := by
      apply cut_ext
      · rw [← mark_prefix d i,md,mp]
      · rw [← mark_suffix d i,md,ms]
      · exact ss
    refine ⟨d,⟨?_,?_,by rw [cut,hw]⟩,cut,by rw [md,me],rfl⟩
    · have := hshape.1; simpa [← ss] using this
    · have := hshape.2.1; simpa [← ss] using this
  unfold Cut.presentation at hf
  split at hf
  next h =>
    cases f with
    | nil => simp at hf
    | cons t sides =>
      obtain ⟨ht,ss⟩ := List.cons.inj hf
      obtain ⟨d,hv,cd,mt,ds⟩ := make t sides ht ss
      exact ⟨d,hv,by rw [cd],by simp only [Diagram.forest,cd,h,if_true,mt,ds]⟩
  next h =>
    obtain empty | ⟨sides,t,ef⟩ := f.eq_nil_or_concat
    · simp [empty] at hf
    rw [List.concat_eq_append] at ef
    subst f
    simp only [List.map_append,List.map_cons,List.map_nil] at hf
    obtain ⟨ss,ht⟩ := List.append_inj' hf rfl
    obtain ⟨d,hv,cd,mt,ds⟩ := make t sides (List.cons.inj ht).1 ss
    exact ⟨d,hv,by rw [cd],by simp [Diagram.forest,cd,h,mt,ds]⟩

end PionProjection.HiddenZeros.Spine
