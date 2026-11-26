import YMEYM.SourceCyclicTrees

namespace PionProjection.HiddenZeros.Spine

open YMEYM.SourceCyclicTrees YMEYM.ChiralAction
open scoped Classical

/-- A marked source cut is read from its external marked leaf. The marked
branch wraps around the other branches if it has leaves before the mark. -/
structure Cut (A : Type*) where
  before : List A
  afterMark : List A
  sides : List (List A)
  deriving DecidableEq

def Cut.around {A : Type*} (c : Cut A) (i : A) := c.before ++ i :: c.afterMark
def Cut.tail {A : Type*} (c : Cut A) := c.afterMark ++ c.sides.flatten ++ c.before

def Cut.presentation {A : Type*} (c : Cut A) (i : A) : Pres A :=
  if c.before.isEmpty then ⟨0,c.around i :: c.sides⟩
  else ⟨1+c.afterMark.length,c.sides ++ [c.around i]⟩

def Cut.Shape {A : Type*} (c : Cut A) : Prop :=
  3 ≤ c.sides.length ∧ c.sides.length % 2 = 1 ∧
    (c.before.length+c.afterMark.length) % 2 = 0 ∧ ∀ b ∈ c.sides, b.length % 2 = 1

theorem canon_last {A : Type*} (p : List (List A)) (last : List A) (j : ℕ) :
    Canon (p.flatten.length + last.length) j (p ++ [last]) ↔ j < last.length := by
  constructor
  · intro h
    have h' := h p.length (by simp)
    rw [off_append_left _ _ le_rfl,off_length] at h'
    omega
  · intro h k hk
    have kle : k ≤ p.length := by simpa using hk
    rw [off_append_left _ _ kle]
    have ho := off_le p k
    omega

theorem Cut.presentation_valid {A : Type*} [DecidableEq A] (c : Cut A) (i : A)
    (shape : c.Shape) : c.presentation i ∈ canonSet (i :: c.tail) := by
  rcases c with ⟨a,b,rest⟩
  obtain ⟨hn, he, hab, hrest⟩ := shape
  simp only at hn he hab hrest
  have nonempty : ∀ x ∈ rest, x ≠ [] := by
    intro x hx hx0
    simpa [hx0] using hrest x hx
  cases a with
  | nil =>
    change (⟨0,(i :: b) :: rest⟩ : Pres A) ∈ canonSet (i :: (b ++ rest.flatten ++ []))
    simp only [List.append_nil]
    rw [mem_canonSet_iff, mem_presSet_iff, mem_srcSplits_iff]
    have ho : (i :: b).length % 2 = 1 := by simp at hab ⊢; omega
    have ne : ∀ x ∈ (i :: b) :: rest, x ≠ [] := by
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact nonempty _ hy
    have hf : ((i :: b) :: rest).flatten = i :: (b ++ rest.flatten) := by simp
    refine ⟨⟨by simp, by simpa using hf, ne, by simp; omega, by simp; omega, ?_⟩, ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact ho
      · exact hrest _ hy
    ·
      intro k hk
      simpa [hf] using off_lt_length _ ne hk
  | cons x a =>
    let left := i :: b
    let right := rest.flatten ++ (x :: a)
    have rotate : (left ++ right).rotate left.length = right ++ left :=
      List.rotate_append_length_eq ..
    have start : 1+b.length < (left ++ right).length := by simp [left,right]; omega
    have ho : ((x :: a) ++ i :: b).length % 2 = 1 := by simp at hab ⊢; omega
    have hf : (rest ++ [(x :: a) ++ i :: b]).flatten =
        (i :: (b ++ rest.flatten ++ x :: a)).rotate (1+b.length) := by
      simpa [left,right,List.append_assoc,Nat.add_comm] using rotate.symm
    change (⟨1+b.length,rest ++ [(x :: a) ++ i :: b]⟩ : Pres A) ∈
      canonSet (i :: (b ++ rest.flatten ++ x :: a))
    rw [mem_canonSet_iff, mem_presSet_iff, mem_srcSplits_iff]
    refine ⟨⟨by simpa [left,right,List.append_assoc] using start, hf, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact nonempty _ hy
      · simp only [List.mem_singleton] at hy; simp [hy]
    · simp; omega
    · simp; omega
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact hrest _ hy
      · simp only [List.mem_singleton] at hy; simpa [hy] using ho
    · have cc := (canon_last rest ((x :: a) ++ i :: b) (1+b.length)).2 (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cc

def readCut {A : Type*} (p : Pres A) : Cut A :=
  if p.1 = 0 then ⟨[], (p.2.headD []).tail, p.2.tail⟩
  else
    let last := p.2.getLastD []
    ⟨last.take (last.length-p.1), (last.drop (last.length-p.1)).tail, p.2.dropLast⟩

theorem read_presentation {A : Type*} (c : Cut A) (i : A) : readCut (c.presentation i) = c := by
  obtain ⟨a,b,s⟩ := c
  cases a with
  | nil => rfl
  | cons x a =>
    let p := x :: a
    have h : (p ++ i :: b).length - (1+b.length) = p.length := by simp; omega
    simp [Cut.presentation,Cut.around,readCut,p] at h ⊢
    simp_all

theorem Cut.presentation_inj {A : Type*} (i : A) : Function.Injective (fun c : Cut A => c.presentation i) := by
  intro c d e
  simpa only [read_presentation] using congrArg readCut e

private theorem locate_last {A : Type*} (i : A) (w : List A) (j : ℕ) (rest : List (List A))
    (last : List A) (hj : 0 < j) (hj' : j < last.length)
    (flat : (rest ++ [last]).flatten = (i :: w).rotate j) :
    ∃ pre post, pre ≠ [] ∧ last = pre ++ i :: post ∧ j = 1+post.length ∧
      w = post ++ rest.flatten ++ pre := by
  let n := last.length - j
  let pre := last.take n
  let suffix := last.drop n
  have split : pre ++ suffix = last := List.take_append_drop ..
  have plen : pre.length = n := by simp [pre,n]
  have slen : suffix.length = j := by simp [suffix,n]; omega
  have pre_ne : pre ≠ [] := by intro h; rw [h] at plen; simp [n] at plen; omega
  have rotate : (i :: w).rotate (j + (rest.flatten ++ pre).length) = i :: w := by
    have hlen := congrArg List.length flat
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.length_append,List.length_rotate] at hlen
    have hn : j + (rest.flatten ++ pre).length = (i :: w).length := by
      rw [List.length_append,plen]
      exact (show j + (rest.flatten.length + n) = rest.flatten.length + last.length by
        dsimp only [n]; omega).trans hlen
    rw [hn,List.rotate_length]
  have cycle : suffix ++ (rest.flatten ++ pre) = i :: w := by
    rw [← rotate, ← List.rotate_rotate, ← flat]
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    calc
      suffix ++ (rest.flatten ++ pre) =
          ((rest.flatten ++ pre) ++ suffix).rotate (rest.flatten ++ pre).length :=
            (List.rotate_append_length_eq ..).symm
      _ = _ := by rw [List.append_assoc,split]
  cases es : suffix with
  | nil => rw [es] at slen; simp at slen; omega
  | cons x post =>
    rw [es] at cycle split slen
    simp only [List.cons_append,List.cons.injEq] at cycle
    obtain ⟨rfl,hw⟩ := cycle
    exact ⟨pre,post,pre_ne,split.symm,by simp at slen; omega,by simpa [List.append_assoc] using hw.symm⟩

theorem cut_surjective {A : Type*} [DecidableEq A] (i : A) (w : List A)
    (z : Pres A) (hz : z ∈ canonSet (i :: w)) :
    ∃ c : Cut A, c.tail = w ∧ c.Shape ∧ c.presentation i = z := by
  obtain ⟨j,p⟩ := z
  obtain ⟨hp,hc⟩ := mem_canonSet_iff.mp hz
  obtain ⟨hj,hs⟩ := mem_presSet_iff.mp hp
  obtain ⟨flat,ne,hn,he,odd⟩ := mem_srcSplits_iff.mp hs
  dsimp only at hc hj flat ne hn he odd
  by_cases h0 : j = 0
  · subst j
    simp only [List.rotate_zero] at flat
    cases p with
    | nil => simp at hn
    | cons head rest =>
      cases head with
      | nil => exact (ne [] (by simp) rfl).elim
      | cons a b =>
        simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at flat
        obtain ⟨rfl,hw⟩ := flat
        refine ⟨⟨[],b,rest⟩,by simpa [Cut.tail] using hw, ?_,rfl⟩
        have ho := odd (a :: b) (by simp)
        simp only [List.length_cons] at hn he ho
        change 3 ≤ rest.length ∧ rest.length % 2 = 1 ∧ (0+b.length) % 2 = 0 ∧ _
        exact ⟨by omega,by omega,by simpa using (show b.length % 2 = 0 by omega),
          fun x hx => odd x (by simp [hx])⟩
  · obtain hp0 | ⟨rest,last,ep⟩ := p.eq_nil_or_concat
    · simp [hp0] at hn
    rw [List.concat_eq_append] at ep
    subst p
    have size : (i :: w).length = rest.flatten.length+last.length := by
      simpa using (congrArg List.length flat).symm
    have hl : j < last.length := by
      apply (canon_last rest last j).mp
      rw [← size]; exact hc
    obtain ⟨pre,post,hpre,hh,hj',hw⟩ := locate_last i w j rest last (by omega) hl flat
    subst last
    have ho := odd (pre ++ i :: post) (by simp)
    simp only [List.length_append,List.length_cons,List.length_nil] at hn he ho
    refine ⟨⟨pre,post,rest⟩,hw.symm,?_,?_⟩
    · change 3 ≤ rest.length ∧ rest.length % 2 = 1 ∧ (pre.length+post.length) % 2 = 0 ∧ _
      exact ⟨by omega,by omega,by omega, fun x hx => odd x (by simp [hx])⟩
    · simp [Cut.presentation,Cut.around,hpre,← hj']

end PionProjection.HiddenZeros.Spine
