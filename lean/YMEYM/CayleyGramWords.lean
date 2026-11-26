import YMEYM.CayleyGramFamily
import YMEYM.CayleyRemainingBlocks

set_option autoImplicit false
namespace YMEYM.CayleyGramWords
noncomputable section
open CayleyGramFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

inductive Label (ι : Type*) where
  | soft
  | hard (k : ι)
  | half
  deriving DecidableEq

def leaf : Label ι → (ι → ℚ)
  | .soft => 0
  | .hard k => basis k
  | .half => half

def hardSet (w : List (Label ι)) : Finset ι := Finset.univ.filter (fun i => Label.hard i ∈ w)

@[simp] theorem mem_hardSet (w : List (Label ι)) (i : ι) : i∈hardSet w ↔ Label.hard i∈w := by
  simp [hardSet]

@[simp] theorem hardSet_nil : hardSet ([] : List (Label ι)) = ∅ := by ext; simp
@[simp] theorem hardSet_soft (w : List (Label ι)) : hardSet (Label.soft::w) = hardSet w := by ext; simp
@[simp] theorem hardSet_half (w : List (Label ι)) : hardSet (Label.half::w) = hardSet w := by ext; simp
@[simp] theorem hardSet_hard (i : ι) (w : List (Label ι)) :
    hardSet (Label.hard i::w) = insert i (hardSet w) := by ext; simp [eq_comm]

theorem mask_insert (i : ι) (S : Finset ι) (hi : i ∉ S) :
    mask (insert i S) = basis i + mask S := by
  funext j
  by_cases h : j=i
  · subst j; simp [mask,basis,hi]
  · simp [mask,basis,h]

theorem sum_leaf (w : List (Label ι)) (hn : w.Nodup) :
    (w.map leaf).sum = mask (hardSet w) + (if Label.half ∈ w then half else 0) := by
  induction w with
  | nil =>
    simp only [List.map_nil,List.sum_nil,hardSet_nil,List.not_mem_nil,if_false,add_zero]
    funext j
    simp [mask]
  | cons a w ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hw := (List.nodup_cons.mp hn).2
    cases a with
    | soft => simpa [leaf] using ih hw
    | half => simp [leaf,ih hw,hnot,add_comm]
    | hard i =>
      have hi : i∉hardSet w := by simpa using hnot
      simp [leaf,ih hw,mask_insert i _ hi,add_assoc]

theorem length_eq (w : List (Label ι)) (hn : w.Nodup) :
    w.length = (hardSet w).card + (if Label.soft∈w then 1 else 0) +
      (if Label.half∈w then 1 else 0) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hw := (List.nodup_cons.mp hn).2
    cases a with
    | soft => simp [ih hw,hnot]; omega
    | half => simp [ih hw,hnot]
    | hard i =>
      have hi : i∉hardSet w := by simpa using hnot
      simp [ih hw,hi]; omega

def isHard : Label ι → Bool
  | .hard _ => true
  | _ => false

theorem filter_self (w : List (Label ι)) (hs : Label.soft∉w) (ha : Label.half∉w) :
    w.filter isHard = w := by
  apply List.filter_eq_self.mpr
  intro a ha'
  cases a with
  | soft => exact (hs ha').elim
  | half => exact (ha ha').elim
  | hard k => rfl

theorem word_nodup (r : List ι) (hn : r.Nodup) :
    (Label.soft :: (r.map Label.hard ++ [Label.half])).Nodup := by
  have hh := hn.map (f:=Label.hard) (by intro i j h; exact Label.hard.inj h)
  simp [List.nodup_append,hh]

theorem channel_nonzero (i j : ι) (r : List ι) (hn : r.Nodup)
    (hlen : r.length = Fintype.card ι) (hL : 3 ≤ Fintype.card ι)
    (c : List (Label ι)) (hc : c.Sublist (Label.soft::(r.map Label.hard ++ [Label.half])))
    (h3 : 3 ≤ c.length) (hbound : c.length ≤ r.length) (hne : c ≠ r.map Label.hard) :
    CayleyTrees.prop (metric i j) (c.map leaf) ≠ 0 := by
  have hcn := (word_nodup r hn).sublist hc
  have hcount := length_eq c hcn
  rw [CayleyTrees.prop,CayleyTrees.total,sum_leaf c hcn]
  by_cases ha : Label.half∈c
  · rw [if_pos ha]
    apply half_norm_nonzero i j _ hL
    · simp only [if_pos ha] at hcount
      split_ifs at hcount <;> omega
    · simp only [if_pos ha] at hcount
      split_ifs at hcount <;> omega
  · rw [if_neg ha,add_zero]
    apply hard_norm_nonzero
    · simp only [if_neg ha] at hcount
      split_ifs at hcount <;> omega
    · have hm : (hardSet c).card ≤ Fintype.card ι := Finset.card_le_univ _
      by_contra hlt
      have he : (hardSet c).card = Fintype.card ι := by omega
      have hs : Label.soft∉c := by
        intro hs
        simp only [if_neg ha,if_pos hs] at hcount
        omega
      have hf := hc.filter isHard
      rw [filter_self c hs ha] at hf
      have hf' : c.Sublist (r.map Label.hard) := by
        simpa [isHard,List.filter_map,Function.comp_def] using hf
      apply hne
      apply hf'.eq_of_length
      simp only [if_neg ha,if_neg hs,List.length_map] at hcount ⊢
      omega

end
end YMEYM.CayleyGramWords
