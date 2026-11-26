import YMEYM.ArcOddSplits20261015
import Mathlib.Data.List.Nodup

/-! Completeness and multiplicity-one semantics of the actual C consecutive
partition generator. These results do not mention BG or tree weights. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical

namespace YMEYM.PlanarPartition20261015
open YMEYM.ArcOddSplits20261015
variable {α : Type*}

theorem mem_splits_of_flatten : ∀ (w : List α) (p : List (List α)),
    p.flatten=w → (∀ b ∈ p, b≠[]) → p ∈ splits w
  | [],p,hf,hne => by
    have hp : p=[] := by
      cases p with
      | nil => rfl
      | cons b bs =>
        have hb := hne b List.mem_cons_self
        have hl := congrArg List.length hf
        simp only [List.flatten_cons,List.length_append,List.length_nil] at hl
        have he : b=[] := List.length_eq_zero_iff.mp (by omega)
        exact False.elim (hb he)
    subst p
    simp [splits]
  | a::w,p,hf,hne => by
    cases p with
    | nil => simp at hf
    | cons b bs =>
      have hb := hne b List.mem_cons_self
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons x xs =>
        simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at hf
        obtain ⟨rfl,hf⟩ := hf
        have hbs : ∀ c ∈ bs, c≠[] := fun c hc => hne c (List.mem_cons_of_mem _ hc)
        cases xs with
        | nil =>
          have hi := mem_splits_of_flatten w bs (by simpa using hf) hbs
          rw [splits_cons,List.mem_flatMap]
          refine ⟨bs,hi,?_⟩
          cases bs <;> simp
        | cons y ys =>
          have hi := mem_splits_of_flatten w ((y::ys)::bs) hf (by
            intro c hc
            rcases List.mem_cons.mp hc with rfl|hc
            · simp
            · exact hbs c hc)
          rw [splits_cons,List.mem_flatMap]
          refine ⟨(y::ys)::bs,hi,?_⟩
          simp

theorem mem_splits_iff (w : List α) (p : List (List α)) :
    p ∈ splits w ↔ p.flatten=w ∧ ∀ b ∈ p, b≠[] :=
  ⟨flatten_of_mem_splits,fun h => mem_splits_of_flatten w p h.1 h.2⟩

def insertHead (a : α) : List (List α) → List (List (List α))
  | [] => [[[a]]]
  | b::bs => [[a]::b::bs,(a::b)::bs]

def removeHead : List (List α) → List (List α)
  | [] => []
  | []::bs => bs
  | (_::xs)::bs => if xs=[] then bs else xs::bs

theorem insertHead_left_inverse (a : α) (p q : List (List α))
    (hne : ∀ b ∈ p, b≠[]) (hq : q ∈ insertHead a p) : removeHead q=p := by
  cases p with
  | nil =>
    simp only [insertHead,List.mem_singleton] at hq
    subst q
    simp [removeHead]
  | cons b bs =>
    have hb := hne b List.mem_cons_self
    simp only [insertHead,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> simp [removeHead,hb]

theorem insertHead_nodup (a : α) (p : List (List α)) (hne : ∀ b ∈ p, b≠[]) :
    (insertHead a p).Nodup := by
  cases p with
  | nil => simp [insertHead]
  | cons b bs =>
    have hb := hne b List.mem_cons_self
    simp only [insertHead,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_false_eq_true,and_true]
    intro he
    have hh : ([a] : List α)=a::b := (List.cons.inj he).1
    have hl : 1=b.length+1 := congrArg List.length hh
    exact hb (List.length_eq_zero_iff.mp (by omega))

theorem splits_nodup (w : List α) : (splits w).Nodup := by
  induction w with
  | nil => simp [splits]
  | cons a w ih =>
    change ((splits w).flatMap (insertHead a)).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro p hp
      exact insertHead_nodup a p (flatten_of_mem_splits hp).2
    · apply ih.imp_of_mem
      intro p q hp hq hpq r hrp hrq
      apply hpq
      exact (insertHead_left_inverse a p r (flatten_of_mem_splits hp).2 hrp).symm.trans
        (insertHead_left_inverse a q r (flatten_of_mem_splits hq).2 hrq)

theorem oddSplits_nodup (w : List α) : (oddSplits w).Nodup :=
  (splits_nodup w).filter _

end YMEYM.PlanarPartition20261015
