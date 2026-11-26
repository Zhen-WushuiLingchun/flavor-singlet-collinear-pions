import YMEYM.DiskPionOverlap

/-! Positional description of the removed root graph, preserved under maps. -/
set_option autoImplicit false
namespace YMEYM.CayleyRemainderShape
noncomputable section
open CayleyTrees CayleySoftOverlap
open scoped Classical BigOperators
variable {α β : Type*}

def overlapShape (L : ℕ) (p : List (List α)) : Prop := p.map List.length = [1,L,1]

theorem overlapShape_map (f : α → β) (L : ℕ) (p : List (List α)) :
    overlapShape L (p.map (List.map f)) ↔ overlapShape L p := by
  simp [overlapShape, List.map_map, Function.comp_def]

theorem shape_eq_root (x a : α) (r : List α) (p : List (List α))
    (hp : p.flatten = x :: (r ++ [a])) (hs : overlapShape r.length p) :
    p = rootPartition x a r := by
  obtain ⟨b,c,d,hp3⟩ : ∃ b c d, p=[b,c,d] := by
    cases p with
    | nil => simp [overlapShape] at hs
    | cons b ps =>
      cases ps with
      | nil => simp [overlapShape] at hs
      | cons c ps =>
        cases ps with
        | nil => simp [overlapShape] at hs
        | cons d ps =>
          have he : ps=[] := by simpa [overlapShape] using congrArg (List.drop 3) hs
          exact ⟨b,c,d,by rw [he]⟩
  subst p
  simp only [overlapShape, List.map_cons, List.map_nil, List.cons.injEq] at hs
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hs.1
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hs.2.2.1
  have hc : c.length=r.length := hs.2.1
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, List.cons.injEq] at hp
  have hcr : c=r := by
    have h := congrArg (List.take r.length) hp.2
    simpa [← hc] using h
  subst c
  have hva : v=a := by simpa using hp.2
  simp [rootPartition,hp.1,hva]

def otherPartitions (w : List α) : List (List (List α)) :=
  (oddSplits w).filter fun p => !decide (overlapShape (w.length-2) p)

theorem otherPartitions_map (f : α → β) (w : List α) :
    otherPartitions (w.map f) = (otherPartitions w).map (List.map (List.map f)) := by
  simp only [otherPartitions, oddSplits_map, List.length_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [Function.comp_def, overlapShape_map]

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def remainderSum (B : LinearMap.BilinForm K V) (w : List V) : K :=
  ((otherPartitions w).map (graphTerm B)).sum

theorem remainderSum_eq (B : LinearMap.BilinForm K V) (x a : V) (r : List V) :
    remainderSum B (x :: (r ++ [a])) = rootRemainder B x a r := by
  classical
  have hnodup : (otherPartitions (x :: (r ++ [a]))).Nodup := (nodup_oddSplits _).filter _
  rw [remainderSum, ← List.sum_toFinset (graphTerm B) hnodup,rootRemainder]
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_erase]
  simp only [otherPartitions,List.mem_filter,List.length_cons,List.length_append,
    List.length_singleton,List.length_nil,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨?_,hp⟩
    intro he
    apply hn
    simp [he,overlapShape,rootPartition]
  · rintro ⟨hne,hp⟩
    exact ⟨hp,fun hs => hne (shape_eq_root x a r p (flatten_of_mem_oddSplits hp) hs)⟩

end
end YMEYM.CayleyRemainderShape
