import Mathlib.Data.List.Rotate
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-reroot-20261019/PureL6VertexCyclic20261019.lean`.
Original SHA-256 `453c70641763eba2619a8307104ea381f49ee8c08085a430b30b5eae704c1d80`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureL6Reroot20261019

open ArcWordVertex20261015 TraceOpenEuler20261014 TraceWordPDeriv20261014 CayleyTraceWordAdapter20261014

noncomputable section

open scoped Classical BigOperators

variable {R ι : Type*} [CommRing R]

theorem cyclicCuts_size (before ss : List (Slot ι)) :
    (cyclicCuts before ss).length=ss.length := by
  induction ss generalizing before with
  | nil => rfl
  | cons s ss ih => simp only [cyclicCuts,List.length_cons,ih]

theorem cyclicCuts_word_get (before ss : List (Slot ι)) (i : ℕ) (hi : i<ss.length) :
    ((cyclicCuts before ss).map (fun c => c.1::c.2))[i]'(by simpa only [List.length_map,cyclicCuts_size] using hi)=
      (before++ss).rotate (before.length+i) := by
  induction ss generalizing before i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => simpa only [cyclicCuts,List.map_cons,List.getElem_cons_zero,Nat.add_zero,
        List.cons_append] using (List.rotate_append_length_eq before (s::ss)).symm
    | succ i =>
      simp only [cyclicCuts,List.map_cons,List.getElem_cons_succ]
      have he := ih (before++[s]) i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
      simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem cyclicCuts_words (ss : List (Slot ι)) (hs : ss≠[]) :
    (cyclicCuts [] ss).map (fun c => c.1::c.2)=ss.cyclicPermutations := by
  apply List.ext_getElem
  · simp only [List.length_map,cyclicCuts_size,List.length_cyclicPermutations_of_ne_nil _ hs]
  · intro i hi _
    rw [cyclicCuts_word_get [] ss i (by simpa only [List.length_map,cyclicCuts_size] using hi)]
    simp

def slotPair (ss : List (Slot ι)) (Ω : List (ι→R)) : R := (List.zipWith slotFreq ss Ω).prod

theorem cyclicPermutations_map_rotate {α : Type*} (w : List α) (n : ℕ) :
    w.cyclicPermutations.map (fun r => r.rotate n)=(w.rotate n).cyclicPermutations := by
  rw [List.cyclicPermutations_rotate]
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_map,List.getElem_cyclicPermutations,List.getElem_rotate,
      List.getElem_cyclicPermutations,List.rotate_rotate]
    rw [←List.rotate_mod]
    cases w <;> simp [List.rotate_mod,Nat.add_comm] at hi ⊢

def tracePair (ss : List (Slot ι)) (Ω : List (ι→R)) : R :=
  (ss.cyclicPermutations.map (fun r => slotPair r Ω)).sum

theorem slotPair_rotate_both (ss : List (Slot ι)) (Ω : List (ι→R)) (n : ℕ)
    (he : ss.length=Ω.length) : slotPair (ss.rotate n) (Ω.rotate n)=slotPair ss Ω := by
  unfold slotPair
  rw [←List.zipWith_rotate_distrib slotFreq ss Ω n he]
  exact (List.rotate_perm _ n).prod_eq

theorem tracePair_rotate (ss : List (Slot ι)) (Ω : List (ι→R)) (hs : ss≠[])
    (he : ss.length=Ω.length) : tracePair ss (Ω.rotate 1)=tracePair ss Ω := by
  have hn : 1+(ss.length-1)=ss.length := by have := List.length_pos_iff.mpr hs; omega
  have hp (r : List (Slot ι)) (hr : r∈ss.cyclicPermutations) :
      slotPair r (Ω.rotate 1)=slotPair (r.rotate (ss.length-1)) Ω := by
    have hl := List.length_mem_cyclicPermutations ss hr
    have h := slotPair_rotate_both r (Ω.rotate 1) (ss.length-1) (by simpa only [List.length_rotate,hl] using he)
    have hΩ : Ω.rotate ss.length=Ω := by rw [he,List.rotate_length]
    rw [List.rotate_rotate,hn,hΩ] at h
    exact h.symm
  unfold tracePair
  rw [List.map_congr_left hp]
  have hm : (ss.cyclicPermutations.map (fun r => r.rotate (ss.length-1))).map (fun r => slotPair r Ω)=
      ss.cyclicPermutations.map (fun r => slotPair (r.rotate (ss.length-1)) Ω) := by
    simp only [List.map_map,Function.comp_def]
  rw [←hm]
  rw [cyclicPermutations_map_rotate,List.cyclicPermutations_rotate,List.map_rotate]
  exact (List.rotate_perm _ (ss.length-1)).sum_eq

theorem wordVertex_tracePair (ss : List (Slot ι)) (Ωs : List (ι→R)) (Ω0 : ι→R)
    (hl : ss.length=Ωs.length+1) : wordVertex ss Ωs Ω0=tracePair ss (Ω0::Ωs) := by
  have hs : ss≠[] := List.ne_nil_of_length_pos (by omega)
  unfold wordVertex tracePair
  rw [←cyclicCuts_words ss hs,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have he := cyclicCuts_length [] ss c hc
  simp only [List.length_nil,Nat.add_zero] at he
  simp only [Function.comp_apply,cutVertex,slotPair,List.zipWith_cons_cons,List.prod_cons,
    ite_eq_left (show c.2.length=Ωs.length by omega)]

theorem wordVertex_root_move (ss : List (Slot ι)) (Ω0 Ω1 : ι→R) (Ωs : List (ι→R))
    (hl : ss.length=Ωs.length+2) :
    wordVertex ss (Ω1::Ωs) Ω0=wordVertex ss (Ωs++[Ω0]) Ω1 := by
  rw [wordVertex_tracePair ss _ _ (by simp only [List.length_cons];omega),
    wordVertex_tracePair ss _ _ (by simp only [List.length_append,List.length_singleton];omega)]
  have he := tracePair_rotate ss (Ω0::Ω1::Ωs) (List.ne_nil_of_length_pos (by omega))
    (by simp only [List.length_cons];omega)
  simpa only [List.rotate_cons_succ,List.rotate_zero,List.cons_append] using he.symm

theorem listVertex_root_move (ws : List (R×List (Slot ι)))
    (Ω0 Ω1 : ι→R) (Ωs : List (ι→R)) (hw : WordsLength (Ωs.length+2) ws) :
    listVertex ws (Ω1::Ωs) Ω0=listVertex ws (Ωs++[Ω0]) Ω1 := by
  unfold listVertex
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [wordVertex_root_move t.2 Ω0 Ω1 Ωs (hw t ht)]

variable [Fintype ι]

theorem V0_root_move (g : ι→ι→R) (ii half : R) (K0 K1 : ι→R) (Ks : List (ι→R)) :
    V0 g ii half (K1::Ks) K0=V0 g ii half (Ks++[K0]) K1 := by
  unfold V0 kineticVertex
  simp only [List.map_cons,List.map_append,List.map_singleton,List.length_cons,List.length_append,
    List.length_map,List.length_singleton,Nat.add_assoc]
  exact listVertex_root_move _ _ _ _ (by simpa only [List.length_map] using
    (kineticTraceWords_length g ii half (Ks.length+2)))

theorem V2_root_move (g : ι→ι→R) (ii third : R) (K0 K1 : ι→R) (Ks : List (ι→R)) :
    V2 g ii third (K1::Ks) K0=V2 g ii third (Ks++[K0]) K1 := by
  unfold V2 l6Vertex
  simp only [List.map_cons,List.map_append,List.map_singleton,List.length_cons,List.length_append,
    List.length_map,List.length_singleton,Nat.add_assoc]
  exact listVertex_root_move _ _ _ _ (by simpa only [List.length_map] using
    (l6TraceWords_length g ii third (Ks.length+2)))

end

end YMEYM.PureL6Reroot20261019

