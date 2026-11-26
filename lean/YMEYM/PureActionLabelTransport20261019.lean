import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyTrees
import YMEYM.CyclicSourceResponse20261014
import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeEnumeration20261015
import YMEYM.PlanarTreeWeights20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-correction-regular-family-20261019/PureActionLabelTransport20261019.lean`.
Original SHA-256 `f4a585d8fd60551f12522b9ef27a64d35e0a47a3b7f5354f8bc030ef2355ebc8`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.PureCorrectionRegularFamily20261019

open PlanarTreeWeights20261015 PlanarTreeEnumeration20261015
open ActualPlanarBG20261015 ArcWordVertex20261015

noncomputable section

variable {A α β : Type*} [CommRing A]

theorem arcOddSplits_map (e : α → β) (w : List α) :
    ArcOddSplits20261015.oddSplits (w.map e)=
      (ArcOddSplits20261015.oddSplits w).map (List.map (List.map e)) := by
  simpa only [PureCayleyKernelBridge20261018.oddSplits_compat] using
    CayleyTrees.oddSplits_map e w

theorem treeSumFuel_relabel (V : List (List β) → A) (P : List β → A) (e : α → β) :
    ∀ n w,treeSumFuel V P n (w.map e)=
      treeSumFuel (fun ps=>V (ps.map (List.map e))) (fun u=>P (u.map e)) n w := by
  intro n
  induction n with
  | zero => intro w;simp only [treeSumFuel_zero]
  | succ n ih =>
    intro w
    rw [treeSumFuel_succ,treeSumFuel_succ,List.length_map]
    split_ifs
    · rfl
    · rw [arcOddSplits_map]
      simp only [List.map_map,Function.comp_def,ih]

theorem rootSumFuel_relabel (V : List (List β) → A) (P : List β → A)
    (e : α → β) (n : ℕ) (w : List α) :
    rootSumFuel V P n (w.map e)=
      rootSumFuel (fun ps=>V (ps.map (List.map e))) (fun u=>P (u.map e)) n w := by
  cases n with
  | zero => simp only [rootSumFuel,enumerateTrees,List.map_nil,List.sum_nil]
  | succ n =>
    rw [rootSumFuel_succ,rootSumFuel_succ,arcOddSplits_map]
    simp only [List.map_map,Function.comp_def,treeSumFuel_relabel]

theorem rootSum_relabel (V : List (List β) → A) (P : List β → A)
    (e : α → β) (w : List α) :
    rootSum V P (w.map e)=
      rootSum (fun ps=>V (ps.map (List.map e))) (fun u=>P (u.map e)) w := by
  change rootSumFuel V P (w.map e).length (w.map e)=
    rootSumFuel (fun ps=>V (ps.map (List.map e))) (fun u=>P (u.map e)) w.length w
  rw [List.length_map,rootSumFuel_relabel]

variable {K ι : Type*} [CommRing K] [Fintype ι]

omit [Fintype ι] in
theorem blockMomentum_relabel (k : ι → β → K) (e : α → β) (w : List α) :
    blockMomentum (fun μ a=>k μ (e a)) w=blockMomentum k (w.map e) := by
  funext μ
  simp only [blockMomentum,List.map_map,Function.comp_def]

theorem actualVertex_relabel (g : ι → ι → K) (ii half third : K)
    (k : ι → β → K) (e : α → β) (ps : List (List α)) :
    actualVertex g ii half third (fun μ a=>k μ (e a)) ps=
      actualVertex g ii half third k (ps.map (List.map e)) := by
  have hKs : ps.map (blockMomentum (fun μ a=>k μ (e a)))=
      (ps.map (List.map e)).map (blockMomentum k):=by
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_relabel k e u
  have h0 : blockMomentum (fun μ a=>k μ (e a)) ps.flatten=
      blockMomentum k (ps.map (List.map e)).flatten:=by
    rw [blockMomentum_relabel,List.map_flatten]
  simp only [actualVertex,hKs,h0]

theorem actualAmputated_relabel (g : ι → ι → K) (ii half third : K)
    (k : ι → β → K) (inv : List β → K) (e : α → β) (w : List α) :
    actualAmputatedTreeSum g ii half third k inv (w.map e)=
      actualAmputatedTreeSum g ii half third (fun μ a=>k μ (e a))
        (fun u=>inv (u.map e)) w := by
  unfold actualAmputatedTreeSum
  rw [rootSum_relabel]
  have hV : (fun ps=>actualVertex g ii half third k (ps.map (List.map e)))=
      actualVertex g ii half third (fun μ a=>k μ (e a)):=by
    funext ps
    exact (actualVertex_relabel g ii half third k e ps).symm
  rw [hV]
  rfl

end

end YMEYM.PureCorrectionRegularFamily20261019

