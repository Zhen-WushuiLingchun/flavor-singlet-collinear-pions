import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/OrderedBGMap20261015.lean`.
Original SHA-256 `f4fd5dd8ea7a8977dff820bf8345232740408588562a3ecea062f02d7354c578`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.OrderedBGMap20261015

open YMEYM.ActualArcOrderedBG20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ArcOddSplits20261015

noncomputable section

variable {K L α ι : Type*} [CommRing K] [CommRing L] [Fintype ι]

theorem leibniz_map (f : K →+* L) (xs : List (K × K)) :
    leibniz (xs.map fun p => (f p.1, f p.2)) = f (leibniz xs) := by
  induction xs with
  | nil => simp [leibniz]
  | cons p xs ih =>
    simp only [List.map_cons, leibniz, ih, map_add, map_mul, map_list_prod,
      List.map_map, Function.comp_def]

section Sources

variable (f : K →+* L) (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (J : List α → K × K) (w : List α)

theorem bgSource0_map :
    bgSource0 (fun a b => f (g a b)) (f ii) (f half) (fun mu x => f (k mu x))
      (fun u => (f (J u).1, f (J u).2)) w = f (bgSource0 g ii half k J w) := by
  unfold bgSource0
  rw [map_list_sum]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  have hm : p.map (blockMomentum (fun mu x => f (k mu x))) =
      (p.map (blockMomentum k)).map (fun K mu => f (K mu)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_map f k u
  have hn : -blockMomentum (fun mu x => f (k mu x)) w =
      fun mu => f ((-blockMomentum k w) mu) := by
    rw [blockMomentum_map f k w]
    funext mu
    exact (map_neg f _).symm
  rw [hm, hn, V0_map]
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map, Function.comp_def]

theorem bgSource2_map :
    bgSource2 (fun a b => f (g a b)) (f ii) (f half) (f third) (fun mu x => f (k mu x))
      (fun u => (f (J u).1, f (J u).2)) w = f (bgSource2 g ii half third k J w) := by
  unfold bgSource2
  rw [map_list_sum]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  have hm : p.map (blockMomentum (fun mu x => f (k mu x))) =
      (p.map (blockMomentum k)).map (fun K mu => f (K mu)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact blockMomentum_map f k u
  have hn : -blockMomentum (fun mu x => f (k mu x)) w =
      fun mu => f ((-blockMomentum k w) mu) := by
    rw [blockMomentum_map f k w]
    funext mu
    exact (map_neg f _).symm
  have hl : leibniz (p.map fun u => (f (J u).1, f (J u).2)) = f (leibniz (p.map J)) := by
    simpa only [List.map_map, Function.comp_def] using leibniz_map f (p.map J)
  rw [hm, hn, V0_map, V2_map, hl]
  simp only [Function.comp_apply, map_add, map_mul, map_list_prod, List.map_map, Function.comp_def]

end Sources

theorem bgCurrent_map (f : K →+* L) (g : ι → ι → K) (ii half third : K)
    (k : ι → α → K) (inv : List α → K) (fuel : ℕ) (w : List α) :
    bgCurrent (fun a b => f (g a b)) (f ii) (f half) (f third) (fun mu x => f (k mu x))
      (fun u => f (inv u)) fuel w =
        (f (bgCurrent g ii half third k inv fuel w).1,
         f (bgCurrent g ii half third k inv fuel w).2) := by
  induction fuel generalizing w with
  | zero => simp [bgCurrent]
  | succ fuel ih =>
    by_cases hw : w.length = 1
    · rw [bgCurrent_succ_single _ _ _ _ _ _ fuel w hw, bgCurrent_succ_single g ii half third k inv fuel w hw]
      simp
    rw [bgCurrent_succ_of_ne _ _ _ _ _ _ fuel w hw,
      bgCurrent_succ_of_ne g ii half third k inv fuel w hw]
    have hJ : bgCurrent (fun a b => f (g a b)) (f ii) (f half) (f third) (fun mu x => f (k mu x))
        (fun u => f (inv u)) fuel =
          fun u => (f (bgCurrent g ii half third k inv fuel u).1,
                    f (bgCurrent g ii half third k inv fuel u).2) := funext ih
    rw [hJ, bgSource0_map, bgSource2_map]
    simp only [map_neg, map_mul]

end

end YMEYM.OrderedBGMap20261015

