import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/OrderedBGFuel20261015.lean`.
Original SHA-256 `47b56cc63975b2ba626aa2c0385ffb2baa3053314be619c52079edca17e9580c`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.OrderedBGFuel20261015

open YMEYM.ArcOddSplits20261015
open YMEYM.ActualArcOrderedBG20261015

noncomputable section

variable {K α ι : Type*} [CommRing K] [Fintype ι]

variable (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (inv : List α → K)

theorem bgCurrent_nil (fuel : ℕ) : bgCurrent g ii half third k inv fuel [] = (0, 0) := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [bgCurrent, bgStep, bgSource0, bgSource2, oddSplits, splits]

theorem bgCurrent_fuel_stable (fuel fuel' : ℕ) (w : List α)
    (hw : w.length ≤ fuel) (hw' : w.length ≤ fuel') :
    bgCurrent g ii half third k inv fuel w = bgCurrent g ii half third k inv fuel' w := by
  induction fuel generalizing fuel' w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rw [bgCurrent_nil, bgCurrent_nil]
  | succ fuel ih =>
    cases fuel' with
    | zero =>
      have he : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      rw [bgCurrent_nil, bgCurrent_nil]
    | succ fuel' =>
      by_cases hsingle : w.length = 1
      · rw [bgCurrent_succ_single g ii half third k inv fuel w hsingle,
          bgCurrent_succ_single g ii half third k inv fuel' w hsingle]
      rw [bgCurrent_succ_of_ne g ii half third k inv fuel w hsingle,
        bgCurrent_succ_of_ne g ii half third k inv fuel' w hsingle]
      have hp : ∀ p ∈ oddSplits w,
          p.map (bgCurrent g ii half third k inv fuel) =
            p.map (bgCurrent g ii half third k inv fuel') := by
        intro p hp
        apply List.map_congr_left
        intro u hu
        have hshort := length_add_two_le_of_mem_oddSplits hp hu
        exact ih fuel' u (by omega) (by omega)
      have h0 : bgSource0 g ii half k (bgCurrent g ii half third k inv fuel) w =
          bgSource0 g ii half k (bgCurrent g ii half third k inv fuel') w := by
        unfold bgSource0
        congr 1
        apply List.map_congr_left
        intro p hmem
        rw [hp p hmem]
      have h2 : bgSource2 g ii half third k (bgCurrent g ii half third k inv fuel) w =
          bgSource2 g ii half third k (bgCurrent g ii half third k inv fuel') w := by
        unfold bgSource2
        congr 1
        apply List.map_congr_left
        intro p hmem
        rw [hp p hmem]
      rw [h0, h2]

end

end YMEYM.OrderedBGFuel20261015

