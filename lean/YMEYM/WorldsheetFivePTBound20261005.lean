import YMEYM.WorldsheetGaugeSlice20261005
import Mathlib.Data.List.Permutation

/-! All 24 finite words, for the literal open-chain denominator. -/
namespace YMEYM.WorldsheetFivePTBound20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetGaugeChain20261005
open scoped BigOperators

def chart (x y : ℝ) : Fin 4 → ℝ := fun i => if i=0 then 0 else if i=1 then x else if i=2 then y else 1
def finiteWords : List (List (Fin 4)) := ([0,1,2,3] : List (Fin 4)).permutations'

theorem mem_finiteWords (W : List (Fin 4)) :
    W ∈ finiteWords ↔ W.Perm [0,1,2,3] := List.mem_permutations'

theorem chainTail_ofReal (f : ℝ) (M : List ℝ) :
    chainTail (f:ℂ) (M.map Complex.ofReal) = ((chainTail f M:ℝ):ℂ) := by
  induction M generalizing f with
  | nil => simp [chainTail]
  | cons b bs ih => simp [chainTail,ih]

theorem openDen_ofReal (W : List ℝ) :
    openDen (W.map Complex.ofReal) = ((openDen W:ℝ):ℂ) := by
  cases W with
  | nil => simp [openDen]
  | cons f M => simpa [openDen] using chainTail_ofReal f M

theorem openPT_ofReal_norm (W : List ℝ) :
    ‖openPT (W.map Complex.ofReal)‖ = |openDen W|⁻¹ := by
  rw [openPT,norm_inv]
  congr 1
  simpa only [Complex.norm_real,Real.norm_eq_abs] using congrArg norm (openDen_ofReal W)

theorem all_words_den_lower (W : List (Fin 4)) (hW : W.Perm [0,1,2,3])
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    x*(y-x)*(1-y) ≤ |openDen (W.map (chart x y))| := by
  have hm := (mem_finiteWords W).mpr hW
  change W ∈ [[0,1,2,3],[1,0,2,3],[1,2,0,3],[1,2,3,0],[0,2,1,3],[2,0,1,3],[2,1,0,3],[2,1,3,0],[0,2,3,1],[2,0,3,1],[2,3,0,1],[2,3,1,0],[0,1,3,2],[1,0,3,2],[1,3,0,2],[1,3,2,0],[0,3,1,2],[3,0,1,2],[3,1,0,2],[3,1,2,0],[0,3,2,1],[3,0,2,1],[3,2,0,1],[3,2,1,0]] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hy0 : 0 < y := lt_trans hx hxy
  have hx1 : x < 1 := lt_trans hxy hy
  have hD : 0 < y-x := sub_pos.mpr hxy
  have hE : 0 < 1-y := sub_pos.mpr hy
  have hF : 0 < 1-x := sub_pos.mpr hx1
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : x*(y-x)*(1-y) ≤ x*(y-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*y*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(y-x)*1 := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ 1*(y-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(y-x)*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*y*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*(y-x)*1 := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ 1*(y-x)*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(1-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*1*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*1*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*(1-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*(1-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*1*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ 1*y*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(1-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ 1*(y-x)*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*(y-x)*1 := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*y*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(y-x)*(1-x) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ 1*(y-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ y*(y-x)*1 := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*y*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring
  · have h : x*(y-x)*(1-y) ≤ x*(y-x)*(1-y) := by gcongr <;> linarith
    convert h using 1 <;> norm_num [List.map_cons,List.map_nil,chart,openDen,chainTail,
      abs_mul,abs_of_pos hx,abs_of_pos hy0,abs_of_pos hD,abs_of_pos hE,abs_of_pos hF,
      abs_of_neg (sub_neg.mpr hxy),abs_of_neg (sub_neg.mpr hx1),abs_of_neg (sub_neg.mpr hy)] <;> ring

theorem all_words_PT_bound (W : List (Fin 4)) (hW : W.Perm [0,1,2,3])
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ‖openPT (W.map (fun i => (chart x y i:ℂ)))‖ ≤ (x*(y-x)*(1-y))⁻¹ := by
  have hp : 0 < x*(y-x)*(1-y) := by positivity
  have hb := all_words_den_lower W hW x y hx hxy hy
  have hn : W.map (fun i => (chart x y i:ℂ)) = (W.map (chart x y)).map Complex.ofReal := by
    simp only [List.map_map,Function.comp_def]
  rw [hn,openPT_ofReal_norm]
  exact inv_anti₀ hp hb

end
end YMEYM.WorldsheetFivePTBound20261005
