import YMEYM.CyclicSourceResponse20261014
import YMEYM.OrderedBGFuel20261015
import YMEYM.PlanarTreeWeights20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.PlanarTreeCore20261015
import YMEYM.PlanarTreeEnumeration20261015

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualPlanarBG20261015.lean`.
Original SHA-256 `439645f39c87301e55017d0526eb7934eb8f094fca5f09e6d3c0a3e34b98d532`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.ActualPlanarBG20261015

open YMEYM.ArcOddSplits20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcOrderedBG20261015
open YMEYM.OrderedBGFuel20261015
open YMEYM.CyclicSourceCounting20261014
open YMEYM.PlanarTreeEnumeration20261015
open YMEYM.PlanarTreeWeights20261015

noncomputable section

variable {K α ι : Type*} [CommRing K] [Fintype ι]

def actualVertex (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (ps : List (List α)) : TrivSqZeroExt K K :=
  dualValue
    (V0 g ii half (ps.map (blockMomentum k)) (-blockMomentum k ps.flatten))
    (V2 g ii third (ps.map (blockMomentum k)) (-blockMomentum k ps.flatten))

def actualProp (inv : List α → K) (w : List α) : TrivSqZeroExt K K :=
  (TrivSqZeroExt.inlHom K K) (-inv w)

def actualTreeSum (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (inv : List α → K) (w : List α) : TrivSqZeroExt K K :=
  treeSum (actualVertex g ii half third k) (actualProp inv) w

def actualAmputatedTreeSum (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (inv : List α → K) (w : List α) : TrivSqZeroExt K K :=
  rootSum (actualVertex g ii half third k) (actualProp inv) w

def dualSource (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (J : List α → K × K) (w : List α) : TrivSqZeroExt K K :=
  ((oddSplits w).map (fun p => actualVertex g ii half third k p *
    (p.map (fun b => dualValue (J b).1 (J b).2)).prod)).sum

theorem dualSource_eq (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (J : List α → K × K) (w : List α) :
    dualSource g ii half third k J w =
      dualValue (bgSource0 g ii half k J w) (bgSource2 g ii half third k J w) := by
  have hterm : ∀ p ∈ oddSplits w,
      (actualVertex g ii half third k p *
        (p.map (fun b => dualValue (J b).1 (J b).2)).prod).fst =
          V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k w) *
            ((p.map J).map Prod.fst).prod ∧
      (actualVertex g ii half third k p *
        (p.map (fun b => dualValue (J b).1 (J b).2)).prod).snd =
          V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k w) *
            ((p.map J).map Prod.fst).prod +
          V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k w) * leibniz (p.map J) := by
    intro p hp
    have hflat := (mem_oddSplits_iff_forward hp).1
    have hprod := dual_list_prod p (fun b => dualValue (J b).1 (J b).2) J
      (fun _ _ => ⟨rfl,rfl⟩)
    constructor
    · simp only [actualVertex,TrivSqZeroExt.fst_mul,dualValue_fst,hflat,hprod.1]
    · simp only [actualVertex,TrivSqZeroExt.snd_mul,dualValue_fst,dualValue_snd,
        hflat,hprod.1,hprod.2,smul_eq_mul,op_smul_eq_mul]
      ring
  have hs := dual_list_sum (oddSplits w) _ _ _ hterm
  apply TrivSqZeroExt.ext
  · exact hs.1
  · exact hs.2

theorem treeSumFuel_actual (g : ι → ι → K) (ii half third : K) (k : ι → α → K)
    (inv : List α → K) (fuel : ℕ) (w : List α) :
    treeSumFuel (actualVertex g ii half third k) (actualProp inv) fuel w =
      dualValue (bgCurrent g ii half third k inv fuel w).1
        (bgCurrent g ii half third k inv fuel w).2 := by
  induction fuel generalizing w with
  | zero =>
    rw [treeSumFuel_zero]
    apply TrivSqZeroExt.ext <;> rfl
  | succ n ih =>
    rw [treeSumFuel_succ]
    by_cases hw : w.length=1
    · rw [ite_eq_left hw,bgCurrent_succ_single g ii half third k inv n w hw]
      rfl
    · rw [ite_eq_right hw]
      have he : treeSumFuel (actualVertex g ii half third k) (actualProp inv) n =
          fun b => dualValue (bgCurrent g ii half third k inv n b).1
            (bgCurrent g ii half third k inv n b).2 := funext ih
      rw [he]
      change actualProp inv w * dualSource g ii half third k
        (bgCurrent g ii half third k inv n) w = _
      rw [dualSource_eq,bgCurrent_succ_of_ne g ii half third k inv n w hw]
      apply TrivSqZeroExt.ext <;>
        simp only [actualProp,TrivSqZeroExt.inlHom_apply,TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,
          dualValue_fst,dualValue_snd,smul_eq_mul,op_smul_eq_mul,zero_mul,add_zero,neg_mul]

theorem actualAmputatedTreeSum_eq_bgSource (g : ι → ι → K) (ii half third : K)
    (k : ι → α → K) (inv : List α → K) (fuel : ℕ) (w : List α)
    (hfuel : w.length ≤ fuel) :
    actualAmputatedTreeSum g ii half third k inv w =
      dualValue (bgSource0 g ii half k (bgCurrent g ii half third k inv fuel) w)
        (bgSource2 g ii half third k (bgCurrent g ii half third k inv fuel) w) := by
  change rootSumFuel (actualVertex g ii half third k) (actualProp inv) w.length w = _
  cases he : w.length with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp he
    subst w
    apply TrivSqZeroExt.ext <;>
      simp [rootSumFuel,enumerateTrees,bgSource0,bgSource2,oddSplits,splits]
  | succ n =>
    rw [rootSumFuel_succ]
    rw [← dualSource_eq]
    unfold dualSource
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    congr 1
    apply congrArg List.prod
    apply List.map_congr_left
    intro b hb
    rw [treeSumFuel_actual,bgCurrent_fuel_stable g ii half third k inv
      n fuel b (by have h := length_add_two_le_of_mem_oddSplits hp hb; omega)
        (by have h := length_add_two_le_of_mem_oddSplits hp hb; omega)]

end

end YMEYM.ActualPlanarBG20261015

