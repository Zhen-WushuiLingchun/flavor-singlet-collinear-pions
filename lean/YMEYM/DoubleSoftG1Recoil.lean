import YMEYM.DoubleSoftG1Algebra

namespace PionProjection.DoubleSoft.G1
noncomputable section
open YMEYM ChiralSoftRegular CayleyCollinearInterpolation
variable {K ι : Type*} [Field K]
local notation "VS" => (ι → PowerSeries K)

def freezeHard (x : VS) : VS := constVec (atZero x)

theorem atZero_freezeHard (x : VS) : atZero (freezeHard x) = atZero x := zero_const _
theorem first_freezeHard (x : VS) : first (freezeHard x) = 0 := first_const _

private theorem freeze_add (x y : VS) : freezeHard (x+y) = freezeHard x + freezeHard y := by
  funext i; simp [freezeHard,constVec,atZero]

private theorem freeze_sum (w : List VS) : (w.map freezeHard).sum = freezeHard w.sum := by
  induction w with
  | nil => funext i; simp [freezeHard,constVec,atZero]
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih,freeze_add]

variable [Fintype ι] [DecidableEq ι]
private theorem null_freeze (G : Matrix ι ι K) (x : VS) (hx : seriesMetric G x x = 0) :
    seriesMetric G (freezeHard x) (freezeHard x) = 0 := by
  have hz := congrArg PowerSeries.constantCoeff hx
  rw [metric_zero,map_zero] at hz
  have he : seriesMetric G (freezeHard x) (freezeHard x) =
      PowerSeries.C (Matrix.toBilin' G (atZero x) (atZero x)) := by
    simp [seriesMetric,Matrix.toBilin'_apply,freezeHard,constVec]
  simp [he,hz]

abbrev axisXU (G : Matrix ι ι K) (x r : VS) (p : ι → K) :=
  recoilFirst G (freezeHard x) (freezeHard r) (-p)
abbrev axisRU (G : Matrix ι ι K) (x r : VS) (p : ι → K) :=
  recoilSecond G (freezeHard x) (freezeHard r) (-p)
abbrev axisXV (G : Matrix ι ι K) (x r : VS) (p : ι → K) := recoilFirst G x r p
abbrev axisRV (G : Matrix ι ι K) (x r : VS) (p : ι → K) := recoilSecond G x r p

structure AxisHardData (G : Matrix ι ι K) (p q : ι → K) (l : VS) (T : List VS) (x r : VS) :
    Prop where
  consU : (hardWord (freezeHard l) (T.map freezeHard ++ [axisXU G x r p]) (axisRU G x r p)).sum +
    parent p = 0
  consV : (hardWord l (T ++ [axisXV G x r p]) (axisRV G x r p)).sum + parent q = 0
  nullU : ∀ k ∈ hardWord (freezeHard l) (T.map freezeHard ++ [axisXU G x r p]) (axisRU G x r p),
    seriesMetric G k k = 0
  nullV : ∀ k ∈ hardWord l (T ++ [axisXV G x r p]) (axisRV G x r p), seriesMetric G k k = 0
  zeroXU : atZero (axisXU G x r p) = atZero x
  zeroRU : atZero (axisRU G x r p) = atZero r
  zeroXV : atZero (axisXV G x r p) = atZero x
  zeroRV : atZero (axisRV G x r p) = atZero r
  firstX : first (axisXU G x r p) + first (axisXV G x r p) = first x
  firstR : first (axisRU G x r p) + first (axisRV G x r p) = first r
  endpointSum : ((hardWord l (T++[x]) r).map atZero).sum = 0

theorem axisHardData [CharZero K] (G : Matrix ι ι K) (p q : ι → K) (l : VS)
    (T : List VS) (x r : VS) (hsymm : ∀ i j, G i j = G j i)
    (hCons : (hardWord l (T++[x]) r).sum + parent p + parent q = 0)
    (hNull : ∀ k ∈ hardWord l (T++[x]) r, seriesMetric G k k = 0)
    (hPair : Matrix.toBilin' G (atZero x) (atZero r) ≠ 0) : AxisHardData G p q l T x r := by
  have hx := hNull x (by simp [hardWord])
  have hr := hNull r (by simp [hardWord])
  have hu := recoil_data G hsymm (freezeHard x) (freezeHard r) (-p)
    (null_freeze G x hx) (null_freeze G r hr) (by simpa only [atZero_freezeHard] using hPair)
  have hv := recoil_data G hsymm x r p hx hr hPair
  dsimp only at hu hv
  obtain ⟨hnxu,hnru,hxu,hru,hfxu,hfru⟩ := hu
  obtain ⟨hnxv,hnrv,hxv,hrv,hfxv,hfrv⟩ := hv
  simp only [first_freezeHard,atZero_freezeHard,map_neg,neg_neg,zero_add,zero_sub] at hxu hru hfxu hfru
  have endpoint : ((hardWord l (T++[x]) r).map atZero).sum = 0 := by
    rw [zero_sum]
    have z := congrArg atZero hCons
    simpa only [zero_add_vec,zero_parent,add_zero,show atZero (0 : VS) = 0 by
      funext i; simp [atZero]] using z
  have hf : freezeHard ((hardWord l (T++[x]) r).sum) = 0 := by
    rw [freezeHard,← zero_sum,endpoint]
    funext i; simp [constVec]
  have su := recoil_sum G (freezeHard x) (freezeHard r) (-p)
  have sv := recoil_sum G x r p
  have hsum (a : VS) (w : List VS) (b c : VS) :
      (hardWord a (w++[b]) c).sum = a+w.sum+(b+c) := by simp [hardWord]; abel
  refine ⟨?_,?_,?_,?_,hxu,hru,hxv,hrv,?_,?_,endpoint⟩
  · rw [hsum,su,parent_neg,freeze_sum]
    rw [hsum,freeze_add,freeze_add,freeze_add] at hf
    linear_combination (norm := abel) hf
  · rw [hsum,sv]
    rw [hsum] at hCons
    linear_combination (norm := abel) hCons
  · intro k hk
    simp only [hardWord,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | (hk | rfl) | rfl
    · exact null_freeze G l (hNull l (by simp [hardWord]))
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
      exact null_freeze G z (hNull z (by simp [hardWord,hz]))
    · exact hnxu
    · exact hnru
  · intro k hk
    simp only [hardWord,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | (hk | rfl) | rfl
    · exact hNull _ (by simp [hardWord])
    · exact hNull k (by simp [hardWord,hk])
    · exact hnxv
    · exact hnrv
  · dsimp only [axisXU,axisXV]
    rw [hfxu,hfxv,neg_div,neg_smul]
    abel
  · dsimp only [axisRU,axisRV]
    rw [hfru,hfrv,neg_div,neg_smul]
    abel

end
end PionProjection.DoubleSoft.G1
