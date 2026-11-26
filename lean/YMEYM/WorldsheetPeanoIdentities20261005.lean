import YMEYM.WorldsheetBGU120261005

/-! Conditional inheritance of the already proved actual period relations.
Only one-sided limits are inputs. No family germ, residue theorem, or uniform
alpha-zero bound is asserted. -/
namespace YMEYM.WorldsheetPeanoIdentities20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter Set
open scoped Topology
open YMEYM.WorldsheetBCJPT20261005 YMEYM.WorldsheetFivePTBound20261005
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveBCJ20261005

/-- Actual nested Peano limits along positive real alpha. -/
def HasRightCoefficients2 (f : ℝ → ℂ) (c0 c1 c2 : ℂ) : Prop :=
  Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c0) ∧
  Tendsto (fun a => (f a-c0)/(a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 c1) ∧
  Tendsto (fun a => (f a-c0-(a:ℂ)*c1)/(a:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 c2)

theorem coefficients_const_zero : HasRightCoefficients2 (fun _ => 0) 0 0 0 := by
  simp only [HasRightCoefficients2,sub_zero,mul_zero,zero_div]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩

theorem coefficients_add (f g : ℝ → ℂ) (f0 f1 f2 g0 g1 g2 : ℂ)
    (hf : HasRightCoefficients2 f f0 f1 f2) (hg : HasRightCoefficients2 g g0 g1 g2) :
    HasRightCoefficients2 (fun a => f a+g a) (f0+g0) (f1+g1) (f2+g2) := by
  refine ⟨hf.1.add hg.1,?_,?_⟩
  · convert hf.2.1.add hg.2.1 using 1
    ext a
    ring
  · convert hf.2.2.add hg.2.2 using 1
    ext a
    ring

theorem coefficients_const_mul (w : ℂ) (f : ℝ → ℂ) (c0 c1 c2 : ℂ)
    (hf : HasRightCoefficients2 f c0 c1 c2) :
    HasRightCoefficients2 (fun a => w*f a) (w*c0) (w*c1) (w*c2) := by
  refine ⟨hf.1.const_mul w,?_,?_⟩
  · convert hf.2.1.const_mul w using 1
    ext a
    ring
  · convert hf.2.2.const_mul w using 1
    ext a
    ring

theorem coefficients_list_sum {ι : Type*} (L : List ι) (f : ι → ℝ → ℂ)
    (c0 c1 c2 : ι → ℂ)
    (hf : ∀ i ∈ L, HasRightCoefficients2 (f i) (c0 i) (c1 i) (c2 i)) :
    HasRightCoefficients2 (fun a => (L.map (fun i => f i a)).sum)
      (L.map c0).sum (L.map c1).sum (L.map c2).sum := by
  induction L with
  | nil => simpa only [List.map_nil,List.sum_nil] using coefficients_const_zero
  | cons i L ih =>
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons,List.sum_cons] using
      coefficients_add (f i) (fun a => (L.map (fun j => f j a)).sum)
        (c0 i) (c1 i) (c2 i) (L.map c0).sum (L.map c1).sum (L.map c2).sum
        (hf i List.mem_cons_self) ht

theorem coefficients_zero_of_positive_identity (f : ℝ → ℂ) (c0 c1 c2 : ℂ)
    (hf : HasRightCoefficients2 f c0 c1 c2) (hz : ∀ a : ℝ, 0<a → f a=0) :
    c0=0 ∧ c1=0 ∧ c2=0 := by
  have h0lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hz a ha).symm)
  have h0 : c0=0 := tendsto_nhds_unique hf.1 h0lim
  have h1lim : Tendsto (fun a => (f a-c0)/(a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      simp [hz a ha,h0])
  have h1 : c1=0 := tendsto_nhds_unique hf.2.1 h1lim
  have h2lim : Tendsto (fun a => (f a-c0-(a:ℂ)*c1)/(a:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      simp [hz a ha,h0,h1])
  exact ⟨h0,h1,tendsto_nhds_unique hf.2.2 h2lim⟩

theorem list_sum_difference {ι : Type*} (L : List ι) (f g : ι → ℂ) :
    (L.map (fun i => f i-g i)).sum=(L.map f).sum-(L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- BCJ of every actual period coefficient, when those Peano limits exist. -/
theorem five_positiveChart_BCJ_coefficients (q : Kinematics) (hq : OpenCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (c : List (Fin 4) → Fin 3 → ℂ)
    (hc : ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c W 0) (c W 1) (c W 2)) :
    ∀ k : Fin 3, ((positionalCuts M).map (fun p => rowWeight q first p*c (afterWord first p) k)).sum=0 := by
  have hs := coefficients_list_sum (positionalCuts M)
    (fun p a => rowWeight q first p*positiveChartPeriod q a (afterWord first p))
    (fun p => rowWeight q first p*c (afterWord first p) 0)
    (fun p => rowWeight q first p*c (afterWord first p) 1)
    (fun p => rowWeight q first p*c (afterWord first p) 2)
    (fun p hcut => coefficients_const_mul _ _ _ _ _ (hc _ (afterWord_perm first M hp p hcut)))
  have hz := coefficients_zero_of_positive_identity _ _ _ _ hs
    (fun a ha => five_positiveChart_BCJ q a hq ha first M hp)
  intro k
  fin_cases k
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2

/-- Full insertion includes the soft-first slot, using the actual proved U(1). -/
theorem five_positiveChart_U1_coefficients (q : Kinematics) (hq : OpenCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (c : List (Fin 4) → Fin 3 → ℂ)
    (hc : ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c W 0) (c W 1) (c W 2)) :
    ∀ k : Fin 3, c (beforeWord first M) k+
      ((positionalCuts M).map (fun p => c (afterWord first p) k)).sum=0 := by
  have hs := coefficients_list_sum (beforeWord first M::(positionalCuts M).map (afterWord first))
    (fun W a => positiveChartPeriod q a W) (fun W => c W 0) (fun W => c W 1) (fun W => c W 2)
    (by
      intro W hW
      simp only [List.mem_cons,List.mem_map] at hW
      rcases hW with rfl | ⟨p,hcut,rfl⟩
      · exact hc _ (beforeWord_perm first M hp)
      · exact hc _ (afterWord_perm first M hp p hcut))
  have hz := coefficients_zero_of_positive_identity _ _ _ _ hs (by
    intro a ha
    simpa only [List.map_cons,List.map_map,Function.comp_def,List.sum_cons] using
      five_positiveChart_U1 q a hq ha first M hp)
  intro k
  fin_cases k
  · simpa [List.map_map,Function.comp_def] using hz.1
  · simpa [List.map_map,Function.comp_def] using hz.2.1
  · simpa [List.map_map,Function.comp_def] using hz.2.2

/-- The soft-first closure applies to the actual worldsheet/BG weight-2
difference too. The common BG phase remains an explicit scalar convention. -/
theorem five_weight2_difference_U1 (q : Kinematics) (hq : OpenCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (c : List (Fin 4) → Fin 3 → ℂ)
    (hc : ∀ W : List (Fin 4), W.Perm [0,1,2,3] →
      HasRightCoefficients2 (fun a => positiveChartPeriod q a W) (c W 0) (c W 1) (c W 2))
    (s : ℕ → ℕ → ℂ) (zeta phase : ℂ) :
    (c (beforeWord first M) 2-phase*zeta*
      (YMEYM.DiskPeriodBG.numer s [1,2,3,4]
        ((beforeWord first M).map YMEYM.WorldsheetBGU120261005.sourceLabel)).2)+
    ((positionalCuts M).map (fun p => c (afterWord first p) 2-phase*zeta*
      (YMEYM.DiskPeriodBG.numer s [1,2,3,4]
        ((afterWord first p).map YMEYM.WorldsheetBGU120261005.sourceLabel)).2)).sum=0 := by
  have hw := five_positiveChart_U1_coefficients q hq first M hp c hc 2
  have hb := YMEYM.WorldsheetBGU120261005.five_BG_U1_weight2 s zeta phase first M
  rw [list_sum_difference]
  linear_combination hw-hb

end
end YMEYM.WorldsheetPeanoIdentities20261005
