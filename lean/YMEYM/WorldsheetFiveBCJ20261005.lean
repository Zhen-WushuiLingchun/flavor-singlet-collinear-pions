import YMEYM.WorldsheetFiveFubini20261005

/-! The actual leg-2 BCJ and full insertion U(1) relations, integrated on the
ordered five-point domain. Every period is individually proved convergent. -/
namespace YMEYM.WorldsheetFiveBCJ20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators Topology
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetBCJSlice20261005 YMEYM.WorldsheetGaugeChain20261005
open YMEYM.WorldsheetBCJEndpoint20261005
open YMEYM.WorldsheetGaugeSlice20261005 YMEYM.WorldsheetFivePTBound20261005
open YMEYM.WorldsheetFiveFubini20261005

/-- Hard labels (1,3,4) embed into finite labels (1,2,3,4). -/
def hardEmbed (i : Fin 3) : Fin 4 := if i=0 then 0 else if i=1 then 2 else 3
def afterWord (first : Fin 3) (p : List (Fin 3) × List (Fin 3)) : List (Fin 4) :=
  hardEmbed first::(p.1.map hardEmbed++1::p.2.map hardEmbed)
def beforeWord (first : Fin 3) (M : List (Fin 3)) : List (Fin 4) :=
  1::((first::M).map hardEmbed)
def rowWeight (q : Kinematics) (first : Fin 3) (p : List (Fin 3) × List (Fin 3)) : ℂ :=
  incident q first+(p.1.map (incident q)).sum

theorem afterWord_perm (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) (p : List (Fin 3) × List (Fin 3))
    (hcut : p ∈ positionalCuts M) : (afterWord first p).Perm [0,1,2,3] := by
  have hs := positionalCuts_spec M p hcut
  have hm : ((first::M).map hardEmbed).Perm [0,2,3] := by
    simpa [hardEmbed] using hp.map hardEmbed
  have he : ((hardEmbed first::p.1.map hardEmbed)++1::p.2.map hardEmbed).Perm
      (1::((first::M).map hardEmbed)) := by
    simpa only [List.cons_append,← List.map_append,hs,List.map_cons] using
      (List.perm_middle (a := (1:Fin 4)) (l₁ := hardEmbed first::p.1.map hardEmbed)
        (l₂ := p.2.map hardEmbed))
  exact he.trans ((hm.cons 1).trans (List.Perm.swap 0 1 [2,3]))

theorem beforeWord_perm (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) : (beforeWord first M).Perm [0,1,2,3] := by
  have hm : ((first::M).map hardEmbed).Perm [0,2,3] := by
    simpa [hardEmbed] using hp.map hardEmbed
  exact (hm.cons 1).trans (List.Perm.swap 0 1 [2,3])

theorem chart_hardEmbed (x y : ℝ) (i : Fin 3) :
    chart x y (hardEmbed i) = hardMark y i := by
  fin_cases i <;> norm_num [hardEmbed,chart,hardMark]

theorem gaugeTerm_eq_density (q : Kinematics) (a x y : ℝ) (first : Fin 3)
    (p : List (Fin 3) × List (Fin 3)) :
    gaugeTerm (hardMark y) (hardPair q) (incident q) (a:ℂ) first p x =
      density q a (afterWord first p) x y := by
  simp only [gaugeTerm,density,finiteKN,afterWord,List.map_cons,List.map_append,
    List.map_map,Function.comp_def,chart_hardEmbed]
  norm_num [chart]

theorem gaugeBeforeFirst_eq_density (q : Kinematics) (a x y : ℝ) (first : Fin 3)
    (M : List (Fin 3)) :
    gaugeBeforeFirst (hardMark y) (hardPair q) (incident q) (a:ℂ) first M x =
      density q a (beforeWord first M) x y := by
  simp only [gaugeBeforeFirst,density,finiteKN,beforeWord,List.map_cons,List.map_map,
    Function.comp_def,chart_hardEmbed]
  norm_num [chart]

theorem hardMark_injective (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    Function.Injective (hardMark y) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals exfalso
  all_goals norm_num [hardMark] at hij
  all_goals linarith [hy.1,hy.2]

theorem hard_chain_ne_zero (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    chainTail (hardMark y first:ℂ) (M.map (fun i => (hardMark y i:ℂ))) ≠ 0 := by
  have hlist : (List.ofFn (fun i : Fin 3 => i))=[0,1,2] := by decide
  exact chainTail_perm_ofFn_ne_zero (fun i => (hardMark y i:ℂ))
    (Complex.ofReal_injective.comp (hardMark_injective y hy)) first M (hlist ▸ hp)

theorem slice_marks_ordered (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∀ i, hardMark y i ≤ 0 ∨ y ≤ hardMark y i := by
  intro i
  fin_cases i <;> simp [hardMark,hy.2.le]

theorem slice_endpoint_positive (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∀ i, (hardMark y i=0 ∨ hardMark y i=y) → 0<((a:ℂ)*incident q i).re := by
  intro i hi
  fin_cases i
  · simpa [incident] using mul_pos ha hq.1
  · simpa [incident] using mul_pos ha hq.2.1
  · norm_num [hardMark] at hi
    linarith [hy.2]

/-- Ordinary Q-side prefix BCJ, on each genuine convergent x-slice. -/
theorem five_slice_BCJ (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    ((positionalCuts M).map (fun p => rowWeight q first p*
      ∫ x in (0:ℝ)..y, density q a (afterWord first p) x y)).sum=0 := by
  have hlist : (List.ofFn (fun i : Fin 3 => i))=[0,1,2] := by decide
  have h := positive_endpoint_gaugeBCJ_sum (hardMark y) (hardPair q) (incident q) (a:ℂ)
    first M 0 y (hlist ▸ hp) (hard_chain_ne_zero first M hp y hy) hy.1
    (slice_marks_ordered y hy) (slice_endpoint_positive q a hq ha y hy)
    ⟨0,by norm_num [hardMark]⟩ ⟨1,by norm_num [hardMark]⟩
  simpa only [gaugeTerm_eq_density,rowWeight] using h

theorem five_slice_U1 (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    (∫ x in (0:ℝ)..y, density q a (beforeWord first M) x y)+
      ((positionalCuts M).map (fun p => ∫ x in (0:ℝ)..y,
        density q a (afterWord first p) x y)).sum=0 := by
  have h := positive_endpoint_gaugeU1_sum (hardMark y) (hardPair q) (incident q) (a:ℂ)
    first M 0 y (hard_chain_ne_zero first M hp y hy) hy.1.le
    (slice_marks_ordered y hy) (slice_endpoint_positive q a hq ha y hy)
  simpa only [gaugeTerm_eq_density,gaugeBeforeFirst_eq_density] using h

/-- Every weighted term has already been proved convergent in both variables. -/
theorem five_triangle_BCJ (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    ((positionalCuts M).map (fun p =>
      rowWeight q first p*trianglePeriod q a (afterWord first p))).sum=0 := by
  let f := fun p : List (Fin 3) × List (Fin 3) => fun y => rowWeight q first p*
    ∫ x in (0:ℝ)..y, density q a (afterWord first p) x y
  have hi : ∀ p ∈ positionalCuts M, IntervalIntegrable (f p) volume 0 1 := by
    intro p hcut
    exact (triangle_outer_integrable q a _ (afterWord_perm first M hp p hcut) hq ha).const_mul _
  have hInt := (listSum_intervalIntegral (positionalCuts M) f 0 1 hi).2
  have hz : (∫ y in (0:ℝ)..1, ((positionalCuts M).map (fun p => f p y)).sum)=0 := by
    calc
      _ = ∫ y in (0:ℝ)..1, (0:ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro y hy
        exact five_slice_BCJ q a hq ha first M hp y hy
      _ = 0 := intervalIntegral.integral_zero
  rw [hz] at hInt
  simpa only [f,trianglePeriod,intervalIntegral.integral_const_mul] using hInt.symm

/-- Full unweighted insertion: the soft-first slot is retained. -/
theorem five_triangle_U1 (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    trianglePeriod q a (beforeWord first M)+
      ((positionalCuts M).map (fun p => trianglePeriod q a (afterWord first p))).sum=0 := by
  let f := fun p : List (Fin 3) × List (Fin 3) => fun y =>
    ∫ x in (0:ℝ)..y, density q a (afterWord first p) x y
  have hi : ∀ p ∈ positionalCuts M, IntervalIntegrable (f p) volume 0 1 := by
    intro p hcut
    exact triangle_outer_integrable q a _ (afterWord_perm first M hp p hcut) hq ha
  obtain ⟨hSumInt,hSumEq⟩ := listSum_intervalIntegral (positionalCuts M) f 0 1 hi
  have hb := triangle_outer_integrable q a _ (beforeWord_perm first M hp) hq ha
  change (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..y, density q a (beforeWord first M) x y)+
    ((positionalCuts M).map (fun p => ∫ y in (0:ℝ)..1, f p y)).sum=0
  rw [← hSumEq,← intervalIntegral.integral_add hb hSumInt]
  calc
    _ = ∫ y in (0:ℝ)..1, (0:ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro y hy
      exact five_slice_U1 q a hq ha first M hp y hy
    _ = 0 := intervalIntegral.integral_zero

/-- Manuscript B.1 at n=5 gives a², with no convention phase adjustment. -/
def positiveChartPeriod (q : Kinematics) (a : ℝ) (W : List (Fin 4)) : ℂ :=
  (a:ℂ)^2*trianglePeriod q a W

theorem five_positiveChart_BCJ (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    ((positionalCuts M).map (fun p =>
      rowWeight q first p*positiveChartPeriod q a (afterWord first p))).sum=0 := by
  unfold positiveChartPeriod
  have he : ((positionalCuts M).map (fun p => rowWeight q first p*
      ((a:ℂ)^2*trianglePeriod q a (afterWord first p)))).sum =
      (a:ℂ)^2*((positionalCuts M).map (fun p => rowWeight q first p*
        trianglePeriod q a (afterWord first p))).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    ring
  rw [he,five_triangle_BCJ q a hq ha first M hp,mul_zero]

theorem five_positiveChart_U1 (q : Kinematics) (a : ℝ) (hq : OpenCone q) (ha : 0<a)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    positiveChartPeriod q a (beforeWord first M)+
      ((positionalCuts M).map (fun p => positiveChartPeriod q a (afterWord first p))).sum=0 := by
  unfold positiveChartPeriod
  rw [List.sum_map_mul_left,← mul_add,five_triangle_U1 q a hq ha first M hp,mul_zero]

def dictionaryWords : List (List (Fin 4)) :=
  (([0,1,2] : List (Fin 3)).permutations').flatMap (fun H => match H with
    | [] => []
    | first::M => beforeWord first M::((positionalCuts M).map (afterWord first)))

/-- Six hard orders times four slots exhaust all 24 infinity-last Q words. -/
theorem dictionaryWords_perm : finiteWords.Perm dictionaryWords := by decide

theorem all_words_row_coverage (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    W ∈ dictionaryWords := dictionaryWords_perm.mem_iff.mp ((mem_finiteWords W).mpr hW)

end
end YMEYM.WorldsheetFiveBCJ20261005
