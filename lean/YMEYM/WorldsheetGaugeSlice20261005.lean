import YMEYM.WorldsheetGaugeIntegrability20261005

/-! Actual infinity-last open-chain slice integrals. Finite-row conservation
and derivative integrability are derived or unnecessary, never BCJ inputs. -/

namespace YMEYM.WorldsheetGaugeSlice20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology BigOperators
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetBCJKN20261005 YMEYM.WorldsheetBCJSlice20261005
open YMEYM.WorldsheetBCJEndpoint20261005
open YMEYM.WorldsheetGaugeChain20261005 YMEYM.WorldsheetGaugeIntegrability20261005

def gaugeSliceIntegrand {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m) (M : List (Fin m)) (y : ℝ) : ℂ :=
  actualKN z q w a y*gaugeInsertionSum (fun i => (z i:ℂ)) w (y:ℂ) first M

def gaugeSlicePrimitive {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m) (M : List (Fin m)) (y : ℝ) : ℂ :=
  openPT ((first::M).map (fun i => (z i:ℂ)))*actualKN z q w a y

theorem finiteWord_sum_eq_fin_sum {m : ℕ} (first : Fin m) (M : List (Fin m))
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i))) (g : Fin m → ℂ) :
    ((first::M).map g).sum = ∑ i, g i := by
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using (hperm.map g).sum_eq

theorem gaugeSliceIntegrand_eq {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m) (M : List (Fin m)) (y : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) : gaugeSliceIntegrand z q w a first M y =
      -openPT ((first::M).map (fun i => (z i:ℂ)))*
        (actualKN z q w a y*rowReciprocal z w y) := by
  have hx : ∀ i ∈ first::M, (y:ℂ)-(z i:ℂ) ≠ 0 := by
    intro i _
    simpa only [← ofReal_sub] using ofReal_ne_zero.mpr (hy i)
  unfold gaugeSliceIntegrand
  rw [gaugeInsertionSum_eq _ _ _ _ _ hbase hx,finiteWord_sum_eq_fin_sum first M hperm]
  unfold rowReciprocal
  ring

/-- Literal infinity-last differential BCJ, with no false finite-row-zero premise. -/
theorem gaugeBCJ_differential {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m) (M : List (Fin m)) (y : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) :
    a*gaugeSliceIntegrand z q w a first M y =
      -openPT ((first::M).map (fun i => (z i:ℂ)))*deriv (actualKN z q w a) y := by
  rw [gaugeSliceIntegrand_eq z q w a first M y hperm hbase hy,
    (actualKN_hasDerivAt z q w a y hy).deriv]
  ring

theorem gaugeSlicePrimitive_hasDerivAt {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ)
    (first : Fin m) (M : List (Fin m)) (y : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hy : ∀ i, y-z i ≠ 0) :
    HasDerivAt (gaugeSlicePrimitive z q w a first M) (-a*gaugeSliceIntegrand z q w a first M y) y := by
  change HasDerivAt (fun u => openPT ((first::M).map (fun i => (z i:ℂ)))*actualKN z q w a u) _ y
  rw [gaugeSliceIntegrand_eq z q w a first M y hperm hbase hy]
  convert (actualKN_hasDerivAt z q w a y hy).const_mul
    (openPT ((first::M).map (fun i => (z i:ℂ)))) using 1
  ring

theorem gaugeSlice_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (l r : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l ≤ r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re) :
    IntervalIntegrable (gaugeSliceIntegrand z q w a first M) volume l r := by
  apply ((actualKN_rowReciprocal_intervalIntegrable z q w a l r hab hz he).const_mul
    (-openPT ((first::M).map (fun i => (z i:ℂ))))).congr_uIoo
  rw [uIoo_of_le hab]
  intro y hy
  exact (gaugeSliceIntegrand_eq z q w a first M y hperm hbase
    (noncollision_on_ordered_slice z l r y hz hy)).symm

/-- Actual primitive, actual derived integrability, positive endpoint exponents. -/
theorem positive_endpoint_gaugeBCJ {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (l r : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l < r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re)
    (hl : ∃ i, z i=l) (hr : ∃ i, z i=r) :
    (∫ y in l..r, gaugeSliceIntegrand z q w a first M y)=0 := by
  obtain ⟨iL,hiL⟩ := hl
  obtain ⟨iR,hiR⟩ := hr
  have ha := scalar_nonzero_of_positive_endpoint w a iL (he iL (Or.inl hiL))
  have hInt := gaugeSlice_intervalIntegrable z q w a first M l r hperm hbase hab.le hz he
  have hC : ContinuousOn (gaugeSlicePrimitive z q w a first M) (Icc l r) :=
    continuousOn_const.mul (actualKN_continuousOn_positive_endpoints z q w a l r hz he)
  have hd : ∀ y ∈ Ioo l r, HasDerivAt (gaugeSlicePrimitive z q w a first M)
      (-a*gaugeSliceIntegrand z q w a first M y) y :=
    fun y hy => gaugeSlicePrimitive_hasDerivAt z q w a first M y hperm hbase
      (noncollision_on_ordered_slice z l r y hz hy)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hC hd (hInt.const_mul (-a))
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hL := actualKN_zero_at_positive_mark z q w a l iL hiL (he iL (Or.inl hiL))
  have hR := actualKN_zero_at_positive_mark z q w a r iR hiR (he iR (Or.inr hiR))
  simp only [gaugeSlicePrimitive,hL,hR,mul_zero,sub_zero] at hFTC
  exact (mul_eq_zero.mp hFTC).resolve_left (neg_ne_zero.mpr ha)

def gaugeTerm {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (p : List (Fin m) × List (Fin m)) (y : ℝ) : ℂ :=
  actualKN z q w a y*openPT ((z first:ℂ)::(p.1.map (fun i => (z i:ℂ))++
    (y:ℂ)::p.2.map (fun i => (z i:ℂ))))

def gaugeBeforeFirst {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first : Fin m) (M : List (Fin m)) (y : ℝ) : ℂ :=
  actualKN z q w a y*openPT ((y:ℂ)::((first::M).map (fun i => (z i:ℂ))))

theorem gaugeTerm_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (p : List (Fin m) × List (Fin m)) (l r : ℝ)
    (hp : p ∈ positionalCuts M)
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l ≤ r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re) :
    IntervalIntegrable (gaugeTerm z q w a first p) volume l r := by
  let P := openPT ((first::M).map (fun i => (z i:ℂ)))
  have hPrev := actualQuotient_intervalIntegrable z q w a l r (lastAt first p.1) hab hz he
  have hx (y : ℝ) (hy : y ∈ Ioo l r) : ∀ i ∈ first::M, (y:ℂ)-(z i:ℂ) ≠ 0 := by
    intro i _
    simpa only [← ofReal_sub] using
      ofReal_ne_zero.mpr (noncollision_on_ordered_slice z l r y hz hy i)
  cases hR : p.2 with
  | nil =>
    apply (hPrev.neg.const_mul P).congr_uIoo
    rw [uIoo_of_le hab]
    intro y hy
    change P*(-actualQuotient z q w a (lastAt first p.1) y)=gaugeTerm z q w a first p y
    unfold gaugeTerm
    rw [openPT_insert_cut _ (y:ℂ) first M p hp hbase (hx y hy)]
    simp only [hR,List.map_nil,nextAt,infinityValue,zero_sub,actualQuotient,div_eq_mul_inv]
    dsimp [P]
    ring
  | cons b bs =>
    apply ((actualQuotient_intervalIntegrable z q w a l r b hab hz he).sub hPrev).const_mul P |>.congr_uIoo
    rw [uIoo_of_le hab]
    intro y hy
    change P*(actualQuotient z q w a b y-actualQuotient z q w a (lastAt first p.1) y)=
      gaugeTerm z q w a first p y
    unfold gaugeTerm
    rw [openPT_insert_cut _ (y:ℂ) first M p hp hbase (hx y hy)]
    simp only [hR,List.map_cons,nextAt,infinityValue,actualQuotient,div_eq_mul_inv]
    dsimp [P]
    simp only [List.map_cons]
    ring

theorem gaugeBeforeFirst_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (l r : ℝ) (hab : l ≤ r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re) :
    IntervalIntegrable (gaugeBeforeFirst z q w a first M) volume l r := by
  apply ((actualQuotient_intervalIntegrable z q w a l r first hab hz he).const_mul
    (openPT ((first::M).map (fun i => (z i:ℂ))))).congr_uIoo
  intro y _
  change openPT ((first::M).map (fun i => (z i:ℂ)))*actualQuotient z q w a first y =
    gaugeBeforeFirst z q w a first M y
  unfold gaugeBeforeFirst actualQuotient
  rw [List.map_cons,openPT_insert_start]
  simp only [div_eq_mul_inv]
  ring

/-- BCJ as a weighted sum of genuine, separately convergent PT integrals. -/
theorem positive_endpoint_gaugeBCJ_sum {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (l r : ℝ)
    (hperm : (first::M).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l < r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re)
    (hl : ∃ i, z i=l) (hr : ∃ i, z i=r) :
    ((positionalCuts M).map (fun p => (w first+(p.1.map w).sum)*
      ∫ y in l..r, gaugeTerm z q w a first p y)).sum=0 := by
  let f := fun p : List (Fin m) × List (Fin m) =>
    fun y => (w first+(p.1.map w).sum)*gaugeTerm z q w a first p y
  have hi : ∀ p ∈ positionalCuts M, IntervalIntegrable (f p) volume l r := by
    intro p hp
    exact (gaugeTerm_intervalIntegrable z q w a first M p l r hp hbase hab.le hz he).const_mul _
  have hInt := (listSum_intervalIntegral (positionalCuts M) f l r hi).2
  have hEq (y : ℝ) : ((positionalCuts M).map (fun p => f p y)).sum =
      gaugeSliceIntegrand z q w a first M y := by
    unfold f gaugeTerm gaugeSliceIntegrand gaugeInsertionSum
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    ring
  simp_rw [hEq] at hInt
  rw [positive_endpoint_gaugeBCJ z q w a first M l r hperm hbase hab hz he hl hr] at hInt
  simpa only [f,intervalIntegral.integral_const_mul] using hInt.symm

/-- The unweighted full insertion relation retains the soft-first slot. -/
theorem positive_endpoint_gaugeU1_sum {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (first : Fin m)
    (M : List (Fin m)) (l r : ℝ)
    (hbase : chainTail (z first:ℂ) (M.map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l ≤ r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 0 < (a*w i).re) :
    (∫ y in l..r, gaugeBeforeFirst z q w a first M y)+
      ((positionalCuts M).map (fun p => ∫ y in l..r, gaugeTerm z q w a first p y)).sum=0 := by
  have hi : ∀ p ∈ positionalCuts M, IntervalIntegrable (gaugeTerm z q w a first p) volume l r :=
    fun p hp => gaugeTerm_intervalIntegrable z q w a first M p l r hp hbase hab hz he
  obtain ⟨hSumInt,hSumEq⟩ := listSum_intervalIntegral (positionalCuts M)
    (gaugeTerm z q w a first) l r hi
  rw [← hSumEq,← intervalIntegral.integral_add
    (gaugeBeforeFirst_intervalIntegrable z q w a first M l r hab hz he) hSumInt]
  have hEq : (Ioo l r).EqOn (fun y => gaugeBeforeFirst z q w a first M y+
      ((positionalCuts M).map (fun p => gaugeTerm z q w a first p y)).sum) (fun _ => 0) := by
    intro y hy
    have hx : ∀ i ∈ first::M, (y:ℂ)-(z i:ℂ) ≠ 0 := by
      intro i _
      simpa only [← ofReal_sub] using
        ofReal_ne_zero.mpr (noncollision_on_ordered_slice z l r y hz hy i)
    have h := congrArg (fun v => actualKN z q w a y*v)
      (fullInsertionSum_zero (fun i => (z i:ℂ)) (y:ℂ) first M hbase hx)
    unfold fullInsertionSum at h
    rw [mul_add,← List.sum_map_mul_left] at h
    simpa only [gaugeBeforeFirst,gaugeTerm,mul_zero] using! h
  rw [intervalIntegral.integral_congr_Ioo_of_le hab hEq,intervalIntegral.integral_zero]

end
end YMEYM.WorldsheetGaugeSlice20261005
