import YMEYM.WorldsheetBCJSlice20261005

/-! A genuine convergent ordered slice with endpoint collisions. Re exponents
greater than one are an independent sufficient condition, not an IBP assumption. -/

namespace YMEYM.WorldsheetBCJEndpoint20261005

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology BigOperators
open YMEYM.WorldsheetPTBoundary20261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetKNCollision20261005 YMEYM.WorldsheetBCJKN20261005
open YMEYM.WorldsheetBCJSlice20261005

def sideSign (l z : ℝ) : ℂ := if z ≤ l then 1 else -1

theorem distancePower_div_pos (d : ℝ) (b : ℂ) (hd : 0 < d) :
    distancePower d b/(d:ℂ) = distancePower d (b-1) := by
  unfold distancePower
  rw [abs_of_pos hd, cpow_sub _ _ (ofReal_ne_zero.mpr hd.ne'),cpow_one]

theorem distancePower_div_neg (d : ℝ) (b : ℂ) (hd : d < 0) :
    distancePower d b/(d:ℂ) = -distancePower d (b-1) := by
  have h := congrArg Neg.neg (distancePower_div_pos (-d) b (by linarith))
  simpa only [distancePower_neg,ofReal_neg,div_neg,neg_neg] using h

theorem distancePower_div_side (z l r y : ℝ) (b : ℂ) (hy : y ∈ Ioo l r)
    (hz : z ≤ l ∨ r ≤ z) :
    distancePower (y-z) b/((y-z:ℝ):ℂ) =
      sideSign l z*distancePower (y-z) (b-1) := by
  by_cases h : z ≤ l
  · simp only [sideSign,ite_eq_left h,one_mul]
    exact distancePower_div_pos _ _ (by linarith [hy.1])
  · have hR : r ≤ z := hz.resolve_left h
    simp only [sideSign,ite_eq_right h,neg_one_mul]
    exact distancePower_div_neg _ _ (by linarith [hy.2])

theorem distanceFactor_continuousOn (z l r : ℝ) (b : ℂ)
    (hz : z ≤ l ∨ r ≤ z) (hb : (z=l ∨ z=r) → 0 < b.re) :
    ContinuousOn (fun y => distancePower (y-z) b) (Icc l r) := by
  intro y hy
  have hc : 0 < b.re ∨ |y-z| ≠ 0 := by
    by_cases h : y-z = 0
    · left
      apply hb
      rcases hz with hz | hz
      · left; linarith [hy.1]
      · right; linarith [hy.2]
    · exact Or.inr (abs_ne_zero.mpr h)
  have hd : ContinuousAt (fun u : ℝ => distancePower (u-z) b) y :=
    (continuousAt_ofReal_cpow |y-z| b hc).comp_of_eq
      ((continuousAt_id.sub continuousAt_const).abs.prodMk continuousAt_const) rfl
  exact hd.continuousWithinAt

def softDerivativeExtended {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (a : ℂ) (l y : ℝ) : ℂ :=
  ∑ i, (a*w i)*sideSign l (z i)*distancePower (y-z i) (a*w i-1)*
    ∏ j ∈ (Finset.univ.erase i), distancePower (y-z j) (a*w j)

def actualDerivativeExtended {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (l y : ℝ) : ℂ :=
  softDerivativeExtended z w a l y * externalKN z q a

theorem softDerivativeExtended_eq {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (a : ℂ) (l r y : ℝ) (hy : y ∈ Ioo l r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i) :
    softDerivativeExtended z w a l y = a*softKN z w a y*rowReciprocal z w y := by
  unfold softDerivativeExtended rowReciprocal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp : distancePower (y-z i) (a*w i)*
      (∏ j ∈ Finset.univ.erase i, distancePower (y-z j) (a*w j)) = softKN z w a y :=
    Finset.mul_prod_erase Finset.univ
      (fun j => distancePower (y-z j) (a*w j)) (Finset.mem_univ i)
  calc
    _ = (a*w i)*(distancePower (y-z i) (a*w i)/((y-z i:ℝ):ℂ))*
        (∏ j ∈ Finset.univ.erase i, distancePower (y-z j) (a*w j)) := by
      rw [distancePower_div_side (z i) l r y (a*w i) hy (hz i)]
      ring
    _ = a*(distancePower (y-z i) (a*w i)*
        (∏ j ∈ Finset.univ.erase i, distancePower (y-z j) (a*w j)))*
        (w i/((y:ℂ)-(z i:ℂ))) := by rw [ofReal_sub]; ring
    _ = _ := by rw [hp]

theorem actualDerivativeExtended_eq {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (l r y : ℝ) (hy : y ∈ Ioo l r)
    (hz : ∀ i, z i ≤ l ∨ r ≤ z i) :
    actualDerivativeExtended z q w a l y = a*actualKN z q w a y*rowReciprocal z w y := by
  rw [actualDerivativeExtended,softDerivativeExtended_eq z w a l r y hy hz]
  unfold actualKN
  ring

theorem actualKN_continuousOn_closed_slice {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re) :
    ContinuousOn (actualKN z q w a) (Icc l r) := by
  have hs : ContinuousOn (softKN z w a) (Icc l r) := by
    unfold softKN
    apply continuousOn_finsetProd
    intro i _
    exact distanceFactor_continuousOn (z i) l r (a*w i) (hz i)
      (fun h => lt_trans (by norm_num) (he i h))
  exact hs.mul continuousOn_const

theorem actualDerivativeExtended_continuousOn {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re) :
    ContinuousOn (actualDerivativeExtended z q w a l) (Icc l r) := by
  have hs : ContinuousOn (softDerivativeExtended z w a l) (Icc l r) := by
    unfold softDerivativeExtended
    apply continuousOn_finsetSum
    intro i _
    have hi : ContinuousOn (fun y => distancePower (y-z i) (a*w i-1)) (Icc l r) :=
      distanceFactor_continuousOn (z i) l r (a*w i-1) (hz i) (by
        intro h
        have hh := he i h
        simp only [sub_re,one_re]
        linarith)
    have hp : ContinuousOn (fun y => ∏ j ∈ Finset.univ.erase i,
        distancePower (y-z j) (a*w j)) (Icc l r) := by
      apply continuousOn_finsetProd
      intro j _
      exact distanceFactor_continuousOn (z j) l r (a*w j) (hz j)
        (fun h => lt_trans (by norm_num) (he j h))
    exact (continuousOn_const.mul hi).mul hp
  exact hs.mul continuousOn_const

theorem actualKN_zero_at_mark {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (y : ℝ) (i : Fin m) (hi : z i=y)
    (he : 1 < (a*w i).re) : actualKN z q w a y = 0 := by
  have hn : a*w i ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hf : distancePower (y-z i) (a*w i) = 0 := by simp [hi,distancePower,zero_cpow hn]
  have hp := Finset.mul_prod_erase Finset.univ
    (fun j => distancePower (y-z j) (a*w j)) (Finset.mem_univ i)
  rw [hf,zero_mul] at hp
  unfold actualKN softKN
  rw [← hp,zero_mul]

theorem scalar_nonzero_of_endpoint {m : ℕ} (w : Fin m → ℂ) (a : ℂ)
    (i : Fin m) (he : 1 < (a*w i).re) : a ≠ 0 := by
  intro h
  rw [h,zero_mul,zero_re] at he
  norm_num at he

/-- Genuine convergent one-dimensional Q-side BCJ; no boundary or IBP input. -/
theorem convergent_ordered_slice_BCJ {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (first last : Fin m) (M : List (Fin m))
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l < r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re)
    (hl : ∃ i, z i=l) (hr : ∃ i, z i=r) (hrow : (∑ i, w i)=0) :
    IntervalIntegrable (sliceIntegrand z q w a first last M) volume l r ∧
      (∫ y in l..r, sliceIntegrand z q w a first last M y)=0 := by
  obtain ⟨iL,hiL⟩ := hl
  obtain ⟨iR,hiR⟩ := hr
  have ha := scalar_nonzero_of_endpoint w a iL (he iL (Or.inl hiL))
  have hy (y : ℝ) (hy : y ∈ Ioo l r) : ∀ i, y-z i ≠ 0 := by
    intro i h
    rcases hz i with hzi | hzi <;> linarith [hy.1,hy.2]
  let P := literalPT ((hardWord first M last).map (fun i => (z i:ℂ)))
  let D := actualDerivativeExtended z q w a l
  have hD : ContinuousOn D (Icc l r) := actualDerivativeExtended_continuousOn z q w a l r hz he
  have hc : ContinuousOn (fun y => (-P/a)*D y) (Icc l r) := continuousOn_const.mul hD
  have hEq (y : ℝ) (hy' : y ∈ Ioo l r) :
      (-P/a)*D y = sliceIntegrand z q w a first last M y := by
    rw [sliceIntegrand_eq z q w a first last M y hperm hbase (hy y hy') hrow]
    dsimp [P,D]
    rw [actualDerivativeExtended_eq z q w a l r y hy' hz]
    field_simp
  have hInt : IntervalIntegrable (sliceIntegrand z q w a first last M) volume l r := by
    have hcu : ContinuousOn (fun y => (-P/a)*D y) (uIcc l r) := by
      simpa only [uIcc_of_le hab.le] using hc
    apply hcu.intervalIntegrable.congr_uIoo
    rw [uIoo_of_le hab.le]
    exact hEq
  have hFcont : ContinuousOn (slicePrimitive z q w a first last M) (Icc l r) :=
    continuousOn_const.mul (actualKN_continuousOn_closed_slice z q w a l r hz he)
  have hFderiv : ∀ y ∈ Ioo l r,
      HasDerivAt (slicePrimitive z q w a first last M) (-a*sliceIntegrand z q w a first last M y) y :=
    fun y hy' => slicePrimitive_hasDerivAt z q w a first last M y hperm hbase (hy y hy') hrow
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFcont hFderiv
    (hInt.const_mul (-a))
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hL := actualKN_zero_at_mark z q w a l iL hiL (he iL (Or.inl hiL))
  have hR := actualKN_zero_at_mark z q w a r iR hiR (he iR (Or.inr hiR))
  simp only [slicePrimitive,hL,hR,mul_zero,sub_zero] at hFTC
  exact ⟨hInt,(mul_eq_zero.mp hFTC).resolve_left (neg_ne_zero.mpr ha)⟩

/-- Continuous extension of the actual soft product divided by one distance. -/
def softQuotientExtended {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (a : ℂ) (l : ℝ) (i : Fin m) (y : ℝ) : ℂ :=
  sideSign l (z i)*distancePower (y-z i) (a*w i-1)*
    ∏ j ∈ Finset.univ.erase i, distancePower (y-z j) (a*w j)

theorem softQuotientExtended_eq {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (a : ℂ) (l r : ℝ) (i : Fin m) (y : ℝ) (hy : y ∈ Ioo l r)
    (hz : ∀ j, z j ≤ l ∨ r ≤ z j) :
    softQuotientExtended z w a l i y = softKN z w a y/((y:ℂ)-(z i:ℂ)) := by
  unfold softQuotientExtended
  rw [← distancePower_div_side (z i) l r y (a*w i) hy (hz i)]
  have hp := Finset.mul_prod_erase Finset.univ
    (fun j => distancePower (y-z j) (a*w j)) (Finset.mem_univ i)
  rw [← ofReal_sub,softKN,← hp]
  ring

theorem softQuotientExtended_continuousOn {m : ℕ} (z : Fin m → ℝ) (w : Fin m → ℂ)
    (a : ℂ) (l r : ℝ) (i : Fin m) (hz : ∀ j, z j ≤ l ∨ r ≤ z j)
    (he : ∀ j, (z j=l ∨ z j=r) → 1 < (a*w j).re) :
    ContinuousOn (softQuotientExtended z w a l i) (Icc l r) := by
  have hi : ContinuousOn (fun y => distancePower (y-z i) (a*w i-1)) (Icc l r) :=
    distanceFactor_continuousOn (z i) l r (a*w i-1) (hz i) (by
      intro h
      have hh := he i h
      simp only [sub_re,one_re]
      linarith)
  have hp : ContinuousOn (fun y => ∏ j ∈ Finset.univ.erase i,
      distancePower (y-z j) (a*w j)) (Icc l r) := by
    apply continuousOn_finsetProd
    intro j _
    exact distanceFactor_continuousOn (z j) l r (a*w j) (hz j)
      (fun h => lt_trans (by norm_num) (he j h))
  exact (continuousOn_const.mul hi).mul hp

def insertionTerm {m : ℕ} (z : Fin m → ℝ) (q : Fin m → Fin m → ℂ)
    (w : Fin m → ℂ) (a : ℂ) (first last : Fin m)
    (p : List (Fin m) × List (Fin m)) (y : ℝ) : ℂ :=
  actualKN z q w a y * literalPT
    ((z first:ℂ)::(p.1.map (fun i => (z i:ℂ))++(y:ℂ)::
      (p.2.map (fun i => (z i:ℂ))++[(z last:ℂ)])))

theorem insertionTerm_intervalIntegrable {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (first last : Fin m) (M : List (Fin m)) (p : List (Fin m) × List (Fin m))
    (hp : p ∈ positionalCuts M)
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l ≤ r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re) :
    IntervalIntegrable (insertionTerm z q w a first last p) volume l r := by
  let P := literalPT ((hardWord first M last).map (fun i => (z i:ℂ)))
  let E := fun y => P*externalKN z q a*
    (softQuotientExtended z w a l (nextAt last p.2) y-
      softQuotientExtended z w a l (lastAt first p.1) y)
  have hc : ContinuousOn E (Icc l r) := continuousOn_const.mul
    ((softQuotientExtended_continuousOn z w a l r (nextAt last p.2) hz he).sub
      (softQuotientExtended_continuousOn z w a l r (lastAt first p.1) hz he))
  have hcu : ContinuousOn E (uIcc l r) := by simpa only [uIcc_of_le hab] using hc
  apply hcu.intervalIntegrable.congr_uIoo
  rw [uIoo_of_le hab]
  intro y hy
  have hx : ∀ i ∈ hardWord first M last, (y:ℂ)-(z i:ℂ) ≠ 0 := by
    intro i _
    apply sub_ne_zero.mpr
    intro h
    have hr : y=z i := ofReal_injective h
    rcases hz i with hi | hi <;> linarith [hy.1,hy.2]
  unfold E insertionTerm
  rw [literalPT_insert_cut (fun i => (z i:ℂ)) (y:ℂ) first last M p hp hbase hx,
    softQuotientExtended_eq z w a l r (nextAt last p.2) y hy hz,
    softQuotientExtended_eq z w a l r (lastAt first p.1) y hy hz]
  dsimp [P,actualKN]
  simp only [div_eq_mul_inv]
  ring

theorem listSum_intervalIntegral {ι : Type*} (W : List ι) (f : ι → ℝ → ℂ) (l r : ℝ)
    (hi : ∀ i ∈ W, IntervalIntegrable (f i) volume l r) :
    IntervalIntegrable (fun y => (W.map (fun i => f i y)).sum) volume l r ∧
      (∫ y in l..r, (W.map (fun i => f i y)).sum) =
        (W.map (fun i => ∫ y in l..r, f i y)).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    obtain ⟨hInt,hEq⟩ := ih (fun j hj => hi j (List.mem_cons_of_mem i hj))
    have hf := hi i List.mem_cons_self
    constructor
    · simpa only [List.map_cons,List.sum_cons] using hf.add hInt
    · simp only [List.map_cons,List.sum_cons]
      rw [intervalIntegral.integral_add hf hInt,hEq]

/-- Ordinary weighted sum of individually convergent actual PT integrals. -/
theorem convergent_ordered_slice_BCJ_sum {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (first last : Fin m) (M : List (Fin m))
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l < r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re)
    (hl : ∃ i, z i=l) (hr : ∃ i, z i=r) (hrow : (∑ i, w i)=0) :
    ((positionalCuts M).map (fun p => (w first+(p.1.map w).sum)*
      ∫ y in l..r, insertionTerm z q w a first last p y)).sum = 0 := by
  let f := fun p : List (Fin m) × List (Fin m) =>
    fun y => (w first+(p.1.map w).sum)*insertionTerm z q w a first last p y
  have hi : ∀ p ∈ positionalCuts M, IntervalIntegrable (f p) volume l r := by
    intro p hp
    exact (insertionTerm_intervalIntegrable z q w a l r first last M p hp hbase hab.le hz he).const_mul _
  have hInt := (listSum_intervalIntegral (positionalCuts M) f l r hi).2
  have heq (y : ℝ) : ((positionalCuts M).map (fun p => f p y)).sum =
      sliceIntegrand z q w a first last M y := by
    unfold f sliceIntegrand insertionSum insertionTerm
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    ring
  simp_rw [heq] at hInt
  rw [(convergent_ordered_slice_BCJ z q w a l r first last M hperm hbase hab hz he hl hr hrow).2] at hInt
  simpa only [f,intervalIntegral.integral_const_mul] using hInt.symm

theorem convergent_ordered_slice_BCJ_FP {m : ℕ} (z : Fin m → ℝ)
    (q : Fin m → Fin m → ℂ) (w : Fin m → ℂ) (a : ℂ) (l r : ℝ)
    (first last i j k : Fin m) (M : List (Fin m))
    (hperm : (hardWord first M last).Perm (List.ofFn (fun i : Fin m => i)))
    (hbase : cyclicDen ((hardWord first M last).map (fun i => (z i:ℂ))) ≠ 0)
    (hab : l < r) (hz : ∀ i, z i ≤ l ∨ r ≤ z i)
    (he : ∀ i, (z i=l ∨ z i=r) → 1 < (a*w i).re)
    (hl : ∃ i, z i=l) (hr : ∃ i, z i=r) (hrow : (∑ i, w i)=0) :
    (∫ y in l..r, hardFP z i j k*sliceIntegrand z q w a first last M y)=0 := by
  rw [intervalIntegral.integral_const_mul,
    (convergent_ordered_slice_BCJ z q w a l r first last M hperm hbase hab hz he hl hr hrow).2,
    mul_zero]

end
end YMEYM.WorldsheetBCJEndpoint20261005
