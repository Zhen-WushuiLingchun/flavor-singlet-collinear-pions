import YMEYM.SourceDenominator
import YMEYM.ChiralShift

/-!
# The polynomial numerator of the shifted source tree sum, and its degree in the shift variable

The scalar variable is the complex shift parameter `z` of the rescaling `p_i ↦ (1 - a_i z) p_i`,
implemented by the frozen `ChiralShift.shifted p a i = AffineChannel.momentum (p i) (-(a i • p i))`
as an element of `ι → RatFunc K₀`.  The actual object studied here is

  `Az p a G singlet w = ChiralAction.treeSum (CayleyDegree.metric G) (shifted p a singlet)
      (w.map (shifted p a)) : RatFunc K₀`,

the literal source tree sum of the frozen `ChiralAction` recursion evaluated on the shifted word.

Contents.

* `shift_pairing_mem`, `shift_natInv_mem`: the two membership inputs required by the frozen
  `SourceDenominator.treeSum_numer_poly` for the coefficient ring `R = K₀[X]`.  Every pairing of
  two shifted momenta and every inverse natural number lies in the image of
  `algebraMap K₀[X] (RatFunc K₀)`.
* `shiftNumer_exists`: consequently `Az * cden` is the image of a genuine polynomial `num : K₀[X]`.
* `cden_intDegree_le`: the cyclic channel product of the shifted word has `intDegree` at most
  `2 * |civs |w||`, because every cyclic segment is a list of degree-one momenta whose sum has a
  degree-at-most-two norm.
* `shiftNumer_natDegree_le` / `shiftNumer_natDegree_le'` /
  `shiftNumer_exists_natDegree_le` / `shiftNumer_exists_natDegree_le'`:
  `num.natDegree ≤ 8 + 2 * |civs |w||`, from the frozen degree-eight bound
  `ChiralDegree.treeSum_degree` for `Az`, either under the cyclic leading-regularity hypothesis or
  under the frozen channel-norm hypothesis of `ChiralShift.cyclic_regular_of_channel_norms`.

No hypothesis on the value, degree, regularity or residues of `Az` or of `num` is assumed: the only
hypotheses are on the original momenta `p`, the shift coefficients `a` and the channel norms, plus
the defining equation of `num`.  The bound is an upper bound for the numerator of the *displayed*
denominator `cden`, which is in general a multiple of the reduced channel product; no claim about
the reduced fraction, about cancellations, or about all-`n` sharpness is made here.

Paper v1.14: the polynomial-in-`z` bookkeeping behind `eq:soft-degree-count`.
-/

set_option autoImplicit false

namespace YMEYM.SourceShiftNumerator

open scoped Polynomial

noncomputable section

/-! ### A. A `Finset` product bound for `RatFunc.intDegree` -/

section ProdDegree

variable {K₀ : Type*} [Field K₀]

/-- A finite product of rational functions of degree at most `d ≥ 0` has degree at most
`|s| * d`.  This is the `Finset.prod` companion of the frozen
`CayleyDegree.finset_sum_degree_le` / `CayleyDegree.prod_degree_le_zero`. -/
theorem finset_prod_degree_le {α : Type*} (s : Finset α) (f : α → RatFunc K₀) {d : ℤ}
    (hd : 0 ≤ d) (h : ∀ i ∈ s, (f i).intDegree ≤ d) :
    (∏ i ∈ s, f i).intDegree ≤ (s.card : ℤ) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : (0 : ℤ) ≤ (s.card : ℤ) * d := mul_nonneg (Int.natCast_nonneg _) hd
    have hmul := CayleyDegree.mul_degree_le (x := f i) (y := ∏ j ∈ s, f j)
      (a := d) (b := (s.card : ℤ) * d) (by linarith) (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hcard : ((insert i s).card : ℤ) * d = d + (s.card : ℤ) * d := by
      rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    rw [Finset.prod_insert hi, hcard]
    exact hmul

end ProdDegree

/-! ### B. Polynomiality of the data entering the frozen denominator theorem -/

section Range

variable {K₀ : Type*} [Field K₀]

/-- A constant rational function is the image of a constant polynomial. -/
theorem ratFunc_C_mem (c : K₀) :
    RatFunc.C c ∈ (algebraMap K₀[X] (RatFunc K₀)).range :=
  ⟨Polynomial.C c, RatFunc.algebraMap_C c⟩

/-- The shift variable is the image of `X`. -/
theorem ratFunc_X_mem :
    (RatFunc.X : RatFunc K₀) ∈ (algebraMap K₀[X] (RatFunc K₀)).range :=
  ⟨Polynomial.X, RatFunc.algebraMap_X⟩

/-- **Inverse natural numbers are (constant) polynomials.**  For `n = 0` the inverse is `0`; this
is the `K₀[X] ⊆ RatFunc K₀` analogue of the frozen `SourceCoordinateModel.natInv_mem`.  It needs no
characteristic assumption because `RatFunc.C` is a homomorphism of fields. -/
theorem shift_natInv_mem (n : ℕ) :
    ((n : RatFunc K₀))⁻¹ ∈ (algebraMap K₀[X] (RatFunc K₀)).range := by
  refine ⟨Polynomial.C ((n : K₀)⁻¹), ?_⟩
  rw [RatFunc.algebraMap_C, map_inv₀, map_natCast]

variable {I ι : Type*}

/-- Every component of the shifted momentum `(1 - a_i z) p_i` is a polynomial in `z`. -/
theorem shifted_component_mem (p : I → ι → K₀) (a : I → K₀) (i : I) (k : ι) :
    ChiralShift.shifted p a i k ∈ (algebraMap K₀[X] (RatFunc K₀)).range := by
  show RatFunc.C (p i k) + RatFunc.X * RatFunc.C (-(a i * p i k)) ∈ _
  exact Subring.add_mem _ (ratFunc_C_mem _)
    (Subring.mul_mem _ ratFunc_X_mem (ratFunc_C_mem _))

variable [Fintype ι] [DecidableEq ι]

/-- **Every pairing of two shifted momenta is a polynomial in the shift variable.** -/
theorem shift_pairing_mem (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (i j : I) :
    Matrix.toBilin' (G.map RatFunc.C) (ChiralShift.shifted p a i) (ChiralShift.shifted p a j)
      ∈ (algebraMap K₀[X] (RatFunc K₀)).range := by
  rw [Matrix.toBilin'_apply]
  refine Subring.sum_mem _ fun x _ => Subring.sum_mem _ fun y _ => ?_
  have hG : (G.map RatFunc.C) x y = RatFunc.C (G x y) := rfl
  rw [hG]
  exact Subring.mul_mem _
    (Subring.mul_mem _ (shifted_component_mem p a i x) (ratFunc_C_mem _))
    (shifted_component_mem p a j y)

/-- The same statement for the frozen `CayleyDegree.metric`, which is definitionally
`Matrix.toBilin' (G.map RatFunc.C)`. -/
theorem shift_metric_mem (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (i j : I) :
    CayleyDegree.metric G (ChiralShift.shifted p a i) (ChiralShift.shifted p a j)
      ∈ (algebraMap K₀[X] (RatFunc K₀)).range :=
  shift_pairing_mem G p a i j

end Range

/-! ### C. The actual shifted source tree sum, its denominator and its numerator -/

section Actual

variable {K₀ : Type*} [Field K₀] {I : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual shifted source tree sum `A(z)`: the frozen `ChiralAction.treeSum` of the frozen
constant metric, evaluated on the shifted singlet momentum and the shifted hard word. -/
def Az (p : I → ι → K₀) (a : I → K₀) (G : Matrix ι ι K₀) (singlet : I) (w : List I) :
    RatFunc K₀ :=
  ChiralAction.treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
    (w.map (ChiralShift.shifted p a))

theorem Az_def (p : I → ι → K₀) (a : I → K₀) (G : Matrix ι ι K₀) (singlet : I) (w : List I) :
    Az p a G singlet w = ChiralAction.treeSum (CayleyDegree.metric G)
      (ChiralShift.shifted p a singlet) (w.map (ChiralShift.shifted p a)) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Each shifted momentum is linear in the shift variable. -/
theorem linearMomentum_shifted (p : I → ι → K₀) (a : I → K₀) (i : I) :
    CayleyDegree.LinearMomentum (ChiralShift.shifted p a i) :=
  AffineChannel.linear_momentum _ _

omit [Fintype ι] [DecidableEq ι] in
theorem linearMomentum_of_mem_map (p : I → ι → K₀) (a : I → K₀) (w : List I) :
    ∀ v ∈ w.map (ChiralShift.shifted p a), CayleyDegree.LinearMomentum v := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
  exact linearMomentum_shifted p a i

/-- Every cyclic-segment propagator of the shifted word is quadratic at worst. -/
theorem cseg_prop_intDegree_le (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I)
    (q : ℕ × ℕ) :
    (CayleyTrees.prop (CayleyDegree.metric G)
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q)).intDegree ≤ 2 := by
  have hs : CayleyDegree.LinearMomentum
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q).sum :=
    CayleyDegree.linear_sum _ fun v hv =>
      linearMomentum_of_mem_map p a w v (SourceDenominator.mem_of_mem_cseg hv)
  exact CayleyDegree.metric_degree G _ _ hs hs

/-- **The displayed cyclic channel product of the shifted word has degree at most
`2 * |civs |w||`.** -/
theorem cden_intDegree_le (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I) :
    (SourceDenominator.cden (CayleyDegree.metric G)
      (w.map (ChiralShift.shifted p a))).intDegree
      ≤ 2 * ((SourceDenominator.civs w.length).card : ℤ) := by
  rw [SourceDenominator.cden, List.length_map]
  have h := finset_prod_degree_le (SourceDenominator.civs w.length)
    (fun q => CayleyTrees.prop (CayleyDegree.metric G)
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q))
    (by norm_num : (0 : ℤ) ≤ 2) (fun q _ => cseg_prop_intDegree_le G p a w q)
  calc (∏ q ∈ SourceDenominator.civs w.length, CayleyTrees.prop (CayleyDegree.metric G)
          (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q)).intDegree
      ≤ ((SourceDenominator.civs w.length).card : ℤ) * 2 := h
    _ = 2 * ((SourceDenominator.civs w.length).card : ℤ) := by ring

/-- The frozen degree-eight bound, transported to `Az`. -/
theorem Az_intDegree_le (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (w : List I)
    (hr : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    (Az p a G singlet w).intDegree ≤ 8 :=
  ChiralDegree.treeSum_degree G _ _ (linearMomentum_shifted p a singlet)
    (linearMomentum_of_mem_map p a w) hr

/-- **The shifted source tree sum times the displayed cyclic channel product is a genuine
polynomial in the shift variable.** -/
theorem shiftNumer_exists (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (w : List I) :
    ∃ num : K₀[X], algebraMap K₀[X] (RatFunc K₀) num =
      Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) := by
  rw [Az_def]
  refine SourceDenominator.treeSum_numer_poly (CayleyDegree.metric G) (K₀[X])
    (ChiralShift.shifted p a singlet) (w.map (ChiralShift.shifted p a)) ?_ ?_ shift_natInv_mem
  · intro u hu v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    exact shift_metric_mem G p a i j
  · intro u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    exact shift_metric_mem G p a i singlet

/-- **Degree of the numerator**, under the cyclic leading-regularity hypothesis on the shifted
word.  The only hypotheses are `hr` (a condition on the shifted channel norms) and the equation
`hnum` that defines `num`. -/
theorem shiftNumer_natDegree_le (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (w : List I)
    (hr : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (num : K₀[X])
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    num.natDegree ≤ 8 + 2 * (SourceDenominator.civs w.length).card := by
  have hcard : (0 : ℤ) ≤ ((SourceDenominator.civs w.length).card : ℤ) := Int.natCast_nonneg _
  have h3 : (Az p a G singlet w * SourceDenominator.cden (CayleyDegree.metric G)
      (w.map (ChiralShift.shifted p a))).intDegree
      ≤ 8 + 2 * ((SourceDenominator.civs w.length).card : ℤ) :=
    CayleyDegree.mul_degree_le (by linarith) (Az_intDegree_le G p a singlet w hr)
      (cden_intDegree_le G p a w)
  have h4 : ((num.natDegree : ℤ)) ≤ 8 + 2 * ((SourceDenominator.civs w.length).card : ℤ) := by
    rw [← RatFunc.intDegree_polynomial (p := num), hnum]
    exact h3
  omega

/-- **Combined existence and degree bound** under cyclic leading regularity. -/
theorem shiftNumer_exists_natDegree_le (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (singlet : I) (w : List I)
    (hr : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    ∃ num : K₀[X], algebraMap K₀[X] (RatFunc K₀) num =
        Az p a G singlet w *
          SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) ∧
      num.natDegree ≤ 8 + 2 * (SourceDenominator.civs w.length).card := by
  obtain ⟨num, hnum⟩ := shiftNumer_exists G p a singlet w
  exact ⟨num, hnum, shiftNumer_natDegree_le G p a singlet w hr num hnum⟩

variable [DecidableEq I]

/-- **Degree of the numerator**, with the hypothesis in the frozen channel-norm form of
`ChiralShift.cyclic_regular_of_channel_norms`: the norms of all proper odd cyclic sublists of `w`,
evaluated on the shift vectors `a i • p i`, are nonzero. -/
theorem shiftNumer_natDegree_le' (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I)
    (w : List I)
    (hr : ∀ b ∈ ChiralShift.channels w,
      Matrix.toBilin' G (b.map fun i => a i • p i).sum (b.map fun i => a i • p i).sum ≠ 0)
    (num : K₀[X])
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    num.natDegree ≤ 8 + 2 * (SourceDenominator.civs w.length).card :=
  shiftNumer_natDegree_le G p a singlet w
    (ChiralShift.cyclic_regular_of_channel_norms G p a w hr) num hnum

/-- **Combined existence and degree bound** with the frozen channel-norm hypothesis. -/
theorem shiftNumer_exists_natDegree_le' (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (singlet : I) (w : List I)
    (hr : ∀ b ∈ ChiralShift.channels w,
      Matrix.toBilin' G (b.map fun i => a i • p i).sum (b.map fun i => a i • p i).sum ≠ 0) :
    ∃ num : K₀[X], algebraMap K₀[X] (RatFunc K₀) num =
        Az p a G singlet w *
          SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) ∧
      num.natDegree ≤ 8 + 2 * (SourceDenominator.civs w.length).card :=
  shiftNumer_exists_natDegree_le G p a singlet w
    (ChiralShift.cyclic_regular_of_channel_norms G p a w hr)

end Actual

end

end YMEYM.SourceShiftNumerator
