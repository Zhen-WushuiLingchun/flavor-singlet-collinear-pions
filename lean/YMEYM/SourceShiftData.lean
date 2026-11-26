import YMEYM.SourceShiftNumerator
import YMEYM.SourceShiftSoft
import YMEYM.FirstDifferenceData

/-!
# The conserved-shift source family as an actual `ShiftData`

This module packages the literal shifted source tree sum

  `Az p a G singlet w = ChiralAction.treeSum (CayleyDegree.metric G) (shifted p a singlet)
      (w.map (shifted p a)) : RatFunc K₀`

of `SourceShiftNumerator` into the frozen one-variable interface
`YMEYM.ShiftData K₀ w.length` of `FirstDifferenceData`, and identifies the three data of that
interface that the uniqueness argument consumes: the pion Adler factors, the third-order singlet
factor, and the undeformed value.

Contents.

* `cden_exists_poly`, `cpoly_comp_eq_shiftDen`, `shiftDen_constantCoeff_eq`,
  `shiftDen_constantCoeff_ne_zero`: the cyclic channel product of the shifted word is the image of
  a polynomial `cpoly`, whose value at a point `r` is the constant coefficient of the expansion of
  the channel product at `z = r + X`; under cyclic channel regularity at `r` that value is nonzero.
* `localShiftData`: the `ShiftData K₀ w.length` with numerator `C c⁻¹ * num`, channels `chan`,
  pion soft points `(a w[k])⁻¹` and singlet soft point `(a singlet)⁻¹`.
* `localShiftData_pionSoft`, `localShiftData_singletSoft`: the two divisibility properties, from the
  frozen Adler roots of `SourceShiftSoft`.
* `localShiftData_atZero`: the interface value at the undeformed point is the literal undeformed
  local tree sum `ChiralAction.treeSum (Matrix.toBilin' G) (p singlet) (w.map p)`.
* `exists_localShiftData`: the assembled existential statement.

All hypotheses are on kinematic data: the momenta `p`, the shift coefficients `a` (nonzero and
injective, as produced by the frozen `ChiralShift.exists_conserved_shift_with_source_bound`), the
hard word (`Nodup`, not containing the singlet), the splitting of the channel polynomial into
distinct linear factors with a nonzero constant `c`, the avoidance of the channel set by the soft
points, cyclic channel regularity at the soft points and at the undeformed point, nullness of the
hard momenta, and cyclic leading regularity of the shifted word.  Nothing is assumed about the
value, degree, regularity or residues of `Az` or of `num` beyond the defining equations `hnum`
and `hcp`.

Not covered here: `ShiftData.zeroResidues` (the vanishing of the simple channel residues), which
concerns the disk-minus-source difference and is not available from the local family alone; the
genericity of the splitting hypothesis `hsplit`; and any statement about the reduced fraction of
`Az` (the displayed `cden` is in general a multiple of the reduced channel product).

Paper v1.14: the local side of the seed data of `thm:seeds`.
-/

set_option autoImplicit false

namespace YMEYM.SourceShiftData

open scoped Polynomial

noncomputable section

variable {K₀ : Type*} [Field K₀] {I : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A. The polynomial channel product and its constant coefficient -/

/-- **The cyclic channel product of the shifted word is the image of a polynomial.**  This is the
companion of `SourceShiftNumerator.shiftNumer_exists` for the denominator alone. -/
theorem cden_exists_poly (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I) :
    ∃ cpoly : K₀[X], algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) := by
  refine RingHom.mem_range.mp ?_
  rw [SourceDenominator.cden]
  refine Subring.prod_mem _ fun q _ => ?_
  refine CayleyDenominator.prop_mem_of_forall_mem _ _ fun u hu v hv => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp (SourceDenominator.mem_of_mem_cseg hu)
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp (SourceDenominator.mem_of_mem_cseg hv)
  exact SourceShiftNumerator.shift_metric_mem G p a i j

/-- The recentred channel polynomial is the power series `shiftDen` of `SourceShiftSoft`. -/
theorem cpoly_comp_eq_shiftDen (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (r : K₀)
    (w : List I) (cpoly : K₀[X])
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    ((cpoly.comp (Polynomial.X + Polynomial.C r) : K₀[X]) : PowerSeries K₀)
      = SourceShiftSoft.shiftDen G p a r w :=
  SourceShiftSoft.inclusion_injective (by
    rw [← SourceShiftSoft.εr_algebraMap r cpoly, hcp, SourceShiftSoft.εr_cden])

/-- **The value of the channel polynomial at `r` is the constant coefficient of the channel
product expanded at `z = r + X`.** -/
theorem shiftDen_constantCoeff_eq (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (r : K₀)
    (w : List I) (cpoly : K₀[X])
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a r w) = cpoly.eval r := by
  rw [← cpoly_comp_eq_shiftDen G p a r w cpoly hcp,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

/-- **Cyclic channel regularity at `r` makes the expanded channel product a unit at `X = 0`.**
The hypothesis is the frozen `ChiralSoftRegular.CyclicRegularChannels` at the point `r`, a
condition on the original channel norms at that point only. -/
theorem shiftDen_constantCoeff_ne_zero (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀)
    (r : K₀) (w : List I)
    (hr : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a r))) :
    PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a r w) ≠ 0 := by
  simp only [SourceShiftSoft.shiftDen, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := SourceDenominator.mem_civs.mp hq
  have hlenw : (w.map (SourceShiftSoft.shiftSeries p a r)).length = w.length := by simp
  have hblen : (SourceDenominator.cseg (w.map (SourceShiftSoft.shiftSeries p a r)) q).length
      = q.2 := by
    simp only [SourceDenominator.cseg, List.length_take, List.length_rotate, hlenw]
    omega
  rw [ChiralSoftRegular.metric_zero, ← ChiralSoftRegular.zero_sum]
  refine hr q.1 (by rw [hlenw]; exact h1) _ (List.take_sublist _ _) ?_ ?_ ?_
  · rw [hblen]; omega
  · rw [hblen, hlenw]; omega
  · rw [hblen]; exact Nat.odd_iff.mpr h2

/-! ### B. The local family as a `ShiftData` -/

/-- **The conserved-shift source family of the hard word `w` as an actual `ShiftData`.**

The numerator is the polynomial numerator `num` of `SourceShiftNumerator.shiftNumer_exists`,
normalised by the leading constant `c⁻¹` of the channel polynomial; the channel set is the root set
`chan` of the channel polynomial; the pion soft points are the shift points `(a w[k])⁻¹` and the
singlet soft point is `(a singlet)⁻¹`. -/
def localShiftData (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I)
    (num cpoly : K₀[X]) (c : K₀) (chan : Finset K₀)
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    ShiftData K₀ w.length where
  numerator := Polynomial.C c⁻¹ * num
  channels := chan
  softPoint := fun o =>
    match o with
    | none => (a singlet)⁻¹
    | some k => (a (w.get k))⁻¹
  softPoint_injective := by
    rintro (_ | k) (_ | l) h
    · rfl
    · exfalso
      have h1 : singlet = w.get l := hainj (inv_inj.mp h)
      apply hsing
      rw [h1]
      exact List.get_mem w l
    · exfalso
      have h1 : w.get k = singlet := hainj (inv_inj.mp h)
      apply hsing
      rw [← h1]
      exact List.get_mem w k
    · exact congrArg some (hw.get_inj_iff.mp (hainj (inv_inj.mp h)))
  softPoint_regular := by
    rintro (_ | k) b hb rfl
    · exact hsoftφ hb
    · exact hsoft (w.get k) (List.get_mem w k) hb
  zero_regular := by
    intro b hb hEq
    have h0 : (0 : K₀) ∈ chan := by rw [hEq]; exact hb
    have hne : Polynomial.eval 0 cpoly ≠ 0 := by
      rw [← shiftDen_constantCoeff_eq G p a (0 : K₀) w cpoly hcp]
      exact shiftDen_constantCoeff_ne_zero G p a (0 : K₀) w hr0
    apply hne
    rw [hsplit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Finset.prod_eq_zero h0 (by simp), mul_zero]
  degree_bound := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0)]
    have hcd : cpoly.natDegree = chan.card := by
      rw [hsplit, Polynomial.natDegree_C_mul hc0]
      exact channelDenominator_natDegree chan
    have hAz : (SourceShiftNumerator.Az p a G singlet w).intDegree ≤ 8 :=
      SourceShiftNumerator.Az_intDegree_le G p a singlet w hlead
    have hcden : (SourceDenominator.cden (CayleyDegree.metric G)
        (w.map (ChiralShift.shifted p a))).intDegree ≤ (cpoly.natDegree : ℤ) := by
      rw [← hcp, RatFunc.intDegree_polynomial]
    have hmul := CayleyDegree.mul_degree_le (by omega) hAz hcden
    have h4 : (num.natDegree : ℤ) ≤ 8 + (cpoly.natDegree : ℤ) := by
      rw [← RatFunc.intDegree_polynomial (p := num), hnum]
      exact hmul
    omega

section Fields

variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I)
    (num cpoly : K₀[X]) (c : K₀) (chan : Finset K₀)

/-- The numerator field of `localShiftData`. -/
theorem localShiftData_numerator
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).numerator = Polynomial.C c⁻¹ * num := rfl

/-- The channel field of `localShiftData`. -/
theorem localShiftData_channels
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).channels = chan := rfl

/-- The singlet soft point of `localShiftData`. -/
theorem localShiftData_softPoint_none
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).softPoint none = (a singlet)⁻¹ := rfl

/-- The pion soft points of `localShiftData`. -/
theorem localShiftData_softPoint_some
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (k : Fin w.length) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).softPoint (some k) = (a (w.get k))⁻¹ := rfl

/-! ### C. The two soft factors -/

/-- **Every pion soft point is a root of the numerator of `localShiftData`.** -/
theorem localShiftData_pionSoft [CharZero K₀]
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (hnull : ∀ i ∈ w, Matrix.toBilin' G (p i) (p i) = 0)
    (hrp : ∀ i ∈ w, ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (a i)⁻¹))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).pionSoft := by
  have hnum' : algebraMap K₀[X] (RatFunc K₀) num =
      ChiralAction.treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) := by
    rw [hnum, SourceShiftNumerator.Az_def]
  intro k
  show Polynomial.X - Polynomial.C (a (w.get k))⁻¹ ∣ Polynomial.C c⁻¹ * num
  refine dvd_mul_of_dvd_right ?_ _
  exact SourceShiftSoft.shiftNumer_pion_root G p a singlet w (w.get k) (List.get_mem w k)
    (ha0 _) hnull (hrp (w.get k) (List.get_mem w k)) num hnum'

/-- **The singlet soft point is a root of order at least three of the numerator of
`localShiftData`** (the frozen `SourceShiftSoft.shiftNumer_singlet_root` gives order four). -/
theorem localShiftData_singletSoft
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (hrφ : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (a singlet)⁻¹))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).singletSoft := by
  have hnum' : algebraMap K₀[X] (RatFunc K₀) num =
      ChiralAction.treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) := by
    rw [hnum, SourceShiftNumerator.Az_def]
  show (Polynomial.X - Polynomial.C (a singlet)⁻¹) ^ 3 ∣ Polynomial.C c⁻¹ * num
  have h4 := SourceShiftSoft.shiftNumer_singlet_root G p a singlet w (ha0 singlet) hrφ num hnum'
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans h4) _

/-! ### D. The undeformed value -/

/-- **The interface value at the undeformed point is the literal undeformed local tree sum.** -/
theorem localShiftData_atZero
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a))) :
    (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead).atZero =
      ChiralAction.treeSum (Matrix.toBilin' G) (p singlet) (w.map p) := by
  have hnum' : algebraMap K₀[X] (RatFunc K₀) num =
      ChiralAction.treeSum (CayleyDegree.metric G) (ChiralShift.shifted p a singlet)
          (w.map (ChiralShift.shifted p a)) *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)) := by
    rw [hnum, SourceShiftNumerator.Az_def]
  -- the endpoint values of the momenta at `z = 0`
  have hatz : ∀ i : I, ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a (0 : K₀) i)
      = p i := by
    intro i
    rw [SourceShiftSoft.atZero_shiftSeries]
    simp
  have hmapz : List.map ChiralSoftRegular.atZero
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))) = w.map p := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hatz i
  -- specialisation of the expanded tree sum at `X = 0`
  obtain ⟨S, hS, hS0⟩ := SourceSoftSeries.treeSum_specializes G
    (SourceShiftSoft.shiftSeries p a (0 : K₀) singlet)
    (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))) hr0
  rw [hatz singlet, hmapz] at hS0
  have hcomp := SourceShiftSoft.comp_eq_of_treeSum (0 : K₀) G p a singlet w num hnum' S hS.symm
  have hnum0 : Polynomial.eval 0 num = PowerSeries.constantCoeff S *
      PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a (0 : K₀) w) := by
    rw [← map_mul, ← hcomp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  have hden0 : PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a (0 : K₀) w)
      = c * Polynomial.eval 0 (channelDenominator chan) := by
    rw [shiftDen_constantCoeff_eq G p a (0 : K₀) w cpoly hcp, hsplit,
      Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  have hD : Polynomial.eval 0 (channelDenominator chan) ≠ 0 :=
    channelDenominator_eval_ne_zero chan 0
      (localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
        hsoft hsoftφ hr0 hlead).zero_regular
  show Polynomial.eval 0 (Polynomial.C c⁻¹ * num) /
    Polynomial.eval 0 (channelDenominator chan) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, hnum0, hden0, hS0]
  field_simp

/-! ### E. The assembled local seed -/

/-- **The local side of the seed data**: the conserved shift of the hard word `w` produces a
`ShiftData` whose numerator has the pion Adler factors and the third-order singlet factor, whose
channel set is `chan`, whose soft points are the shift points, and whose undeformed value is the
literal local tree sum `ChiralAction.treeSum (Matrix.toBilin' G) (p singlet) (w.map p)`. -/
theorem exists_localShiftData [CharZero K₀]
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hw : w.Nodup) (hsing : singlet ∉ w)
    (ha0 : ∀ i, a i ≠ 0) (hainj : Function.Injective a)
    (hsoft : ∀ i ∈ w, (a i)⁻¹ ∉ chan) (hsoftφ : (a singlet)⁻¹ ∉ chan)
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (0 : K₀))))
    (hlead : ChiralDegree.CyclicLeadingRegular G (w.map (ChiralShift.shifted p a)))
    (hnull : ∀ i ∈ w, Matrix.toBilin' G (p i) (p i) = 0)
    (hrp : ∀ i ∈ w, ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (a i)⁻¹)))
    (hrφ : ChiralSoftRegular.CyclicRegularChannels G
      (w.map (SourceShiftSoft.shiftSeries p a (a singlet)⁻¹))) :
    ∃ d : ShiftData K₀ w.length, d.pionSoft ∧ d.singletSoft ∧
      d.atZero = ChiralAction.treeSum (Matrix.toBilin' G) (p singlet) (w.map p) ∧
      d.channels = chan ∧ d.softPoint none = (a singlet)⁻¹ ∧
      ∀ k : Fin w.length, d.softPoint (some k) = (a (w.get k))⁻¹ :=
  ⟨localShiftData G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0 hainj
      hsoft hsoftφ hr0 hlead,
    localShiftData_pionSoft G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0
      hainj hsoft hsoftφ hr0 hlead hnull hrp,
    localShiftData_singletSoft G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0
      hainj hsoft hsoftφ hr0 hlead hrφ,
    localShiftData_atZero G p a singlet w num cpoly c chan hnum hcp hc0 hsplit hw hsing ha0
      hainj hsoft hsoftφ hr0 hlead,
    rfl, rfl, fun _ => rfl⟩

end Fields

end

end YMEYM.SourceShiftData
