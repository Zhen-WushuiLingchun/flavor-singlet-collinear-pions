import YMEYM.UniformNumerator263
import YMEYM.ChannelForms264
import YMEYM.LowerCyclicIH265
import YMEYM.DenominatorDictionary266
import YMEYM.O1Bridge
import YMEYM.PositionalDenominatorDictionary220

/-!
# Component 269 (task BL), helper 1: bridges and the division step along the realized path

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**

BL1 of the task packet: the dictionary between the realized 255/210 path objects used by components 263, 264,
265 and 266, at `K = ℚ`:

* (a) `qOf_eq_qOf210`: the 264 legs `qOf x d` are the 263 legs `qOf210 (gOf x) (gOf d)` (definitional);
* (b) `treeAlong_eq`: the 265 tree term `treeAlong G q Q (h + 2)` is the 263 tree term (definitional);
* (c) endpoint kinematics of the realized path for conserved `x, d`, in each literal form consumed by 265 / 220 /
  254 / 263 / 266 (`realized_hsymm`, `realized_hKnull`, `realized_hP`, `realized_hcons`, `realized_hConserve`,
  `realized_series_null`, `realized_series_parent_null`, `realized_lift_cons`);
* (d) cut shapes (`hardCut_shape`, `mixedCut_shape`): on the divisor of a hard / mixed channel form the channel
  mass along the path is `X * C (ℓ(d))`.

and the generic division step `pow_dvd_of_diff`: if the difference `sourceAlong − treeAlong` along the realized
path is a power series, then `X ^ chanMult h c` divides the path value of the 263 numerator `Nd h` (266
`Dd_along_path`; the 263 and 266 denominator polynomials are bridged through the literal denominator `den`,
never identified).
-/

set_option autoImplicit false

namespace YMEYM.ContactAssembly269

open MvPolynomial
open ChiralSoftRegular AffineFixedGramCut210 FixedMetricSeriesGram208

noncomputable section

/-! ## A. Instance-independent evaluation over `ℚ` -/

/-- Evaluation of a rational polynomial at rational values does not depend on the `ℚ`-algebra structure of `ℚ`. -/
theorem aeval_eq_eval_any {σ : Type*} {inst : Algebra ℚ ℚ} (x : σ → ℚ) (p : MvPolynomial σ ℚ) :
    @aeval ℚ ℚ σ _ _ inst x p = eval x p := by
  show eval₂ (@algebraMap ℚ ℚ _ _ inst) x p = eval₂ (RingHom.id ℚ) x p
  rw [RingHom.ext_rat (@algebraMap ℚ ℚ _ _ inst) (RingHom.id ℚ)]

/-- `inclusion` commutes with rational evaluation, for any `ℚ`-algebra structures on the two series rings (local
variant of 263 `aeval_inclusion`, stated with the instances as unification variables). -/
theorem aeval_inclusion_any {σ : Type*} {instL : Algebra ℚ (LaurentSeries ℚ)}
    {instP : Algebra ℚ (PowerSeries ℚ)} (t : σ → PowerSeries ℚ) (p : MvPolynomial σ ℚ) :
    @aeval ℚ (LaurentSeries ℚ) σ _ _ instL (fun e => inclusion (t e)) p =
      inclusion (@aeval ℚ (PowerSeries ℚ) σ _ _ instP t p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    have hext := RingHom.ext_rat ((inclusion (K := ℚ)).comp (@algebraMap ℚ (PowerSeries ℚ) _ _ instP))
      (@algebraMap ℚ (LaurentSeries ℚ) _ _ instL)
    exact (DFunLike.congr_fun hext a).symm
  | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

/-! ## B. BL1 (a), (b): the two path dictionaries are definitional -/

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

/-- **BL1 (a).** The 264 legs of the realized path are the 263 legs of the 210 path (definitional). -/
theorem qOf_eq_qOf210 {h : ℕ} (x d : LinearDivisorCriterion255.OPair h → ℚ) :
    ChannelForms264.qOf x d =
      UniformNumerator263.qOf210 (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d) :=
  rfl

/-- The explicit identity `toO255` of strict pairs, composed with the base change along `ℚ → ℚ` (any algebra
structure), is the identity of `MQ h` (O1: the 255 and 009 strict pairs are definitionally equal). -/
theorem map_rename_toO255 {h : ℕ} {inst : Algebra ℚ ℚ} (p : EndgameFrame262.MQ h) :
    (MvPolynomial.map (@algebraMap ℚ ℚ _ _ inst) (rename UniformNumerator263.toO255 p) :
      MvPolynomial (LinearDivisorCriterion255.OPair h) ℚ) = p := by
  rw [RingHom.ext_rat (@algebraMap ℚ ℚ _ _ inst) (RingHom.id ℚ), MvPolynomial.map_id]
  exact rename_id_apply p

end

/-- **BL1 (b).** The 265 tree term along a path at `n = h + 2` is the 263 tree term (definitional). -/
theorem treeAlong_eq {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (h : ℕ) :
    LowerCyclicIH265.treeAlong G q Q (h + 2) =
      ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1))) :=
  rfl

/-! ## C. Label sums -/

/-- The sum over the standard hard word at `n = h + 2` is the sum over `Icc 1 h`. -/
theorem stdWord_map_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h : ℕ) :
    ((DiskSource.stdWord (h + 2)).map f).sum = ∑ i ∈ Finset.Icc 1 h, f i := by
  rw [DiskSource.stdWord, List.map_map]
  have hh : h + 2 - 2 = h := rfl
  rw [hh, LowerCyclicIH265.list_sum_range_map, ← EndgameFrame262.sum_fin_eq_sum_Icc,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- `atZero` is additive. -/
theorem atZero_add_eq {κ : Type*} (u v : κ → PowerSeries ℚ) :
    atZero (u + v) = atZero u + atZero v := by
  funext a
  simp only [atZero, Pi.add_apply, map_add]

theorem atZero_zero_eq {κ : Type*} : atZero (0 : κ → PowerSeries ℚ) = 0 := by
  funext a
  simp only [atZero, Pi.zero_apply, map_zero]

/-- `lift` is additive. -/
theorem lift_add_eq {κ : Type*} (u v : κ → PowerSeries ℚ) : lift (u + v) = lift u + lift v := by
  funext a
  simp only [lift, Pi.add_apply, map_add]

theorem lift_zero_eq {κ : Type*} : lift (0 : κ → PowerSeries ℚ) = 0 := by
  funext a
  simp only [lift, Pi.zero_apply, map_zero]

theorem lift_finsetSum {κ ι : Type*} (s : Finset ι) (v : ι → κ → PowerSeries ℚ) :
    lift (∑ j ∈ s, v j) = ∑ j ∈ s, lift (v j) := by
  funext a
  simp only [lift, Finset.sum_apply, map_sum]

/-! ## D. BL1 (c): endpoint kinematics of the realized path, and BL1 (d): cut shapes -/

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

open LinearDivisorCriterion255 (OPair gOf hardForm mixedForm row)

variable {h : ℕ}

/-- The symmetry of the endpoint metric (208). -/
theorem realized_hsymm (v w : Sum (Fin h) (Fin h) → ℚ) :
    Matrix.toBilin' (fixedMetric (K := ℚ)) v w = Matrix.toBilin' (fixedMetric (K := ℚ)) w v :=
  fixedBilin_symmetric v w

/-- The realized legs are null as power series (210 `leg_null`; no hypothesis on `x`, `d`). -/
theorem realized_series_null (x d : OPair h → ℚ) :
    ∀ i, 1 ≤ i → i ≤ h →
      seriesMetric (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d i) (ChannelForms264.qOf x d i) = 0 := by
  intro i hi1 hi2
  simp only [ChannelForms264.qOf, dite_eq_left (show 1 ≤ i ∧ i ≤ h from ⟨hi1, hi2⟩)]
  exact leg_null _ _ (LinearDivisorCriterion255.gOf_diag x) (LinearDivisorCriterion255.gOf_diag d) _

/-- The realized parent is null as a power series (conserved `x`, `d`; 255 `realize`). -/
theorem realized_series_parent_null (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) :
    seriesMetric (fixedMetric (K := ℚ)) (parent (gOf x) (gOf d)) (parent (gOf x) (gOf d)) = 0 :=
  (LinearDivisorCriterion255.realize x d hx hd).2.2.1

/-- The endpoint hard legs are null (the `hKnull` of 265 / 220 / 254 at `n = h + 2`). -/
theorem realized_hKnull (x d : OPair h → ℚ) :
    ∀ i, 1 ≤ i → i ≤ h + 2 - 2 →
      Matrix.toBilin' (fixedMetric (K := ℚ)) (atZero (ChannelForms264.qOf x d i))
        (atZero (ChannelForms264.qOf x d i)) = 0 := by
  intro i hi1 hi2
  rw [← metric_zero, realized_series_null x d i hi1 hi2, map_zero]

/-- The endpoint parent is null (the `hP` / `hPnull` of 265 / 220 / 254). -/
theorem realized_hP (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) :
    Matrix.toBilin' (fixedMetric (K := ℚ)) (atZero (parent (gOf x) (gOf d)))
      (atZero (parent (gOf x) (gOf d))) = 0 := by
  rw [← metric_zero, realized_series_parent_null x d hx hd, map_zero]

/-- The realized hard legs summed over `Icc 1 h` are the 210 legs summed over `Fin h`. -/
theorem sum_qOf_Icc (x d : OPair h → ℚ) :
    ∑ i ∈ Finset.Icc 1 h, ChannelForms264.qOf x d i = ∑ j : Fin h, leg (gOf x) (gOf d) j := by
  rw [← EndgameFrame262.sum_fin_eq_sum_Icc]
  exact Finset.sum_congr rfl fun j _ => ChannelForms264.qOf_succ x d j

/-- The sum of the realized endpoint hard legs over the standard word. -/
theorem stdWord_atZero_sum (x d : OPair h → ℚ) :
    ((DiskSource.stdWord (h + 2)).map fun i => atZero (ChannelForms264.qOf x d i)).sum =
      atZero (∑ j : Fin h, leg (gOf x) (gOf d) j) := by
  rw [stdWord_map_sum, ← ChannelForms264.atZero_finsetSum, sum_qOf_Icc]

/-- Endpoint conservation in the 229 `k0` form consumed by 265 `source_sub_tree_regular_cyclic`. -/
theorem realized_hcons (x d : OPair h → ℚ) :
    atZero (parent (gOf x) (gOf d)) +
      ((DiskSource.stdWord (h + 2)).map
        (HardCutResidueFormula229.k0 (ChannelForms264.qOf x d) (parent (gOf x) (gOf d)) (h + 2))).sum = 0 := by
  rw [LowerCyclicIH265.k0_map_eq _ _ _ (fun i hi => HardCutRowReduction234.mem_stdWord_iff.mp hi),
    stdWord_atZero_sum, ← atZero_add_eq, add_comm, parent_conserved, atZero_zero_eq]

/-- Endpoint conservation in the `CayleyTrees.total` form consumed by 254 / 220 / 265 (soft boundary, mixed). -/
theorem realized_hConserve (x d : OPair h → ℚ) (hh : 1 ≤ h) :
    CayleyTrees.total (((1 :: DiskKernelRows.hardLabels (h + 2)).map (ChannelForms264.qOf x d)).map atZero) +
      atZero (parent (gOf x) (gOf d)) = 0 := by
  rw [← HardCutRowReduction234.stdWord_eq_cons (by omega), List.map_map, CayleyTrees.total]
  have hfun : (atZero ∘ ChannelForms264.qOf x d) = fun i => atZero (ChannelForms264.qOf x d i) := rfl
  rw [hfun, stdWord_atZero_sum, ← atZero_add_eq, parent_conserved, atZero_zero_eq]

/-- Conservation of the lifted configuration over `LaurentSeries ℚ` (the `hcons` of 266 `den_eq_aeval_Dd`). -/
theorem realized_lift_cons (x d : OPair h → ℚ) :
    (∑ i ∈ Finset.Icc 1 h, lift (ChannelForms264.qOf x d i)) + lift (parent (gOf x) (gOf d)) = 0 := by
  rw [← lift_finsetSum, ← lift_add_eq, sum_qOf_Icc, parent_conserved, lift_zero_eq]

/-- The realized hard legs summed over the labels of a `Fin h` set. -/
theorem sum_qOf_labSet (x d : OPair h → ℚ) (T : Finset (Fin h)) :
    ∑ i ∈ ChannelForms264.labSet T, ChannelForms264.qOf x d i = ∑ j ∈ T, leg (gOf x) (gOf d) j := by
  rw [ChannelForms264.labSet, Finset.sum_image (ChannelForms264.succ_injOn T)]
  exact Finset.sum_congr rfl fun j _ => ChannelForms264.qOf_succ x d j

/-- A duplicate-free label list with the label set of `T`. -/
theorem list_sum_qOf (x d : OPair h → ℚ) (L : List ℕ) (hL : L.Nodup) (T : Finset (Fin h))
    (hLT : L.toFinset = ChannelForms264.labSet T) :
    (L.map (ChannelForms264.qOf x d)).sum = ∑ j ∈ T, leg (gOf x) (gOf d) j := by
  rw [← List.sum_toFinset _ hL, hLT, sum_qOf_labSet]

/-- **BL1 (d), hard.** On the divisor `hardForm T = 0` the hard mass along the realized path is
`X * C (hardForm T (d))` (255 `hardMass_path`; list order free). -/
theorem hardCut_shape (x d : OPair h → ℚ) (L : List ℕ) (hL : L.Nodup) (T : Finset (Fin h))
    (hLT : L.toFinset = ChannelForms264.labSet T) (hxT : eval x (hardForm (K := ℚ) T) = 0) :
    seriesMetric (fixedMetric (K := ℚ)) (L.map (ChannelForms264.qOf x d)).sum
        (L.map (ChannelForms264.qOf x d)).sum =
      PowerSeries.X * PowerSeries.C (eval d (hardForm (K := ℚ) T)) := by
  rw [list_sum_qOf x d L hL T hLT, LinearDivisorCriterion255.hardMass_path, hxT, map_zero, zero_add]

/-- 031 `halfVec` is the half scalar multiple. -/
theorem halfVec_eq_smul (v : Sum (Fin h) (Fin h) → PowerSeries ℚ) :
    DiskShiftFamily.halfVec v = (1 / 2 : ℚ) • v := by
  funext j
  simp only [DiskShiftFamily.halfVec, Pi.smul_apply, PowerSeries.smul_eq_C_mul]

/-- **BL1 (d), mixed.** On the divisor `mixedForm J = 0` the 204/220 half-parent mass
`B(k_J + ½P, k_J + ½P)` along the realized path is `X * C (mixedForm J (d))` (conserved `x`, `d`;
255 `mixedMass_path`; the half-parent letter is `halfVec Q`, the 210 `marked` momentum). -/
theorem mixedCut_shape (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) (I : List ℕ) (hI : I.Nodup) (J : Finset (Fin h))
    (hIJ : I.toFinset = ChannelForms264.labSet J) (hxJ : eval x (mixedForm (K := ℚ) J) = 0) :
    seriesMetric (fixedMetric (K := ℚ))
        (I.map (ChannelForms264.qOf x d) ++ [DiskShiftFamily.halfVec (parent (gOf x) (gOf d))]).sum
        (I.map (ChannelForms264.qOf x d) ++ [DiskShiftFamily.halfVec (parent (gOf x) (gOf d))]).sum =
      PowerSeries.X * PowerSeries.C (eval d (mixedForm (K := ℚ) J)) := by
  have hs : (I.map (ChannelForms264.qOf x d) ++
      [DiskShiftFamily.halfVec (parent (gOf x) (gOf d))]).sum = marked (gOf x) (gOf d) J := by
    rw [List.sum_append, List.sum_singleton, list_sum_qOf x d I hI J hIJ, halfVec_eq_smul, marked]
  rw [hs, LinearDivisorCriterion255.mixedMass_path x d hx hd J, hxJ, map_zero, zero_add]

end

/-! ## E. The generic division step (263 + 266 along the realized path) -/

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

open LinearDivisorCriterion255 (OPair gOf row pathTable)

variable {h : ℕ}

/-- **The denominator along the realized path.**  For conserved `x`, `d`, the literal denominator
`den = presentationDen · cden` of the lifted configuration over `LaurentSeries ℚ` is the inclusion of the 255 path
value of the **266** polynomial `Dd h` (266 `den_eq_aeval_Dd` at the Laurent field, 263 `physTable_lift`,
`aeval_seriesTable_qOf210`). -/
theorem den_along_realized (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) :
    UniformNumerator263.den (metric (fixedMetric (K := ℚ)))
        (fun i => lift (UniformNumerator263.qOf210 (gOf x) (gOf d) i))
        (lift (parent (gOf x) (gOf d))) h =
      inclusion (aeval (pathTable (gOf x) (gOf d)) (DenominatorDictionary266.Dd h)) := by
  have hnull : ∀ i, 1 ≤ i → i ≤ h →
      metric (fixedMetric (K := ℚ)) (lift (UniformNumerator263.qOf210 (gOf x) (gOf d) i))
        (lift (UniformNumerator263.qOf210 (gOf x) (gOf d) i)) = 0 := by
    intro i hi1 hi2
    rw [metric_lift]
    have h0 := realized_series_null x d i hi1 hi2
    rw [qOf_eq_qOf210] at h0
    rw [h0, map_zero]
  have hP : metric (fixedMetric (K := ℚ)) (lift (parent (gOf x) (gOf d)))
      (lift (parent (gOf x) (gOf d))) = 0 := by
    rw [metric_lift, realized_series_parent_null x d hx hd, map_zero]
  have hcons := realized_lift_cons x d
  rw [qOf_eq_qOf210] at hcons
  have h1 := DenominatorDictionary266.den_eq_aeval_Dd (metric (fixedMetric (K := ℚ)))
    (fun i => lift (UniformNumerator263.qOf210 (gOf x) (gOf d) i)) (lift (parent (gOf x) (gOf d))) h
    (UniformNumerator263.metric_symm_of _ fixedMetric_symmetric) hnull hP hcons
  have h2 := UniformNumerator263.physTable_lift (fixedMetric (K := ℚ))
    (UniformNumerator263.qOf210 (gOf x) (gOf d)) (parent (gOf x) (gOf d)) h
  rw [h2] at h1
  rw [UniformNumerator263.den, h1]
  have h3 := UniformNumerator263.aeval_seriesTable_qOf210 (gOf x) (gOf d) (DenominatorDictionary266.Dd h)
  rw [map_rename_toO255] at h3
  rw [← h3]
  exact aeval_inclusion_any _ _

/-- **The generic division step.**  Let `x`, `d` be conserved tables, `c ∈ chanSet h` a channel whose form vanishes
at `x` but not at `d`, and suppose no other channel form of `chanSet h` vanishes at `x`.  If the actual disk source
minus the local tree sum along the realized path is a power series, then `X ^ chanMult h c` divides the 255 path
value of the 263 numerator `Nd h`.  (266 `Dd_along_path` for the order of the denominator, `den_along_realized`
for the bridge, 263 `pow_dvd_along_path_of_ne` for the division.) -/
theorem pow_dvd_of_diff (hh : 1 ≤ h) (x d : OPair h → ℚ) (hx : ∀ o, eval x (row (K := ℚ) o) = 0)
    (hd : ∀ o, eval d (row (K := ℚ) o) = 0) (c : DenominatorDictionary266.Chan h)
    (hc : c ∈ DenominatorDictionary266.chanSet h)
    (hxc : eval x (DenominatorDictionary266.chanForm c) = 0)
    (hdc : eval d (DenominatorDictionary266.chanForm c) ≠ 0)
    (hoth : ∀ c' ∈ DenominatorDictionary266.chanSet h, c' ≠ c →
      eval x (DenominatorDictionary266.chanForm c') ≠ 0)
    (A : PowerSeries ℚ)
    (hdiff : ActualSourceCutSpecialization203.sourceAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
        (parent (gOf x) (gOf d)) (h + 2) -
      LowerCyclicIH265.treeAlong (fixedMetric (K := ℚ)) (ChannelForms264.qOf x d)
        (parent (gOf x) (gOf d)) (h + 2) = inclusion A) :
    PowerSeries.X ^ DenominatorDictionary266.chanMult h c ∣
      aeval (pathTable (gOf x) (gOf d)) (UniformNumerator263.Nd h) := by
  obtain ⟨W, hW, hW0⟩ := DenominatorDictionary266.Dd_along_path x d hx hd c hc
    ((aeval_eq_eval_any _ _).trans hxc) (fun h0 => hdc ((aeval_eq_eval_any _ _).symm.trans h0))
    (fun c' hc' hne h0 => hoth c' hc' hne ((aeval_eq_eval_any _ _).symm.trans h0))
  have hWne : W ≠ 0 := fun h0 => hW0 (by rw [h0, map_zero])
  have hden := den_along_realized x d hx hd
  rw [hW] at hden
  have hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric (fixedMetric (K := ℚ))
      (UniformNumerator263.qOf210 (gOf x) (gOf d) i) (UniformNumerator263.qOf210 (gOf x) (gOf d) i) = 0 := by
    intro i hi1 hi2
    have h0 := realized_series_null x d i hi1 hi2
    rw [qOf_eq_qOf210] at h0
    exact h0
  rw [qOf_eq_qOf210, treeAlong_eq] at hdiff
  have hdvd := UniformNumerator263.pow_dvd_along_path_of_ne (fixedMetric (K := ℚ))
    (UniformNumerator263.qOf210 (gOf x) (gOf d)) (parent (gOf x) (gOf d)) h hh fixedMetric_symmetric
    hnull (realized_series_parent_null x d hx hd) (DenominatorDictionary266.chanMult h c) W A hWne hden hdiff
  rw [UniformNumerator263.aeval_seriesTable_qOf210, map_rename_toO255] at hdvd
  exact hdvd

end

end

end YMEYM.ContactAssembly269
