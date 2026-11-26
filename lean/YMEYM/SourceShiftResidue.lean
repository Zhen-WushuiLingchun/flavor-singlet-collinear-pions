import YMEYM.SourceShiftData
import YMEYM.SourceCutCyclic
import YMEYM.CayleyLaurentResidue

/-!
# The local residue of the conserved shift at a channel root

For the local (source) family of `SourceShiftData` the residue of the shifted source tree sum at a
channel root `b ∈ chan` is the product of the lower amputated Cayley numerator of the cut interval
and the local source of the contracted word.  The Laurent form of this statement is frozen
(`SourceCutCyclic.treeSum_cut_cyclic_coeff`); this module transports it to the one-variable
`simpleResidue` of `PoleRemoval` used by the frozen `ShiftData` interface.

Contents.

* `coeff_neg_one_eq_simpleResidue`: the `X⁻¹`-coefficient of the expansion `z = b + X` of the
  literal shifted tree sum `SourceShiftNumerator.Az` equals the one-variable simple residue
  `simpleResidue chan (C c⁻¹ * num) b` of the frozen `ShiftData` numerator.
* `local_residue_eq`: given a cyclic positional interval `q` whose shifted channel norm has a
  simple zero at `b` (`X * U`, `U(0) ≠ 0`) and every other cyclic positional interval regular at
  `b`, the simple residue is `(-numer(I)(0) · treeSum(contracted word)) / U(0)`.
* `exists_cut_data`: from the splitting hypothesis `hsplit` alone, such a `q` exists, is unique,
  and all other intervals are regular at `b`.
* `contracted_length`, `merged_null`, `rest_null`, `contracted_conserved`, `odd_cut`: cheap
  kinematic facts about the contracted configuration.

All hypotheses are on kinematic data (momenta, shift coefficients, channel norms at the stated
points, nullness and conservation of the original momenta) and on the defining equations `hnum`,
`hcp`, `hsplit` of the frozen `SourceShiftData.localShiftData`.  Nothing about the value, degree,
regularity or residues of the tree sum or of `num` is assumed, and nothing about the disk side is
used.

Paper v1.14: the local half of the proof of `thm:seeds`.
-/

set_option autoImplicit false

namespace YMEYM.SourceShiftResidue

open scoped Polynomial

noncomputable section

open CayleyTrees ChiralAction ChiralSoftRegular SourceDenominator CayleyPoleFactorization
  CayleyMarkedCut CayleyCurrentCut

/-! ### A. The power-series word at a root and its cyclic intervals -/

section Words

variable {K₀ : Type*} [Field K₀] {I ι : Type*}

/-- The power-series word of the conserved shift, expanded at `z = b + X`. -/
def wS (p : I → ι → K₀) (a : I → K₀) (w : List I) (b : K₀) : List (ι → PowerSeries K₀) :=
  w.map (SourceShiftSoft.shiftSeries p a b)

/-- The cyclic positional interval `q` of the word at the root `b`. -/
def Iq (p : I → ι → K₀) (a : I → K₀) (w : List I) (b : K₀) (q : ℕ × ℕ) :
    List (ι → PowerSeries K₀) := ((wS p a w b).rotate q.1).take q.2

/-- The complement of the cyclic positional interval `q` in the rotated word. -/
def Rq (p : I → ι → K₀) (a : I → K₀) (w : List I) (b : K₀) (q : ℕ × ℕ) :
    List (ι → PowerSeries K₀) := ((wS p a w b).rotate q.1).drop q.2

variable (p : I → ι → K₀) (a : I → K₀) (w : List I) (b : K₀)

theorem wS_length : (wS p a w b).length = w.length := List.length_map ..

theorem Iq_eq_cseg (q : ℕ × ℕ) : Iq p a w b q = SourceDenominator.cseg (wS p a w b) q := rfl

theorem Iq_append_Rq (q : ℕ × ℕ) :
    Iq p a w b q ++ Rq p a w b q = (wS p a w b).rotate q.1 :=
  List.take_append_drop _ _

theorem Iq_length {q : ℕ × ℕ} (hq : q.2 ≤ w.length) : (Iq p a w b q).length = q.2 := by
  simp only [Iq, List.length_take, List.length_rotate, wS_length]
  omega

theorem Rq_length (q : ℕ × ℕ) : (Rq p a w b q).length = w.length - q.2 := by
  simp only [Rq, List.length_drop, List.length_rotate, wS_length]

theorem mem_wS_of_mem_Rq {q : ℕ × ℕ} {v : ι → PowerSeries K₀} (hv : v ∈ Rq p a w b q) :
    v ∈ wS p a w b :=
  List.mem_rotate.mp (List.mem_of_mem_drop hv)

theorem exists_of_mem_wS {v : ι → PowerSeries K₀} (hv : v ∈ wS p a w b) :
    ∃ i ∈ w, SourceShiftSoft.shiftSeries p a b i = v := List.mem_map.mp hv

theorem mem_wS_of_mem_Iq {q : ℕ × ℕ} {v : ι → PowerSeries K₀} (hv : v ∈ Iq p a w b q) :
    v ∈ wS p a w b :=
  List.mem_rotate.mp (List.mem_of_mem_take hv)

end Words

/-! ### B. The Laurent coefficient at `z = b + X` is the simple residue -/

section Coeff

variable {K₀ : Type*} [Field K₀] [DecidableEq K₀] {I : Type*} {ι : Type*} [Fintype ι]
  [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I)
variable (num cpoly : K₀[X]) (c : K₀) (chan : Finset K₀) (b : K₀)

/-- The recentring of the channel polynomial at a root: `cpoly(b + X) = c · X · ∏(X + (b − b'))`. -/
theorem cpoly_comp_split
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hb : b ∈ chan) :
    cpoly.comp (Polynomial.X + Polynomial.C b)
      = Polynomial.C c * (Polynomial.X *
          ∏ b' ∈ chan.erase b, (Polynomial.X + Polynomial.C (b - b'))) := by
  have hprodcomp : (∏ b' ∈ chan, (Polynomial.X - Polynomial.C b')).comp
      (Polynomial.X + Polynomial.C b)
      = ∏ b' ∈ chan, (Polynomial.X + Polynomial.C (b - b')) := by
    rw [← Polynomial.coe_compRingHom_apply, map_prod]
    refine Finset.prod_congr rfl fun b' _ => ?_
    rw [Polynomial.coe_compRingHom_apply]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
    ring
  have hsplitprod : ∏ b' ∈ chan, (Polynomial.X + Polynomial.C (b - b'))
      = Polynomial.X * ∏ b' ∈ chan.erase b, (Polynomial.X + Polynomial.C (b - b')) := by
    rw [← Finset.mul_prod_erase chan _ hb]
    simp
  rw [hsplit, Polynomial.mul_comp, Polynomial.C_comp, hprodcomp, hsplitprod]

omit [DecidableEq K₀] in
/-- The polynomial channel product is nonzero. -/
theorem cpoly_ne_zero (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b')) :
    cpoly ≠ 0 := by
  rw [hsplit]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (channelDenominator_ne_zero chan)

/-- **B1a.1.** The `X⁻¹`-coefficient of the expansion of the literal shifted source tree sum at a
channel root is the one-variable simple residue of the frozen `ShiftData` numerator. -/
theorem coeff_neg_one_eq_simpleResidue
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hb : b ∈ chan) :
    (SourceShiftSoft.εr b (SourceShiftNumerator.Az p a G singlet w)).coeff (-1)
      = simpleResidue chan (Polynomial.C c⁻¹ * num) b := by
  classical
  set D : K₀ := ∏ b' ∈ chan.erase b, (b - b') with hD
  have hD0 : D ≠ 0 := residue_denominator_ne_zero chan b
  set P : K₀[X] := ∏ b' ∈ chan.erase b, (Polynomial.X + Polynomial.C (b - b')) with hPdef
  set U : PowerSeries K₀ := ((Polynomial.C c * P : K₀[X]) : PowerSeries K₀) with hUdef
  -- the constant coefficient of `U`
  have hPeval : P.eval 0 = D := by
    rw [hPdef, hD, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun b' _ => by simp
  have hUc : PowerSeries.constantCoeff U = c * D := by
    rw [hUdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C, hPeval]
  have hU : PowerSeries.constantCoeff U ≠ 0 := by
    rw [hUc]; exact mul_ne_zero hc0 hD0
  -- the recentred channel polynomial is `X · U`
  have hXU : ((cpoly.comp (Polynomial.X + Polynomial.C b) : K₀[X]) : PowerSeries K₀)
      = PowerSeries.X * U := by
    rw [cpoly_comp_split cpoly c chan b hsplit hb, ← hPdef, hUdef]
    rw [show Polynomial.C c * (Polynomial.X * P) = Polynomial.X * (Polynomial.C c * P) by ring]
    rw [Polynomial.coe_mul, Polynomial.coe_X]
  -- the defining equation of `num`, with `cden` replaced by the polynomial `cpoly`
  have hmulnum : algebraMap K₀[X] (RatFunc K₀) num
      = SourceShiftNumerator.Az p a G singlet w * algebraMap K₀[X] (RatFunc K₀) cpoly := by
    rw [hcp, hnum]
  -- the specialisation input of the frozen simple-pole glue
  have hspec : CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        SourceShiftSoft.εr b (SourceShiftNumerator.Az p a G singlet w)) (num.eval b) := by
    refine ⟨((num.comp (Polynomial.X + Polynomial.C b) : K₀[X]) : PowerSeries K₀), ?_, ?_⟩
    · rw [← hXU, ← SourceShiftSoft.εr_algebraMap b cpoly,
        ← SourceShiftSoft.εr_algebraMap b num, hmulnum, map_mul]
      exact mul_comm _ _
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp
  have hres := (CayleyLaurentResidue.residue_of_specializes
    (SourceShiftSoft.εr b (SourceShiftNumerator.Az p a G singlet w)) U (num.eval b) hU hspec).2.1
  rw [hres, hUc, simpleResidue, ← hD, Polynomial.eval_mul, Polynomial.eval_C]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Coeff

/-! ### C. The local residue formula -/

section Main

variable {K₀ : Type*} [Field K₀] [DecidableEq K₀] {I : Type*} {ι : Type*} [Fintype ι]
  [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I)
variable (num cpoly : K₀[X]) (c : K₀) (chan : Finset K₀) (b : K₀) (q : ℕ × ℕ)

omit [DecidableEq K₀] in
/-- Regularity of every cyclic positional interval other than `q` is exactly the frozen positional
regularity hypothesis `SourceCutSewing.CycGood` of the cut at `q`. -/
theorem cycGood_of_good (hq : q ∈ SourceDenominator.civs w.length)
    (hgood : ∀ q' ∈ SourceDenominator.civs w.length, q' ≠ q →
      Good G (SourceDenominator.cseg (wS p a w b) q')) :
    SourceCutSewing.CycGood G (Iq p a w b q ++ Rq p a w b q) 0 (Iq p a w b q).length := by
  obtain ⟨hq1, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hWl : (Iq p a w b q ++ Rq p a w b q).length = w.length := by
    rw [Iq_append_Rq, List.length_rotate, wS_length]
  have hIl : (Iq p a w b q).length = q.2 := Iq_length p a w b (by omega)
  intro j hj i cw hocc h3 hodd hlen hne
  rw [hWl] at hj hlen
  rw [hWl, hIl] at hne
  rw [Iq_append_Rq, List.rotate_rotate] at hocc
  have hwpos : 0 < w.length := by omega
  have hile : i + cw.length ≤ (wS p a w b).length := by
    have h := CayleyCurrentCut.occurs_length_le hocc (by omega)
    rwa [List.length_rotate] at h
  have hcseg : SourceDenominator.cseg (wS p a w b) ((q.1 + j + i) % w.length, cw.length) = cw := by
    rw [← wS_length p a w b, SourceDenominator.cseg_rotate (wS p a w b) (q.1 + j) i cw.length hile]
    exact hocc.symm
  have hmem : ((q.1 + j + i) % w.length, cw.length) ∈ SourceDenominator.civs w.length :=
    SourceDenominator.mem_civs.mpr ⟨Nat.mod_lt _ hwpos, hodd, h3, hlen⟩
  have hne' : ((q.1 + j + i) % w.length, cw.length) ≠ q := by
    intro hEq
    rcases hne with hne | hne
    · apply hne
      have h1 : (q.1 + j + i) % w.length = q.1 := congrArg Prod.fst hEq
      have h2 : (q.1 + (j + i)) % w.length = (q.1 + 0) % w.length := by
        rw [← Nat.add_assoc, h1, Nat.add_zero, Nat.mod_eq_of_lt hq1]
      have h3' : (j + i) % w.length = 0 % w.length := Nat.ModEq.add_left_cancel' q.1 h2
      rw [Nat.add_comm i j]
      simpa using h3'
    · exact hne (congrArg Prod.snd hEq)
  have hg := hgood ((q.1 + j + i) % w.length, cw.length) hmem hne'
  rwa [hcseg] at hg

variable [CharZero K₀]

/-- **B1a.3.** The local residue at a channel root: the product of the lower amputated Cayley
numerator of the cut interval and the literal local source tree sum of the contracted word. -/
theorem local_residue_eq
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hb : b ∈ chan) (hq : q ∈ SourceDenominator.civs w.length)
    (U : PowerSeries K₀) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
      (SourceDenominator.cseg (wS p a w b) q).sum = PowerSeries.X * U)
    (hgood : ∀ q' ∈ SourceDenominator.civs w.length, q' ≠ q →
      CayleyPoleFactorization.Good G (SourceDenominator.cseg (wS p a w b) q')) :
    simpleResidue chan (Polynomial.C c⁻¹ * num) b =
      (-(CayleyTrees.numer (Matrix.toBilin' G) ((Iq p a w b q).map ChiralSoftRegular.atZero)) *
        ChiralAction.treeSum (Matrix.toBilin' G)
          (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b singlet))
          (((Iq p a w b q).sum :: Rq p a w b q).map ChiralSoftRegular.atZero)) /
        PowerSeries.constantCoeff U := by
  obtain ⟨hq1, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hIl : (Iq p a w b q).length = q.2 := Iq_length p a w b (by omega)
  have hk : (wS p a w b).rotate q.1 = [] ++ Iq p a w b q ++ Rq p a w b q :=
    (Iq_append_Rq p a w b q).symm
  have hreg := cycGood_of_good G p a w b q hq hgood
  have hcut' : ChiralSoftRegular.seriesMetric G (Iq p a w b q).sum (Iq p a w b q).sum
      = PowerSeries.X * U := hcut
  have hcoeff := SourceCutCyclic.treeSum_cut_cyclic_coeff G (wS p a w b) []
    (Iq p a w b q) (Rq p a w b q) (SourceShiftSoft.shiftSeries p a b singlet)
    q.1 hk (by rw [hIl]; exact hq2) (by rw [hIl]; exact hq3) hreg U hU hcut'
  rw [← coeff_neg_one_eq_simpleResidue G p a singlet w num cpoly c chan b hnum hcp hc0 hsplit hb,
    SourceShiftNumerator.Az_def, SourceShiftSoft.εr_Az]
  exact hcoeff.1

end Main

/-! ### D. The root ↔ cyclic-interval dictionary -/

section CutPoly

variable {K₀ : Type*} [Field K₀] {I : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I) (b : K₀) (q : ℕ × ℕ)

/-- Every cyclic-interval propagator of the shifted word is the image of a polynomial in the shift
variable.  This is the per-interval companion of the frozen `SourceShiftData.cden_exists_poly`. -/
theorem cprop_exists : ∃ f : K₀[X], algebraMap K₀[X] (RatFunc K₀) f =
    CayleyTrees.prop (CayleyDegree.metric G)
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q) := by
  refine RingHom.mem_range.mp ?_
  refine CayleyDenominator.prop_mem_of_forall_mem _ _ fun u hu v hv => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp (SourceDenominator.mem_of_mem_cseg hu)
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp (SourceDenominator.mem_of_mem_cseg hv)
  exact SourceShiftNumerator.shift_metric_mem G p a i j

/-- The polynomial channel factor of one cyclic positional interval of the shifted word. -/
def cq : K₀[X] := (cprop_exists G p a w q).choose

theorem cq_spec : algebraMap K₀[X] (RatFunc K₀) (cq G p a w q) =
    CayleyTrees.prop (CayleyDegree.metric G)
      (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q) :=
  (cprop_exists G p a w q).choose_spec

/-- The recentred interval factor at `z = b + X` is the channel norm of the power-series word. -/
theorem cq_comp_eq :
    (((cq G p a w q).comp (Polynomial.X + Polynomial.C b) : K₀[X]) : PowerSeries K₀)
      = ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
          (SourceDenominator.cseg (wS p a w b) q).sum := by
  have hwS : wS p a w b = w.map (SourceShiftSoft.shiftSeries p a b) := rfl
  refine SourceShiftSoft.inclusion_injective ?_
  rw [hwS, ← SourceShiftSoft.εr_algebraMap b (cq G p a w q), cq_spec]
  have h := CayleyFunctorial.prop_map (SourceShiftSoft.εr b)
    (G.map ⇑(RatFunc.C : K₀ →+* RatFunc K₀))
    (SourceDenominator.cseg (w.map (ChiralShift.shifted p a)) q)
  rw [SourceShiftSoft.toBilin'_map_εr] at h
  rw [SourceShiftSoft.cayleyMetric_eq, ← h, ← SourceHomogeneous.cseg_map,
    SourceShiftSoft.word_map_εr, SourceHomogeneous.cseg_map, ChiralSoftRegular.prop_lift]

/-- The value of the interval factor at `b` is the constant coefficient of that channel norm. -/
theorem cq_eval_constantCoeff :
    (cq G p a w q).eval b
      = PowerSeries.constantCoeff (ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (wS p a w b) q).sum
          (SourceDenominator.cseg (wS p a w b) q).sum) := by
  rw [← cq_comp_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

/-- The value of the interval factor at `b` is the endpoint channel norm of the interval. -/
theorem cq_eval_eq :
    (cq G p a w q).eval b
      = Matrix.toBilin' G
          ((SourceDenominator.cseg (wS p a w b) q).map ChiralSoftRegular.atZero).sum
          ((SourceDenominator.cseg (wS p a w b) q).map ChiralSoftRegular.atZero).sum := by
  rw [cq_eval_constantCoeff, ChiralSoftRegular.metric_zero]
  simp only [ChiralSoftRegular.zero_sum]

/-- `Good` for a cyclic interval is exactly nonvanishing of its polynomial factor at `b`. -/
theorem good_iff :
    CayleyPoleFactorization.Good G (SourceDenominator.cseg (wS p a w b) q)
      ↔ (cq G p a w q).eval b ≠ 0 := by
  rw [cq_eval_eq]
  exact Iff.rfl

end CutPoly

section CutData

variable {K₀ : Type*} [Field K₀] [DecidableEq K₀] {I : Type*} {ι : Type*} [Fintype ι]
  [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (w : List I)
variable (cpoly : K₀[X]) (c : K₀) (chan : Finset K₀) (b : K₀)

omit [DecidableEq K₀] in
/-- **The channel polynomial factors over the cyclic positional intervals.** -/
theorem cpoly_eq_prod
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a))) :
    cpoly = ∏ q ∈ SourceDenominator.civs w.length, cq G p a w q := by
  refine IsFractionRing.injective K₀[X] (RatFunc K₀) ?_
  rw [hcp, map_prod, SourceDenominator.cden, List.length_map]
  exact Finset.prod_congr rfl fun q _ => (cq_spec G p a w q).symm

/-- Root multiplicities add over a finite product of polynomials. -/
theorem rootMultiplicity_finset_prod {α : Type*} (s : Finset α) (f : α → K₀[X])
    (h : ∏ i ∈ s, f i ≠ 0) (x : K₀) :
    Polynomial.rootMultiplicity x (∏ i ∈ s, f i)
      = ∑ i ∈ s, Polynomial.rootMultiplicity x (f i) := by
  rw [← Polynomial.count_roots, Polynomial.roots_prod _ _ h, Multiset.count_bind]
  simp only [Polynomial.count_roots]
  rfl

omit [DecidableEq K₀] in
/-- Every interval factor is nonzero. -/
theorem cq_ne_zero (hc0 : c ≠ 0)
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b')) :
    ∀ q ∈ SourceDenominator.civs w.length, cq G p a w q ≠ 0 := by
  intro q hq h
  exact cpoly_ne_zero cpoly c chan hc0 hsplit
    ((cpoly_eq_prod G p a w cpoly hcp).trans (Finset.prod_eq_zero hq h))

/-- The total root multiplicity of the interval factors at a point is that of the channel
polynomial, hence at most one, and exactly one at a channel root. -/
theorem rootMultiplicity_sum (hc0 : c ≠ 0)
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b')) :
    ∑ q ∈ SourceDenominator.civs w.length,
        Polynomial.rootMultiplicity b (cq G p a w q) = Multiset.count b chan.val := by
  have hprod : cpoly = ∏ q ∈ SourceDenominator.civs w.length, cq G p a w q :=
    cpoly_eq_prod G p a w cpoly hcp
  have hprodne : (∏ q ∈ SourceDenominator.civs w.length, cq G p a w q) ≠ 0 := by
    rw [← hprod]; exact cpoly_ne_zero cpoly c chan hc0 hsplit
  rw [← rootMultiplicity_finset_prod _ _ hprodne b, ← hprod, ← Polynomial.count_roots, hsplit,
    Polynomial.roots_C_mul _ hc0, Polynomial.roots_prod_X_sub_C]

/-- **B1a.2.** At a channel root exactly one cyclic positional interval has a vanishing channel
norm, the zero is simple, and every other cyclic positional interval is regular there. -/
theorem exists_cut_data (hc0 : c ≠ 0)
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hb : b ∈ chan) :
    ∃ q ∈ SourceDenominator.civs w.length, ∃ U : PowerSeries K₀,
      PowerSeries.constantCoeff U ≠ 0 ∧
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
        (SourceDenominator.cseg (wS p a w b) q).sum = PowerSeries.X * U ∧
      ∀ q' ∈ SourceDenominator.civs w.length, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (wS p a w b) q') := by
  have hqne := cq_ne_zero G p a w cpoly c chan hc0 hcp hsplit
  have hsum := rootMultiplicity_sum G p a w cpoly c chan b hc0 hcp hsplit
  rw [Multiset.count_eq_one_of_mem chan.nodup hb] at hsum
  obtain ⟨q₀, hq₀s, hq₀⟩ : ∃ q ∈ SourceDenominator.civs w.length,
      Polynomial.rootMultiplicity b (cq G p a w q) ≠ 0 := by
    by_contra hcon
    have h0 : ∑ q ∈ SourceDenominator.civs w.length,
        Polynomial.rootMultiplicity b (cq G p a w q) = 0 :=
      Finset.sum_eq_zero fun q hq => by
        by_contra h
        exact hcon ⟨q, hq, h⟩
    omega
  have herase := (Finset.add_sum_erase (SourceDenominator.civs w.length)
    (fun q => Polynomial.rootMultiplicity b (cq G p a w q)) hq₀s).symm
  rw [hsum] at herase
  have hm1 : Polynomial.rootMultiplicity b (cq G p a w q₀) = 1 := by omega
  have hrest : ∀ q ∈ (SourceDenominator.civs w.length).erase q₀,
      Polynomial.rootMultiplicity b (cq G p a w q) = 0 := by
    have hz : ∑ q ∈ (SourceDenominator.civs w.length).erase q₀,
        Polynomial.rootMultiplicity b (cq G p a w q) = 0 := by omega
    exact fun q hq => Finset.sum_eq_zero_iff.mp hz q hq
  have hgood : ∀ q' ∈ SourceDenominator.civs w.length, q' ≠ q₀ →
      CayleyPoleFactorization.Good G (SourceDenominator.cseg (wS p a w b) q') := by
    intro q' hq' hne
    rw [good_iff]
    intro h0
    have hpos : 0 < Polynomial.rootMultiplicity b (cq G p a w q') :=
      (Polynomial.rootMultiplicity_pos (hqne q' hq')).mpr h0
    have hz := hrest q' (Finset.mem_erase.mpr ⟨hne, hq'⟩)
    omega
  have hev0 : (cq G p a w q₀).eval b = 0 :=
    (Polynomial.rootMultiplicity_pos (hqne q₀ hq₀s)).mp (by omega)
  obtain ⟨V, hV⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
  have hV0 : V ≠ 0 := fun h => hqne q₀ hq₀s (by rw [hV, h, mul_zero])
  have hmm : Polynomial.rootMultiplicity b (cq G p a w q₀)
      = Polynomial.rootMultiplicity b (Polynomial.X - Polynomial.C b)
        + Polynomial.rootMultiplicity b V := by
    conv_lhs => rw [hV]
    exact Polynomial.rootMultiplicity_mul (by rw [← hV]; exact hqne q₀ hq₀s)
  rw [Polynomial.rootMultiplicity_X_sub_C_self, hm1] at hmm
  have hVev : V.eval b ≠ 0 := by
    intro h0
    have : 0 < Polynomial.rootMultiplicity b V := (Polynomial.rootMultiplicity_pos hV0).mpr h0
    omega
  refine ⟨q₀, hq₀s, ((V.comp (Polynomial.X + Polynomial.C b) : K₀[X]) : PowerSeries K₀), ?_, ?_,
    hgood⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simpa using hVev
  · rw [← cq_comp_eq G p a w b q₀]
    conv_lhs => rw [hV]
    rw [Polynomial.mul_comp]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [show (Polynomial.X + Polynomial.C b - Polynomial.C b : K₀[X]) = Polynomial.X by ring,
      Polynomial.coe_mul, Polynomial.coe_X]

/-- **Uniqueness of the cut interval.**  Two cyclic positional intervals whose channel norms both
vanish at `b` coincide. -/
theorem cut_unique (hc0 : c ≠ 0)
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (q₁ q₂ : ℕ × ℕ) (hq₁ : q₁ ∈ SourceDenominator.civs w.length)
    (hq₂ : q₂ ∈ SourceDenominator.civs w.length) (U₁ U₂ : PowerSeries K₀)
    (h₁ : ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q₁).sum
      (SourceDenominator.cseg (wS p a w b) q₁).sum = PowerSeries.X * U₁)
    (h₂ : ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q₂).sum
      (SourceDenominator.cseg (wS p a w b) q₂).sum = PowerSeries.X * U₂) :
    q₁ = q₂ := by
  by_contra hne
  have hqne := cq_ne_zero G p a w cpoly c chan hc0 hcp hsplit
  have hsum := rootMultiplicity_sum G p a w cpoly c chan b hc0 hcp hsplit
  have hcount : Multiset.count b chan.val ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp chan.nodup b
  have hz : ∀ q ∈ SourceDenominator.civs w.length,
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
        (SourceDenominator.cseg (wS p a w b) q).sum = PowerSeries.X * U₁ ∨
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
        (SourceDenominator.cseg (wS p a w b) q).sum = PowerSeries.X * U₂ →
      0 < Polynomial.rootMultiplicity b (cq G p a w q) := by
    intro q hq hor
    refine (Polynomial.rootMultiplicity_pos (hqne q hq)).mpr ?_
    rw [Polynomial.IsRoot.def, cq_eval_constantCoeff]
    rcases hor with h | h <;> rw [h] <;> simp
  have h1 := hz q₁ hq₁ (Or.inl h₁)
  have h2 := hz q₂ hq₂ (Or.inr h₂)
  have hsub : ({q₁, q₂} : Finset (ℕ × ℕ)) ⊆ SourceDenominator.civs w.length := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq₁
    · rw [Finset.mem_singleton] at hx; subst hx; exact hq₂
  have hle := Finset.sum_le_sum_of_subset (f := fun q => Polynomial.rootMultiplicity b
    (cq G p a w q)) hsub
  rw [Finset.sum_pair hne] at hle
  omega

end CutData

/-! ### E. The contracted configuration -/

section Contracted

variable {K₀ : Type*} [Field K₀] {I : Type*} [Fintype I] [DecidableEq I] {ι : Type*} [Fintype ι]
  [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I) (b : K₀)
  (q : ℕ × ℕ)

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] in
/-- The contracted word has `|w| − q.2 + 1` letters. -/
theorem contracted_length :
    (((Iq p a w b q).sum :: Rq p a w b q).map ChiralSoftRegular.atZero).length
      = w.length - q.2 + 1 := by
  simp [Rq_length]

omit [Fintype I] [DecidableEq I] in
/-- The merged pion of the cut interval is null at the endpoint. -/
theorem merged_null (U : PowerSeries K₀)
    (hcut : ChiralSoftRegular.seriesMetric G (Iq p a w b q).sum (Iq p a w b q).sum
      = PowerSeries.X * U) :
    Matrix.toBilin' G (ChiralSoftRegular.atZero (Iq p a w b q).sum)
      (ChiralSoftRegular.atZero (Iq p a w b q).sum) = 0 := by
  rw [← ChiralSoftRegular.metric_zero, hcut]
  simp

omit [Fintype I] [DecidableEq I] in
/-- Every remaining hard momentum of the contracted word is null at the endpoint. -/
theorem rest_null (hnull : ∀ i ∈ w, Matrix.toBilin' G (p i) (p i) = 0) :
    ∀ v ∈ (Rq p a w b q).map ChiralSoftRegular.atZero, Matrix.toBilin' G v v = 0 := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_wS p a w b (mem_wS_of_mem_Rq p a w b hu)
  simp only [SourceShiftSoft.atZero_shiftSeries, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hnull i hi, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- **Momentum conservation of the contracted configuration.**  The merged pion, the remaining hard
momenta and the singlet source momentum of the contracted word sum to zero. -/
theorem contracted_conserved (hshift : ∀ z : K₀, ∑ i, (1 - z * a i) • p i = 0)
    (hw : w.Nodup) (hsing : singlet ∉ w) (hcover : ∀ i : I, i = singlet ∨ i ∈ w) :
    ChiralSoftRegular.atZero (Iq p a w b q).sum
      + ((Rq p a w b q).map ChiralSoftRegular.atZero).sum
      + ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b singlet) = 0 := by
  have hatz : ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b singlet)
      = (1 - b * a singlet) • p singlet := SourceShiftSoft.atZero_shiftSeries p a b singlet
  have hmapz : (wS p a w b).map ChiralSoftRegular.atZero
      = w.map (fun i => (1 - b * a i) • p i) := by
    simp only [wS, List.map_map, Function.comp_def, SourceShiftSoft.atZero_shiftSeries]
  have h1 : ChiralSoftRegular.atZero (Iq p a w b q).sum
      = ((Iq p a w b q).map ChiralSoftRegular.atZero).sum :=
    (ChiralSoftRegular.zero_sum _).symm
  have h2 : ((Iq p a w b q).map ChiralSoftRegular.atZero).sum
      + ((Rq p a w b q).map ChiralSoftRegular.atZero).sum
      = ∑ i ∈ w.toFinset, (1 - b * a i) • p i := by
    rw [← List.sum_append, ← List.map_append, Iq_append_Rq, List.map_rotate, hmapz,
      (List.rotate_perm (w.map (fun i => (1 - b * a i) • p i)) q.1).sum_eq,
      List.sum_toFinset _ hw]
  have huniv : (Finset.univ : Finset I) = insert singlet w.toFinset := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, List.mem_toFinset]
    exact hcover i
  have hsing' : singlet ∉ w.toFinset := by simpa using hsing
  have hs := hshift b
  rw [huniv, Finset.sum_insert hsing'] at hs
  rw [h1, h2, hatz, add_comm]
  exact hs

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] in
/-- The cut interval has odd length at least three, and at least three letters remain. -/
theorem odd_cut (hq : q ∈ SourceDenominator.civs w.length) :
    q.2 % 2 = 1 ∧ 3 ≤ q.2 ∧ q.2 + 3 ≤ w.length :=
  ⟨(SourceDenominator.mem_civs.mp hq).2.1, (SourceDenominator.mem_civs.mp hq).2.2.1,
    (SourceDenominator.mem_civs.mp hq).2.2.2⟩

end Contracted

/-! ### F. The assembled local residue statement -/

section Assembled

variable {K₀ : Type*} [Field K₀] [DecidableEq K₀] [CharZero K₀] {I : Type*} {ι : Type*}
  [Fintype ι] [DecidableEq ι]
variable (G : Matrix ι ι K₀) (p : I → ι → K₀) (a : I → K₀) (singlet : I) (w : List I)
variable (num cpoly : K₀[X]) (c : K₀) (chan : Finset K₀) (b : K₀)

/-- **The local residue at a channel root, with the cut interval produced from the splitting
hypothesis alone** (B1a.2 feeding B1a.3).  The only hypotheses are the frozen defining equations of
`num` and `cpoly`, the splitting of the channel polynomial into distinct linear factors with
nonzero leading constant, and membership of the root. -/
theorem exists_local_residue_eq
    (hnum : algebraMap K₀[X] (RatFunc K₀) num =
      SourceShiftNumerator.Az p a G singlet w *
        SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hcp : algebraMap K₀[X] (RatFunc K₀) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) (w.map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hb : b ∈ chan) :
    ∃ q ∈ SourceDenominator.civs w.length, ∃ U : PowerSeries K₀,
      PowerSeries.constantCoeff U ≠ 0 ∧
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a w b) q).sum
        (SourceDenominator.cseg (wS p a w b) q).sum = PowerSeries.X * U ∧
      simpleResidue chan (Polynomial.C c⁻¹ * num) b =
        (-(CayleyTrees.numer (Matrix.toBilin' G) ((Iq p a w b q).map ChiralSoftRegular.atZero)) *
          ChiralAction.treeSum (Matrix.toBilin' G)
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b singlet))
            (((Iq p a w b q).sum :: Rq p a w b q).map ChiralSoftRegular.atZero)) /
          PowerSeries.constantCoeff U := by
  obtain ⟨q, hq, U, hU, hcut, hgood⟩ := exists_cut_data G p a w cpoly c chan b hc0 hcp hsplit hb
  exact ⟨q, hq, U, hU, hcut, local_residue_eq G p a singlet w num cpoly c chan b q hnum hcp hc0
    hsplit hb hq U hU hcut hgood⟩

end Assembled

end

end YMEYM.SourceShiftResidue
