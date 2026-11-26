import YMEYM.ReducedDenominatorBridge221
import YMEYM.DiskActualPeriodApplications
import YMEYM.DiskShiftDegree
import YMEYM.CayleyLaurentResidue
import YMEYM.PoleRemoval

/-!
# Exact expansion interfaces for the remaining `DiskShiftInputs` fields (component 226)

`DiskShiftFamily.DiskShiftInputs F G p a c chan` (031) has the fields `numDisk`, `hrep`, `hdeg`,
`hpion`, `hsinglet`, `hres`.  Component 221 reduced `hrep` to root-regularity inputs, and 083
(`DiskActualPeriodApplications.actual_disk_numerator_degree`) derives `hdeg` from `hrep` and the
kinematic leading regularity `DiskShiftDegree.DiskLeadingRegular G p a`.  This file reduces the
remaining fields `hpion`, `hsinglet`, `hres` to statements about the Laurent expansion
`SourceShiftSoft.εr b f` of the actual shifted disk source

  `f := DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a`

at the relevant points `b`, so that no remaining input mentions the numerator `numDisk`.

* **G1** (`pow_X_sub_C_dvd_of_expansion`, `pow_X_sub_C_dvd_of_expansion_mul`): an order-`m` zero
  of the expansion of `f` at `b` gives `(X - C b) ^ m ∣ num` for every polynomial numerator
  `num = f * D` whose denominator `D` is regular at `b`.
* **G2** (`hpion_of_expansion`, `hsinglet_of_expansion`): the field shapes `hpion`, `hsinglet` for
  the actual object, the denominator being the physical cyclic channel product `cden` (regular at
  every point by the frozen `SourceShiftSoft.εr_cden`).
* **G3** (`simpleResidue_eq_laurent_coeff`, `simpleResidue_eq_constantCoeff_of_simple`): the
  frozen `YMEYM.simpleResidue chan (C c⁻¹ * numDisk) b` is the `X⁻¹` Laurent coefficient of
  `εr b f`, for `b ∈ chan`, given `hrep` and the channel data `cpoly = C c * ∏ (X - C b')`.
* **G3c** (`laurent_hres_of_inputs`): conversely, the 031 field `hres` gives the Laurent form, so
  the replacement in G4 is exact (no strengthening), given the channel data.
* **G4** (`diskShiftInputs_of_expansions`, `exists_diskShiftInputs_of_expansions`): assembly of
  the literal record `DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan`;
  `diskShiftInputs_of_expansions_witness` takes the channel data from a 031 `ShiftWitness`.
* **G5** (`diskShiftInputs_of_root_regularity_and_expansions`): G4 combined with 221's
  `hrep_of_root_regularity`, so that no hypothesis mentions a numerator at all.
* **G6** (optional, beyond the packet; `singlet_expansion_of_physical_paths`): the expansion
  statement (G) from the verbatim 083/046 positional-domain hypothesis at the singlet point.

**Nothing here proves the expansion statements themselves.**  The pion expansions (F), the
third-order singlet expansion (G), the Laurent residue values (H) and 221's root-regularity inputs
(R1)–(R4) remain open obligations and appear as explicit hypotheses; see the README.  G6 only
trades (G) for the 083 domain hypothesis `hpaths` at the 031 singlet point, which is itself not
established here.  Theorem 1 of the paper is open.
-/

set_option autoImplicit false

namespace YMEYM.ShiftFieldInterfaces226

open scoped Polynomial
open ChiralSoftRegular

noncomputable section

/-! ### A. Pure algebra over a field -/

section

variable {K : Type*} [Field K]

/-- The shift embedding sends the linear factor `X - C b` to the soft parameter `X`. -/
theorem shiftExpand_X_sub_C (b : K) :
    SourceShiftSoft.εr b (algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
      inclusion (PowerSeries.X : PowerSeries K) := by
  rw [SourceShiftSoft.εr_algebraMap, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    add_sub_cancel_right, Polynomial.coe_X]

/-- **G1a (order-`m` zero, general regular denominator).**  If `num = f * D` in `RatFunc K`, the
denominator `D` expands at `b` as a power series and `f` expands at `b` as `X ^ m` times a power
series, then `(X - C b) ^ m` divides `num`. -/
theorem pow_X_sub_C_dvd_of_expansion_mul (f D : RatFunc K) (num : K[X]) (b : K) (m : ℕ)
    (hrep : algebraMap K[X] (RatFunc K) num = f * D)
    (S : PowerSeries K) (hS : SourceShiftSoft.εr b D = inclusion S)
    (A : PowerSeries K) (hA : SourceShiftSoft.εr b f = inclusion (PowerSeries.X ^ m * A)) :
    (Polynomial.X - Polynomial.C b) ^ m ∣ num := by
  have h1 := congrArg (SourceShiftSoft.εr b) hrep
  rw [map_mul, hA, hS, ← map_mul, SourceShiftSoft.εr_algebraMap] at h1
  have hcomp := SourceShiftSoft.inclusion_injective h1
  have hdvd : (Polynomial.X : K[X]) ^ m ∣ num.comp (Polynomial.X + Polynomial.C b) := by
    refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
    have h0 : (PowerSeries.coeff d)
        ((num.comp (Polynomial.X + Polynomial.C b) : K[X]) : PowerSeries K) = 0 := by
      rw [hcomp, mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hmd
      · omega
      · rfl
    rwa [Polynomial.coeff_coe] at h0
  have himg := map_dvd (Polynomial.compRingHom (Polynomial.X - Polynomial.C b)) hdvd
  rw [map_pow] at himg
  simpa only [Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
    SourceShiftSoft.comp_add_comp_sub] using himg

/-- **G1 (packet form).**  Order-`m` zero of a polynomial numerator from the expansion of the
rational function: `num = f * D` with `D` a polynomial. -/
theorem pow_X_sub_C_dvd_of_expansion (f : RatFunc K) (num D : K[X]) (b : K) (m : ℕ)
    (hrep : algebraMap K[X] (RatFunc K) num = f * algebraMap K[X] (RatFunc K) D)
    (A : PowerSeries K) (hA : SourceShiftSoft.εr b f = inclusion (PowerSeries.X ^ m * A)) :
    (Polynomial.X - Polynomial.C b) ^ m ∣ num :=
  pow_X_sub_C_dvd_of_expansion_mul f (algebraMap K[X] (RatFunc K) D) num b m hrep
    ((D.comp (Polynomial.X + Polynomial.C b) : K[X]) : PowerSeries K)
    (SourceShiftSoft.εr_algebraMap b D) A hA

/-- **R0 (Laurent residue from the simple-pole datum).**  If `(z - b) f` expands at `z = b` as the
power series `A`, the `X⁻¹` coefficient of the expansion of `f` is the constant coefficient of
`A`.  Proved through the frozen 026 `CayleyLaurentResidue.residue_of_specializes` with `U = 1`. -/
theorem coeff_neg_one_of_simple (f : RatFunc K) (b : K) (A : PowerSeries K)
    (hA : SourceShiftSoft.εr b (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
      inclusion A) :
    (SourceShiftSoft.εr b f).coeff (-1) = PowerSeries.constantCoeff A := by
  have e1 : SourceShiftSoft.εr b
      (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
        SourceShiftSoft.εr b f * inclusion (PowerSeries.X : PowerSeries K) := by
    rw [map_mul, shiftExpand_X_sub_C]
  have hspec : CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * (1 : PowerSeries K)) * SourceShiftSoft.εr b f)
      (PowerSeries.constantCoeff A) := by
    refine ⟨A, ?_, rfl⟩
    rw [← hA, e1, mul_one, mul_comm]
  have h := (CayleyLaurentResidue.residue_of_specializes (SourceShiftSoft.εr b f) 1
    (PowerSeries.constantCoeff A) (by simp) hspec).2.1
  rw [h, map_one, div_one]

/-- A power series with nonzero constant coefficient divides out inside Laurent series. -/
theorem eq_inclusion_mul_inv_of_mul_eq (x : LaurentSeries K) (M T : PowerSeries K)
    (hT : PowerSeries.constantCoeff T ≠ 0) (h : inclusion M = x * inclusion T) :
    x = inclusion (M * T⁻¹) := by
  have hTT : inclusion T * inclusion T⁻¹ = (1 : LaurentSeries K) := by
    rw [← map_mul, PowerSeries.mul_inv_cancel T hT, map_one]
  rw [map_mul, h, mul_assoc, hTT, mul_one]

variable [DecidableEq K]

/-- Splitting off the linear factor at a channel root. -/
theorem channel_poly_split (c : K) (chan : Finset K) (b : K) (hb : b ∈ chan) :
    Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b') =
      (Polynomial.X - Polynomial.C b) *
        (Polynomial.C c * ∏ b' ∈ chan.erase b, (Polynomial.X - Polynomial.C b')) := by
  rw [← Finset.mul_prod_erase chan (fun b' => Polynomial.X - Polynomial.C b') hb]
  ring

omit [DecidableEq K] in
/-- Value of the complementary channel factor at the root. -/
theorem eval_channel_rest (c : K) (s : Finset K) (b : K) :
    (Polynomial.C c * ∏ b' ∈ s, (Polynomial.X - Polynomial.C b')).eval b =
      c * ∏ b' ∈ s, (b - b') := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- **R1 (the simple-pole datum at a channel root, computed).**  If `num = f * cpoly` with
`cpoly = C c * ∏ b' ∈ chan, (X - C b')`, `c ≠ 0`, then at every `b ∈ chan` the function
`(z - b) f` expands at `z = b` as a power series whose constant coefficient is the frozen
`simpleResidue chan (C c⁻¹ * num) b`. -/
theorem simple_expansion_of_rep (f : RatFunc K) (num cpoly : K[X]) (c : K) (chan : Finset K)
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hrep : algebraMap K[X] (RatFunc K) num = f * algebraMap K[X] (RatFunc K) cpoly)
    (b : K) (hb : b ∈ chan) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) =
        inclusion A ∧
      PowerSeries.constantCoeff A = simpleResidue chan (Polynomial.C c⁻¹ * num) b := by
  have hg : algebraMap K[X] (RatFunc K) num =
      (f * algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) *
        algebraMap K[X] (RatFunc K)
          (Polynomial.C c * ∏ b' ∈ chan.erase b, (Polynomial.X - Polynomial.C b')) := by
    rw [hrep, hsplit, channel_poly_split c chan b hb, map_mul]
    ring
  have h1 := congrArg (SourceShiftSoft.εr b) hg
  rw [map_mul, SourceShiftSoft.εr_algebraMap, SourceShiftSoft.εr_algebraMap] at h1
  have hT0 : PowerSeries.constantCoeff
      ((((Polynomial.C c * ∏ b' ∈ chan.erase b, (Polynomial.X - Polynomial.C b')).comp
        (Polynomial.X + Polynomial.C b)) : K[X]) : PowerSeries K) =
        c * ∏ b' ∈ chan.erase b, (b - b') := by
    rw [ReducedDenominatorBridge221.shift_constantCoeff, eval_channel_rest]
  have hTne : c * ∏ b' ∈ chan.erase b, (b - b') ≠ 0 :=
    mul_ne_zero hc0 (residue_denominator_ne_zero chan b)
  refine ⟨_, eq_inclusion_mul_inv_of_mul_eq _ _ _ (hT0 ▸ hTne) h1, ?_⟩
  rw [map_mul, PowerSeries.constantCoeff_inv, hT0, ReducedDenominatorBridge221.shift_constantCoeff,
    simpleResidue, Polynomial.eval_mul, Polynomial.eval_C, mul_inv, div_eq_mul_inv]
  ring

/-- **R2.**  Under the hypotheses of R1, the frozen `simpleResidue chan (C c⁻¹ * num) b` is the
`X⁻¹` Laurent coefficient of the expansion of `f` at `b`. -/
theorem simpleResidue_eq_coeff_of_rep (f : RatFunc K) (num cpoly : K[X]) (c : K)
    (chan : Finset K) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hrep : algebraMap K[X] (RatFunc K) num = f * algebraMap K[X] (RatFunc K) cpoly)
    (b : K) (hb : b ∈ chan) :
    simpleResidue chan (Polynomial.C c⁻¹ * num) b = (SourceShiftSoft.εr b f).coeff (-1) := by
  obtain ⟨A, hA, hA0⟩ := simple_expansion_of_rep f num cpoly c chan hc0 hsplit hrep b hb
  rw [coeff_neg_one_of_simple f b A hA, hA0]

end

/-! ### B. The actual shifted disk source

Throughout, `f := DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a` (031 object, 081
period family) and `cden := SourceDenominator.cden (CayleyDegree.metric G)
((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))` (the physical cyclic channel product
of the hard word, the denominator of the 031 field `hrep`).  Both are written out in full. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **B0.**  An order-`m` zero of the expansion of the actual shifted disk source at any point `b`
gives `(X - C b) ^ m ∣ numDisk` for its numerator over `cden`.  The denominator is handled by the
frozen `SourceShiftSoft.εr_cden` (it expands at every `b` as `inclusion (shiftDen …)`), so no
polynomial representative of `cden` is needed. -/
theorem actual_pow_dvd_of_expansion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk : K[X])
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (b : K) (m : ℕ) (A : PowerSeries K)
    (hA : SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
      inclusion (PowerSeries.X ^ m * A)) :
    (Polynomial.X - Polynomial.C b) ^ m ∣ numDisk :=
  pow_X_sub_C_dvd_of_expansion_mul _ _ numDisk b m hrep
    (SourceShiftSoft.shiftDen G p a b (DiskShiftFamily.hardWord N))
    (SourceShiftSoft.εr_cden b G p a (DiskShiftFamily.hardWord N)) A hA

/-- **G2 (`hpion` shape).**  A simple zero of the expansion of the actual shifted disk source at
the pion point `(a (some i))⁻¹` gives the `hpion` divisibility for label `i`. -/
theorem hpion_of_expansion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk : K[X])
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (i : Fin N) (A : PowerSeries K)
    (hA : SourceShiftSoft.εr (a (some i))⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
      inclusion (PowerSeries.X * A)) :
    (Polynomial.X - Polynomial.C (a (some i))⁻¹) ∣ numDisk := by
  have h := actual_pow_dvd_of_expansion G p a numDisk hrep (a (some i))⁻¹ 1 A
    (by rw [pow_one]; exact hA)
  rwa [pow_one] at h

/-- **G2 (`hsinglet` shape).**  A third-order zero of the expansion of the actual shifted disk
source at the singlet point `(a none)⁻¹` gives the `hsinglet` divisibility. -/
theorem hsinglet_of_expansion (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk : K[X])
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (A : PowerSeries K)
    (hA : SourceShiftSoft.εr (a none)⁻¹
        (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
      inclusion (PowerSeries.X ^ 3 * A)) :
    (Polynomial.X - Polynomial.C (a none)⁻¹) ^ 3 ∣ numDisk :=
  actual_pow_dvd_of_expansion G p a numDisk hrep (a none)⁻¹ 3 A hA

variable [DecidableEq K]

/-- **G3 (`hres` shape, Laurent-coefficient form).**  For `b ∈ chan`, the frozen
`YMEYM.simpleResidue chan (C c⁻¹ * numDisk) b` appearing in the 031 field `hres` is the `X⁻¹`
coefficient of the expansion of the actual shifted disk source at `z = b + X`. -/
theorem simpleResidue_eq_laurent_coeff (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk cpoly : K[X]) (c : K) (chan : Finset K) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (b : K) (hb : b ∈ chan) :
    simpleResidue chan (Polynomial.C c⁻¹ * numDisk) b =
      (SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff
        (-1) :=
  simpleResidue_eq_coeff_of_rep _ numDisk cpoly c chan hc0 hsplit (by rw [hrep, hcp]) b hb

/-- **G3b (`hres` shape, simple-pole-datum form).**  The packet's alternative form: if
`(z - b) f` expands at `z = b` as the power series `A`, the frozen residue is `A(0)`. -/
theorem simpleResidue_eq_constantCoeff_of_simple (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (numDisk cpoly : K[X]) (c : K)
    (chan : Finset K) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (b : K) (hb : b ∈ chan) (A : PowerSeries K)
    (hA : SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
      algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A) :
    simpleResidue chan (Polynomial.C c⁻¹ * numDisk) b = PowerSeries.constantCoeff A := by
  rw [simpleResidue_eq_laurent_coeff G p a numDisk cpoly c chan hc0 hsplit hcp hrep b hb,
    coeff_neg_one_of_simple _ b A hA]

/-- **G4 (assembly, with the numerator).**  The literal 031 record
`DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan`, with numerator the
given `numDisk`, from: the defining equation `hrep`; the channel data `cpoly`, `hc0`, `hsplit`,
`hcp` (the 031 `ShiftWitness` fields of the same names, needed to identify `simpleResidue` with a
Laurent coefficient); the kinematic leading regularity `hlead` (for `hdeg`, through 083); the
expansions of `f` at the pion points and at the singlet point; and the Laurent residue values of
`f` at `b ∈ chan` (the 031 `hres` clause with `simpleResidue chan (C c⁻¹ * numDisk) b` replaced
by `(εr b f).coeff (-1)`, everything else verbatim). -/
theorem exists_diskShiftInputs_of_expansions (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (c : K) (chan : Finset K) (cpoly numDisk : K[X]) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hlead : DiskShiftDegree.DiskLeadingRegular G p a)
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X ^ 3 * A))
    (hres : ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q')) →
      (SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff
          (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
              DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
        PowerSeries.constantCoeff U) :
    ∃ s : DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan,
      s.numDisk = numDisk :=
  ⟨{ numDisk := numDisk
     hrep := hrep
     hdeg := DiskActualPeriodApplications.actual_disk_numerator_degree G p a hlead numDisk hrep
     hpion := fun i => by
       obtain ⟨A, hA⟩ := hpion i
       exact hpion_of_expansion G p a numDisk hrep i A hA
     hsinglet := by
       obtain ⟨A, hA⟩ := hsing
       exact hsinglet_of_expansion G p a numDisk hrep A hA
     hres := by
       intro b hb q hq U hU hcut hgood
       rw [simpleResidue_eq_laurent_coeff G p a numDisk cpoly c chan hc0 hsplit hcp hrep b hb]
       exact hres b hb q hq U hU hcut hgood }, rfl⟩

/-- **G4 (packet form).**  `Nonempty` of the literal 031 record, under the hypotheses of
`exists_diskShiftInputs_of_expansions`. -/
theorem diskShiftInputs_of_expansions (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (c : K) (chan : Finset K) (cpoly numDisk : K[X]) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hlead : DiskShiftDegree.DiskLeadingRegular G p a)
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X ^ 3 * A))
    (hres : ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q')) →
      (SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff
          (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
              DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
        PowerSeries.constantCoeff U) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan) := by
  obtain ⟨s, -⟩ := exists_diskShiftInputs_of_expansions G p a c chan cpoly numDisk hc0 hsplit hcp
    hrep hlead hpion hsing hres
  exact ⟨s⟩

/-- **G3c (exactness of the `hres` replacement).**  Conversely, the `hres` field of any record
`s : DiskShiftInputs DiskActualPeriodFamily.family G p a c chan`, together with the channel data,
gives the Laurent-coefficient `hres` hypothesis of G4.  So, given the channel data, hypothesis
(H) of G4 is equivalent to the 031 field `hres` (no strengthening). -/
theorem laurent_hres_of_inputs (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (c : K) (chan : Finset K) (cpoly : K[X]) (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (s : DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan) :
    ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q')) →
      (SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff
          (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
              DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
        PowerSeries.constantCoeff U := by
  intro b hb q hq U hU hcut hgood
  rw [← simpleResidue_eq_laurent_coeff G p a s.numDisk cpoly c chan hc0 hsplit hcp s.hrep b hb]
  exact s.hres b hb q hq U hU hcut hgood

/-- **G4w (convenience).**  G4 with the 031 conserved-shift witness `s` supplying the shift
coefficients `a := s.a` and the channel data `s.c`, `s.chan`, `s.cpoly`, `s.hc0`, `s.hsplit`,
`s.hcp`. -/
theorem diskShiftInputs_of_expansions_witness (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (numDisk : K[X])
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p s.a)))
    (hlead : DiskShiftDegree.DiskLeadingRegular G p s.a)
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X ^ 3 * A))
    (hres : ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G
          (SourceDenominator.cseg (DiskShiftFamily.wS p s.a b) q')) →
      (SourceShiftSoft.εr b
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a)).coeff (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p s.a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p s.a b q).sum ::
              DiskShiftFamily.Rq p s.a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p s.a b none))
            (N - q.2 + 3)) /
        PowerSeries.constantCoeff U) :
    Nonempty
      (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p s.a s.c s.chan) :=
  diskShiftInputs_of_expansions G p s.a s.c s.chan s.cpoly numDisk s.hc0 s.hsplit s.hcp hrep
    hlead hpion hsing hres

/-- **G5 (capstone: no numerator anywhere).**  Combining 221's
`ReducedDenominatorBridge221.hrep_of_root_regularity` with G4: the literal 031 record exists as
soon as the 221 root-regularity inputs (`Dp`, `hDp`, `hD0`, `hDs`, `hreg`, `hsimple`), the channel
data, the kinematic leading regularity and the expansion statements (F), (G), (H) about `f` hold.
Every hypothesis is either a defining equation, kinematic, or a statement about the expansions of
`f` alone. -/
theorem diskShiftInputs_of_root_regularity_and_expansions (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (Dp cpoly : K[X]) (c : K)
    (chan : Finset K)
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p a)
    (hD0 : Dp ≠ 0) (hDs : Dp.Splits)
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G)
        ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a)))
    (hc0 : c ≠ 0)
    (hsplit : cpoly = Polynomial.C c * ∏ b' ∈ chan, (Polynomial.X - Polynomial.C b'))
    (hreg : ∀ b ∈ Dp.roots, b ∉ chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion A)
    (hsimple : ∀ b ∈ Dp.roots, b ∈ chan → ∃ A : PowerSeries K,
      SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a *
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C b)) = inclusion A)
    (hlead : DiskShiftDegree.DiskLeadingRegular G p a)
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X ^ 3 * A))
    (hres : ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
      PowerSeries.constantCoeff U ≠ 0 →
      ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum
          (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q).sum = PowerSeries.X * U →
      (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
        CayleyPoleFactorization.Good G (SourceDenominator.cseg (DiskShiftFamily.wS p a b) q')) →
      (SourceShiftSoft.εr b (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a)).coeff
          (-1) =
        (-(CayleyTrees.numer (Matrix.toBilin' G)
            ((DiskShiftFamily.Iq p a b q).map ChiralSoftRegular.atZero)) *
          DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G)
            (DiskShiftFamily.P2of DiskActualPeriodFamily.family K)
            (DiskShiftFamily.kOfList (((DiskShiftFamily.Iq p a b q).sum ::
              DiskShiftFamily.Rq p a b q).map ChiralSoftRegular.atZero))
            (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
        PowerSeries.constantCoeff U) :
    Nonempty (DiskShiftFamily.DiskShiftInputs DiskActualPeriodFamily.family G p a c chan) := by
  obtain ⟨numDisk, hrep⟩ := ReducedDenominatorBridge221.hrep_of_root_regularity G p a Dp cpoly c
    chan hDp hD0 hDs hcp hc0 hsplit hreg hsimple
  exact diskShiftInputs_of_expansions G p a c chan cpoly numDisk hc0 hsplit hcp hrep hlead hpion
    hsing hres

end

/-! ### C. Optional lead beyond the packet: a sufficient condition for (G)

This section is **not** one of the packet targets G1–G4.  It applies the frozen 083 theorem
`DiskActualPeriodApplications.actual_diskSource_order_three` (the 046 order-three singlet theorem
for the actual period family) at the 031 singlet point `z = (a none)⁻¹`, with the frozen 028
dictionary `SourceShiftSoft.lift_shiftSeries_singlet`.  Its hypothesis `hpaths` is verbatim the
083 domain hypothesis for the 031 hard momenta `kOf (shiftSeries p a (a none)⁻¹)` and the parent
datum `Q := -(a none) • p none`; it is **not** established here for the 031 shift, so (G) stays
open. -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The singlet momentum of the 031 shift at `z = (a none)⁻¹ + X` is the collinear parent
`CayleyCollinearInterpolation.parent Q` of `Q := -(a none) • p none`, after lifting. -/
theorem lift_shiftSeries_singlet_eq_parent (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (ha : a none ≠ 0) :
    lift (SourceShiftSoft.shiftSeries p a (a none)⁻¹ none) =
      lift (CayleyCollinearInterpolation.parent (fun j => -(a none * p none j))) := by
  rw [SourceShiftSoft.lift_shiftSeries_singlet p a none ha]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, lift, CayleyCollinearInterpolation.parent,
    CayleyCollinearInterpolation.soft, one_mul, map_mul]

/-- **G6 (optional).**  Under the verbatim 083/046 positional-domain hypothesis `hpaths` at the
031 singlet point, the expansion statement (G) holds for the actual shifted disk source. -/
theorem singlet_expansion_of_physical_paths (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (ha : a none ≠ 0) (hN : 4 ≤ N)
    (hpaths : ∀ r ∈ DiskKernelRows.columns (N + 2), ∃ l M t,
      CayleyCollinearInterpolation.hardWord l M t =
          [DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) 1] ++
            r.map (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) ∧
        CayleySplitSoft.Physical G (fun j => -(a none * p none j)) l M t) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹ (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X ^ 3 * A) := by
  obtain ⟨u, hu⟩ := DiskActualPeriodApplications.actual_diskSource_order_three G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹))
    (fun j => -(a none * p none j)) (N + 2) (by omega) hpaths
  have hk : (DiskShiftFamily.kOf fun o => lift (SourceShiftSoft.shiftSeries p a (a none)⁻¹ o)) =
      fun i => lift (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) i) :=
    (DiskShiftFamily.kOf_comp lift DiskShiftFamily.lift_zero _).symm
  refine ⟨u, ?_⟩
  rw [DiskShiftFamily.εr_diskAz, hk, lift_shiftSeries_singlet_eq_parent p a ha]
  exact hu

end

end

end YMEYM.ShiftFieldInterfaces226
