import YMEYM.EndgameFrame262
import YMEYM.NonRootPionZero253

/-!
# Component 268 (task BK), part 1: the slim soft count (BK1) and the factor list (BK2)

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.**

* BK1: `softcount_vanishing_slim` is 262 `shift_softcount_vanishing` with the 031 `ShiftWitness` replaced by the data
  the proof actually reads (`a`, `ha0`, `hainj`, `hshift`, `hrp`, `hrφ`); `softcount_vanishing_of_witness` recovers
  the 262 statement.  `regularChannels_shifted` derives the shifted regularity `hregz` from the undeformed regularity.
  `softcount_vanishing_kinematic` composes with 227 (label `⟨0,_⟩`), 253 (labels `≠ ⟨0,_⟩`) and 235 (singlet), so that
  every remaining hypothesis besides `ContactRep`/degree is kinematic.
* BK2: the explicit factor families (`pairF`, `baseHardF`, `baseMixedF`, `softHardF`, `softMixedF`, defined over any
  commutative ring) and `softcount_vanishing_of_factors`: non-vanishing of every factor implies the conclusion.
-/

set_option autoImplicit false

namespace YMEYM.FourDChart268Soft

open MvPolynomial

noncomputable section

/-! ## BK1: the slim soft count -/

section

/-- Local copy of 262 `tree_pion_zero` reading only `a`, `ha0`, `hrp` (instead of a whole `ShiftWitness`). -/
theorem treePionZero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] {N : ℕ}
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (a : Option (Fin N) → K) (ha0 : ∀ o, a o ≠ 0)
    (hrp : ∀ o ∈ DiskShiftFamily.hardWord N, ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a o)⁻¹)))
    (i : Fin N) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (SourceShiftNumerator.Az p a G none (DiskShiftFamily.hardWord N)) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A) := by
  have hi0 : (some i : Option (Fin N)) ∈ DiskShiftFamily.hardWord N :=
    DiskShiftFamily.mem_hardWord.mpr (Option.some_ne_none i)
  obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hi0
  have hklen : k < ((DiskShiftFamily.hardWord N).map
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹)).length := by simpa using hk
  have hsoft : ChiralSoftRegular.atZero ((DiskShiftFamily.hardWord N).map
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹))[k] = 0 := by
    rw [List.getElem_map, hwk, SourceShiftSoft.atZero_shiftSeries, inv_mul_cancel₀ (ha0 _),
      sub_self, zero_smul]
  obtain ⟨A, hA⟩ := SourceSoftSeries.treeSum_soft_order_one G
    (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) _ k hklen hsoft
    (SourceShiftSoft.null_atZero_shiftSeries G p a _ _ fun o _ => hnull o) (hrp (some i) hi0)
  exact ⟨A, by rw [SourceShiftNumerator.Az, SourceShiftSoft.εr_Az]; exact hA⟩

/-- Local copy of 262 `tree_singlet_zero` reading only `a`, `ha0`, `hrφ`. -/
theorem treeSingletZero {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (ha0 : ∀ o, a o ≠ 0)
    (hrφ : ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹))) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹
          (SourceShiftNumerator.Az p a G none (DiskShiftFamily.hardWord N)) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 4 * A) := by
  obtain ⟨A, hA⟩ := ChiralSoftRegular.singlet_soft_order_four G
    (fun j => PowerSeries.C (-(a none * p none j)))
    ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) hrφ
  rw [← SourceShiftSoft.lift_shiftSeries_singlet p a none (ha0 none)] at hA
  exact ⟨A, by rw [SourceShiftNumerator.Az, SourceShiftSoft.εr_Az]; exact hA⟩

/-- **BK1 (slim soft count).**  262 `shift_softcount_vanishing` with the 031 `ShiftWitness` replaced by exactly the
data its proof reads: the coefficients `a`, `ha0`, `hainj`, the conserved-shift identity `hshift`, and the two
tree-side regularity families `hrp`, `hrφ`.  The remaining hypotheses (`hregz`, `hpion`, `hsing`) are as in 262. -/
theorem softcount_vanishing_slim {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (a : Option (Fin N) → K) (ha0 : ∀ o, a o ≠ 0) (hainj : Function.Injective a)
    (hshift : ∀ z : K, ∑ o, (1 - z * a o) • p o = 0)
    (hrp : ∀ o ∈ DiskShiftFamily.hardWord N, ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a o)⁻¹)))
    (hrφ : ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹)))
    (pc : EndgameFrame262.MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : EndgameFrame262.ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2))
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A)) :
    MvPolynomial.aeval (EndgameFrame262.physTable (Matrix.toBilin' G) p) pc = 0 := by
  have hdiff := EndgameFrame262.shift_difference_eq G hG p hnull a hshift pc hrep hregz
  have hpoly_pion : ∀ i : Fin N, Polynomial.X - Polynomial.C (a (some i))⁻¹ ∣
      MvPolynomial.aeval (EndgameFrame262.shiftTable G p a) pc := by
    intro i
    obtain ⟨A, hA⟩ := hpion i
    obtain ⟨A', hA'⟩ := treePionZero G p hnull a ha0 hrp i
    have h := congrArg (SourceShiftSoft.εr (a (some i))⁻¹) hdiff
    rw [map_sub, hA, hA', ← map_sub, ← mul_sub] at h
    have hd := EndgameFrame262.dvd_of_epsr_eq _ _ 1 (A - A') (by rw [pow_one]; exact h.symm)
    rwa [pow_one] at hd
  have hpoly_sing : (Polynomial.X - Polynomial.C (a none)⁻¹) ^ 3 ∣
      MvPolynomial.aeval (EndgameFrame262.shiftTable G p a) pc := by
    obtain ⟨A, hA⟩ := hsing
    obtain ⟨A', hA'⟩ := treeSingletZero G p a ha0 hrφ
    have h := congrArg (SourceShiftSoft.εr (a none)⁻¹) hdiff
    rw [map_sub, hA, hA', ← map_sub] at h
    have h' : PowerSeries.X ^ 3 * A - PowerSeries.X ^ 4 * A' =
        PowerSeries.X ^ 3 * (A - PowerSeries.X * A') := by ring
    rw [h'] at h
    exact EndgameFrame262.dvd_of_epsr_eq _ _ 3 _ h.symm
  have hzero : MvPolynomial.aeval (EndgameFrame262.shiftTable G p a) pc = 0 := by
    refine SoftUniqueness.eq_zero_of_pion_singlet hN (a := fun i : Fin N => (a (some i))⁻¹)
      ?_ ?_ hpoly_pion hpoly_sing ?_
    · intro i j hij
      exact Option.some_injective _ (hainj (inv_inj.mp hij))
    · intro k hk
      exact Option.some_ne_none k (hainj (inv_inj.mp hk))
    · exact (EndgameFrame262.natDegree_aeval_le _ 2
        (EndgameFrame262.natDegree_shiftTable_le G p a) pc).trans (by omega)
  rw [← EndgameFrame262.aeval_shiftTable_eval_zero G p a pc, hzero, Polynomial.eval_zero]

/-- Consistency: the 262 statement `shift_softcount_vanishing` (with a whole `ShiftWitness`) is the special case of the
slim theorem using the witness fields `a`, `ha0`, `hainj`, `hshift`, `hrp`, `hrφ`. -/
theorem softcount_vanishing_of_witness {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (s : DiskFirstDifference.ShiftWitness G p) (pc : EndgameFrame262.MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : EndgameFrame262.ContactRep.{0, 0} N pc)
    (hregz : DiskSource.RegularChannels (CayleyDegree.metric G)
      (DiskShiftFamily.kOf (ChiralShift.shifted p s.a)) (ChiralShift.shifted p s.a none) (N + 2))
    (hpion : ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X * A))
    (hsing : ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a none)⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 3 * A)) :
    MvPolynomial.aeval (EndgameFrame262.physTable (Matrix.toBilin' G) p) pc = 0 :=
  softcount_vanishing_slim G hG hN p hnull s.a s.ha0 s.hainj s.hshift s.hrp s.hrφ pc hdeg hrep hregz
    hpion hsing

end

/-! ## BK1: the shifted regularity from the undeformed regularity -/

section

variable {K : Type*} [Field K] {ι : Type*}

/-- The affine momentum `u + X v` as an additive map on pairs. -/
def momHom : (ι → K) × (ι → K) →+ (ι → RatFunc K) where
  toFun x := AffineChannel.momentum x.1 x.2
  map_zero' := by
    funext j
    simp [AffineChannel.momentum, AffineChannel.constant]
  map_add' x y := by
    funext j
    simp only [AffineChannel.momentum, AffineChannel.constant, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add]
    ring

theorem momHom_apply (x : (ι → K) × (ι → K)) : momHom x = AffineChannel.momentum x.1 x.2 := rfl

theorem momHom_smul (c : K) (x : (ι → K) × (ι → K)) :
    momHom (c • x) = (RatFunc.C c) • momHom x := by
  funext j
  simp only [momHom_apply, AffineChannel.momentum, AffineChannel.constant, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

variable [Fintype ι] [DecidableEq ι]

/-- The channel norm of an affine momentum vanishes only if the undeformed norm does. -/
theorem metric_momHom_ne_zero (G : Matrix ι ι K) (x : (ι → K) × (ι → K))
    (h : Matrix.toBilin' G x.1 x.1 ≠ 0) :
    CayleyDegree.metric G (momHom x) (momHom x) ≠ 0 := by
  rw [momHom_apply, AffineChannel.norm_affine]
  intro h0
  have he : RatFunc.C (Matrix.toBilin' G x.2 x.2) * RatFunc.X ^ 2 +
      RatFunc.C (Matrix.toBilin' G x.1 x.2 + Matrix.toBilin' G x.2 x.1) * RatFunc.X +
      RatFunc.C (Matrix.toBilin' G x.1 x.1) =
      algebraMap (Polynomial K) (RatFunc K)
        (Polynomial.C (Matrix.toBilin' G x.2 x.2) * Polynomial.X ^ 2 +
          Polynomial.C (Matrix.toBilin' G x.1 x.2 + Matrix.toBilin' G x.2 x.1) * Polynomial.X +
          Polynomial.C (Matrix.toBilin' G x.1 x.1)) := by simp
  rw [he, ← map_zero (algebraMap (Polynomial K) (RatFunc K))] at h0
  have h1 := congrArg (fun q : Polynomial K => q.coeff 0)
    (IsFractionRing.injective (Polynomial K) (RatFunc K) h0)
  simp at h1
  exact h h1

/-- Transfer of `RegularWord` from the undeformed word to the affine word. -/
theorem regularWord_momHom [CharZero K] (G : Matrix ι ι K) (w : List ((ι → K) × (ι → K)))
    (h : DiskSource.RegularWord (Matrix.toBilin' G) (w.map Prod.fst)) :
    DiskSource.RegularWord (CayleyDegree.metric G) (w.map momHom) := by
  intro i l h3 hl hodd hil
  rw [List.length_map] at hl hil
  have h0 := h i l h3 (by rw [List.length_map]; exact hl) hodd (by rw [List.length_map]; exact hil)
  have hsub : ∀ {β : Type _} (f : (ι → K) × (ι → K) → β),
      DiskSource.subBlock (w.map f) i l = (DiskSource.subBlock w i l).map f := by
    intro β f
    simp [DiskSource.subBlock, List.map_take, List.map_drop]
  rw [hsub] at h0 ⊢
  have ht : CayleyTrees.total ((DiskSource.subBlock w i l).map momHom) =
      momHom (CayleyTrees.total (DiskSource.subBlock w i l)) := by
    simp only [CayleyTrees.total]
    exact (map_list_sum (momHom (K := K) (ι := ι)) _).symm
  have ht0 : CayleyTrees.total ((DiskSource.subBlock w i l).map Prod.fst) =
      (CayleyTrees.total (DiskSource.subBlock w i l)).1 := by
    simp only [CayleyTrees.total]
    exact (map_list_sum (AddMonoidHom.fst (ι → K) (ι → K)) _).symm
  rw [ht]
  rw [ht0] at h0
  exact metric_momHom_ne_zero G _ h0

omit [Fintype ι] [DecidableEq ι] in
/-- The pair `(u, v)` of a shifted momentum `u + X v` (`v = -a u`). -/
def shiftPair {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (o : Option (Fin N)) :
    (ι → K) × (ι → K) :=
  (p o, -(a o • p o))

omit [Fintype ι] [DecidableEq ι] in
/-- The one-based pair assignment. -/
def kPair {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (j : ℕ) : (ι → K) × (ι → K) :=
  (DiskShiftFamily.kOf p j, DiskShiftFamily.kOf (fun o => -(a o • p o)) j)

omit [Fintype ι] [DecidableEq ι] in
theorem kOf_shifted_eq {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (j : ℕ) :
    DiskShiftFamily.kOf (ChiralShift.shifted p a) j = momHom (kPair p a j) := by
  simp only [DiskShiftFamily.kOf, kPair]
  split_ifs with h
  · rfl
  · show (0 : ι → RatFunc K) = momHom 0
    exact (map_zero _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem shifted_eq_momHom {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (o : Option (Fin N)) : ChiralShift.shifted p a o = momHom (shiftPair p a o) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem half_ratFunc [CharZero K] : (1 / 2 : RatFunc K) = RatFunc.C (1 / 2 : K) := by
  rw [map_div₀, map_one, map_ofNat]

/-- **BK1 (shifted regularity).**  The regularity of the shifted configuration over `RatFunc K` (262's `hregz`)
follows from the regularity of the undeformed configuration: every channel norm of the shift is a polynomial in the
shift parameter whose constant term is the undeformed channel norm. -/
theorem regularChannels_shifted [CharZero K] (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K)
    (hreg0 : DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2)) :
    DiskSource.RegularChannels (CayleyDegree.metric G) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
      (ChiralShift.shifted p a none) (N + 2) := by
  obtain ⟨h1, h2⟩ := hreg0
  have hk : DiskShiftFamily.kOf (ChiralShift.shifted p a) = fun j => momHom (kPair p a j) :=
    funext (kOf_shifted_eq p a)
  refine ⟨fun r hr => ?_, fun j hj => ?_⟩
  · have hw : (DiskSource.diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
        (ChiralShift.shifted p a none) r).dropLast =
        ((DiskSource.diskWord K (kPair p a) (shiftPair p a none) r).dropLast).map momHom := by
      rw [hk, shifted_eq_momHom, List.map_dropLast]
      congr 1
      simp only [DiskSource.diskWord, List.map_append, List.map_cons, List.map_nil, List.map_map,
        momHom_smul, half_ratFunc]
      rfl
    have hw0 : ((DiskSource.diskWord K (kPair p a) (shiftPair p a none) r).dropLast).map Prod.fst =
        (DiskSource.diskWord K (DiskShiftFamily.kOf p) (p none) r).dropLast := by
      rw [List.map_dropLast]
      congr 1
      simp only [DiskSource.diskWord, List.map_append, List.map_cons, List.map_nil, List.map_map]
      rfl
    rw [hw]
    exact regularWord_momHom G _ (by rw [hw0]; exact h1 r hr)
  · have hw : (DiskSource.hardWord (DiskShiftFamily.kOf (ChiralShift.shifted p a)) (N + 2)).rotate j =
        ((DiskSource.hardWord (kPair p a) (N + 2)).rotate j).map momHom := by
      rw [hk, List.map_rotate]
      simp only [DiskSource.hardWord, List.map_map]
      rfl
    have hw0 : ((DiskSource.hardWord (kPair p a) (N + 2)).rotate j).map Prod.fst =
        (DiskSource.hardWord (DiskShiftFamily.kOf p) (N + 2)).rotate j := by
      rw [List.map_rotate]
      simp only [DiskSource.hardWord, List.map_map]
      rfl
    rw [hw]
    exact regularWord_momHom G _ (by rw [hw0]; exact h2 j hj)

end

/-! ## BK1: the composed form with 227, 253 and 235 -/

section

/-- **BK1 (composed).**  The slim soft count with the disk soft zeros supplied by the frozen soft theorems: 227
`hpion_label_one_of_pairing` at the label `⟨0, _⟩`, 253 `hpion_label_of_generic` at the other labels, 235
`hsing_of_shift` at the singlet (its odd part from `hrφ` via `singletHardGeneric_of_cyclicRegular`, its pairing part
from `hB`), and the shifted regularity from the undeformed one (`regularChannels_shifted`).  Every hypothesis other
than `hrep`/`hdeg` is kinematic: symmetry, nullness, the shift identity, coefficient non-vanishing/injectivity and
channel norms of the undeformed configuration and of its soft-point endpoints. -/
theorem softcount_vanishing_kinematic {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (he : Even N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (a : Option (Fin N) → K) (ha0 : ∀ o, a o ≠ 0) (hainj : Function.Injective a)
    (hshift : ∀ z : K, ∑ o, (1 - z * a o) • p o = 0)
    (hrp : ∀ o ∈ DiskShiftFamily.hardWord N, ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a o)⁻¹)))
    (hrφ : ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a none)⁻¹)))
    (pc : EndgameFrame262.MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : EndgameFrame262.ContactRep.{0, 0} N pc)
    (hreg0 : DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2))
    (hB : ∀ i : Fin N, Matrix.toBilin' G (p (some i)) (p none) ≠ 0)
    (hother : ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hdom : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → NonRootPionZero253.SoftLabelChannels G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) (N + 2) (i.val + 1))
    (hmix : SingletCubicZero235.SingletMixedGeneric G p a) :
    MvPolynomial.aeval (EndgameFrame262.physTable (Matrix.toBilin' G) p) pc = 0 := by
  refine softcount_vanishing_slim G hG hN p hnull a ha0 hainj hshift hrp hrφ pc hdeg hrep
    (regularChannels_shifted G p a hreg0) ?_ ?_
  · intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      exact ShiftPionLabelOne227.hpion_label_one_of_pairing G p a (by omega) he hG hnull hshift
        (ha0 _) (hB _) hother
    · exact NonRootPionZero253.hpion_label_of_generic G p a (by omega) he hG hnull hshift i hi
        (ha0 _) (hB i) (hdom i hi)
  · exact SingletCubicZero235.hsing_of_shift G p a (by omega) he hG hnull hshift (ha0 none) hainj
      (SingletCubicZero235.singletHardGeneric_of_cyclicRegular G p a he hrφ) hmix
      (fun x => by rw [hG]; exact hB x)

end

/-! ## BK2: the factor families (over any commutative ring) -/

section

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The one-based 029 label of a 031 label: `none ↦ 0` (never a hard label), `some i ↦ i + 1`. -/
def optLabel : Option (Fin N) → ℕ
  | none => 0
  | some i => i.val + 1

omit [Fintype ι] [DecidableEq ι] in
/-- The soft momenta at the soft point of `o0`, cleared of the denominator `a o0`:
`a_{o0} (1 - a_o / a_{o0}) p_o = (a_{o0} - a_o) p_o`. -/
def softMom (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R) (o0 o : Option (Fin N)) : ι → R :=
  (a o0 - a o) • p o

/-- The quadratic form of `G`. -/
def quad (G : Matrix ι ι R) (v : ι → R) : R := Matrix.toBilin' G v v

/-- **Pair factor** `B(p_i, p_∅)` (227 `hne`, 253 `hB`, 235 `SingletPairGeneric`). -/
def pairF (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (i : Fin N) : R :=
  Matrix.toBilin' G (p (some i)) (p none)

/-- **Base hard channel factor** `B(∑_{j ∈ T} k_j)²` (undeformed regularity). -/
def baseHardF (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (T : Finset ℕ) : R :=
  quad G (∑ j ∈ T, DiskShiftFamily.kOf p j)

/-- **Base mixed channel factor** `B(2 ∑_{j ∈ J} k_j + P)² = 4 B(∑_J k_j + P/2)²` (undeformed regularity). -/
def baseMixedF (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (J : Finset ℕ) : R :=
  quad G ((2 : R) • ∑ j ∈ J, DiskShiftFamily.kOf p j + p none)

/-- **Soft-point hard channel factor** at the soft point of `o0`, cleared:
`a_{o0}² B(∑_{j ∈ T} (1 - a_j/a_{o0}) k_j)²`. -/
def softHardF (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R)
    (o0 : Option (Fin N)) (T : Finset ℕ) : R :=
  quad G (∑ j ∈ T, DiskShiftFamily.kOf (softMom p a o0) j)

/-- **Soft-point mixed channel factor** at the pion point of `i`, cleared:
`4 a_i² B(∑_{j ∈ J} (1 - a_j/a_i) k_j + (1 - a_∅/a_i) P/2)²`. -/
def softMixedF (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R) (i : Fin N)
    (J : Finset ℕ) : R :=
  quad G ((2 : R) • ∑ j ∈ J, DiskShiftFamily.kOf (softMom p a (some i)) j + softMom p a (some i) none)

/-- Index set of the soft hard factors at `o0`: hard labels, the soft label excluded, `2 ≤ |T| ≤ N - 2` (the
forced zeros `|T| ≥ N - 1` are excluded). -/
def SoftIdx (N : ℕ) (o0 : Option (Fin N)) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc 1 N ∧ optLabel o0 ∉ T ∧ 2 ≤ T.card ∧ T.card ≤ N - 2

/-- Index set of the soft mixed factors at the pion point of `i`: hard labels, `i + 1` excluded,
`1 ≤ |J| ≤ N - 2`. -/
def SoftMixIdx (N : ℕ) (i : Fin N) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.Icc 1 N ∧ i.val + 1 ∉ J ∧ 1 ≤ J.card ∧ J.card ≤ N - 2

end

/-! ## BK2: masses of label lists at the undeformed and soft endpoints -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem kOf_optLabel {M : Type*} [Zero M] (q : Option (Fin N) → ι → M) (i : Fin N) :
    DiskShiftFamily.kOf q (optLabel (some i)) = q (some i) := by
  simp [optLabel, DiskShiftFamily.kOf, show i.val + 1 ≤ N from i.isLt]

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint legs of `(kOf q, P)` summed over a duplicate-free label list in `{1, …, N+1}`. -/
theorem endpoint_sum (q : Option (Fin N) → ι → K) (P : ι → K) (L : List ℕ) (hL : L.Nodup)
    (hb : ∀ j ∈ L, 1 ≤ j ∧ j ≤ N + 1) :
    (L.map (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P (N + 2))).sum =
      ∑ j ∈ L.toFinset.erase (N + 1), DiskShiftFamily.kOf q j +
        (if N + 1 ∈ L then (1 / 2 : K) • P else 0) := by
  rw [← List.sum_toFinset _ hL]
  have hin : ∀ j ∈ L.toFinset.erase (N + 1),
      DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P (N + 2) j = DiskShiftFamily.kOf q j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_erase.mp hj
    have := hb j (List.mem_toFinset.mp hj2)
    simp only [DiskSource.endpointLegN]
    rw [if_pos ⟨this.1, by omega⟩]
  by_cases hN1 : N + 1 ∈ L
  · rw [if_pos hN1, ← Finset.sum_erase_add _ _ (List.mem_toFinset.mpr hN1), Finset.sum_congr rfl hin]
    congr 1
    simp only [DiskSource.endpointLegN]
    rw [if_neg (by omega), if_pos (Or.inl (by omega))]
  · rw [if_neg hN1, add_zero, Finset.erase_eq_of_notMem (by simpa using hN1)]
    refine Finset.sum_congr rfl fun j hj => hin j ?_
    rw [Finset.erase_eq_of_notMem (by simpa using hN1)]
    exact hj

theorem quad_smul (G : Matrix ι ι K) (c : K) (v : ι → K) : quad G (c • v) = c ^ 2 * quad G v := by
  simp only [quad, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem quad_half [CharZero K] (G : Matrix ι ι K) (x P : ι → K) :
    quad G (x + (1 / 2 : K) • P) = (1 / 4 : K) * quad G ((2 : K) • x + P) := by
  have h : (2 : K) • x + P = (2 : K) • (x + (1 / 2 : K) • P) := by
    rw [smul_add, smul_smul]
    norm_num
  rw [h, quad_smul]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- At the soft point `b = (a o0)⁻¹` the endpoint momenta are `(a o0)⁻¹` times the cleared soft momenta. -/
theorem kOf_soft (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (o0 : Option (Fin N))
    (ha : a o0 ≠ 0) :
    DiskShiftFamily.kOf (fun o => (1 - (a o0)⁻¹ * a o) • p o) =
      fun j => (a o0)⁻¹ • DiskShiftFamily.kOf (softMom p a o0) j := by
  funext j
  simp only [DiskShiftFamily.kOf, softMom]
  split_ifs
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [smul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem soft_none (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (o0 : Option (Fin N))
    (ha : a o0 ≠ 0) :
    (1 - (a o0)⁻¹ * a none) • p none = (a o0)⁻¹ • softMom p a o0 none := by
  simp only [softMom, smul_smul]
  congr 1
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- The soft label carries momentum zero at its own soft point. -/
theorem kOf_softMom_self {M : Type*} [CommRing M] (p : Option (Fin N) → ι → M)
    (a : Option (Fin N) → M) (i : Fin N) :
    DiskShiftFamily.kOf (softMom p a (some i)) (i.val + 1) = 0 := by
  have := kOf_optLabel (softMom p a (some i)) i
  simp only [optLabel] at this
  rw [this, softMom, sub_self, zero_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_softMom_erase {M : Type*} [CommRing M] (p : Option (Fin N) → ι → M)
    (a : Option (Fin N) → M) (o0 : Option (Fin N)) (T : Finset ℕ) :
    ∑ j ∈ T.erase (optLabel o0), DiskShiftFamily.kOf (softMom p a o0) j =
      ∑ j ∈ T, DiskShiftFamily.kOf (softMom p a o0) j := by
  by_cases h : optLabel o0 ∈ T
  · rw [← Finset.sum_erase_add _ _ h]
    cases o0 with
    | none =>
      have h0 : DiskShiftFamily.kOf (softMom p a none) (optLabel (none : Option (Fin N))) = 0 := by
        simp [optLabel, DiskShiftFamily.kOf]
      rw [h0, add_zero]
    | some i => rw [show optLabel (some i) = i.val + 1 from rfl, kOf_softMom_self, add_zero]
  · rw [Finset.erase_eq_of_notMem h]

end

/-! ## BK2: mass of a label list -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A word of `some`-labels is the image of its one-based label list under `kOf`. -/
theorem map_eq_map_kOf {M : Type*} [Zero M] (g : Option (Fin N) → ι → M) (L : List (Option (Fin N)))
    (hL : none ∉ L) : L.map g = (L.map optLabel).map (DiskShiftFamily.kOf g) := by
  rw [List.map_map]
  refine List.map_congr_left fun o ho => ?_
  cases o with
  | none => exact absurd ho hL
  | some i => exact (kOf_optLabel g i).symm

omit [Fintype ι] [DecidableEq ι] in
theorem nodup_map_optLabel (L : List (Option (Fin N))) (hL : L.Nodup) (hn : none ∉ L) :
    (L.map optLabel).Nodup := by
  refine hL.map_on fun x hx y hy hxy => ?_
  cases x with
  | none => exact absurd hx hn
  | some i =>
    cases y with
    | none => exact absurd hy hn
    | some j =>
      simp only [optLabel, Nat.add_right_cancel_iff] at hxy
      rw [Fin.ext hxy]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_map_optLabel (L : List (Option (Fin N))) (hn : none ∉ L) :
    ∀ j ∈ L.map optLabel, 1 ≤ j ∧ j ≤ N := by
  intro j hj
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hj
  cases o with
  | none => exact absurd ho hn
  | some i => exact ⟨by simp [optLabel], by have := i.isLt; simp only [optLabel]; omega⟩

theorem quad_list_sum (G : Matrix ι ι K) (w : List (ι → K)) :
    CayleyTrees.prop (Matrix.toBilin' G) w = quad G w.sum := rfl

/-- **Soft hard mass of a label list.**  At the soft point of `o0` the channel norm of a duplicate-free hard label
list is `(a o0)⁻²` times the cleared factor `softHardF` of its label set (the soft label itself removed). -/
theorem soft_hard_ne_zero (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (o0 : Option (Fin N)) (ha : a o0 ≠ 0) (L : List ℕ) (hL : L.Nodup)
    (h : softHardF G p a o0 (L.toFinset.erase (optLabel o0)) ≠ 0) :
    quad G (L.map (DiskShiftFamily.kOf fun o => (1 - (a o0)⁻¹ * a o) • p o)).sum ≠ 0 := by
  rw [← List.sum_toFinset _ hL, kOf_soft p a o0 ha, ← Finset.smul_sum, quad_smul]
  refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha)) ?_
  rwa [softHardF, sum_softMom_erase] at h

/-- **Soft mixed mass of a label list** (at a pion point), the list containing the half-parent label `N + 1`. -/
theorem soft_mixed_ne_zero [CharZero K] (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (i : Fin N) (ha : a (some i) ≠ 0) (L : List ℕ) (hL : L.Nodup)
    (hb : ∀ j ∈ L, 1 ≤ j ∧ j ≤ N + 1) (hN1 : N + 1 ∈ L)
    (h : softMixedF G p a i ((L.toFinset.erase (N + 1)).erase (i.val + 1)) ≠ 0) :
    quad G (L.map (DiskSource.endpointLegN K (DiskShiftFamily.kOf fun o => (1 - (a (some i))⁻¹ * a o) • p o)
      ((1 - (a (some i))⁻¹ * a none) • p none) (N + 2))).sum ≠ 0 := by
  rw [endpoint_sum _ _ L hL hb, if_pos hN1, kOf_soft p a (some i) ha, soft_none p a (some i) ha,
    ← Finset.smul_sum, smul_comm (1 / 2 : K) (a (some i))⁻¹, ← smul_add, quad_smul, quad_half]
  refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha)) (mul_ne_zero (by norm_num) ?_)
  have he := sum_softMom_erase p a (some i) (L.toFinset.erase (N + 1))
  simp only [optLabel] at he
  rwa [softMixedF, he] at h

/-- Nullness of the endpoint legs of a null configuration. -/
theorem endpoint_null (G : Matrix ι ι K) (q : Option (Fin N) → ι → K) (P : ι → K)
    (hq : ∀ o, Matrix.toBilin' G (q o) (q o) = 0) (hP : Matrix.toBilin' G P P = 0) (n j : ℕ) :
    Matrix.toBilin' G (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P n j)
      (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P n j) = 0 := by
  simp only [DiskSource.endpointLegN, DiskShiftFamily.kOf]
  split_ifs <;> simp [hq, hP]

omit [Fintype ι] [DecidableEq ι] in
/-- The column words: `r ∈ columns (N + 2)` is a permutation of `2, …, N`. -/
theorem column_mem {r : List ℕ} (hr : r ∈ DiskKernelRows.columns (N + 2)) (hN : 1 ≤ N) :
    ∀ j, j ∈ r ↔ 2 ≤ j ∧ j ≤ N := by
  intro j
  rw [(ShiftRootClassification230.column_perm hr).mem_iff,
    ShiftRootClassification230.mem_hardLabels_two hN]

end

/-! ## BK2: the undeformed regularity from the base factors -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem pivs_of_regular {V : Type*} {w : List V} {i l : ℕ} (h3 : 3 ≤ l) (hl : l + 2 ≤ w.length)
    (hodd : l % 2 = 1) (hil : i + l ≤ w.length) : (i, l) ∈ CayleyDenominator.pivs w.length :=
  CayleyDenominator.mem_pivs.mpr ⟨hil, hodd, h3, hl⟩

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem diskWord_dropLast (k : ℕ → ι → K) (P : ι → K) (r : List ℕ) :
    (DiskSource.diskWord K k P r).dropLast = k 1 :: (r.map k ++ [(1 / 2 : K) • P]) := by
  have h : DiskSource.diskWord K k P r = (k 1 :: (r.map k ++ [(1 / 2 : K) • P])) ++ [(1 / 2 : K) • P] := by
    simp [DiskSource.diskWord]
  rw [h, List.dropLast_concat]

/-- **BK2 (undeformed regularity).**  The base hard and mixed factors give 029 `RegularChannels` of the
undeformed configuration (hence, by `regularChannels_shifted`, 262's `hregz`). -/
theorem regularChannels_of_factors (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (hN : 2 ≤ N)
    (hbh : ∀ T, ShiftRootClassification230.HardOddClass N T → baseHardF G p T ≠ 0)
    (hbm : ∀ J, ShiftRootClassification230.MixedEvenClass N J → baseMixedF G p J ≠ 0) :
    DiskSource.RegularChannels (Matrix.toBilin' G) (DiskShiftFamily.kOf p) (p none) (N + 2) := by
  refine ⟨fun r hr => ?_, fun j hj => ?_⟩
  · intro i l h3 hl hodd hil
    have hq := pivs_of_regular h3 hl hodd hil
    rw [diskWord_dropLast] at hq ⊢
    rcases ShiftRootClassification230.seg_classification_word (by omega) (DiskShiftFamily.kOf p)
        ((1 / 2 : K) • p none) hr hq with
      ⟨S, hS, hSo, hS3, hSl, hseg⟩ | ⟨S, hS, hSe, hS2, hSl, hseg⟩
    · have hnd := ShiftRootClassification230.infix_column_nodup hr hS
      have hsub := ShiftRootClassification230.infix_column_subset hN hr hS
      change quad G (CayleyTrees.total (CayleyDenominator.seg _ (i, l))) ≠ 0
      rw [hseg, CayleyTrees.total, ← List.sum_toFinset _ hnd]
      refine hbh _ ⟨hsub, ?_, ?_, ?_⟩ <;> rw [List.toFinset_card_of_nodup hnd] <;> assumption
    · have hnd := ShiftRootClassification230.infix_column_nodup hr hS.isInfix
      have hsub := ShiftRootClassification230.infix_column_subset hN hr hS.isInfix
      change quad G (CayleyTrees.total (CayleyDenominator.seg _ (i, l))) ≠ 0
      rw [hseg, CayleyTrees.total, List.sum_append, List.sum_singleton, ← List.sum_toFinset _ hnd,
        quad_half]
      refine mul_ne_zero (by norm_num) (hbm _ ⟨hsub, ?_, ?_, ?_⟩) <;>
        rw [List.toFinset_card_of_nodup hnd] <;> assumption
  · intro i l h3 hl hodd hil
    have hw : DiskSource.hardWord (DiskShiftFamily.kOf p) (N + 2) =
        ((List.range N).map (· + 1)).map (DiskShiftFamily.kOf p) := by
      simp [DiskSource.hardWord, List.map_map, Function.comp_def]
    rw [hw, ← List.map_rotate] at hl hil ⊢
    rw [List.length_map] at hl hil
    have hnd0 : (((List.range N).map (· + 1)).rotate j).Nodup :=
      List.nodup_rotate.mpr ((List.nodup_range).map fun a b h => by omega)
    have hlen0 : (((List.range N).map (· + 1)).rotate j).length = N := by simp
    set S := DiskSource.subBlock (((List.range N).map (· + 1)).rotate j) i l with hSdef
    have hSsub : S.Sublist (((List.range N).map (· + 1)).rotate j) :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hnd : S.Nodup := hnd0.sublist hSsub
    have hSlen : S.length = l := by
      rw [hSdef, DiskSource.subBlock, List.length_take, List.length_drop]
      omega
    have hb : S.toFinset ⊆ Finset.Icc 1 (N + 2 - 2) := by
      intro x hx
      have hx' := (List.mem_rotate.mp (hSsub.subset (List.mem_toFinset.mp hx)))
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      simp only [Finset.mem_Icc]
      have := List.mem_range.mp hy
      omega
    have hblk : DiskSource.subBlock ((((List.range N).map (· + 1)).rotate j).map (DiskShiftFamily.kOf p)) i l =
        S.map (DiskShiftFamily.kOf p) := by
      simp [hSdef, DiskSource.subBlock, List.map_take, List.map_drop]
    change quad G (CayleyTrees.total _) ≠ 0
    rw [hblk, CayleyTrees.total, ← List.sum_toFinset _ hnd]
    refine hbh _ ⟨hb, ?_, ?_, ?_⟩ <;> rw [List.toFinset_card_of_nodup hnd, hSlen]
    · exact Nat.odd_iff.mpr hodd
    · exact h3
    · omega

end

/-! ## BK2: the soft-point predicates from the soft factors -/

section

/-- A block of an odd partition of `x :: (m ++ [y])` as long as `m` and avoiding `x` and `y` forces the removed
overlap shape `[1, |m|, 1]` (so it never occurs in `otherPartitions`). -/
theorem overlap_of_long_block {α : Type*} (x y : α) (m : List α) (bs : List (List α))
    (hbs : bs ∈ CayleyTrees.oddSplits (x :: (m ++ [y]))) (b : List α) (hb : b ∈ bs)
    (hlen : b.length = m.length) (hx : x ∉ b) (hy : y ∉ b) :
    CayleyRemainderShape.overlapShape m.length bs := by
  obtain ⟨hf, hne, -, -, -⟩ := CayleyTrees.mem_oddSplits_iff.mp hbs
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  have hneb : ∀ c ∈ pre ++ b :: post, c ≠ [] := hne
  rw [List.flatten_append, List.flatten_cons] at hf
  have hL := congrArg List.length hf
  simp only [List.length_append, List.length_cons, List.length_nil] at hL
  have hpre : pre.flatten ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hf
    obtain ⟨c, b', hcb⟩ := List.exists_cons_of_ne_nil (hneb b (by simp))
    rw [hcb, List.cons_append, List.cons.injEq] at hf
    apply hx
    rw [hcb, ← hf.1]
    simp
  have hpost : post.flatten ≠ [] := by
    intro h0
    rw [h0, List.append_nil] at hf
    rcases List.eq_nil_or_concat b with hb0 | ⟨b'', d, hbd⟩
    · exact hneb b (by simp) hb0
    · try simp only [List.concat_eq_append] at hbd
      rw [hbd, ← List.append_assoc, show x :: (m ++ [y]) = (x :: m) ++ [y] from rfl] at hf
      have hdy := List.append_inj_right' hf rfl
      simp only [List.cons.injEq, and_true] at hdy
      exact hy (by rw [hbd, ← hdy]; simp)
  have hp1 := List.length_pos_of_ne_nil hpre
  have hp2 := List.length_pos_of_ne_nil hpost
  have hsingle : ∀ q : List (List α), (∀ c ∈ q, c ≠ []) → q.flatten.length = 1 →
      q.map List.length = [1] := by
    intro q hq hl
    match q with
    | [] => simp at hl
    | u :: q' =>
      simp only [List.flatten_cons, List.length_append] at hl
      have hu := List.length_pos_of_ne_nil (hq u (by simp))
      have hq' : q' = [] := by
        cases q' with
        | nil => rfl
        | cons v q'' =>
          exfalso
          simp only [List.flatten_cons, List.length_append] at hl
          have := List.length_pos_of_ne_nil (hq v (by simp))
          omega
      subst hq'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      simp only [List.flatten_nil, List.length_nil] at hl
      omega
  unfold CayleyRemainderShape.overlapShape
  rw [List.map_append, List.map_cons, hsingle pre (fun c hc => hneb c (by simp [hc])) (by omega),
    hsingle post (fun c hc => hneb c (by simp [hc])) (by omega), hlen]
  rfl

/-- In a column `1 :: r`, a contiguous block one letter shorter than the column avoiding a label `l ≥ 2` of the
column misses exactly `l`, which is then the last letter of `r`. -/
theorem infix_long_last {r S : List ℕ} {l : ℕ} (hS : S <:+: 1 :: r) (hlen : S.length + 1 = (1 :: r).length)
    (hl : l ∈ r) (hlS : l ∉ S) : r.getLast? = some l := by
  obtain ⟨s, t, hst⟩ := hS
  have hL := congrArg List.length hst
  simp only [List.length_append, List.length_cons] at hL hlen
  rcases s with _ | ⟨u, s'⟩
  · rcases t with _ | ⟨d, t'⟩
    · simp only [List.length_nil] at hL
      omega
    · have ht' : t' = [] := List.eq_nil_of_length_eq_zero (by simp at hL; omega)
      subst ht'
      simp only [List.nil_append] at hst
      have hlm : l ∈ S ++ [d] := by rw [hst]; exact List.mem_cons_of_mem _ hl
      have hld : l = d := by
        rcases List.mem_append.mp hlm with h | h
        · exact absurd h hlS
        · simpa using h
      subst hld
      rcases S with _ | ⟨e, S'⟩
      · simp only [List.nil_append, List.cons.injEq] at hst
        rw [← hst.2] at hl
        simp at hl
      · simp only [List.cons_append, List.cons.injEq] at hst
        rw [← hst.2]
        simp
  · have hs' : s' = [] ∧ t = [] := by
      constructor <;> apply List.eq_nil_of_length_eq_zero <;> simp at hL <;> omega
    obtain ⟨rfl, rfl⟩ := hs'
    simp only [List.singleton_append, List.append_nil, List.cons.injEq] at hst
    rw [← hst.2] at hl
    exact absurd hl hlS

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] in
/-- **BK2 (tree-side cyclic regularity at a soft point).**  The soft hard factors at `o0` give the 031 witness field
`hrp` (`o0 = some i`) / `hrφ` (`o0 = none`). -/
theorem cyclicRegular_of_factors (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (o0 : Option (Fin N)) (ha : a o0 ≠ 0)
    (hsh : ∀ T, SoftIdx N o0 T → softHardF G p a o0 T ≠ 0) :
    ChiralSoftRegular.CyclicRegularChannels G
      ((DiskShiftFamily.hardWord N).map (SourceShiftSoft.shiftSeries p a (a o0)⁻¹)) := by
  intro j _ c hc h3 hlen _
  rw [← List.map_rotate] at hc
  obtain ⟨L, hL, rfl⟩ := List.sublist_map_iff.mp hc
  have hnd : L.Nodup := (List.nodup_rotate.mpr DiskShiftFamily.hardWord_nodup).sublist hL
  have hn : none ∉ L := fun h =>
    DiskShiftFamily.none_not_mem_hardWord (List.mem_rotate.mp (hL.subset h))
  simp only [List.length_map, DiskShiftFamily.length_hardWord] at h3 hlen
  have hmap : (L.map (SourceShiftSoft.shiftSeries p a (a o0)⁻¹)).map ChiralSoftRegular.atZero =
      (L.map optLabel).map (DiskShiftFamily.kOf fun o => (1 - (a o0)⁻¹ * a o) • p o) := by
    rw [List.map_map, ← map_eq_map_kOf _ L hn]
    exact List.map_congr_left fun o _ => SourceShiftSoft.atZero_shiftSeries p a _ o
  rw [hmap]
  have hM := nodup_map_optLabel L hnd hn
  have hcard : (L.map optLabel).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hM, List.length_map]
  refine soft_hard_ne_zero G p a o0 ha _ hM (hsh _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
  · intro x hx
    have := mem_map_optLabel L hn x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx))
    exact Finset.mem_Icc.mpr this
  · have := Finset.pred_card_le_card_erase (s := (L.map optLabel).toFinset) (a := optLabel o0)
    omega
  · have := Finset.card_erase_le (s := (L.map optLabel).toFinset) (a := optLabel o0)
    omega

omit [CharZero K] in
/-- **BK2 (235 even genericity).**  The singlet soft hard factors give 235 `SingletMixedGeneric`. -/
theorem singletMixedGeneric_of_factors (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (ha : a none ≠ 0)
    (hsh : ∀ T, SoftIdx N none T → softHardF G p a none T ≠ 0) :
    SingletCubicZero235.SingletMixedGeneric G p a := by
  intro J hJ
  obtain ⟨hsub, -, h2, hle⟩ := hJ
  unfold ShiftRootClassification230.mixedMass
  have h0 : ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a (a none)⁻¹ none) = 0 := by
    rw [SourceShiftSoft.atZero_shiftSeries, inv_mul_cancel₀ ha, sub_self, zero_smul]
  have hk : ∀ x, ChiralSoftRegular.atZero
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a none)⁻¹) x) =
      (a none)⁻¹ • DiskShiftFamily.kOf (softMom p a none) x := by
    intro x
    have h1 := congrFun (DiskShiftFamily.kOf_comp ChiralSoftRegular.atZero DiskShiftFamily.atZero_zero
      (SourceShiftSoft.shiftSeries p a (a none)⁻¹)) x
    try simp only at h1
    rw [h1, show (fun o => ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a (a none)⁻¹ o)) =
      fun o => (1 - (a none)⁻¹ * a o) • p o from
        funext fun o => SourceShiftSoft.atZero_shiftSeries p a _ o, kOf_soft p a none ha]
  simp only [h0, smul_zero, add_zero, hk, ← Finset.smul_sum]
  change quad G _ ≠ 0
  rw [quad_smul]
  refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha)) (hsh J ⟨?_, ?_, h2, ?_⟩)
  · simpa using hsub
  · intro h
    have := Finset.mem_Icc.mp (hsub h)
    simp [optLabel] at this
  · omega

/-- **BK2 (227 `hother`).**  The soft factors at the pion point of `⟨0, _⟩` give 227's endpoint channel
genericity `hother`. -/
theorem hother_of_factors (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (p : Option (Fin N) → ι → K) (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (a : Option (Fin N) → K) (hN : 2 ≤ N) (ha : a (some ⟨0, by omega⟩) ≠ 0)
    (hsh : ∀ T, SoftIdx N (some ⟨0, by omega⟩) T → softHardF G p a (some ⟨0, by omega⟩) T ≠ 0)
    (hsm : ∀ J, SoftMixIdx N ⟨0, by omega⟩ J → softMixedF G p a ⟨0, by omega⟩ J ≠ 0) :
    ∀ r ∈ DiskKernelRows.columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0 := by
  intro r hr T hT h2 hlt hperm
  have hlegs : (fun i => ChiralSoftRegular.atZero (DiskShiftFamily.legS
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹))
      (SourceShiftSoft.shiftSeries p a (a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i)) =
      DiskSource.endpointLegN K
        (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2) :=
    funext fun i => ShiftPionLabelOne227.atZero_legS_shift p a _ (N + 2) i
  rw [hlegs]
  have hcol := column_mem hr (by omega)
  have hrnd : r.Nodup := (ShiftRootClassification230.column_perm hr).nodup_iff.mpr List.nodup_range'
  have hnd0 : (r ++ [N + 1]).Nodup := by
    refine List.Nodup.append hrnd (List.nodup_singleton _) (fun x hx hy => ?_)
    have := (hcol x).mp hx
    simp only [List.mem_singleton] at hy
    omega
  have hnd : T.Nodup := hnd0.sublist hT
  have hbT : ∀ j ∈ T, 1 ≤ j ∧ j ≤ N + 1 := by
    intro j hj
    rcases List.mem_append.mp (hT.subset hj) with h | h
    · have := (hcol j).mp h
      omega
    · simp only [List.mem_singleton] at h
      omega
  have hnullT : ∀ j ∈ T, Matrix.toBilin' G
      (DiskSource.endpointLegN K (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2) j)
      (DiskSource.endpointLegN K (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2) j) = 0 := by
    intro j _
    refine endpoint_null G _ _ (fun o => ?_) ?_ (N + 2) j <;>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull, mul_zero]
  rw [PhysicalMassDictionary160.mass_pairTable _ _ hG T hnullT, quad_list_sum]
  have hlenr : r.length = N - 1 := ShiftRootClassification230.column_length hr
  by_cases hN1 : N + 1 ∈ T
  · refine soft_mixed_ne_zero G p a ⟨0, by omega⟩ ha T hnd hbT hN1 (hsm _ ⟨?_, ?_, ?_, ?_⟩)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
      obtain ⟨hx3, hx4⟩ := Finset.mem_erase.mp hx2
      have := hbT x (List.mem_toFinset.mp hx4)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · exact Finset.notMem_erase _ _
    · show 1 ≤ ((T.toFinset.erase (N + 1)).erase (0 + 1)).card
      have h2' := Finset.card_erase_of_mem (List.mem_toFinset.mpr hN1)
      rw [List.toFinset_card_of_nodup hnd] at h2'
      have h1n : (0 + 1 : ℕ) ∉ T.toFinset.erase (N + 1) := by
        intro hx
        obtain ⟨-, hx⟩ := Finset.mem_erase.mp hx
        rcases List.mem_append.mp (hT.subset (List.mem_toFinset.mp hx)) with h | h
        · have := (hcol 1).mp h
          omega
        · simp only [List.mem_singleton] at h
          omega
      rw [Finset.erase_eq_of_notMem h1n, h2']
      omega
    · show ((T.toFinset.erase (N + 1)).erase (0 + 1)).card ≤ N - 2
      have h1 := Finset.card_erase_le (s := T.toFinset.erase (N + 1)) (a := 0 + 1)
      have h2' := Finset.card_erase_of_mem (List.mem_toFinset.mpr hN1)
      rw [List.toFinset_card_of_nodup hnd] at h2'
      simp only [List.length_append, List.length_singleton, hlenr] at hlt
      omega
  · have hTr : T.Sublist r := by
      obtain ⟨l1, l2, rfl, h1, h2'⟩ := List.sublist_append_iff.mp hT
      rcases List.sublist_singleton.mp h2' with h | h
      · rw [h, List.append_nil]
        exact h1
      · exact absurd (by rw [h]; simp) hN1
    have hmapk : T.map (DiskSource.endpointLegN K
        (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o)
        ((1 - (a (some ⟨0, by omega⟩))⁻¹ * a none) • p none) (N + 2)) =
        T.map (DiskShiftFamily.kOf fun o => (1 - (a (some ⟨0, by omega⟩))⁻¹ * a o) • p o) := by
      refine List.map_congr_left fun j hj => ?_
      have := (hcol j).mp (hTr.subset hj)
      simp only [DiskSource.endpointLegN]
      rw [if_pos ⟨by omega, by omega⟩]
    rw [hmapk]
    have h1T : (0 + 1 : ℕ) ∉ T.toFinset := by
      intro hx
      have := (hcol 1).mp (hTr.subset (List.mem_toFinset.mp hx))
      omega
    refine soft_hard_ne_zero G p a (some ⟨0, by omega⟩) ha T hnd (hsh _ ⟨?_, ?_, ?_, ?_⟩)
    · intro x hx
      have := (hcol x).mp (hTr.subset (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx)))
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · exact Finset.notMem_erase _ _
    · show 2 ≤ (T.toFinset.erase (0 + 1)).card
      rw [Finset.erase_eq_of_notMem h1T, List.toFinset_card_of_nodup hnd]
      exact h2
    · show (T.toFinset.erase (0 + 1)).card ≤ N - 2
      rw [Finset.erase_eq_of_notMem h1T, List.toFinset_card_of_nodup hnd]
      have hle := hTr.length_le
      rcases Nat.lt_or_ge T.length (N - 1) with h | h
      · omega
      · have heq : T = r := hTr.eq_of_length (by omega)
        rw [heq] at hperm
        exact absurd (List.Perm.refl r) hperm

end

/-! ## BK2: the 253 soft-label channels and the headline -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **BK2 (253 `SoftLabelChannels`).**  At the pion point of a label `i ≠ ⟨0, _⟩`, the soft hard and mixed factors
give 253's endpoint channel conditions (`RegularWord` of the columns not ending in `i + 1`, `RemainingChannels` and
`ProperChannels` of the rerooted words).  The forced zero `Icc 1 N \ {i+1}` never occurs: on the columns because
`r.getLast? ≠ some (i+1)`, in `RemainingChannels` because the overlap partition is removed (`overlap_of_long_block`). -/
theorem softLabelChannels_of_factors (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 2 ≤ N) (i : Fin N) (hi : i.val ≠ 0) (ha : a (some i) ≠ 0)
    (hsh : ∀ T, SoftIdx N (some i) T → softHardF G p a (some i) T ≠ 0)
    (hsm : ∀ J, SoftMixIdx N i J → softMixedF G p a i J ≠ 0) :
    NonRootPionZero253.SoftLabelChannels G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) (N + 2) (i.val + 1) := by
  have hlegs : (fun j => ChiralSoftRegular.atZero (DiskShiftFamily.legS
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) (N + 2) j)) =
      DiskSource.endpointLegN K (DiskShiftFamily.kOf fun o => (1 - (a (some i))⁻¹ * a o) • p o)
        ((1 - (a (some i))⁻¹ * a none) • p none) (N + 2) :=
    funext fun j => ShiftPionLabelOne227.atZero_legS_shift p a _ (N + 2) j
  have hQ : ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) =
      (1 - (a (some i))⁻¹ * a none) • p none := SourceShiftSoft.atZero_shiftSeries p a _ none
  unfold NonRootPionZero253.SoftLabelChannels
  rw [hlegs, hQ]
  set q : Option (Fin N) → ι → K := fun o => (1 - (a (some i))⁻¹ * a o) • p o with hqdef
  set P0 : ι → K := (1 - (a (some i))⁻¹ * a none) • p none with hP0
  have hEk : ∀ j, 1 ≤ j → j ≤ N →
      DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P0 (N + 2) j = DiskShiftFamily.kOf q j := by
    intro j h1 h2
    simp only [DiskSource.endpointLegN]
    rw [if_pos ⟨h1, by omega⟩]
  have hEh : DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P0 (N + 2) (N + 1) = (1 / 2 : K) • P0 := by
    simp only [DiskSource.endpointLegN]
    rw [if_neg (by omega), if_pos (Or.inl (by omega))]
  have hiN := i.isLt
  have hcard_erase := fun (s : Finset ℕ) (x : ℕ) => Finset.pred_card_le_card_erase (s := s) (a := x)
  refine ⟨fun r hr hlast => ?_, fun r0 hr0 => ?_, fun r0 hr0 => ?_⟩
  · -- the columns not ending in `i + 1`
    have hcol := column_mem hr (by omega)
    have hlenr : r.length = N - 1 := ShiftRootClassification230.column_length hr
    intro i' l' h3 hl hodd hil
    have hq := pivs_of_regular h3 hl hodd hil
    rw [diskWord_dropLast] at hq ⊢
    rcases ShiftRootClassification230.seg_classification_word (by omega)
        (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P0 (N + 2)) ((1 / 2 : K) • P0) hr hq with
      ⟨S, hS, hSo, hS3, hSl, hseg⟩ | ⟨S, hS, hSe, hS2, hSl, hseg⟩
    · have hnd := ShiftRootClassification230.infix_column_nodup hr hS
      have hsub := ShiftRootClassification230.infix_column_subset hN hr hS
      have hSb : ∀ j ∈ S, 1 ≤ j ∧ j ≤ N := fun j hj => by
        have := Finset.mem_Icc.mp (hsub (List.mem_toFinset.mpr hj))
        omega
      change quad G (CayleyTrees.total (CayleyDenominator.seg _ (i', l'))) ≠ 0
      rw [hseg, CayleyTrees.total,
        List.map_congr_left fun j hj => hEk j (hSb j hj).1 (hSb j hj).2]
      have hcS := List.toFinset_card_of_nodup hnd
      refine soft_hard_ne_zero G p a (some i) ha S hnd (hsh _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
      · intro x hx
        exact Finset.mem_Icc.mpr (hSb x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx)))
      · have := hcard_erase S.toFinset (optLabel (some i))
        omega
      · show (S.toFinset.erase (i.val + 1)).card ≤ N - 2
        by_cases hlS : i.val + 1 ∈ S.toFinset
        · rw [Finset.card_erase_of_mem hlS]
          omega
        · rw [Finset.erase_eq_of_notMem hlS, hcS]
          rcases Nat.lt_or_ge S.length (N - 1) with h | h
          · omega
          · exfalso
            apply hlast
            refine infix_long_last hS (by simp only [List.length_cons, hlenr]; omega)
              ((hcol _).mpr ⟨by omega, by omega⟩) (fun h' => hlS (List.mem_toFinset.mpr h'))
    · have hnd := ShiftRootClassification230.infix_column_nodup hr hS.isInfix
      have hsub := ShiftRootClassification230.infix_column_subset hN hr hS.isInfix
      have hSb : ∀ j ∈ S, 1 ≤ j ∧ j ≤ N := fun j hj => by
        have := Finset.mem_Icc.mp (hsub (List.mem_toFinset.mpr hj))
        omega
      change quad G (CayleyTrees.total (CayleyDenominator.seg _ (i', l'))) ≠ 0
      have hw : S.map (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P0 (N + 2)) ++
          [(1 / 2 : K) • P0] =
          (S ++ [N + 1]).map (DiskSource.endpointLegN K (DiskShiftFamily.kOf q) P0 (N + 2)) := by
        rw [List.map_append, List.map_singleton, hEh]
      rw [hseg, CayleyTrees.total, hw]
      have hnd' : (S ++ [N + 1]).Nodup := by
        refine List.Nodup.append hnd (List.nodup_singleton _) (fun x hx hy => ?_)
        have := hSb x hx
        simp only [List.mem_singleton] at hy
        omega
      have hb' : ∀ j ∈ S ++ [N + 1], 1 ≤ j ∧ j ≤ N + 1 := by
        intro j hj
        rcases List.mem_append.mp hj with h | h
        · have := hSb j h
          omega
        · simp only [List.mem_singleton] at h
          omega
      have hc1 := Finset.card_erase_of_mem (s := (S ++ [N + 1]).toFinset) (a := N + 1) (by simp)
      rw [List.toFinset_card_of_nodup hnd', List.length_append, List.length_singleton] at hc1
      refine soft_mixed_ne_zero G p a i ha (S ++ [N + 1]) hnd' hb' (by simp)
        (hsm _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
      · intro x hx
        obtain ⟨-, hx2⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx3, hx4⟩ := Finset.mem_erase.mp hx2
        have := hb' x (List.mem_toFinset.mp hx4)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · have := hcard_erase ((S ++ [N + 1]).toFinset.erase (N + 1)) (i.val + 1)
        omega
      · have := Finset.card_erase_le (s := (S ++ [N + 1]).toFinset.erase (N + 1)) (a := i.val + 1)
        omega
  · -- the remaining channels of the rerooted word
    have hp0 := ShiftRootClassification230.column_perm hr0
    have hnd0 : (r0 ++ [i.val + 1]).Nodup := hp0.nodup_iff.mpr List.nodup_range'
    have hlen0 : (r0 ++ [i.val + 1]).length = N - 1 := ShiftRootClassification230.column_length hr0
    have hcol0 := column_mem hr0 (by omega)
    simp only [List.length_append, List.length_singleton] at hlen0
    have hr0b : ∀ j ∈ r0, 2 ≤ j ∧ j ≤ N := fun j hj => (hcol0 j).mp (List.mem_append_left _ hj)
    have hlr0 : i.val + 1 ∉ r0 := by
      intro h
      rw [List.nodup_append] at hnd0
      exact hnd0.2.2 _ h _ (List.mem_singleton_self _) rfl
    have hr0nd : r0.Nodup := hnd0.sublist (List.sublist_append_left _ _)
    intro bs hbs b hb c hc h3 hodd
    rw [show N + 2 - 1 = N + 1 from by omega] at hbs
    obtain ⟨hbs', hshape⟩ := List.mem_filter.mp hbs
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hshape
    have hwnd : ((i.val + 1) :: ((1 :: r0).reverse ++ [N + 1])).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.Nodup.append (List.nodup_reverse.mpr (List.nodup_cons.mpr
        ⟨fun h => by have := hr0b 1 h; omega, hr0nd⟩)) (List.nodup_singleton _) ?_⟩
      · intro h
        rcases List.mem_append.mp h with h | h
        · rw [List.mem_reverse, List.mem_cons] at h
          rcases h with h | h
          · omega
          · exact hlr0 h
        · simp only [List.mem_singleton] at h
          omega
      · intro x hx hy
        rw [List.mem_reverse, List.mem_cons] at hx
        simp only [List.mem_singleton] at hy
        rcases hx with hx | hx
        · omega
        · have := hr0b x hx
          omega
    have hwb : ∀ j ∈ (i.val + 1) :: ((1 :: r0).reverse ++ [N + 1]), 1 ≤ j ∧ j ≤ N + 1 := by
      intro j hj
      rcases List.mem_cons.mp hj with h | h
      · omega
      · rcases List.mem_append.mp h with h | h
        · rw [List.mem_reverse, List.mem_cons] at h
          rcases h with h | h
          · omega
          · have := hr0b j h
            omega
        · simp only [List.mem_singleton] at h
          omega
    have hcw := hc.trans (CayleyDegree.block_sublist hbs' hb)
    have hcnd := hwnd.sublist hcw
    have hblen := CayleyTrees.length_add_two_le_of_mem_oddSplits hbs' hb
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
      at hblen
    have hclen := hc.length_le
    have hcS := List.toFinset_card_of_nodup hcnd
    rw [quad_list_sum]
    by_cases hN1 : N + 1 ∈ c
    · have hc1 := Finset.card_erase_of_mem (s := c.toFinset) (a := N + 1) (List.mem_toFinset.mpr hN1)
      refine soft_mixed_ne_zero G p a i ha c hcnd (fun j hj => hwb j (hcw.subset hj)) hN1
        (hsm _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
      · intro x hx
        obtain ⟨-, hx2⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx3, hx4⟩ := Finset.mem_erase.mp hx2
        have := hwb x (hcw.subset (List.mem_toFinset.mp hx4))
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · have := hcard_erase (c.toFinset.erase (N + 1)) (i.val + 1)
        omega
      · have := Finset.card_erase_le (s := c.toFinset.erase (N + 1)) (a := i.val + 1)
        omega
    · have hcb : ∀ j ∈ c, 1 ≤ j ∧ j ≤ N := fun j hj => by
        have := hwb j (hcw.subset hj)
        have hj' : j ≠ N + 1 := fun h => hN1 (h ▸ hj)
        omega
      rw [List.map_congr_left fun j hj => hEk j (hcb j hj).1 (hcb j hj).2]
      refine soft_hard_ne_zero G p a (some i) ha c hcnd (hsh _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
      · intro x hx
        exact Finset.mem_Icc.mpr (hcb x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx)))
      · have := hcard_erase c.toFinset (optLabel (some i))
        omega
      · show (c.toFinset.erase (i.val + 1)).card ≤ N - 2
        by_cases hlc : i.val + 1 ∈ c.toFinset
        · rw [Finset.card_erase_of_mem hlc]
          omega
        · rw [Finset.erase_eq_of_notMem hlc, hcS]
          rcases Nat.lt_or_ge c.length (N - 1) with h | h
          · omega
          · exfalso
            have hcb' : c = b := hc.eq_of_length (by omega)
            apply hshape
            have hov := overlap_of_long_block (i.val + 1) (N + 1) (1 :: r0).reverse bs hbs' b hb
              (by simp only [List.length_reverse, List.length_cons]; omega)
              (fun h' => hlc (List.mem_toFinset.mpr (hcb' ▸ h')))
              (fun h' => hN1 (hcb' ▸ h'))
            simp only [List.length_cons, List.length_append, List.length_reverse,
              List.length_nil] at hov ⊢
            convert hov using 2
            omega
  · -- the proper channels of the rerooted lower word
    have hp0 := ShiftRootClassification230.column_perm hr0
    have hnd0 : (r0 ++ [i.val + 1]).Nodup := hp0.nodup_iff.mpr List.nodup_range'
    have hlen0 : (r0 ++ [i.val + 1]).length = N - 1 := ShiftRootClassification230.column_length hr0
    have hcol0 := column_mem hr0 (by omega)
    simp only [List.length_append, List.length_singleton] at hlen0
    have hr0b : ∀ j ∈ r0, 2 ≤ j ∧ j ≤ N := fun j hj => (hcol0 j).mp (List.mem_append_left _ hj)
    have hlr0 : i.val + 1 ∉ r0 := by
      intro h
      rw [List.nodup_append] at hnd0
      exact hnd0.2.2 _ h _ (List.mem_singleton_self _) rfl
    have hr0nd : r0.Nodup := hnd0.sublist (List.sublist_append_left _ _)
    intro c hc h3 hodd hlt
    have hwnd : (1 :: r0).reverse.Nodup :=
      List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨fun h => by have := hr0b 1 h; omega, hr0nd⟩)
    have hcnd := hwnd.sublist hc
    have hcb : ∀ j ∈ c, (1 ≤ j ∧ j ≤ N) ∧ j ≠ i.val + 1 := by
      intro j hj
      have h := hc.subset hj
      rw [List.mem_reverse, List.mem_cons] at h
      rcases h with h | h
      · omega
      · have := hr0b j h
        exact ⟨⟨by omega, this.2⟩, fun h' => hlr0 (h' ▸ h)⟩
    simp only [List.length_reverse, List.length_cons] at hlt
    rw [quad_list_sum, List.map_congr_left fun j hj => hEk j (hcb j hj).1.1 (hcb j hj).1.2]
    have hlc : i.val + 1 ∉ c.toFinset := fun h => (hcb _ (List.mem_toFinset.mp h)).2 rfl
    refine soft_hard_ne_zero G p a (some i) ha c hcnd (hsh _ ⟨?_, Finset.notMem_erase _ _, ?_, ?_⟩)
    · intro x hx
      exact Finset.mem_Icc.mpr (hcb x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx))).1
    · show 2 ≤ (c.toFinset.erase (i.val + 1)).card
      rw [Finset.erase_eq_of_notMem hlc, List.toFinset_card_of_nodup hcnd]
      omega
    · show (c.toFinset.erase (i.val + 1)).card ≤ N - 2
      rw [Finset.erase_eq_of_notMem hlc, List.toFinset_card_of_nodup hcnd]
      omega

end

section

/-- **BK2 (headline).**  On one configuration `(p, a)`: if every factor of the explicit families is non-zero
(`pairF`, the base hard/mixed channel factors, the soft-point hard/mixed factors at every pion point and at the
singlet point), then the degree-four contact representative vanishes on the physical table of `p`.  The remaining
hypotheses are symmetry, nullness, the conserved-shift identity and `a` non-vanishing and injective. -/
theorem softcount_vanishing_of_factors {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι K) (hG : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    {N : ℕ} (hN : 6 ≤ N) (he : Even N) (p : Option (Fin N) → ι → K)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (a : Option (Fin N) → K) (ha0 : ∀ o, a o ≠ 0) (hainj : Function.Injective a)
    (hshift : ∀ z : K, ∑ o, (1 - z * a o) • p o = 0)
    (pc : EndgameFrame262.MQ N) (hdeg : pc.totalDegree ≤ 4)
    (hrep : EndgameFrame262.ContactRep.{0, 0} N pc)
    (hpair : ∀ i, pairF G p i ≠ 0)
    (hbh : ∀ T, ShiftRootClassification230.HardOddClass N T → baseHardF G p T ≠ 0)
    (hbm : ∀ J, ShiftRootClassification230.MixedEvenClass N J → baseMixedF G p J ≠ 0)
    (hsh : ∀ o0 T, SoftIdx N o0 T → softHardF G p a o0 T ≠ 0)
    (hsm : ∀ i J, SoftMixIdx N i J → softMixedF G p a i J ≠ 0) :
    MvPolynomial.aeval (EndgameFrame262.physTable (Matrix.toBilin' G) p) pc = 0 :=
  softcount_vanishing_kinematic G hG hN he p hnull a ha0 hainj hshift
    (fun o _ => cyclicRegular_of_factors G p a o (ha0 o) (hsh o))
    (cyclicRegular_of_factors G p a none (ha0 none) (hsh none))
    pc hdeg hrep
    (regularChannels_of_factors G p (by omega) hbh hbm)
    hpair
    (hother_of_factors G hG p hnull a (by omega) (ha0 _) (hsh _) (hsm _))
    (fun i hi => softLabelChannels_of_factors G p a (by omega) i (fun h => hi (Fin.ext h)) (ha0 _)
      (hsh _) (hsm i))
    (singletMixedGeneric_of_factors G p a (ha0 none) (hsh none))

end

end

end YMEYM.FourDChart268Soft
