import YMEYM.DimensionalReduction
import StrictRecoil
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Adjacent Laurent coefficient before dimensional reduction

Appendix A.3 of v1.20 (`eq:pole-ideal`, `eq:strict-match`). The three marked
contractions remain symbolic when the regular factors in the pole coefficient
are frozen. Evaluating the marks at the unprojected endpoint recovers the
coefficient of the transverse three-gluon graph on the stated path. Evaluating
them by dimensional reduction uses the momentum-copy contraction on the path.
-/

namespace YMEYM.StrictAdjacentPole

open PowerSeries

noncomputable section

section Vertex

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The color-ordered three-gluon numerator contracted against the current `J`. -/
def vertex (g : LinearMap.BilinForm R V) (ka kb ea eb J : V) : R :=
  g ea eb * g (ka - kb) J + 2 * g ea kb * g eb J - 2 * g eb ka * g ea J

/-- Transversality of the lifted polarizations factors one power of the path
parameter out of each term before the dimensional reduction. -/
theorem transverse_vertex_factorization (g : LinearMap.BilinForm R V)
    (t : R) (ka kb ea eb u J : V)
    (hpath : ka - kb = (2 * t) • u) (ha : g ea ka = 0) (hb : g eb kb = 0) :
    vertex g ka kb ea eb J = 2 * t *
      (g ea eb * g u J - 2 * g ea u * g eb J - 2 * g eb u * g ea J) := by
  have hleft := congrArg (fun k => g ea k) hpath
  have hright := congrArg (fun k => g eb k) hpath
  have hcurrent := congrArg (fun k => g k J) hpath
  simp only [map_sub, map_smul, smul_eq_mul, ha, zero_sub] at hleft
  simp only [map_sub, map_smul, smul_eq_mul, hb, sub_zero] at hright
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hcurrent
  have hcross : g ea kb = -(2 * t * g ea u) := by
    rw [← hleft, neg_neg]
  rw [vertex, hcross, hright, hcurrent]
  ring

/-- Extend the doubled dot product to vectors over the regular series ring. -/
def doubledMetric (g : LinearMap.BilinForm R V) : LinearMap.BilinForm R (V × V) :=
  g.compl₁₂ (LinearMap.fst R V V) (LinearMap.fst R V V) +
    g.compl₁₂ (LinearMap.snd R V V) (LinearMap.snd R V V)

@[simp] theorem doubledMetric_apply (g : LinearMap.BilinForm R V) (p q : V × V) :
    doubledMetric g p q = g p.1 q.1 + g p.2 q.2 := rfl

end Vertex

section DoubledVertex

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Agreement with the already formalized doubled-space numerator. -/
theorem vertex_eq_adjacentNumerator (g : LinearMap.BilinForm K V)
    (ka kb ea eb J : V × V) :
    vertex (doubledMetric g) ka kb ea eb J =
      DimensionalReduction.adjacentNumerator g ka kb ea eb J := rfl

end DoubledVertex

/-- The pair contractions that carry the pion projection at the residue. -/
inductive PoleContraction
  | polarizationPair
  | leftWithU
  | rightWithU

section Residue

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R⟦X⟧ V]

def contractionValues (g : LinearMap.BilinForm R⟦X⟧ V) (ea eb u : V) :
    PoleContraction → R⟦X⟧
  | .polarizationPair => g ea eb
  | .leftWithU => g ea u
  | .rightWithU => g eb u

/-- The transverse numerator after clearing the common factor of `X` and
scaling by twice the inverse leading coefficient of the adjacent propagator. -/
def liftedShiftedAmplitude (scale : R) (g : LinearMap.BilinForm R⟦X⟧ V)
    (ea eb u J : V) : MvPolynomial PoleContraction R⟦X⟧ :=
  MvPolynomial.C (C scale) *
    (MvPolynomial.X .polarizationPair * MvPolynomial.C (g u J) -
      2 * MvPolynomial.X .leftWithU * MvPolynomial.C (g eb J) -
      2 * MvPolynomial.X .rightWithU * MvPolynomial.C (g ea J))

/-- The Laurent coefficient at degree `-1`, retaining the marked contractions
and extracting the constant coefficient of their regular series factors. -/
def poleResidue (scale : R) (g : LinearMap.BilinForm R⟦X⟧ V)
    (ea eb u J : V) : MvPolynomial PoleContraction R :=
  MvPolynomial.map constantCoeff (liftedShiftedAmplitude scale g ea eb u J)

/-- The tagged expression specializes to the genuine Laurent residue. With
`sPair` the adjacent invariant, `q` is the unique regular series representing
`X` times the graph and its constant coefficient is the residue. -/
theorem actual_residue [IsDomain R] (lead scale : R) (hLead : lead ≠ 0)
    (hScale : lead * scale = 2) (sPair : R⟦X⟧)
    (hs : sPair = X^2 * C lead) (g : LinearMap.BilinForm R⟦X⟧ V)
    (ka kb ea eb u J : V) (hpath : ka - kb = ((2 : R⟦X⟧) * X) • u)
    (ha : g ea ka = 0) (hb : g eb kb = 0) :
    let tags := contractionValues g ea eb u
    let q := MvPolynomial.eval₂Hom (RingHom.id R⟦X⟧) tags
      (liftedShiftedAmplitude scale g ea eb u J)
    (∀ r : R⟦X⟧, sPair * r = X * vertex g ka kb ea eb J ↔ r = q) ∧
    coeff 0 q = MvPolynomial.eval₂Hom (RingHom.id R)
      (fun tag => constantCoeff (tags tag)) (poleResidue scale g ea eb u J) := by
  dsimp only
  have hcSeries : C lead * C scale = (2 : R⟦X⟧) := by
    rw [← map_mul, hScale, map_ofNat]
  have hden : sPair ≠ 0 := by
    rw [hs]
    apply mul_ne_zero (pow_ne_zero _ X_ne_zero)
    intro hz
    apply hLead
    simpa only [constantCoeff_C, map_zero] using congrArg constantCoeff hz
  have hq : sPair * MvPolynomial.eval₂Hom (RingHom.id R⟦X⟧)
      (contractionValues g ea eb u) (liftedShiftedAmplitude scale g ea eb u J) =
      X * vertex g ka kb ea eb J := by
    rw [hs, transverse_vertex_factorization g X ka kb ea eb u J hpath ha hb]
    simp only [liftedShiftedAmplitude, map_mul, map_sub, map_ofNat,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
      contractionValues]
    have hscalar (bracket : R⟦X⟧) :
        X^2 * C lead * (C scale * bracket) = X * (2 * X * bracket) := by
      calc
        _ = X^2 * (C lead * C scale) * bracket := by ring
        _ = _ := by rw [hcSeries]; ring
    exact hscalar
      (g ea eb * g u J - 2 * g ea u * g eb J - 2 * g eb u * g ea J)
  constructor
  · intro r
    rw [← hq]
    exact ⟨mul_left_cancel₀ hden, congrArg (sPair * ·)⟩
  · rw [coeff_zero_eq_constantCoeff_apply, MvPolynomial.map_eval₂Hom]
    simp [poleResidue]

end Residue

section Projection

variable {K R V : Type*} [Field K] [CharZero K] [CommRing R]
  [AddCommGroup V] [Module K⟦X⟧ V]

/-- After the hard trace, DR-I sends the tagged polarization pair to
`-sPair/2`, and both contractions with the physical recoil direction to zero.
`coefficientMap` represents the regular substitution of the other contractions. -/
def pionSubstitution (coefficientMap : R →+* K⟦X⟧) (sPair : K⟦X⟧) :
    MvPolynomial PoleContraction R →+* K⟦X⟧ :=
  MvPolynomial.eval₂Hom coefficientMap (fun
    | .polarizationPair => -sPair * C ((1 : K) / 2)
    | .leftWithU => 0
    | .rightWithU => 0)

/-- The tagged substitution is induced by the three momentum-copy
contractions with the physical path vectors. -/
theorem pion_substitution_contractions (g : LinearMap.BilinForm K⟦X⟧ V)
    (coefficientMap : R →+* K⟦X⟧) (sPair : K⟦X⟧) (ka kb u : V)
    (hs : sPair = 2 * g ka kb) (ii : K) (hi : ii^2 = -1) (tag : PoleContraction) :
    pionSubstitution coefficientMap sPair (MvPolynomial.X tag) =
      contractionValues (doubledMetric g) (0, C ii • ka) (0, C ii • kb) (u, 0) tag := by
  have hiSeries : (C ii)^2 = (-1 : K⟦X⟧) := by
    rw [← map_pow, hi, map_neg, map_one]
  have hhalf : C ((1 : K) / 2) + C ((1 : K) / 2) = (1 : K⟦X⟧) := by
    rw [← map_add]
    norm_num
  cases tag
  · simp only [pionSubstitution, MvPolynomial.eval₂Hom_X', contractionValues, hs,
      doubledMetric_apply, map_zero, zero_add, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    calc
      -(2 * g ka kb) * C ((1 : K) / 2) = -(g ka kb) := by
        linear_combination -(g ka kb) * hhalf
      _ = _ := by
        rw [← neg_one_mul (g ka kb), ← hiSeries]
        ring
  · simp [pionSubstitution, contractionValues]
  · simp [pionSubstitution, contractionValues]

omit [CharZero K] in
/-- Reduction acts on the actual extracted residue. Both pole coefficients
and the possible finite-part contribution of the pole vanish. The regular
finite term and remainder are arbitrary at the selected low-energy order. -/
theorem projected_residue_and_finite_part {W : Type*} [AddCommGroup W] [Module R⟦X⟧ W]
    (scale : R) (w : K) (sPair : K⟦X⟧)
    (hs : sPair = X^2 * C (-4 * w)) (g : LinearMap.BilinForm R⟦X⟧ W)
    (ea eb u J : W) (coefficientMap : R →+* K⟦X⟧)
    (weights rest : K⟦X⟧) (finite : MvPolynomial PoleContraction R) :
    let D := pionSubstitution coefficientMap sPair
    let pole := D (poleResidue scale g ea eb u J)
    X^2 ∣ pole ∧ coeff 0 pole = 0 ∧ coeff 1 pole = 0 ∧
      coeff 1 (weights * (pole + X * D finite + X^2 * rest)) =
        constantCoeff weights * constantCoeff (D finite) := by
  dsimp only
  have hproj : X^2 ∣ pionSubstitution coefficientMap sPair (poleResidue scale g ea eb u J) := by
    simp only [poleResidue, liftedShiftedAmplitude, pionSubstitution, map_mul, map_sub,
      map_ofNat, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', zero_mul, mul_zero, sub_zero, constantCoeff_C]
    refine ⟨coefficientMap scale *
      (-C (-4 * w) * C ((1 : K) / 2) * coefficientMap (constantCoeff (g u J))), ?_⟩
    rw [hs]
    ring
  have hcoeff := X_pow_dvd_iff.mp hproj
  exact ⟨hproj, hcoeff 0 (by omega), hcoeff 1 (by omega),
    DimensionalReduction.finite_part_convolution _ _ _ _ hproj⟩

/-- With the physical invariant `w = u²` fixed by the coefficient
substitution, the projected residue has the exact coefficient `-D(u·J₀)`. -/
theorem projected_residue_exact (w : K) (hw : w ≠ 0) (sPair : K⟦X⟧)
    (hs : sPair = X^2 * C (-4 * w)) (g : LinearMap.BilinForm K⟦X⟧ V)
    (ea eb u J : V) (coefficientMap : K →+* K⟦X⟧)
    (hwMap : coefficientMap w = C w) :
    pionSubstitution coefficientMap sPair (poleResidue ((-1 : K) / (2 * w)) g ea eb u J) =
      -X^2 * coefficientMap (constantCoeff (g u J)) := by
  have hhalf : C ((1 : K) / 2) + C ((1 : K) / 2) = (1 : K⟦X⟧) := by
    rw [← map_add]
    norm_num
  have hpair : -sPair * C ((1 : K) / 2) = X^2 * (2 * C w) := by
    rw [hs, map_mul, map_neg, map_ofNat]
    linear_combination 2 * X^2 * C w * hhalf
  have hscale : ((-1 : K) / (2 * w)) * (2 * w) = -1 := by
    exact div_mul_cancel₀ (-1) (mul_ne_zero (by norm_num) hw)
  have hscaleSeries := congrArg coefficientMap hscale
  simp only [map_mul, map_ofNat, map_neg, map_one, hwMap] at hscaleSeries
  simp only [poleResidue, liftedShiftedAmplitude, pionSubstitution, map_mul, map_sub,
    map_ofNat, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', zero_mul, mul_zero, sub_zero, constantCoeff_C]
  rw [hpair]
  calc
    _ = X^2 * (coefficientMap ((-1 : K) / (2 * w)) * (2 * C w)) *
      coefficientMap (constantCoeff (g u J)) := by ring
    _ = _ := by rw [hscaleSeries]; ring

/-- The series quotient, the evaluation of its extracted residue, and the
finite-part statement on the manuscript's actual symmetric recoil path. -/
theorem symmetric_path_residue_and_finite_part (x w : K) (hx : x ≠ 0) (hw : w ≠ 0)
    (g : LinearMap.BilinForm K⟦X⟧ V) (symm : ∀ p q, g p q = g q p)
    (P ℓ u : V) (hP : g P P = 0) (hℓ : g ℓ ℓ = 0)
    (huP : g P u = 0) (huℓ : g ℓ u = 0) (hxGram : g P ℓ = C x) (hwGram : g u u = C w)
    (ea eb J : V × V)
    (ha : doubledMetric g ea (StrictRecoil.vector P ℓ u (StrictRecoil.kPlus x w), 0) = 0)
    (hb : doubledMetric g eb (StrictRecoil.vector P ℓ u (StrictRecoil.kMinus x w), 0) = 0)
    (ii : K) (hi : ii^2 = -1) (coefficientMap : K →+* K⟦X⟧)
    (weights rest : K⟦X⟧) (finite : MvPolynomial PoleContraction K) :
    let ka := StrictRecoil.vector P ℓ u (StrictRecoil.kPlus x w)
    let kb := StrictRecoil.vector P ℓ u (StrictRecoil.kMinus x w)
    let sPair := StrictRecoil.pairInvariant x w
    let G := doubledMetric g
    let U := (u, (0 : V))
    let scale := (-1 : K) / (2 * w)
    let tags := contractionValues G ea eb U
    let q := MvPolynomial.eval₂Hom (RingHom.id K⟦X⟧) tags
      (liftedShiftedAmplitude scale G ea eb U J)
    let residue := poleResidue scale G ea eb U J
    let D := pionSubstitution coefficientMap sPair
    let pole := D residue
    sPair = 2 * g ka kb ∧
    (∀ r : K⟦X⟧, sPair * r = X * vertex G (ka, 0) (kb, 0) ea eb J ↔ r = q) ∧
    coeff 0 q = MvPolynomial.eval₂Hom (RingHom.id K)
      (fun tag => constantCoeff (tags tag)) residue ∧
    (∀ tag, D (MvPolynomial.X tag) = contractionValues G (0, C ii • ka) (0, C ii • kb) U tag) ∧
    X^2 ∣ pole ∧ coeff 0 pole = 0 ∧ coeff 1 pole = 0 ∧
    coeff 1 (weights * (pole + X * D finite + X^2 * rest)) =
      constantCoeff weights * constantCoeff (D finite) := by
  let ka := StrictRecoil.vector P ℓ u (StrictRecoil.kPlus x w)
  let kb := StrictRecoil.vector P ℓ u (StrictRecoil.kMinus x w)
  have hsplit : ka - kb = ((2 : K⟦X⟧) * X) • u := by
    rw [two_mul, add_smul]
    simp only [ka, kb, StrictRecoil.vector, StrictRecoil.kPlus, StrictRecoil.kMinus,
      StrictRecoil.legPlus, StrictRecoil.legMinus, neg_smul]
    abel
  have hpath : (ka, (0 : V)) - (kb, (0 : V)) = ((2 : K⟦X⟧) * X) • (u, (0 : V)) := by
    apply Prod.ext
    · exact hsplit
    · simp
  have hpair : StrictRecoil.pairInvariant x w = 2 * g ka kb := by
    dsimp only [ka, kb]
    rw [StrictRecoil.frame_gram g symm P ℓ u hP hℓ huP huℓ, hxGram, hwGram]
    rfl
  have hs := StrictRecoil.pairInvariant_eq x w hx
  have hLead : (-4 : K) * w ≠ 0 := mul_ne_zero (by norm_num) hw
  have hScale : (-4 * w) * ((-1 : K) / (2 * w)) = 2 := by
    field_simp [hw]
    ring
  obtain ⟨hquotient, hresidue⟩ := actual_residue _ _ hLead hScale (StrictRecoil.pairInvariant x w)
    hs (doubledMetric g) (ka, 0) (kb, 0) ea eb (u, 0) J hpath ha hb
  exact ⟨hpair, hquotient, hresidue,
    pion_substitution_contractions g coefficientMap _ ka kb u hpair ii hi,
    projected_residue_and_finite_part _ w _ hs (doubledMetric g) ea eb (u, 0) J
      coefficientMap weights rest finite⟩

end Projection

end

end YMEYM.StrictAdjacentPole
