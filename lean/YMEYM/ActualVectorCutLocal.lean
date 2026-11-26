import YMEYM.TensorSpecialization281Transfer
import YMEYM.CayleySoftRegular

/-!
# Actual vector currents at a local cut

The generic cut mass is explicitly nonzero. Its special value is zero;
all proper current denominators remain nonzero. The conclusion relates the
scaled ACTUAL 275 current/field to their precise boundary numerators. A
power-series instance supplies actual regular lifts. This is a local tree
cut, before regrouping all marked trees of an entire amplitude.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorCutLocal

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec

noncomputable section

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]

omit [Fintype σ] in
theorem wedge_smul_right (c : F) (a b : σ → F) :
    wedge a (c • b) = c • wedge a b := by
  ext i j
  simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem bin_smul_left (G : Matrix σ σ F) (c : F) (a b pa pb : σ → F) :
    bin G (c • a) b pa pb = c • bin G a b pa pb := by
  ext i
  simp only [bin, dot_smul_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem bin_smul_right (G : Matrix σ σ F) (c : F) (a b pa pb : σ → F) :
    bin G a (c • b) pa pb = c • bin G a b pa pb := by
  ext i
  simp only [bin, dot_smul_right, dot_smul_left,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_smul_left (G : Matrix σ σ F) (d : F) (a b c : σ → F) :
    tri G (d • a) b c = d • tri G a b c := by
  ext i
  simp only [tri, dot_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_smul_middle (G : Matrix σ σ F) (d : F) (a b c : σ → F) :
    tri G a (d • b) c = d • tri G a b c := by
  ext i
  simp only [tri, dot_smul_left, dot_smul_right,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_smul_right (G : Matrix σ σ F) (d : F) (a b c : σ → F) :
    tri G a b (d • c) = d • tri G a b c := by
  ext i
  simp only [tri, dot_smul_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem t8_smul_first (r : F) (a b c d : Matrix σ σ F) :
    t8 (r • a) b c d = r * t8 a b c d := by
  simp only [t8, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

variable {S : LocalSpec A F K}
  {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-- The cut seed is the actual BG numerator at EVERY word length.
`NumerReg` mentions only proper infixes, so the vanishing cut root is not
silently inverted at the endpoint. No conclusion is an input. -/
theorem root_current_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0) :
    S.RelV (dot GF (mom pF w) (mom pF w) • current GF pF eF w)
      (numer GK pK eK w) := by
  rw [mul_current_of_two_le GF pF eF hw hden]
  exact numer_rel hG hp he hreg

/-- The nonlinear field correction has no pole when every proper
current is regular; its scaled endpoint is exactly zero. -/
theorem root_field_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0)
    (hcut : dot GK (mom pK w) (mom pK w) = 0) :
    S.RelM (dot GF (mom pF w) (mom pF w) • field GF pF eF w)
      (wedge (mom pK w) (numer GK pK eK w) * GK) := by
  have hD : S.Rel (dot GF (mom pF w) (mom pF w)) 0 := by
    simpa only [hcut] using rel_dot hG (relV_mom hp w) (relV_mom hp w)
  have hJ := root_current_cut hG hp he hw hreg hden
  have hc : S.RelM
      (((splits2 w).map fun xy => wedge (current GF pF eF xy.1)
        (current GF pF eF xy.2)).sum)
      (((splits2 w).map fun xy => wedge (current GK pK eK xy.1)
        (current GK pK eK xy.2)).sum) := by
    apply RelM.list_sum
    intro xy hxy
    obtain ⟨hx, hy⟩ := infix_of_mem_splits2 hxy
    obtain ⟨lx, ly⟩ := length_lt_of_mem_splits2 hxy
    exact relM_wedge (current_rel hG hp he (hreg.flatReg hx lx))
      (current_rel hG hp he (hreg.flatReg hy ly))
  have hr := ((relM_wedge (relV_mom hp w) hJ).sub (RelM.smul hD hc)).mul hG
  rw [field, fieldRaw, ← Matrix.smul_mul, smul_sub, ← wedge_smul_right]
  simpa only [zero_smul, sub_zero] using hr

/-- The actual binary summand in a larger BG numerator, with the cut
on its left child. The other actual child is regular by its explicit
denominators. The root of the larger amplitude is not divided. -/
theorem binary_current_cut_left
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w v : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hv : FlatReg GK pK v)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0) :
    S.RelV (dot GF (mom pF w) (mom pF w) •
      bin GF (current GF pF eF w) (current GF pF eF v) (mom pF w) (mom pF v))
      (bin GK (numer GK pK eK w) (current GK pK eK v) (mom pK w) (mom pK v)) := by
  rw [← bin_smul_left]
  exact relV_bin hG (root_current_cut hG hp he hw hreg hden)
    (current_rel hG hp he hv) (relV_mom hp w) (relV_mom hp v)

theorem binary_current_cut_right
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w v : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hv : FlatReg GK pK v)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0) :
    S.RelV (dot GF (mom pF w) (mom pF w) •
      bin GF (current GF pF eF v) (current GF pF eF w) (mom pF v) (mom pF w))
      (bin GK (current GK pK eK v) (numer GK pK eK w) (mom pK v) (mom pK w)) := by
  rw [← bin_smul_right]
  exact relV_bin hG (current_rel hG hp he hv)
    (root_current_cut hG hp he hw hreg hden) (relV_mom hp v) (relV_mom hp w)

/-- The ternary summand, with an arbitrary-length cut on the middle
child. The two uncut children are actual 275 currents. -/
theorem ternary_current_cut_middle
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w u v : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hu : FlatReg GK pK u) (hv : FlatReg GK pK v)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0) :
    S.RelV (dot GF (mom pF w) (mom pF w) •
      tri GF (current GF pF eF u) (current GF pF eF w) (current GF pF eF v))
      (tri GK (current GK pK eK u) (numer GK pK eK w) (current GK pK eK v)) := by
  rw [← tri_smul_middle]
  exact relV_tri hG (current_rel hG hp he hu)
    (root_current_cut hG hp he hw hreg hden) (current_rel hG hp he hv)

/-- An actual one-F4 four-block vertex, when one whole block carries
the cut. The lower seed is YM and the remaining vertex carries F4.
Regrouping all cyclic partitions, including the complementary cut, is
separate from this local statement. -/
theorem f4_field_block_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w u v z : List Nat}
    (hw : 2 ≤ w.length) (hreg : NumerReg GK pK w)
    (hu : FlatReg GK pK u) (hv : FlatReg GK pK v) (hz : FlatReg GK pK z)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0)
    (hcut : dot GK (mom pK w) (mom pK w) = 0) (h4 : (4 : K) ≠ 0) :
    S.Rel (dot GF (mom pF w) (mom pF w) *
      (t8 (field GF pF eF w) (field GF pF eF u)
        (field GF pF eF v) (field GF pF eF z) / 4))
      (t8 (wedge (mom pK w) (numer GK pK eK w) * GK)
        (field GK pK eK u) (field GK pK eK v) (field GK pK eK z) / 4) := by
  have hr := (rel_t8 (root_field_cut hG hp he hw hreg hden hcut)
    (field_rel hG hp he hu) (field_rel hG hp he hv) (field_rel hG hp he hz)).div
      (Rel.ofNat 4) h4
  rw [t8_smul_first] at hr
  simpa only [mul_div_assoc] using hr

/-- Power series give the required local ring, with genuine regular
Laurent lifts. The relation below is exactly `Specializes`. -/
def powerSeriesSpec : LocalSpec (PowerSeries K) (LaurentSeries K) K where
  iota := ChiralSoftRegular.inclusion
  psi := PowerSeries.constantCoeff
  hunit := fun _a ha => PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)

theorem powerSeriesSpec_rel_iff (x : LaurentSeries K) (y : K) :
    (powerSeriesSpec (K := K)).Rel x y ↔ CayleySoftRegular.Specializes x y := Iff.rfl

end
end YMEYM.ActualVectorCutLocal
