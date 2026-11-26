import YMEYM.ArcTraceAssembly20261014

/-! A transparent support adapter. It compares actual polynomial coefficients
on proper squarefree degrees and assumes actual zero constants; it never assumes
the final trace identity. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical

namespace YMEYM.CyclicCurrentTraceAssembly20261014
open Matrix MvPolynomial
open YMEYM.CyclicSourceCounting20261014
noncomputable section
variable {K : Type*} [CommRing K] {h : ℕ} [NeZero h]

def CoeffBelow (p q : PosPoly K h) : Prop :=
  ∀ d, d ≤ topDegree h → d ≠ topDegree h → p.coeff d = q.coeff d

def MatrixCoeffBelow (A B : ColorMatrix K h) : Prop :=
  ∀ s t, CoeffBelow (A s t) (B s t)

def ZeroConstant (A : ColorMatrix K h) : Prop :=
  ∀ s t, (A s t).coeff 0 = 0

def ProperSquarefreeCoefficients (A B : ColorMatrix K h) : Prop :=
  ∀ s t d, d ≤ topDegree h → d ≠ 0 → d ≠ topDegree h →
    (A s t).coeff d = (B s t).coeff d

theorem degree_components_le {d : ZMod h →₀ ℕ} {x : (ZMod h →₀ ℕ) × (ZMod h →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) : x.1 ≤ d ∧ x.2 ≤ d := by
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  constructor <;> intro i <;> have hi := congrArg (fun e : ZMod h →₀ ℕ => e i) he <;>
    simp only [Finsupp.add_apply] at hi <;> omega

theorem degree_component_proper {d : ZMod h →₀ ℕ}
    {x : (ZMod h →₀ ℕ) × (ZMod h →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d)
    (hd : d ≤ topDegree h) (hx2 : x.2 ≠ 0) : x.1 ≠ topDegree h := by
  intro he
  apply hx2
  apply Finsupp.ext
  intro i
  have ha := congrArg (fun e : ZMod h →₀ ℕ => e i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  have hb := hd i
  rw [he] at ha
  simp only [Finsupp.add_apply, topDegree_apply, Finsupp.zero_apply] at ha hb ⊢
  omega

theorem CoeffBelow.mul {p p' q q' : PosPoly K h}
    (hp : CoeffBelow p p') (hq : CoeffBelow q q') : CoeffBelow (p * q) (p' * q') := by
  intro d hd hdtop
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hc := degree_components_le hx
  have ha : x.1 ≠ topDegree h := by
    intro he
    exact hdtop (le_antisymm hd (he ▸ hc.1))
  have hb : x.2 ≠ topDegree h := by
    intro he
    exact hdtop (le_antisymm hd (he ▸ hc.2))
  rw [hp _ (hc.1.trans hd) ha, hq _ (hc.2.trans hd) hb]

theorem coeff_mul_congr_top {p p' q q' : PosPoly K h}
    (hp : CoeffBelow p p') (hq : CoeffBelow q q')
    (hp0 : p.coeff 0 = 0) (hp'0 : p'.coeff 0 = 0)
    (hq0 : q.coeff 0 = 0) (hq'0 : q'.coeff 0 = 0) :
    (p * q).coeff (topDegree h) = (p' * q').coeff (topDegree h) := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases ha0 : x.1 = 0
  · simp [ha0, hp0, hp'0]
  by_cases hb0 : x.2 = 0
  · simp [hb0, hq0, hq'0]
  have hc := degree_components_le hx
  have ha := degree_component_proper hx (le_refl _) hb0
  have hx' : (x.2, x.1) ∈ Finset.HasAntidiagonal.antidiagonal (topDegree h) := by
    simpa [Finset.HasAntidiagonal.mem_antidiagonal, add_comm] using hx
  have hb := degree_component_proper hx' (le_refl _) ha0
  rw [hp _ hc.1 ha, hq _ hc.2 hb]

theorem MatrixCoeffBelow.mul {A A' B B' : ColorMatrix K h}
    (hA : MatrixCoeffBelow A A') (hB : MatrixCoeffBelow B B') :
    MatrixCoeffBelow (A * B) (A' * B') := by
  intro s t d hd hdt
  simp only [Matrix.mul_apply, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (hA s k).mul (hB k t) d hd hdt

theorem zeroConstant_mul_left {A B : ColorMatrix K h} (hA : ZeroConstant A) :
    ZeroConstant (A * B) := by
  intro s t
  simp only [Matrix.mul_apply, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro k hk
  simp [MvPolynomial.coeff_mul, Finsupp.antidiagonal_zero, hA s k]

theorem matrix_coeff_mul_congr_top {A A' B B' : ColorMatrix K h}
    (hA : MatrixCoeffBelow A A') (hB : MatrixCoeffBelow B B')
    (hA0 : ZeroConstant A) (hA'0 : ZeroConstant A')
    (hB0 : ZeroConstant B) (hB'0 : ZeroConstant B') (s t : ZMod h) :
    ((A * B) s t).coeff (topDegree h) = ((A' * B') s t).coeff (topDegree h) := by
  simp only [Matrix.mul_apply, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact coeff_mul_congr_top (hA s k) (hB k t) (hA0 s k) (hA'0 s k) (hB0 k t) (hB'0 k t)

def currentProduct {b : ℕ} (J : Fin b → ColorMatrix K h) : ColorMatrix K h :=
  (List.ofFn J).prod

@[simp] theorem currentProduct_succ {b : ℕ} (J : Fin (b + 1) → ColorMatrix K h) :
    currentProduct J = J 0 * currentProduct (fun a : Fin b => J a.succ) := by
  simp [currentProduct, List.ofFn_succ]

theorem currentProduct_coeffBelow {b : ℕ} (J A : Fin b → ColorMatrix K h)
    (he : ∀ a, MatrixCoeffBelow (J a) (A a)) :
    MatrixCoeffBelow (currentProduct J) (currentProduct A) := by
  induction b with
  | zero => intro s t d hd hdt; simp [currentProduct]
  | succ b ih =>
    rw [currentProduct_succ, currentProduct_succ]
    exact (he 0).mul (ih _ _ (fun a => he a.succ))

theorem currentProduct_zeroConstant {b : ℕ} (hb : 0 < b)
    (J : Fin b → ColorMatrix K h) (hJ : ∀ a, ZeroConstant (J a)) :
    ZeroConstant (currentProduct J) := by
  cases b with
  | zero => omega
  | succ b => rw [currentProduct_succ]; exact zeroConstant_mul_left (hJ 0)

theorem currentProduct_top_congr {b : ℕ} (hb : 2 ≤ b)
    (J A : Fin b → ColorMatrix K h) (he : ∀ a, MatrixCoeffBelow (J a) (A a))
    (hJ : ∀ a, ZeroConstant (J a)) (hA : ∀ a, ZeroConstant (A a))
    (s t : ZMod h) :
    (currentProduct J s t).coeff (topDegree h) =
      (currentProduct A s t).coeff (topDegree h) := by
  cases b with
  | zero => omega
  | succ b =>
    rw [currentProduct_succ, currentProduct_succ]
    exact matrix_coeff_mul_congr_top (he 0)
      (currentProduct_coeffBelow _ _ (fun a => he a.succ))
      (hJ 0) (hA 0) (currentProduct_zeroConstant (by omega) _ (fun a => hJ a.succ))
      (currentProduct_zeroConstant (by omega) _ (fun a => hA a.succ)) s t

theorem matrixCoeffBelow_of_proper {A B : ColorMatrix K h}
    (he : ProperSquarefreeCoefficients A B) (hA : ZeroConstant A) (hB : ZeroConstant B) :
    MatrixCoeffBelow A B := by
  intro s t d hd hdt
  by_cases hd0 : d = 0
  · simp [hd0, hA s t, hB s t]
  · exact he s t d hd hd0 hdt

/-- Generic arbitrary-current adapter: only their actual zero constants and
proper squarefree entry coefficients are required. Full-top and repeated-power
coefficients are deliberately unconstrained. -/
theorem arbitrary_current_trace_top_assembly {b : ℕ} (hb : 2 ≤ b)
    (J : Fin b → ColorMatrix K h) (c : Fin b → SlotCoeff K h)
    (hJ : ∀ a, ZeroConstant (J a))
    (hproper : ∀ a, ProperSquarefreeCoefficients (J a) (arcSlot (c a))) :
    (Matrix.trace (currentProduct J)).coeff (topDegree h) =
      ∑ x : Index h b, indexWeight c x := by
  have hA : ∀ a, ZeroConstant (arcSlot (c a)) := fun a => arcSlot_zero_constant (c a)
  have he : ∀ a, MatrixCoeffBelow (J a) (arcSlot (c a)) :=
    fun a => matrixCoeffBelow_of_proper (hproper a) (hJ a) (hA a)
  calc
    (Matrix.trace (currentProduct J)).coeff (topDegree h) =
        (Matrix.trace (slotProduct c)).coeff (topDegree h) := by
      simp only [Matrix.trace, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro s hs
      exact currentProduct_top_congr hb _ _ he hJ hA s s
    _ = _ := actual_trace_top_assembly hb c

/-- Finite linear combinations of actual trace words. This is the algebraic
input for a raw finite source polynomial, without substituting any off-shell
vertex or derivative normalization dictionary. -/
theorem finite_trace_word_assembly {ι : Type*} [Fintype ι]
    (b : ι → ℕ) (hb : ∀ r, 2 ≤ b r) (w : ι → K)
    (J : (r : ι) → Fin (b r) → ColorMatrix K h)
    (c : (r : ι) → Fin (b r) → SlotCoeff K h)
    (hJ : ∀ r a, ZeroConstant (J r a))
    (hproper : ∀ r a, ProperSquarefreeCoefficients (J r a) (arcSlot (c r a))) :
    (∑ r, C (w r) * Matrix.trace (currentProduct (J r))).coeff (topDegree h) =
      ∑ r, w r * ∑ x : Index h (b r), indexWeight (c r) x := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [arbitrary_current_trace_top_assembly (hb r) (J r) (c r) (hJ r) (hproper r)]

end
end YMEYM.CyclicCurrentTraceAssembly20261014
