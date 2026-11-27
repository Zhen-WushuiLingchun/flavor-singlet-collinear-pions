import YMEYM.Round8Scaling
import YMEYM.Round8Specialization
import YMEYM.Round8ChannelPolynomials

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section
open MvPolynomial YMEYM YMEYM.TensorGenerators275

private def twiceVars {σ : Type*} : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  aeval (fun i => 2 * X i)

private theorem twice_monomial {σ : Type*} (d : σ →₀ ℕ) (r : ℚ) :
    twiceVars (monomial d r) = monomial d ((2 : ℚ)^d.degree * r) := by
  classical
  rw [twiceVars, aeval_monomial, monomial_eq]
  simp only [algebraMap_eq, map_mul, map_pow, map_ofNat, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

private theorem twice_coeff {σ : Type*} (A : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (twiceVars A).coeff d = 2^d.degree * A.coeff d := by
  classical
  calc
    _ = (twiceVars (∑ e ∈ A.support, monomial e (A.coeff e))).coeff d :=
      congrArg (fun B => (twiceVars B).coeff d) A.as_sum
    _ = _ := by
      simp only [map_sum, coeff_sum, twice_monomial, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.mp h, mul_zero]

private theorem degree_of_twice {σ : Type*} (A : MvPolynomial σ ℚ) (h : twiceVars A = 2*A) :
    IsHomogeneous A 1 := by
  intro d hd
  have hv := twice_coeff A d
  rw [h, show (2 : MvPolynomial σ ℚ) = C (2 : ℚ) by exact (map_ofNat C 2).symm, coeff_C_mul] at hv
  have he : (2 : ℚ)^d.degree = (2 : ℚ)^1 := by
    simpa only [pow_one] using mul_right_cancel₀ hd hv.symm
  change Finsupp.weight (fun _ : σ => (1 : ℕ)) d = 1
  rw [← Finsupp.degree_eq_weight_one]
  exact pow_right_injective₀ (by norm_num : 0 < (2 : ℚ)) (by norm_num) he

private theorem scaledEval (n : ℕ) :
    Residues.pointEval n ((2 : Func n) • gram n) (q n) =
      (algebraMap (Base n) (Func n)).comp twiceVars.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (Subsingleton.elim
      ((Residues.pointEval n ((2 : Func n) • gram n) (q n)).comp C)
      (((algebraMap (Base n) (Func n)).comp twiceVars.toRingHom).comp C)) r
  · intro e
    rw [Residues.pointEval, eval₂Hom_X']
    change 2 * dot ((2 : Func n) • gram n) (q n (e.val.1.val+1)) (q n (e.val.2.val+1)) =
      (algebraMap (Base n) (Func n)) (twiceVars (X e))
    rw [dot_scaleMetric, dot_eq_bilin, q_chart, q_chart, chartLeg_axis, chartLeg_axis,
      Matrix.toBilin'_single]
    simp only [twiceVars, aeval_X, map_mul, map_ofNat]
    rw [gram, smallS_free e.2.1 e.2.2]
    ring

/-- A polynomial remainder scales linearly under a common rescaling of the independent
invariants. Comparing monomial coefficients over the rationals gives its degree. -/
theorem linearForm : LinearFormContract := by
  intro n i j A hn hi hin hj hjn hij hA
  let w := List.range' 1 n
  let E := Residues.pointEval n ((2 : Func n) • gram n) (q n)
  let inc := algebraMap (Base n) (Func n)
  have hcons : mom (q n) w = 0 := by
    apply chartLeg_sum_word_zero _ _ List.nodup_range'
    · intro d; have := d.isLt; simp only [List.mem_range'_1]; omega
    · simp only [List.mem_range'_1]; omega
  have hsym : (gram n).IsSymm := mappedGram_symm inc
  have hnull (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ n) :
      dot ((2 : Func n) • gram n) (q n r) (q n r) = 0 := by
    rw [dot_scaleMetric, dot_eq_bilin]
    change 2 * Matrix.toBilin' (mappedGram inc) (chartLeg (Func n) n r) (chartLeg (Func n) n r) = 0
    rw [chartLeg_null inc hn r h₁ h₂, mul_zero]
  have hreg (X : List ℕ) (hx : X <:+: w.dropLast) (h₂ : 2 ≤ X.length) (hl : X.length+2 ≤ n) :
      dot ((2 : Func n) • gram n) (mom (q n) X) (mom (q n) X) ≠ 0 := by
    rw [dot_scaleMetric, dot_eq_bilin]
    apply mul_ne_zero two_ne_zero
    have hs := hx.sublist.trans (List.dropLast_sublist w)
    apply Residues.channel_ne_zero n X (hs.nodup List.nodup_range') _ h₂ hl
    intro r hr; have hr' := List.mem_range'_1.mp (hs.subset hr); omega
  obtain ⟨hY,hC⟩ := specialization (Func n) (Axis n) ((2 : Func n) • gram n) (q n) n i j w
    (List.Perm.refl _) hn (hsym.smul 2) hnull hcons hreg
  have hscaled := scaling (Func n) (Axis n) (gram n) (q n) 2 i j w two_ne_zero
    List.nodup_range' (List.mem_range'_1.mpr (by omega)) (List.mem_range'_1.mpr (by omega)) hij
  rw [hscaled.1] at hY
  rw [hscaled.2] at hC
  have hphase := (regularAt_one (ev := E)).neg.pow (n/2)
  have hd := hY.add ((hphase.mul hC).neg)
  change RegularAt E (rawYM n i j w + -(_ * genericPions n w))
    (2 * rawYM n i j w + -((-1 : Func n)^(n/2) * (2 * genericPions n w))) at hd
  have hval : RegularAt E (inc A) (2 * inc A) := by
    rw [← hA]
    convert hd using 1 <;> unfold diff <;> ring
  have h := regularAt_unique E (regularAt_of_base A) hval
  change (Residues.pointEval n _ _ A) = _ at h
  rw [scaledEval] at h
  apply degree_of_twice
  apply IsFractionRing.injective (Base n) (Func n)
  rw [map_mul, map_ofNat]
  exact h

#print axioms linearForm
end
end PionProjection.Contact
