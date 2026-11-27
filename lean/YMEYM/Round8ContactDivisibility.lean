import YMEYM.Round8SimplePoles
import YMEYM.Round8ChannelPolynomials
import YMEYM.LinearDivisorCriterion255

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275
open scoped BigOperators

theorem channelWord_of_mem_blocks {n : ℕ} {X : List ℕ} (hX : X ∈ blocks n) :
    Residues.ChannelWord n X := by
  obtain ⟨hi, h2, hu⟩ := mem_blocks_iff.mp hX
  refine ⟨hi.sublist.nodup ((List.dropLast_sublist _).nodup List.nodup_range'), ?_, h2, hu⟩
  intro a ha
  have hm := List.mem_range'_1.mp ((List.dropLast_sublist _).subset (hi.subset ha))
  omega

private theorem nonroot_of_mem_blocks {n : ℕ} {X : List ℕ} (hX : X ∈ blocks n) : n ∉ X := by
  intro h
  have hs := (mem_blocks_iff.mp hX).1.subset h
  rw [dropLast_standard] at hs
  have hh := List.mem_range'_1.mp hs
  omega

theorem relPrime_block_polynomials {n : ℕ} {I J : List ℕ} (hn : 4 ≤ n)
    (hI : I ∈ blocks n) (hJ : J ∈ blocks n) (hne : I ≠ J) :
    IsRelPrime (Residues.channelPoly n I) (Residues.channelPoly n J) := by
  have hfin : I.toFinset ≠ J.toFinset := by
    intro h
    have hmem (r : ℕ) : r ∈ I ↔ r ∈ J := by
      rw [← List.mem_toFinset, ← List.mem_toFinset, h]
    obtain ⟨a, l, _, _, _, rfl⟩ := block_shape.mp hI
    obtain ⟨b, m, _, _, _, rfl⟩ := block_shape.mp hJ
    exact hne ((List.pairwise_lt_range' _ (by decide : 0 < 1)).eq_of_mem_iff
      (List.pairwise_lt_range' _ (by decide : 0 < 1)) hmem)
  have hcomp : I.toFinset ≠ Finset.Icc 1 n \ J.toFinset := by
    intro h
    have hnmem : n ∈ Finset.Icc 1 n \ J.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        fun hh => nonroot_of_mem_blocks hJ (List.mem_toFinset.mp hh)⟩
    exact nonroot_of_mem_blocks hI (List.mem_toFinset.mp (h ▸ hnmem))
  obtain ⟨hIn, hIl, hI2, hIu⟩ := channelWord_of_mem_blocks hI
  obtain ⟨hJn, hJl, hJ2, hJu⟩ := channelWord_of_mem_blocks hJ
  obtain ⟨C, C', hC, hC', hr⟩ := Residues.distinctChannelsContract n I J hn hIn hIl hI2 hIu
    hJn hJl hJ2 hJu hfin hcomp
  have h₁ := IsFractionRing.injective (Base n) (Func n)
    (hC.trans (Residues.channelPoly_generic n I).symm)
  have h₂ := IsFractionRing.injective (Base n) (Func n)
    (hC'.trans (Residues.channelPoly_generic n J).symm)
  rwa [← h₁, ← h₂]

theorem pointEval_chart (n : ℕ) (x : Edge n → ℚ) :
    Residues.pointEval n (mappedGram (MvPolynomial.eval x)) (chartLeg ℚ n) = MvPolynomial.eval x := by
  ext e
  · simp [Residues.pointEval]
  · simp only [Residues.pointEval, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, dot_eq_bilin,
      chartLeg_axis, Matrix.toBilin'_single, mappedGram, smallS_free e.property.1 e.property.2]
    ring

private theorem channel_constant (n : ℕ) (I : List ℕ) :
    MvPolynomial.constantCoeff (Residues.channelPoly n I) = 0 := by
  simp only [Residues.channelPoly, twicePair, map_mul, map_sum]
  suffices h : ∀ a b : Axis n, MvPolynomial.constantCoeff (smallS n a b) = 0 by simp [h]
  intro a b
  simp only [smallS]
  split_ifs
  · simp [map_sum]
  · rw [map_sum]
    exact Finset.sum_eq_zero fun e _ => by split_ifs <;> simp

private theorem chartCutPoint {n a l : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l) (hu : l + 2 ≤ n)
    (ha : a + l ≤ n - 1) (x : Edge n → ℚ)
    (he : MvPolynomial.eval x (Residues.channelPoly n (List.range' (a+1) l)) = 0)
    (hreg : ∀ X ∈ (blocks n).erase (List.range' (a+1) l),
      MvPolynomial.eval x (Residues.channelPoly n X) ≠ 0) :
    Residues.CutPoint n (mappedGram (MvPolynomial.eval x)) (chartLeg ℚ n) (List.range' 1 a)
      (List.range' (a+1) l) (List.range' (a+l+1) (n-a-l)) := by
  let G := mappedGram (MvPolynomial.eval x)
  let k := chartLeg ℚ n
  let I := List.range' (a+1) l
  let W := List.range' 1 n
  have hW := standard_append_block n a l (by omega)
  have hnull (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) : dot G (k r) (k r) = 0 := by
    rw [dot_eq_bilin]
    exact chartLeg_null _ hn r hr hrn
  have hsum : mom k W = 0 := by
    apply chartLeg_sum_word_zero _ _ List.nodup_range'
    · intro r
      apply List.mem_range'_1.mpr
      have := r.isLt
      omega
    · apply List.mem_range'_1.mpr
      omega
  have prop_eval (X : List ℕ) :
      MvPolynomial.eval x (Residues.channelPoly n X) = dot G (mom k X) (mom k X) := by
    rw [Residues.map_channelPoly, Residues.prop_dot]
  refine ⟨?_, ?_, by simpa [I] using hl, by simpa [I] using hu, mappedGram_symm _, hnull, hsum, ?_, ?_⟩
  · rw [hW]
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_range', List.length_nil] at hlen
    omega
  · exact (prop_eval I).symm.trans he
  · intro X hi h2 hlen hne
    rw [hW] at hi
    rw [← prop_eval X]
    exact hreg X ((List.mem_erase_of_ne hne).mpr (mem_blocks_iff.mpr ⟨hi,h2,hlen⟩))

theorem residueDivisibility : ResidueDivisibilityContract := by
  intro n i j a l hn h2 hu ha hres
  let I := List.range' (a + 1) l
  let c := Residues.channelPoly n I
  let Q := (((blocks n).erase I).map (Residues.channelPoly n)).prod
  let phi := algebraMap (Base n) (Func n)
  have hI : I ∈ blocks n := block_shape.mpr ⟨a, l, h2, hu, ha, rfl⟩
  have hmapQ : phi Q = (((blocks n).erase I).map (chan n)).prod := by
    simp only [Q, phi, map_list_prod, List.map_map, Function.comp_def, Residues.channelPoly_generic]
    rfl
  have hmul : ((blocks n).map (chan n)).prod = chan n I * phi Q := by
    rw [hmapQ]
    have hp := List.perm_cons_erase hI
    simpa only [List.map_cons, List.prod_cons] using (hp.map (chan n)).prod_eq
  obtain ⟨NY, NC, hY, hC⟩ := simplePoles n i j hn
  let P := NY - (-1)^(n/2) * NC
  have hP : phi P = phi Q * (chan n I * diff n i j) := by
    simp only [P, map_sub, map_mul, map_pow, map_neg, map_one]
    rw [← hY, ← hC, hmul, diff]
    ring
  have hnonzero : c ≠ 0 := Residues.channelPoly_ne_zero (channelWord_of_mem_blocks hI)
  have hdegree : c.totalDegree ≤ 1 := Residues.channel_degree_le n I
  have hconst := channel_constant n I
  have hprime := LinearDivisorCriterion255.prime_of_linear c hdegree hconst hnonzero
  have vanish (x : Edge n → ℚ) (hx : MvPolynomial.aeval x c = 0) :
      MvPolynomial.aeval x (P * Q) = 0 := by
    let ev := MvPolynomial.eval x
    change ev c = 0 at hx
    change ev (P * Q) = 0
    rw [map_mul]
    by_cases hQ : ev Q = 0
    · rw [hQ, mul_zero]
    suffices hP₀ : ev P = 0 by rw [hP₀, zero_mul]
    have hother (X : List ℕ) (hX : X ∈ (blocks n).erase I) : ev (Residues.channelPoly n X) ≠ 0 := by
      intro he
      apply hQ
      simp only [Q, map_list_prod, List.map_map, Function.comp_def]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨X, hX, he⟩)
    have hpt := chartCutPoint hn h2 hu ha x hx hother
    have hzero := hres (Axis n) (mappedGram ev) (chartLeg ℚ n) hpt
    rw [pointEval_chart] at hzero
    change RegularAt ev (chan n I * diff n i j) 0 at hzero
    have hPQ := (regularAt_of_base (ev := ev) Q).mul hzero
    rw [mul_zero, ← hP] at hPQ
    exact regularAt_unique ev (regularAt_of_base (ev := ev) P) hPQ
  have hdvd := LinearDivisorCriterion255.dvd_of_vanish_on_hyperplane c (P * Q)
    hdegree hconst hnonzero vanish
  have hPdiv : c ∣ P := by
    rcases hprime.dvd_mul.mp hdvd with hh | hh
    · exact hh
    exfalso
    obtain ⟨aPoly, haPoly, hdiv⟩ := hprime.dvd_prod_iff.mp hh
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp haPoly
    have hXne : X ≠ I := fun h => by
      subst X
      exact (blocks_nodup n).not_mem_erase hX
    have hX' := List.mem_of_mem_erase hX
    exact hprime.not_isUnit ((relPrime_block_polynomials hn hI hX' (Ne.symm hXne)) (dvd_refl _) hdiv)
  obtain ⟨A, hA⟩ := hPdiv
  have hc : phi c = chan n I := Residues.channelPoly_generic n I
  have hnonzero' : chan n I ≠ 0 := by
    rw [← hc, map_ne_zero_iff _ (IsFractionRing.injective (Base n) (Func n))]
    exact hnonzero
  refine ⟨A, ?_⟩
  rw [← hmapQ]
  apply mul_left_cancel₀ hnonzero'
  rw [← hc, ← map_mul, ← hA, hP, hc]
  ring

#print axioms residueDivisibility

end
end PionProjection.Contact
