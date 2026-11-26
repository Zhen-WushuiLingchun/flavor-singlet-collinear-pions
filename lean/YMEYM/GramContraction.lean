import YMEYM.GramColumn
import YMEYM.ConstrainedGramMetric

/-!
# R2, the shell-ideal transport and the low-degree Gram contraction

With the actual extraction operator `extract C` and `θ = theta 1` (identity metric,
`θ t_{ij} = Σ_μ x_{iμ} x_{jμ}`) we prove, from R1 (`GramColumn.extract_X_mul_X_mul`) alone:

* `extract_theta_X_mul : E_C(θ(t_p) g) = t_p · Σ_{μ∈C} E_{C∖μ}(g)` for every `g`;
* **R2** `extract_theta : E_C(θ f) = (|C|)! • homogeneousPiece |C| f` for every `f` (monomial
  induction on the degree; diagonals, repeated factors, `C = ∅`, degree ≠ |C| all included);
* `extract_theta_shellLinear_mul : E_C(θ(ℓ) h) = ℓ · Σ_{μ∈C} E_{C∖μ}(h)` for the actual generators
  `ℓ = shellLinear o`, hence `extract_mem_linearShellIdeal : θ f ∈ shellIdeal 1 → E_C(θ f) ∈ L`;
* **contraction** `contraction : f.totalDegree ≤ |σ| → θ f ∈ shellIdeal 1 → f ∈ linearShellIdeal`
  (choose `|C| = d`, invert `d!` in characteristic zero, sum the homogeneous pieces);
* **assembly** with the read-only transfer modules: `actual_contraction` for every symmetric
  nondegenerate `G` (via `ConstrainedGramMetric.actual_to_identity`), and the low-degree
  injectivity of the actual constrained map `ConstrainedGramActual.constrained G hs` on
  representatives of total degree `≤ |σ|` (`constrained_eq_zero_iff_low`).
-/

set_option autoImplicit false

namespace YMEYM.GramContraction

open MvPolynomial YMEYM.ConstrainedGramExtraction YMEYM.GramColumn

variable {K ι σ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]

/-! ### One Gram variable -/

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem entryPair_self (p : UpperPair ι) : entryPair p.1.1 p.1.2 = p := by
  unfold entryPair
  rw [dif_pos p.2]

/-- `E_C(θ(t_p) · g) = t_p · Σ_{μ ∈ C} E_{C∖μ}(g)`. -/
theorem extract_theta_X_mul (C : Finset σ) (p : UpperPair ι)
    (g : Components (K := K) (ι := ι) (σ := σ)) :
    extract C (theta (1 : Matrix σ σ K) (X p) * g) =
      X p * ∑ μ ∈ C, extract (C.erase μ) g := by
  rw [theta_identity_X, Finset.sum_mul, map_sum]
  simp_rw [extract_X_mul_X_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, entry_eq_X, entryPair_self, Finset.mul_sum]

/-! ### R2 on monomials -/

omit [Fintype ι] [Fintype σ] in
theorem pattern_ne_zero_of_nonempty (C : Finset σ) (hC : C.Nonempty) (r : C → UpperPair ι) :
    pattern C r ≠ 0 := by
  obtain ⟨c₀, hc₀⟩ := hC
  intro h0
  have := congrArg (fun d : (ι × σ) →₀ ℕ => d ((r ⟨c₀, hc₀⟩).1.1, c₀)) h0
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  rw [pattern_split C hc₀, Finsupp.add_apply, colExp, Finsupp.add_apply, Finsupp.single_apply,
    if_pos rfl] at this
  omega

theorem extract_C (C : Finset σ) (a : K) :
    extract C (MvPolynomial.C a : Components (K := K) (ι := ι) (σ := σ)) =
      if C.card = 0 then MvPolynomial.C a else 0 := by
  by_cases hC : C = ∅
  · subst hC
    rw [extract_empty, coeff_C, if_pos rfl, if_pos Finset.card_empty]
  · rw [if_neg (by simpa [Finset.card_eq_zero] using hC), extract_apply]
    apply Finset.sum_eq_zero
    intro r _
    rw [coeff_C, if_neg, zero_smul]
    exact fun h => pattern_ne_zero_of_nonempty C (Finset.nonempty_iff_ne_empty.mpr hC) r h.symm

theorem extract_theta_monomial (n : ℕ) :
    ∀ (m : UpperPair ι →₀ ℕ), m.degree = n → ∀ (C : Finset σ) (a : K),
      extract C (theta (1 : Matrix σ σ K) (monomial m a)) =
        if n = C.card then (C.card.factorial : K) • monomial m a else 0 := by
  induction n with
  | zero =>
    intro m hm C a
    rw [Finsupp.degree_eq_zero_iff] at hm
    subst hm
    rw [monomial_zero', algHom_C, MvPolynomial.algebraMap_eq, extract_C]
    by_cases hC : C.card = 0
    · rw [if_pos hC, if_pos hC.symm, hC, Nat.factorial_zero, Nat.cast_one, one_smul]
    · rw [if_neg hC, if_neg (fun h => hC h.symm)]
  | succ n ih =>
    intro m hm C a
    -- pick a variable of positive exponent
    have hne : m ≠ 0 := by
      intro h; rw [h, map_zero] at hm; exact absurd hm (by omega)
    obtain ⟨p, hp⟩ : ∃ p, m p ≠ 0 := by
      by_contra hcon
      exact hne (Finsupp.ext fun p => not_not.mp (fun h => hcon ⟨p, h⟩))
    have hle : Finsupp.single p 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hp)
    set m' := m - Finsupp.single p 1 with hm'
    have hsplit : m = Finsupp.single p 1 + m' := (add_tsub_cancel_of_le hle).symm
    have hdeg : m'.degree = n := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hm] at this
      omega
    rw [hsplit, monomial_single_add, pow_one, map_mul, extract_theta_X_mul]
    simp_rw [ih m' hdeg]
    by_cases hc : n + 1 = C.card
    · rw [if_pos hc]
      have hterm : ∀ μ ∈ C, (if n = (C.erase μ).card then ((C.erase μ).card.factorial : K) •
          monomial m' a else 0) = (n.factorial : K) • monomial m' a := by
        intro μ hμ
        rw [Finset.card_erase_of_mem hμ, ← hc, Nat.add_sub_cancel, if_pos rfl]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← hc, Nat.factorial_succ, Nat.cast_mul,
        mul_smul, ← Nat.cast_smul_eq_nsmul K, mul_smul_comm, mul_smul_comm]
    · rw [if_neg hc]
      have hterm : ∀ μ ∈ C, (if n = (C.erase μ).card then ((C.erase μ).card.factorial : K) •
          monomial m' a else 0) = 0 := by
        intro μ hμ
        rw [Finset.card_erase_of_mem hμ, if_neg]
        have := Finset.card_pos.mpr ⟨μ, hμ⟩
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]

/-! ### R2 for arbitrary `f` -/

/-- **R2**: `E_C(θ f) = |C|! • (homogeneous piece of degree |C| of f)`, for every `f`. -/
theorem extract_theta (C : Finset σ) (f : Gram (K := K) (ι := ι)) :
    extract C (theta (1 : Matrix σ σ K) f) =
      (C.card.factorial : K) • homogeneousPiece C.card f := by
  have hf : theta (1 : Matrix σ σ K) f =
      ∑ m ∈ f.support, theta (1 : Matrix σ σ K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
  rw [hf, map_sum]
  simp_rw [fun m => extract_theta_monomial (σ := σ) m.degree m rfl C (f.coeff m)]
  rw [homogeneousPiece, Finset.smul_sum, Finset.sum_filter]

/-! ### Transport of the shell generators -/

theorem extract_theta_shellLinear_mul (C : Finset σ) (o : Option ι)
    (h : Components (K := K) (ι := ι) (σ := σ)) :
    extract C (theta (1 : Matrix σ σ K) (shellLinear o) * h) =
      shellLinear o * ∑ μ ∈ C, extract (C.erase μ) h := by
  cases o with
  | some i =>
    rw [shellLinear, entry_eq_X, extract_theta_X_mul]
  | none =>
    simp only [shellLinear, map_sum, Finset.sum_mul]
    simp_rw [entry_eq_X, extract_theta_X_mul]

omit [CharZero K] in
theorem identity_symm :
    ∀ x y : σ → K, Matrix.toBilin' (1 : Matrix σ σ K) x y = Matrix.toBilin' 1 y x := by
  intro x y
  simp only [Matrix.toBilin'_apply, Matrix.one_apply]
  simp [mul_comm]

/-- If `θ f` lies in the actual shell ideal (identity metric) then every extraction lies in the
linear shell ideal. -/
theorem extract_mem_linearShellIdeal (C : Finset σ) (f : Gram (K := K) (ι := ι))
    (hf : theta (1 : Matrix σ σ K) f ∈ ConstrainedGramActual.shellIdeal (ι := ι) (1 : Matrix σ σ K)) :
    extract C (theta (1 : Matrix σ σ K) f) ∈ linearShellIdeal (K := K) (ι := ι) := by
  change theta (1 : Matrix σ σ K) f ∈ FixedSumJacobian.ideal (ι := ι) (1 : Matrix σ σ K) 0 at hf
  rw [FixedSumJacobian.ideal, Ideal.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, hc⟩ := hf
  rw [← hc, map_sum]
  refine Ideal.sum_mem _ fun o _ => ?_
  rw [← theta_shellLinear (1 : Matrix σ σ K) identity_symm o, mul_comm,
    extract_theta_shellLinear_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨o, rfl⟩)

/-! ### The low-degree contraction -/

omit [CharZero K] [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem sum_homogeneousPiece (f : Gram (K := K) (ι := ι)) :
    ∑ d ∈ Finset.range (f.totalDegree + 1), homogeneousPiece d f = f := by
  unfold homogeneousPiece
  rw [Finset.sum_fiberwise_of_maps_to (g := Finsupp.degree) (fun m hm => ?_), ← as_sum]
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact le_totalDegree hm

theorem homogeneousPiece_mem (f : Gram (K := K) (ι := ι))
    (hf : theta (1 : Matrix σ σ K) f ∈ ConstrainedGramActual.shellIdeal (ι := ι) (1 : Matrix σ σ K))
    (d : ℕ) (hd : d ≤ Fintype.card σ) :
    homogeneousPiece d f ∈ linearShellIdeal (K := K) (ι := ι) := by
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset σ)) (n := d)
    (by rw [Finset.card_univ]; exact hd)
  have h := extract_mem_linearShellIdeal C f hf
  rw [extract_theta, hC] at h
  have hne : ((d.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have := Ideal.mul_mem_left linearShellIdeal (MvPolynomial.C ((d.factorial : K)⁻¹)) h
  rwa [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at this

/-- **Low-degree contraction**: a Gram polynomial of total degree `≤ |σ|` whose identity-metric
substitution lies in the actual shell ideal lies in the linear shell ideal. -/
theorem contraction (f : Gram (K := K) (ι := ι)) (hdeg : f.totalDegree ≤ Fintype.card σ)
    (hf : theta (1 : Matrix σ σ K) f ∈ ConstrainedGramActual.shellIdeal (ι := ι) (1 : Matrix σ σ K)) :
    f ∈ linearShellIdeal (K := K) (ι := ι) := by
  rw [← sum_homogeneousPiece f]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [Finset.mem_range] at hd
  exact homogeneousPiece_mem f hf d (by omega)

/-! ### Assembly with the actual constrained map -/

section Actual

variable [IsAlgClosed K]

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- Contraction for every symmetric nondegenerate metric, via the isometry to the identity metric
on `Fin |σ|` columns (`ConstrainedGramMetric.actual_to_identity`). -/
theorem actual_contraction (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (f : Gram (K := K) (ι := ι))
    (hdeg : f.totalDegree ≤ Fintype.card σ)
    (hf : theta G f ∈ ConstrainedGramActual.shellIdeal (ι := ι) G) :
    f ∈ linearShellIdeal (K := K) (ι := ι) := by
  rw [ConstrainedGramMetric.actual_to_identity G hs hG f] at hf
  exact contraction f (by rw [Fintype.card_fin]; exact hdeg) hf

/-- Low-degree kernel of the Gram-side constrained map. -/
theorem gramConstrained_eq_zero_iff_low (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft) (f : Gram (K := K) (ι := ι))
    (hdeg : f.totalDegree ≤ Fintype.card σ) :
    ConstrainedGramDictionary.gramConstrained G hs (Ideal.Quotient.mk _ f) = 0 ↔
      Ideal.Quotient.mk (linearShellIdeal (K := K) (ι := ι)) f = 0 := by
  constructor
  · intro h
    change Ideal.Quotient.mk _ (theta G f) = 0 at h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h ⊢
    exact actual_contraction G hs hG f hdeg h
  · intro h
    rw [h, map_zero]

/-- **Low-degree injectivity of the actual constrained map** `R_N → A/J`: a conserved Mandelstam
representative of total degree `≤ |σ|` whose image under the actual component substitution
vanishes is already zero in `R_N`. -/
theorem constrained_eq_zero_iff_low (G : Matrix σ σ K)
    (hs : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hG : (Matrix.toBilin' G).SeparatingLeft)
    (p : ConstrainedGramActual.Mandelstam (K := K) (ι := ι))
    (hdeg : p.totalDegree ≤ Fintype.card σ) :
    ConstrainedGramActual.constrained (ι := ι) G hs (Ideal.Quotient.mk _ p) = 0 ↔
      Ideal.Quotient.mk (ConstrainedGramActual.rowIdeal (K := K) (ν := Option ι)) p = 0 := by
  constructor
  · intro h
    rw [ConstrainedGramDictionary.constrained_via_gram G hs, AlgHom.comp_apply] at h
    change ConstrainedGramDictionary.gramConstrained G hs
      (Ideal.Quotient.mk _ (ConstrainedGramDictionary.toGram p)) = 0 at h
    have h2 := (gramConstrained_eq_zero_iff_low G hs hG _
      ((ConstrainedGramDegree.toGram_degree_le p).trans hdeg)).mp h
    have h3 : ConstrainedGramDictionary.quotientEquiv (K := K) (ι := ι) (Ideal.Quotient.mk _ p) = 0 :=
      h2
    rw [← map_zero (ConstrainedGramDictionary.quotientEquiv (K := K) (ι := ι))] at h3
    exact (ConstrainedGramDictionary.quotientEquiv (K := K) (ι := ι)).injective h3
  · intro h
    rw [h, map_zero]

end Actual

end YMEYM.GramContraction
