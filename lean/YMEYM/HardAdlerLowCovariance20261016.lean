import YMEYM.HardAdlerJetProlongation20261016

/-! H, module 3 (cc-physics-20261016). Covariance of the actual second-jet Euler operator and of the
actual SJ-Noether stress of `TwoClosedSecondJetNoether20261014` under a point transformation
`delta phi_b = Q_b(phi)` whose characteristic depends on the undifferentiated fields only.

`prL Qt` is the literal Low-level prolongation
`phi_b ↦ Qt_b`, `v_(b,mu) ↦ sum_c d_c Qt_b v_(c,mu)`,
`w_(b,mu,nu) ↦ sum_c d_c Qt_b w_(c,mu,nu) + sum_(c,d) d_d d_c Qt_b v_(c,mu) v_(d,nu)`.
We PROVE, for an arbitrary Low polynomial `M`:
* `embed (prL Qt M) = prolong Q (embed M)` with `Q = embed ∘ Qt` (`embed_prL`);
* `euler (prL Qt M) a = prolong Q (euler M a) + sum_b (embed d_a Qt_b) * euler M b` (`euler_prL`);
* `stress (prL Qt M) = prolong Q (stress M)` (`stress_prL`);
* the factor-count transfer: if `embed M` has at least `k+1` field factors, then `euler M a` has at
  least `k` and `stress M` at least `k+1` (`euler_atLeast_of_embed`, `stress_atLeast_of_embed`).
No symmetry of `M`, no field equation and no Ward identity is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
open MvPolynomial

namespace YMEYM.ActionHardAdler20261016
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFactorDegree20261014

/-! ## Partial derivatives -/

section PD
variable {R σ : Type*} [CommRing R]

theorem pderiv_pderiv_X (i j x : σ) : pderiv i (pderiv j (X x : MvPolynomial σ R)) = 0 := by
  rw [pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- Partial derivatives of polynomials commute (proved by `C`/add/mul-`X` induction). -/
theorem pderiv_comm' (i j : σ) (f : MvPolynomial σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_pderiv_X, hf]
    ring

theorem sum_mul_pderiv_X [Fintype σ] (F : σ → MvPolynomial σ R) (x : σ) :
    ∑ z, F z * pderiv z (X x : MvPolynomial σ R) = F x := by
  rw [Finset.sum_eq_single x (fun z _ hz => by rw [pderiv_X_of_ne (Ne.symm hz), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h), pderiv_X_self, mul_one]

/-- Commutator of a partial derivative with an arbitrary derivation. -/
theorem pderiv_derivation [Fintype σ] (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (y : σ) (f : MvPolynomial σ R) :
    pderiv y (D f) = D (pderiv y f) + ∑ z, pderiv y (D (X z)) * pderiv z f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add f g hf hg =>
    simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]; ring
  | mul_X f x hf =>
    have hc : D (pderiv y (X x : MvPolynomial σ R)) = 0 := by
      rw [pderiv_X, Pi.single_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact D.map_zero
    have hS : ∑ z, pderiv y (D (X z)) * pderiv z (f * X x) =
        f * pderiv y (D (X x)) + X x * ∑ z, pderiv y (D (X z)) * pderiv z f := by
      have e : ∀ z, pderiv y (D (X z)) * pderiv z (f * X x) =
          f * (pderiv y (D (X z)) * pderiv z (X x)) + X x * (pderiv y (D (X z)) * pderiv z f) := by
        intro z; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl (fun z _ => e z), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_mul_pderiv_X]
    rw [hS]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hc, hf]
    ring

end PD

/-! ## The Low-level prolongation -/

section LowProlong
variable {R A ι : Type*} [CommRing R]
local notation "LL" => Low (R := R) (A := A) (ι := ι)
local notation "J" => Jet (R := R) (A := A) (ι := ι)

/-- The Low first- and second-derivative variables. -/
def xv (a : A) (mu : ι) : LL := X (Sum.inr (Sum.inl (a, mu)))
def xw (a : A) (mu nu : ι) : LL := X (Sum.inr (Sum.inr (a, mu, nu)))
/-- Derivative with respect to the undifferentiated field `phi_a`. -/
def dphi (a : A) (F : LL) : LL := pderiv (Sum.inl a) F
/-- `F` depends on the undifferentiated fields only. -/
def PhiOnly (F : LL) : Prop := ∀ y : (A × ι) ⊕ (A × ι × ι), pderiv (Sum.inr y) F = 0

theorem phiOnly_dphi {F : LL} (hF : PhiOnly F) (c : A) : PhiOnly (dphi c F) := by
  intro y; unfold dphi; rw [pderiv_comm', hF y, map_zero]

theorem pderiv_inl_xv (a c : A) (mu : ι) : pderiv (Sum.inl a) (xv (R := R) c mu) = 0 :=
  pderiv_X_of_ne Sum.inr_ne_inl
theorem pderiv_inl_xw (a c : A) (mu nu : ι) : pderiv (Sum.inl a) (xw (R := R) c mu nu) = 0 :=
  pderiv_X_of_ne Sum.inr_ne_inl

theorem pderiv_phiOnly_mul {F : LL} (hF : PhiOnly F) (y : (A × ι) ⊕ (A × ι × ι)) (G : LL) :
    pderiv (Sum.inr y) (F * G) = F * pderiv (Sum.inr y) G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hF y, mul_zero, add_zero]

@[simp] theorem embed_xv (a : A) (mu : ι) : embed (xv (R := R) a mu) = v a mu := by
  unfold xv; rw [embed_X]; rfl
@[simp] theorem embed_xw (a : A) (mu nu : ι) : embed (xw (R := R) a mu nu) = w a mu nu := by
  unfold xw; rw [embed_X]; rfl

variable [Fintype A]

/-- Generator values of the literal prolongation. -/
def prLgen (Qt : A → LL) : LowVar A ι → LL
  | Sum.inl b => Qt b
  | Sum.inr (Sum.inl (b, mu)) => ∑ c, dphi c (Qt b) * xv c mu
  | Sum.inr (Sum.inr (b, mu, nu)) => ∑ c, dphi c (Qt b) * xw c mu nu +
      ∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv c mu * xv d nu

/-- The literal Low-level prolongation of `delta phi_b = Qt_b`. -/
def prL (Qt : A → LL) : Derivation R LL LL := MvPolynomial.mkDerivation R (prLgen Qt)

@[simp] theorem prL_X (Qt : A → LL) (z : LowVar A ι) : prL Qt (X z) = prLgen Qt z := by
  simp [prL]

/-- Jet characteristic `Q_b = embed Qt_b` and its field derivatives `A_ab = embed (d_a Qt_b)`. -/
abbrev Qj (Qt : A → LL) : A → J := fun b => embed (Qt b)
abbrev Aj (Qt : A → LL) (a : A) : A → J := fun b => embed (dphi a (Qt b))

theorem dphi_prLgen (Qt : A → LL) (a : A) (z : LowVar A ι) :
    dphi a (prLgen Qt z) = prLgen (fun b => dphi a (Qt b)) z := by
  rcases z with b | ⟨b, mu⟩ | ⟨b, mu, nu⟩
  · rfl
  · show pderiv (Sum.inl a) (∑ c, dphi c (Qt b) * xv c mu) = ∑ c, dphi c (dphi a (Qt b)) * xv c mu
    rw [map_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_inl_xv, mul_zero, zero_add, mul_comm]
    unfold dphi; rw [pderiv_comm' (Sum.inl a : LowVar A ι) (Sum.inl c)]
  · show pderiv (Sum.inl a) (∑ c, dphi c (Qt b) * xw c mu nu +
        ∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv c mu * xv d nu) =
      ∑ c, dphi c (dphi a (Qt b)) * xw c mu nu +
        ∑ c, ∑ d, dphi d (dphi c (dphi a (Qt b))) * xv c mu * xv d nu
    rw [map_add, map_sum, map_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro c _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_inl_xw, mul_zero, zero_add, mul_comm]
      unfold dphi; rw [pderiv_comm' (Sum.inl a : LowVar A ι) (Sum.inl c)]
    · apply Finset.sum_congr rfl; intro c _
      rw [map_sum]; apply Finset.sum_congr rfl; intro d _
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_inl_xv, mul_zero, zero_add]
      unfold dphi
      rw [pderiv_comm' (Sum.inl a : LowVar A ι) (Sum.inl d), pderiv_comm' (Sum.inl a : LowVar A ι) (Sum.inl c)]
      ring

variable [Fintype ι]

theorem total_embed_phiOnly {F : LL} (hF : PhiOnly F) (mu : ι) :
    total mu (embed F) = ∑ c, embed (dphi c F) * v c mu := by
  rw [chain_rule, Fintype.sum_sum_type]
  have h2 : ∑ y : (A × ι) ⊕ (A × ι × ι), embed (pderiv (Sum.inr y) F) * total mu (lowJet (Sum.inr y)) = 0 :=
    Finset.sum_eq_zero (fun y _ => by rw [hF y, map_zero, zero_mul])
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro c _
  simp only [lowJet, total_phi, dphi]

theorem embed_prLgen (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (z : LowVar A ι) :
    embed (prLgen Qt z) = prolong (Qj Qt) (lowJet z) := by
  rcases z with b | ⟨b, mu⟩ | ⟨b, mu, nu⟩
  · show embed (Qt b) = prolong (Qj Qt) (X (b, 0))
    rw [prolong_X, totalIdx_zero]
  · show embed (∑ c, dphi c (Qt b) * xv c mu) = prolong (Qj Qt) (X (b, Finsupp.single mu 1))
    rw [prolong_X, totalIdx_single, total_embed_phiOnly (hQ b)]
    simp only [map_sum, map_mul, embed_xv]
  · show embed (∑ c, dphi c (Qt b) * xw c mu nu + ∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv c mu * xv d nu) =
      prolong (Qj Qt) (X (b, Finsupp.single mu 1 + Finsupp.single nu 1))
    rw [prolong_X, totalIdx_add_single, totalIdx_single, total_embed_phiOnly (hQ b), map_sum]
    have hw : ∀ c : A, w (R := R) c nu mu = w c mu nu := fun c => w_symmetric c nu mu
    have hd : ∀ c : A, total nu (embed (dphi c (Qt b))) = ∑ d, embed (dphi d (dphi c (Qt b))) * v d nu :=
      fun c => total_embed_phiOnly (phiOnly_dphi (hQ b) c) nu
    simp only [map_add, map_sum, map_mul, embed_xv, embed_xw, total_mul, total_v, hd, hw,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    refine congrArg (· + _) ?_
    apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring

/-- (V0) The literal Low prolongation is the jet prolongation of `embed`. -/
theorem embed_prL (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) :
    embed (prL Qt M) = prolong (Qj Qt) (embed M) := by
  induction M using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f z hf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hf,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, prL_X, embed_X, embed_prLgen Qt hQ z]

/-- Chain rule of an arbitrary jet derivation through `embed`. -/
theorem derivation_embed (D : Derivation R J J) (M : LL) :
    D (embed M) = ∑ z : LowVar A ι, embed (pderiv z M) * D (lowJet z) := by
  induction M using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f x hf =>
    have hx : ∑ z, embed (pderiv z (X x : LL)) * D (lowJet z) = D (lowJet x) := by
      rw [Finset.sum_eq_single x (fun z _ hz => by rw [pderiv_X_of_ne (Ne.symm hz), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ x) h), pderiv_X_self, map_one, one_mul]
    have e : ∀ z, embed (pderiv z (f * X x)) * D (lowJet z) =
        embed f * (embed (pderiv z (X x)) * D (lowJet z)) + lowJet x * (embed (pderiv z f) * D (lowJet z)) := by
      intro z; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, embed_X]; ring
    rw [Finset.sum_congr rfl (fun z _ => e z), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf, embed_X]

/-- First-variation expansion of a jet prolongation on an embedded Low polynomial. -/
theorem prolong_embed_expand (η : A → J) (M : LL) :
    prolong η (embed M) = ∑ b, lphi M b * η b + ∑ b, ∑ mu, p M b mu * total mu (η b) +
      ∑ b, ∑ mu, ∑ nu, rawQ M b mu nu * total nu (total mu (η b)) := by
  rw [derivation_embed]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lowJet, phi, v, w, prolong_X, totalIdx_zero,
    totalIdx_add_single, totalIdx_single, lphi, p, rawQ]
  ring

/-! ### Derivatives of the prolonged polynomial -/

theorem lphi_prL (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) (a : A) :
    lphi (prL Qt M) a = prolong (Qj Qt) (lphi M a) + prolong (Aj Qt a) (embed M) := by
  have h2 : embed (∑ z, pderiv (Sum.inl a) (prL Qt (X z)) * pderiv z M) = prolong (Aj Qt a) (embed M) := by
    rw [derivation_embed (prolong (Aj Qt a)) M, map_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [map_mul, prL_X, mul_comm]
    change embed (pderiv z M) * embed (dphi a (prLgen Qt z)) = _
    rw [dphi_prLgen, embed_prLgen _ (fun b => phiOnly_dphi (hQ b) a)]
  unfold lphi
  rw [pderiv_derivation (prL Qt) (Sum.inl a) M, map_add, embed_prL Qt hQ, h2]

theorem embed_ite (P : Prop) [Decidable P] (x : LL) :
    embed (if P then x else 0) = if P then embed x else 0 := by
  split_ifs <;> simp

theorem pderiv_v_xv (a c : A) (mu rho : ι) :
    pderiv (Sum.inr (Sum.inl (a, mu)) : LowVar A ι) (xv (R := R) c rho) = if c = a ∧ rho = mu then 1 else 0 := by
  unfold xv
  by_cases h : c = a ∧ rho = mu
  · obtain ⟨rfl, rfl⟩ := h; rw [pderiv_X_self, if_pos ⟨rfl, rfl⟩]
  · rw [pderiv_X_of_ne, if_neg h]
    intro he; apply h; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he; exact he

theorem pderiv_v_xw (a c : A) (mu rho sigma : ι) :
    pderiv (Sum.inr (Sum.inl (a, mu)) : LowVar A ι) (xw (R := R) c rho sigma) = 0 :=
  pderiv_X_of_ne (by simp)

theorem pderiv_w_xv (a c : A) (mu rho sigma : ι) :
    pderiv (Sum.inr (Sum.inr (a, mu, rho)) : LowVar A ι) (xv (R := R) c sigma) = 0 :=
  pderiv_X_of_ne (by simp)

theorem pderiv_w_xw (a c : A) (mu rho mu' rho' : ι) :
    pderiv (Sum.inr (Sum.inr (a, mu, rho)) : LowVar A ι) (xw (R := R) c mu' rho') =
      if c = a ∧ mu' = mu ∧ rho' = rho then 1 else 0 := by
  unfold xw
  by_cases h : c = a ∧ mu' = mu ∧ rho' = rho
  · obtain ⟨rfl, rfl, rfl⟩ := h; rw [pderiv_X_self, if_pos ⟨rfl, rfl, rfl⟩]
  · rw [pderiv_X_of_ne, if_neg h]
    intro he; apply h; simp only [Sum.inr.injEq, Prod.mk.injEq] at he; exact he

theorem sum_sum_ite_right (P : Prop) (f : A → A → J) (a : A) :
    (∑ c, ∑ d, if d = a ∧ P then f c d else 0) = if P then ∑ c, f c a else 0 := by
  by_cases hP : P <;> simp [hP]

theorem sum_sum_ite_left (P : Prop) (f : A → A → J) (a : A) :
    (∑ c, ∑ d, if c = a ∧ P then f c d else 0) = if P then ∑ d, f a d else 0 := by
  by_cases hP : P <;> simp [hP]

/-- Generator derivatives with respect to a first-derivative variable. -/
theorem pv_gen_inl (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (mu : ι) (b : A) :
    pderiv (Sum.inr (Sum.inl (a, mu))) (prLgen Qt (Sum.inl b)) = 0 := hQ b _

theorem pv_gen_v (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (mu : ι) (b : A) (nu : ι) :
    embed (pderiv (Sum.inr (Sum.inl (a, mu))) (prLgen Qt (Sum.inr (Sum.inl (b, nu))))) =
      if nu = mu then Aj Qt a b else 0 := by
  show embed (pderiv (Sum.inr (Sum.inl (a, mu))) (∑ c, dphi c (Qt b) * xv c nu)) = _
  rw [map_sum, map_sum]
  have e : ∀ c, embed (pderiv (Sum.inr (Sum.inl (a, mu))) (dphi c (Qt b) * xv (R := R) c nu)) =
      if c = a ∧ nu = mu then embed (dphi c (Qt b)) else 0 := by
    intro c
    rw [pderiv_phiOnly_mul (phiOnly_dphi (hQ b) c), pderiv_v_xv]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun c _ => e c)]
  by_cases h : nu = mu <;> simp [h]

theorem pv_gen_w (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (mu : ι) (b : A) (rho sigma : ι) :
    embed (pderiv (Sum.inr (Sum.inl (a, mu))) (prLgen Qt (Sum.inr (Sum.inr (b, rho, sigma))))) =
      (if rho = mu then total sigma (Aj Qt a b) else 0) + (if sigma = mu then total rho (Aj Qt a b) else 0) := by
  show embed (pderiv (Sum.inr (Sum.inl (a, mu))) (∑ c, dphi c (Qt b) * xw c rho sigma +
      ∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv c rho * xv d sigma)) = _
  have h1 : pderiv (Sum.inr (Sum.inl (a, mu))) (∑ c, dphi c (Qt b) * xw (R := R) c rho sigma) = 0 := by
    rw [map_sum]; apply Finset.sum_eq_zero; intro c _
    rw [pderiv_phiOnly_mul (phiOnly_dphi (hQ b) c), pderiv_v_xw, mul_zero]
  have h2 : ∀ c d : A, embed (pderiv (Sum.inr (Sum.inl (a, mu)))
      (dphi d (dphi c (Qt b)) * xv (R := R) c rho * xv d sigma)) =
      (if d = a ∧ sigma = mu then embed (dphi d (dphi c (Qt b))) * v c rho else 0) +
      (if c = a ∧ rho = mu then embed (dphi d (dphi c (Qt b))) * v d sigma else 0) := by
    intro c d
    rw [mul_assoc, pderiv_phiOnly_mul (phiOnly_dphi (phiOnly_dphi (hQ b) c) d), Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, pderiv_v_xv, pderiv_v_xv]
    split_ifs <;> simp [mul_add]
  rw [map_add, h1, zero_add, map_sum]
  simp only [map_sum, h2, Finset.sum_add_distrib, sum_sum_ite_right, sum_sum_ite_left]
  have hA1 : ∑ c, embed (dphi a (dphi c (Qt b))) * v c rho = total rho (Aj Qt a b) := by
    rw [total_embed_phiOnly (phiOnly_dphi (hQ b) a)]
    apply Finset.sum_congr rfl; intro c _
    rw [show dphi a (dphi c (Qt b)) = dphi c (dphi a (Qt b)) from pderiv_comm' _ _ _]
  have hA2 : ∑ d, embed (dphi d (dphi a (Qt b))) * v d sigma = total sigma (Aj Qt a b) :=
    (total_embed_phiOnly (phiOnly_dphi (hQ b) a) sigma).symm
  rw [hA1, hA2, add_comm]

/-- Generator derivatives with respect to a second-derivative variable. -/
theorem pw_gen_v (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (mu rho : ι) (b : A) (nu : ι) :
    pderiv (Sum.inr (Sum.inr (a, mu, rho))) (prLgen Qt (Sum.inr (Sum.inl (b, nu)))) = 0 := by
  show pderiv (Sum.inr (Sum.inr (a, mu, rho))) (∑ c, dphi c (Qt b) * xv c nu) = 0
  rw [map_sum]; apply Finset.sum_eq_zero; intro c _
  rw [pderiv_phiOnly_mul (phiOnly_dphi (hQ b) c), pderiv_w_xv, mul_zero]

theorem pw_gen_w (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (mu rho : ι) (b : A) (mu' rho' : ι) :
    embed (pderiv (Sum.inr (Sum.inr (a, mu, rho))) (prLgen Qt (Sum.inr (Sum.inr (b, mu', rho'))))) =
      if mu' = mu ∧ rho' = rho then Aj Qt a b else 0 := by
  show embed (pderiv (Sum.inr (Sum.inr (a, mu, rho))) (∑ c, dphi c (Qt b) * xw c mu' rho' +
      ∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv c mu' * xv d rho')) = _
  have h2 : pderiv (Sum.inr (Sum.inr (a, mu, rho)))
      (∑ c, ∑ d, dphi d (dphi c (Qt b)) * xv (R := R) c mu' * xv d rho') = 0 := by
    rw [map_sum]; apply Finset.sum_eq_zero; intro c _
    rw [map_sum]; apply Finset.sum_eq_zero; intro d _
    rw [mul_assoc, pderiv_phiOnly_mul (phiOnly_dphi (phiOnly_dphi (hQ b) c) d), Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, pderiv_w_xv, pderiv_w_xv, mul_zero, mul_zero, add_zero, mul_zero]
  rw [map_add, h2, add_zero, map_sum, map_sum]
  have e : ∀ c, embed (pderiv (Sum.inr (Sum.inr (a, mu, rho))) (dphi c (Qt b) * xw (R := R) c mu' rho')) =
      if c = a ∧ (mu' = mu ∧ rho' = rho) then embed (dphi c (Qt b)) else 0 := by
    intro c
    rw [pderiv_phiOnly_mul (phiOnly_dphi (hQ b) c), pderiv_w_xw]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun c _ => e c)]
  by_cases h : mu' = mu ∧ rho' = rho <;> simp [h]

/-! ### First and second derivative coefficients of the prolonged polynomial -/

theorem sum_lowVar (F : LowVar A ι → J) :
    ∑ z, F z = ∑ b, F (Sum.inl b) + ∑ b, ∑ nu, F (Sum.inr (Sum.inl (b, nu))) +
      ∑ b, ∑ rho, ∑ sigma, F (Sum.inr (Sum.inr (b, rho, sigma))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

theorem p_prL (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) (a : A) (mu : ι) :
    p (prL Qt M) a mu = prolong (Qj Qt) (p M a mu) + ∑ b, Aj Qt a b * p M b mu +
      ∑ b, ∑ sigma, total sigma (Aj Qt a b) * rawQ M b mu sigma +
      ∑ b, ∑ rho, total rho (Aj Qt a b) * rawQ M b rho mu := by
  unfold p rawQ
  have h0 : ∑ b, embed (pderiv (Sum.inr (Sum.inl (a, mu))) (prL Qt (X (Sum.inl b))) *
      pderiv (Sum.inl b) M) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [map_mul, prL_X, pv_gen_inl Qt hQ, map_zero, zero_mul]
  have h1 : ∑ b, ∑ nu, embed (pderiv (Sum.inr (Sum.inl (a, mu))) (prL Qt (X (Sum.inr (Sum.inl (b, nu))))) *
      pderiv (Sum.inr (Sum.inl (b, nu))) M) = ∑ b, Aj Qt a b * embed (pderiv (Sum.inr (Sum.inl (b, mu))) M) := by
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single mu]
    · rw [map_mul, prL_X, pv_gen_v Qt hQ, if_pos rfl]
    · intro nu _ hnu; rw [map_mul, prL_X, pv_gen_v Qt hQ, if_neg hnu, zero_mul]
    · intro h; exact absurd (Finset.mem_univ mu) h
  have h2 : ∑ b, ∑ rho, ∑ sigma, embed (pderiv (Sum.inr (Sum.inl (a, mu)))
      (prL Qt (X (Sum.inr (Sum.inr (b, rho, sigma))))) * pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) =
      ∑ b, ∑ sigma, total sigma (Aj Qt a b) * embed (pderiv (Sum.inr (Sum.inr (b, mu, sigma))) M) +
      ∑ b, ∑ rho, total rho (Aj Qt a b) * embed (pderiv (Sum.inr (Sum.inr (b, rho, mu))) M) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    have e : ∀ rho sigma, embed (pderiv (Sum.inr (Sum.inl (a, mu)))
        (prL Qt (X (Sum.inr (Sum.inr (b, rho, sigma))))) * pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) =
        (if rho = mu then total sigma (Aj Qt a b) * embed (pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) else 0) +
        (if sigma = mu then total rho (Aj Qt a b) * embed (pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) else 0) := by
      intro rho sigma
      rw [map_mul, prL_X, pv_gen_w Qt hQ, add_mul, ite_mul, ite_mul, zero_mul]
    simp only [e, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_eq_single mu]
      · apply Finset.sum_congr rfl; intro sigma _; rw [if_pos rfl]
      · intro rho _ hr; apply Finset.sum_eq_zero; intro sigma _; rw [if_neg hr]
      · intro h; exact absurd (Finset.mem_univ mu) h
    · apply Finset.sum_congr rfl; intro rho _
      rw [Finset.sum_ite_eq' Finset.univ mu, if_pos (Finset.mem_univ mu)]
  rw [pderiv_derivation (prL Qt) _ M, map_add, embed_prL Qt hQ, map_sum]
  simp only [sum_lowVar]
  rw [h0, h1, h2, zero_add]
  ring

theorem rawQ_prL (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) (a : A) (mu rho : ι) :
    rawQ (prL Qt M) a mu rho = prolong (Qj Qt) (rawQ M a mu rho) + ∑ b, Aj Qt a b * rawQ M b mu rho := by
  unfold rawQ
  have h0 : ∑ b, embed (pderiv (Sum.inr (Sum.inr (a, mu, rho))) (prL Qt (X (Sum.inl b))) *
      pderiv (Sum.inl b) M) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [map_mul, prL_X, show pderiv (Sum.inr (Sum.inr (a, mu, rho))) (prLgen Qt (Sum.inl b)) = 0 from hQ b _,
      map_zero, zero_mul]
  have h1 : ∑ b, ∑ nu, embed (pderiv (Sum.inr (Sum.inr (a, mu, rho))) (prL Qt (X (Sum.inr (Sum.inl (b, nu))))) *
      pderiv (Sum.inr (Sum.inl (b, nu))) M) = 0 := by
    apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro nu _
    rw [map_mul, prL_X, pw_gen_v Qt hQ, map_zero, zero_mul]
  have h2 : ∑ b, ∑ mu', ∑ rho', embed (pderiv (Sum.inr (Sum.inr (a, mu, rho)))
      (prL Qt (X (Sum.inr (Sum.inr (b, mu', rho'))))) * pderiv (Sum.inr (Sum.inr (b, mu', rho'))) M) =
      ∑ b, Aj Qt a b * embed (pderiv (Sum.inr (Sum.inr (b, mu, rho))) M) := by
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single mu]
    · rw [Finset.sum_eq_single rho]
      · rw [map_mul, prL_X, pw_gen_w Qt hQ, if_pos ⟨rfl, rfl⟩]
      · intro rho' _ hr; rw [map_mul, prL_X, pw_gen_w Qt hQ, if_neg (fun h => hr h.2), zero_mul]
      · intro h; exact absurd (Finset.mem_univ rho) h
    · intro mu' _ hm; apply Finset.sum_eq_zero; intro rho' _
      rw [map_mul, prL_X, pw_gen_w Qt hQ, if_neg (fun h => hm h.1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ mu) h
  rw [pderiv_derivation (prL Qt) _ M, map_add, embed_prL Qt hQ, map_sum]
  simp only [sum_lowVar]
  rw [h0, h1, h2, zero_add, zero_add]

/-- The prolongation of a constant multiple. -/
theorem prolong_C_mul (η : A → J) (r : R) (G : J) : prolong η (C r * G) = C r * prolong η G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.derivation_C, mul_zero, add_zero]

theorem q_prL (half : R) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) (a : A) (mu rho : ι) :
    q half (prL Qt M) a mu rho = prolong (Qj Qt) (q half M a mu rho) + ∑ b, Aj Qt a b * q half M b mu rho := by
  unfold q
  rw [rawQ_prL Qt hQ, rawQ_prL Qt hQ, prolong_C_mul, map_add]
  have e2 : ∑ b, Aj Qt a b * (C half * (rawQ M b mu rho + rawQ M b rho mu)) =
      C half * (∑ b, Aj Qt a b * rawQ M b mu rho) + C half * (∑ b, Aj Qt a b * rawQ M b rho mu) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _; ring
  rw [e2]; ring

theorem two_q (half : R) (hhalf : 2 * half = 1) (M : LL) (b : A) (mu sigma : ι) :
    rawQ M b mu sigma + rawQ M b sigma mu = 2 * q half M b mu sigma := by
  have h2 : (2 : J) * C half = 1 := by rw [← map_ofNat C 2, ← map_mul, hhalf, map_one]
  rw [q, ← mul_assoc, h2, one_mul]

theorem momentum_prL (half : R) (hhalf : 2 * half = 1) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL)
    (a : A) (mu : ι) :
    momentum half (prL Qt M) a mu = prolong (Qj Qt) (momentum half M a mu) +
      ∑ b, Aj Qt a b * momentum half M b mu + ∑ b, ∑ sigma, total sigma (Aj Qt a b) * q half M b mu sigma := by
  have hr : (∑ b, ∑ sigma, total sigma (Aj Qt a b) * rawQ M b mu sigma) +
      (∑ b, ∑ rho, total rho (Aj Qt a b) * rawQ M b rho mu) =
      2 * ∑ b, ∑ sigma, total sigma (Aj Qt a b) * q half M b mu sigma := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro sigma _
    rw [← mul_add, two_q half hhalf]; ring
  have hq : ∀ rho, total rho (q half (prL Qt M) a mu rho) = prolong (Qj Qt) (total rho (q half M a mu rho)) +
      ∑ b, (total rho (Aj Qt a b) * q half M b mu rho + Aj Qt a b * total rho (q half M b mu rho)) := by
    intro rho
    rw [q_prL half Qt hQ, map_add, ← prolong_total, map_sum]
    simp only [total_mul]
  have hs : ∑ rho, ∑ b, (total rho (Aj Qt a b) * q half M b mu rho + Aj Qt a b * total rho (q half M b mu rho)) =
      ∑ b, ∑ sigma, total sigma (Aj Qt a b) * q half M b mu sigma +
        ∑ b, Aj Qt a b * ∑ rho, total rho (q half M b mu rho) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  unfold momentum
  rw [p_prL Qt hQ, Finset.sum_congr rfl (fun rho _ => hq rho), Finset.sum_add_distrib, hs, map_sub, map_sum]
  have hm : ∑ b, Aj Qt a b * (p M b mu - ∑ rho, total rho (q half M b mu rho)) =
      ∑ b, Aj Qt a b * p M b mu - ∑ b, Aj Qt a b * ∑ rho, total rho (q half M b mu rho) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
  rw [hm]
  linear_combination hr


/-! ### (V1) Euler covariance -/

/-- `euler (prL Qt M) a = prolong Q (euler M a) + sum_b (embed d_a Qt_b) * euler M b`. -/
theorem euler_prL (half : R) (hhalf : 2 * half = 1) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL)
    (a : A) :
    euler half (prL Qt M) a = prolong (Qj Qt) (euler half M a) + ∑ b, Aj Qt a b * euler half M b := by
  have hT : ∀ mu, total mu (momentum half (prL Qt M) a mu) =
      prolong (Qj Qt) (total mu (momentum half M a mu)) +
      ∑ b, (total mu (Aj Qt a b) * momentum half M b mu + Aj Qt a b * total mu (momentum half M b mu)) +
      ∑ b, ∑ sigma, (total mu (total sigma (Aj Qt a b)) * q half M b mu sigma +
        total sigma (Aj Qt a b) * total mu (q half M b mu sigma)) := by
    intro mu
    rw [momentum_prL half hhalf Qt hQ]
    simp only [map_add, map_sum, total_mul, ← prolong_total]
  have hL : ∑ b, lphi M b * Aj Qt a b = ∑ b, Aj Qt a b * lphi M b :=
    Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  have hM2 : ∑ mu, ∑ b, Aj Qt a b * total mu (momentum half M b mu) =
      ∑ b, Aj Qt a b * ∑ mu, total mu (momentum half M b mu) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
  have hM1 : ∑ mu, ∑ b, total mu (Aj Qt a b) * momentum half M b mu =
      ∑ b, ∑ mu, p M b mu * total mu (Aj Qt a b) -
        ∑ mu, ∑ b, ∑ rho, total mu (Aj Qt a b) * total rho (q half M b mu rho) := by
    have e : ∀ mu b, total mu (Aj Qt a b) * momentum half M b mu = p M b mu * total mu (Aj Qt a b) -
        ∑ rho, total mu (Aj Qt a b) * total rho (q half M b mu rho) := by
      intro mu b; rw [momentum, mul_sub, Finset.mul_sum, mul_comm]
    simp only [e, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun mu b => p M b mu * total mu (Aj Qt a b))]
  have hE : ∑ b, ∑ mu, ∑ nu, rawQ M b mu nu * total nu (total mu (Aj Qt a b)) =
      ∑ mu, ∑ b, ∑ sigma, total mu (total sigma (Aj Qt a b)) * q half M b mu sigma := by
    have h1 : ∀ b, ∑ mu, ∑ nu, rawQ M b mu nu * total nu (total mu (Aj Qt a b)) =
        ∑ mu, ∑ nu, q half M b mu nu * total nu (total mu (Aj Qt a b)) := by
      intro b
      unfold q
      exact (symmetrized_contraction half hhalf (fun mu nu => rawQ M b mu nu)
        (fun mu nu => total nu (total mu (Aj Qt a b))) (fun mu nu => total_commute nu mu _)).symm
    rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro mu _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro sigma _
    rw [total_commute sigma mu, mul_comm]
  have hN : ∑ mu, ∑ b, ∑ sigma, total sigma (Aj Qt a b) * total mu (q half M b mu sigma) =
      ∑ mu, ∑ b, ∑ rho, total mu (Aj Qt a b) * total rho (q half M b mu rho) := by
    have e : ∀ mu b sigma, total sigma (Aj Qt a b) * total mu (q half M b mu sigma) =
        total sigma (Aj Qt a b) * total mu (q half M b sigma mu) := by
      intro mu b sigma; rw [q_symmetric]
    rw [Finset.sum_congr rfl (fun mu _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
      (fun sigma _ => e mu b sigma)))]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
  have hR : ∑ b, Aj Qt a b * (lphi M b - ∑ mu, total mu (momentum half M b mu)) =
      ∑ b, Aj Qt a b * lphi M b - ∑ b, Aj Qt a b * ∑ mu, total mu (momentum half M b mu) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
  unfold euler
  rw [lphi_prL Qt hQ, prolong_embed_expand, Finset.sum_congr rfl (fun mu _ => hT mu)]
  simp only [Finset.sum_add_distrib]
  rw [map_sub, map_sum, hR]
  linear_combination hL - hM1 + hE - hM2 - hN

/-! ### (V2) Stress covariance -/

theorem prolong_v (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (nu : ι) :
    prolong (Qj Qt) (v a nu) = ∑ c, Aj Qt c a * v c nu := by
  rw [v, prolong_X, totalIdx_single, total_embed_phiOnly (hQ a)]

theorem prolong_w (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (a : A) (rho nu : ι) :
    prolong (Qj Qt) (w a rho nu) = ∑ c, (total rho (Aj Qt c a) * v c nu + Aj Qt c a * w c rho nu) := by
  rw [w, prolong_X, totalIdx_add_single, totalIdx_single, total_commute, total_embed_phiOnly (hQ a), map_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [total_mul, total_v]

theorem prolong_raisedV (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (g : ι → ι → R) (a : A) (rho : ι) :
    prolong (Qj Qt) (raisedV g a rho) = ∑ c, Aj Qt c a * raisedV g c rho := by
  unfold raisedV
  simp only [map_sum, prolong_C_mul, prolong_v Qt hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro sigma _; ring

/-- Exchange of the field-derivative matrix between two contracted factors. -/
theorem sum_swap_A (Qt : A → LL) (F G : A → J) :
    ∑ a, (∑ b, Aj Qt a b * F b) * G a = ∑ a, F a * ∑ c, Aj Qt c a * G c := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring

theorem improvement_prL (half : R) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL) (g : ι → ι → R)
    (rho mu nu : ι) :
    improvement half (prL Qt M) g rho mu nu = prolong (Qj Qt) (improvement half M g rho mu nu) := by
  unfold improvement
  simp only [map_sum, map_sub, Derivation.leibniz, smul_eq_mul, q_prL half Qt hQ, prolong_raisedV Qt hQ, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : ∑ a, (∑ b, Aj Qt a b * q half M b mu nu) * raisedV g a rho =
      ∑ a, q half M a mu nu * ∑ c, Aj Qt c a * raisedV g c rho := sum_swap_A Qt _ _
  have s2 : ∑ a, (∑ b, Aj Qt a b * q half M b rho nu) * raisedV g a mu =
      ∑ a, q half M a rho nu * ∑ c, Aj Qt c a * raisedV g c mu := sum_swap_A Qt _ _
  have e : ∀ (x y : ι), ∑ a, raisedV g a x * prolong (Qj Qt) (q half M a y nu) =
      ∑ a, prolong (Qj Qt) (q half M a y nu) * raisedV g a x :=
    fun x y => Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [s1, s2, e rho mu, e mu rho]
  ring

theorem canonicalMixed_prL (half : R) (hhalf : 2 * half = 1) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL)
    (mu nu : ι) :
    canonicalMixed half (prL Qt M) mu nu = prolong (Qj Qt) (canonicalMixed half M mu nu) := by
  have hite : prolong (Qj Qt) (if mu = nu then embed M else 0) = if mu = nu then embed (prL Qt M) else 0 := by
    split_ifs
    · rw [embed_prL Qt hQ]
    · exact (prolong (Qj Qt)).map_zero
  have hflow : ∑ a, flow half (prL Qt M) a mu nu = prolong (Qj Qt) (∑ a, flow half M a mu nu) := by
    have hL : ∀ a, flow half (prL Qt M) a mu nu = prolong (Qj Qt) (momentum half M a mu) * v a nu +
        (∑ b, Aj Qt a b * momentum half M b mu) * v a nu +
        (∑ b, ∑ sigma, total sigma (Aj Qt a b) * q half M b mu sigma) * v a nu +
        ∑ rho, prolong (Qj Qt) (q half M a mu rho) * w a rho nu +
        ∑ rho, (∑ b, Aj Qt a b * q half M b mu rho) * w a rho nu := by
      intro a
      unfold flow
      rw [momentum_prL half hhalf Qt hQ]
      simp only [q_prL half Qt hQ, add_mul, Finset.sum_add_distrib]
      ring
    have hR : ∀ a, prolong (Qj Qt) (flow half M a mu nu) = v a nu * prolong (Qj Qt) (momentum half M a mu) +
        momentum half M a mu * ∑ c, Aj Qt c a * v c nu +
        ∑ rho, w a rho nu * prolong (Qj Qt) (q half M a mu rho) +
        ∑ rho, q half M a mu rho * ∑ c, Aj Qt c a * w c rho nu +
        ∑ rho, q half M a mu rho * ∑ c, total rho (Aj Qt c a) * v c nu := by
      intro a
      unfold flow
      simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, prolong_v Qt hQ, prolong_w Qt hQ,
        Finset.sum_add_distrib, mul_add]
      ring
    have h1 : ∑ a, (∑ b, Aj Qt a b * momentum half M b mu) * v a nu =
        ∑ a, momentum half M a mu * ∑ c, Aj Qt c a * v c nu := sum_swap_A Qt _ _
    have h2 : ∑ a, ∑ rho, (∑ b, Aj Qt a b * q half M b mu rho) * w a rho nu =
        ∑ a, ∑ rho, q half M a mu rho * ∑ c, Aj Qt c a * w c rho nu := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro rho _
      exact sum_swap_A Qt _ _
    have h3 : ∑ a, (∑ b, ∑ sigma, total sigma (Aj Qt a b) * q half M b mu sigma) * v a nu =
        ∑ a, ∑ rho, q half M a mu rho * ∑ c, total rho (Aj Qt c a) * v c nu := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro sigma _
      apply Finset.sum_congr rfl; intro a _
      ring
    have h4 : ∑ a, ∑ rho, prolong (Qj Qt) (q half M a mu rho) * w a rho nu =
        ∑ a, ∑ rho, w a rho nu * prolong (Qj Qt) (q half M a mu rho) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun rho _ => mul_comm _ _))
    have h5 : ∑ a, prolong (Qj Qt) (momentum half M a mu) * v a nu =
        ∑ a, v a nu * prolong (Qj Qt) (momentum half M a mu) :=
      Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    rw [Finset.sum_congr rfl (fun a _ => hL a), map_sum, Finset.sum_congr rfl (fun a _ => hR a)]
    simp only [Finset.sum_add_distrib]
    linear_combination h1 + h2 + h3 + h4 + h5
  unfold canonicalMixed
  rw [map_sub, hite, hflow]

theorem stress_prL (half : R) (hhalf : 2 * half = 1) (Qt : A → LL) (hQ : ∀ b, PhiOnly (Qt b)) (M : LL)
    (g : ι → ι → R) (mu nu : ι) :
    stress half (prL Qt M) g mu nu = prolong (Qj Qt) (stress half M g mu nu) := by
  unfold stress canonicalRaised
  simp only [map_add, map_sum, prolong_C_mul, canonicalMixed_prL half hhalf Qt hQ, improvement_prL half Qt hQ,
    prolong_total]

/-! ### Factor-count transfer through `embed` -/

/-- The jet variable carried by each Low variable. -/
def lowVarJet : LowVar A ι → JetVar A ι
  | Sum.inl a => (a, 0)
  | Sum.inr (Sum.inl (a, mu)) => (a, Finsupp.single mu 1)
  | Sum.inr (Sum.inr (a, mu, nu)) => (a, Finsupp.single mu 1 + Finsupp.single nu 1)

theorem lowJet_eq_X (z : LowVar A ι) : lowJet (R := R) z = X (lowVarJet z) := by
  rcases z with a | ⟨a, mu⟩ | ⟨a, mu, nu⟩ <;> rfl

theorem pderiv_embed_jet (y : JetVar A ι) (M : LL) :
    pderiv y (embed M) = ∑ z : LowVar A ι, if lowVarJet z = y then embed (pderiv z M) else 0 := by
  rw [derivation_embed (pderiv y) M]
  apply Finset.sum_congr rfl; intro z _
  rw [lowJet_eq_X, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem lowVarJet_degree (z : LowVar A ι) :
    YMEYM.PolynomialProperOrder20261014.degree (lowVarJet z).2 =
      match z with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => 2 := by
  rcases z with a | ⟨a, mu⟩ | ⟨a, mu, nu⟩
  · exact YMEYM.PolynomialProperOrder20261014.degree_zero
  · exact YMEYM.PolynomialProperOrder20261014.degree_single mu 1
  · show YMEYM.PolynomialProperOrder20261014.degree (Finsupp.single mu 1 + Finsupp.single nu 1) = 2
    rw [YMEYM.PolynomialProperOrder20261014.degree_add, YMEYM.PolynomialProperOrder20261014.degree_single,
      YMEYM.PolynomialProperOrder20261014.degree_single]

theorem ne_of_degree {z : LowVar A ι} {y : JetVar A ι} {m n : ℕ}
    (hz : YMEYM.PolynomialProperOrder20261014.degree (lowVarJet z).2 = m)
    (hy : YMEYM.PolynomialProperOrder20261014.degree y.2 = n) (hmn : m ≠ n) : lowVarJet z ≠ y := by
  intro he; rw [he, hy] at hz; exact hmn hz.symm

theorem deg_inl (b : A) : YMEYM.PolynomialProperOrder20261014.degree (lowVarJet (Sum.inl b : LowVar A ι)).2 = 0 :=
  lowVarJet_degree _
theorem deg_v (b : A) (nu : ι) :
    YMEYM.PolynomialProperOrder20261014.degree (lowVarJet (Sum.inr (Sum.inl (b, nu))) : JetVar A ι).2 = 1 :=
  lowVarJet_degree _
theorem deg_w (b : A) (rho sigma : ι) :
    YMEYM.PolynomialProperOrder20261014.degree (lowVarJet (Sum.inr (Sum.inr (b, rho, sigma))) : JetVar A ι).2 = 2 :=
  lowVarJet_degree _
theorem deg_two (mu rho : ι) :
    YMEYM.PolynomialProperOrder20261014.degree (Finsupp.single mu 1 + Finsupp.single rho 1) = 2 := by
  rw [YMEYM.PolynomialProperOrder20261014.degree_add, YMEYM.PolynomialProperOrder20261014.degree_single,
    YMEYM.PolynomialProperOrder20261014.degree_single]

theorem lphi_eq_pderiv (M : LL) (a : A) : lphi M a = pderiv (a, 0) (embed M) := by
  unfold lphi
  rw [pderiv_embed_jet]
  simp only [sum_lowVar]
  have h1 : ∑ b, ∑ nu, (if lowVarJet (Sum.inr (Sum.inl (b, nu)) : LowVar A ι) = (a, (0 : ι →₀ ℕ)) then
      embed (pderiv (Sum.inr (Sum.inl (b, nu))) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro nu _
    rw [if_neg (ne_of_degree (deg_v b nu) YMEYM.PolynomialProperOrder20261014.degree_zero (by omega))]
  have h2 : ∑ b, ∑ rho, ∑ sigma, (if lowVarJet (Sum.inr (Sum.inr (b, rho, sigma)) : LowVar A ι) = (a, (0 : ι →₀ ℕ))
      then embed (pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro rho _; apply Finset.sum_eq_zero
    intro sigma _
    rw [if_neg (ne_of_degree (deg_w b rho sigma) YMEYM.PolynomialProperOrder20261014.degree_zero (by omega))]
  rw [h1, h2, add_zero, add_zero, Finset.sum_eq_single a]
  · rw [if_pos (show lowVarJet (Sum.inl a : LowVar A ι) = (a, 0) from rfl)]
  · intro b _ hb; rw [if_neg]; intro he; exact hb (Prod.ext_iff.mp he).1
  · intro h; exact absurd (Finset.mem_univ a) h

theorem p_eq_pderiv (M : LL) (a : A) (mu : ι) : p M a mu = pderiv (a, Finsupp.single mu 1) (embed M) := by
  unfold p
  rw [pderiv_embed_jet]
  simp only [sum_lowVar]
  have h0 : ∑ b, (if lowVarJet (Sum.inl b : LowVar A ι) = (a, Finsupp.single mu 1) then
      embed (pderiv (Sum.inl b) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg (ne_of_degree (deg_inl b) (YMEYM.PolynomialProperOrder20261014.degree_single mu 1) (by omega))]
  have h2 : ∑ b, ∑ rho, ∑ sigma, (if lowVarJet (Sum.inr (Sum.inr (b, rho, sigma)) : LowVar A ι) =
      (a, Finsupp.single mu 1) then embed (pderiv (Sum.inr (Sum.inr (b, rho, sigma))) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro rho _; apply Finset.sum_eq_zero
    intro sigma _
    rw [if_neg (ne_of_degree (deg_w b rho sigma) (YMEYM.PolynomialProperOrder20261014.degree_single mu 1) (by omega))]
  rw [h0, h2, zero_add, add_zero, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single mu]
    · rw [if_pos (show lowVarJet (Sum.inr (Sum.inl (a, mu)) : LowVar A ι) = (a, Finsupp.single mu 1) from rfl)]
    · intro nu _ hnu; rw [if_neg]; intro he
      exact hnu ((Finsupp.single_left_inj one_ne_zero).mp (Prod.ext_iff.mp he).2)
    · intro h; exact absurd (Finset.mem_univ mu) h
  · intro b _ hb; apply Finset.sum_eq_zero; intro nu _; rw [if_neg]; intro he; exact hb (Prod.ext_iff.mp he).1
  · intro h; exact absurd (Finset.mem_univ a) h

theorem single_pair_iff (sigma tau mu rho : ι) :
    Finsupp.single sigma 1 + Finsupp.single tau 1 = Finsupp.single mu 1 + Finsupp.single rho 1 ↔
      (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu) := by
  rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem rawQ_pair_eq_pderiv (M : LL) (a : A) (mu rho : ι) :
    pderiv (a, Finsupp.single mu 1 + Finsupp.single rho 1) (embed M) =
      ∑ sigma, ∑ tau, if (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu) then rawQ M a sigma tau else 0 := by
  rw [pderiv_embed_jet]
  simp only [sum_lowVar]
  have h0 : ∑ b, (if lowVarJet (Sum.inl b : LowVar A ι) = (a, Finsupp.single mu 1 + Finsupp.single rho 1) then
      embed (pderiv (Sum.inl b) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg (ne_of_degree (deg_inl b) (deg_two mu rho) (by omega))]
  have h1 : ∑ b, ∑ nu, (if lowVarJet (Sum.inr (Sum.inl (b, nu)) : LowVar A ι) =
      (a, Finsupp.single mu 1 + Finsupp.single rho 1) then embed (pderiv (Sum.inr (Sum.inl (b, nu))) M) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro nu _
    rw [if_neg (ne_of_degree (deg_v b nu) (deg_two mu rho) (by omega))]
  rw [h0, h1, zero_add, zero_add, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl; intro sigma _; apply Finset.sum_congr rfl; intro tau _
    have hiff : lowVarJet (Sum.inr (Sum.inr (a, sigma, tau)) : LowVar A ι) =
        (a, Finsupp.single mu 1 + Finsupp.single rho 1) ↔ (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu) := by
      rw [← single_pair_iff]
      constructor
      · intro he; exact (Prod.ext_iff.mp he).2
      · intro he; show (a, _) = (a, _); rw [he]
    by_cases hc : (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu)
    · rw [if_pos (hiff.mpr hc), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  · intro b _ hb; apply Finset.sum_eq_zero; intro sigma _; apply Finset.sum_eq_zero; intro tau _
    rw [if_neg]; intro he; exact hb (Prod.ext_iff.mp he).1
  · intro h; exact absurd (Finset.mem_univ a) h

theorem rawQ_pair_atLeast (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) (mu rho : ι) :
    AtLeast k (rawQ M a mu rho + rawQ M a rho mu) := by
  have hd := actual_pderiv_atLeast hM (a, Finsupp.single mu 1 + Finsupp.single rho 1)
  rw [rawQ_pair_eq_pderiv] at hd
  by_cases h : mu = rho
  · rw [← h] at hd ⊢
    have e : (∑ sigma, ∑ tau, if (sigma = mu ∧ tau = mu) ∨ (sigma = mu ∧ tau = mu) then rawQ M a sigma tau else 0) =
        rawQ M a mu mu := by
      rw [Finset.sum_eq_single mu]
      · rw [Finset.sum_eq_single mu]
        · rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        · intro tau _ ht; rw [if_neg]; rintro (h | h) <;> exact ht h.2
        · intro h; exact absurd (Finset.mem_univ mu) h
      · intro sigma _ hs; apply Finset.sum_eq_zero; intro tau _; rw [if_neg]; rintro (h | h) <;> exact hs h.1
      · intro h; exact absurd (Finset.mem_univ mu) h
    rw [e] at hd
    exact atLeast_add hd hd
  · have e : (∑ sigma, ∑ tau, if (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu) then rawQ M a sigma tau else 0) =
        rawQ M a mu rho + rawQ M a rho mu := by
      have hs : ∀ sigma, (∑ tau, if (sigma = mu ∧ tau = rho) ∨ (sigma = rho ∧ tau = mu) then rawQ M a sigma tau else 0) =
          (if sigma = mu then rawQ M a mu rho else 0) + (if sigma = rho then rawQ M a rho mu else 0) := by
        intro sigma
        by_cases h1 : sigma = mu
        · subst h1
          rw [if_pos rfl, if_neg h, add_zero, Finset.sum_eq_single rho]
          · rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
          · intro tau _ ht; rw [if_neg]; rintro (h' | h')
            · exact ht h'.2
            · exact h h'.1
          · intro h'; exact absurd (Finset.mem_univ rho) h'
        · by_cases h2 : sigma = rho
          · subst h2
            rw [if_neg h1, if_pos rfl, zero_add, Finset.sum_eq_single mu]
            · rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
            · intro tau _ ht; rw [if_neg]; rintro (h' | h')
              · exact h1 h'.1
              · exact ht h'.2
            · intro h'; exact absurd (Finset.mem_univ mu) h'
          · rw [if_neg h1, if_neg h2, add_zero]
            apply Finset.sum_eq_zero; intro tau _; rw [if_neg]; rintro (h' | h')
            · exact h1 h'.1
            · exact h2 h'.1
      rw [Finset.sum_congr rfl (fun sigma _ => hs sigma), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    rw [e] at hd
    exact hd

theorem lphi_atLeast_of_embed (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) : AtLeast k (lphi M a) := by
  rw [lphi_eq_pderiv]; exact actual_pderiv_atLeast hM _

theorem p_atLeast_of_embed (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) (mu : ι) :
    AtLeast k (p M a mu) := by
  rw [p_eq_pderiv]; exact actual_pderiv_atLeast hM _

theorem q_atLeast_of_embed (half : R) (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) (mu rho : ι) :
    AtLeast k (q half M a mu rho) := atLeast_scale half (rawQ_pair_atLeast M hM a mu rho)

theorem momentum_atLeast_of_embed (half : R) (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) (mu : ι) :
    AtLeast k (momentum half M a mu) := by
  unfold momentum
  apply atLeast_sub (p_atLeast_of_embed M hM a mu)
  apply atLeast_sum; intro rho _
  exact actual_total_atLeast (q_atLeast_of_embed half M hM a mu rho) rho

/-- If `embed M` has at least `k+1` field factors, every Euler component has at least `k`. -/
theorem euler_atLeast_of_embed (half : R) (M : LL) {k : ℕ} (hM : AtLeast (k + 1) (embed M)) (a : A) :
    AtLeast k (euler half M a) := by
  unfold euler
  apply atLeast_sub (lphi_atLeast_of_embed M hM a)
  apply atLeast_sum; intro mu _
  exact actual_total_atLeast (momentum_atLeast_of_embed half M hM a mu) mu

theorem atLeast_v (a : A) (mu : ι) : AtLeast 1 (v (R := R) a mu) := atLeast_X _
theorem atLeast_w (a : A) (mu nu : ι) : AtLeast 1 (w (R := R) a mu nu) := atLeast_X _

theorem atLeast_raisedV (g : ι → ι → R) (a : A) (rho : ι) : AtLeast 1 (raisedV g a rho) := by
  unfold raisedV
  apply atLeast_sum; intro sigma _
  exact atLeast_scale _ (atLeast_v a sigma)

/-- If `embed M` has at least `k+1` field factors, so has every stress component. -/
theorem stress_atLeast_of_embed (half : R) (M : LL) (g : ι → ι → R) {k : ℕ} (hM : AtLeast (k + 1) (embed M))
    (mu nu : ι) : AtLeast (k + 1) (stress half M g mu nu) := by
  unfold stress canonicalRaised
  apply atLeast_add
  · apply atLeast_sum; intro sigma _
    apply atLeast_scale
    unfold canonicalMixed
    apply atLeast_sub
    · apply atLeast_sum; intro a _
      unfold flow
      apply atLeast_add
      · exact atLeast_mul (momentum_atLeast_of_embed half M hM a mu) (atLeast_v a sigma)
      · apply atLeast_sum; intro rho _
        exact atLeast_mul (q_atLeast_of_embed half M hM a mu rho) (atLeast_w a rho sigma)
    · split_ifs
      · exact hM
      · exact atLeast_zero _
  · apply atLeast_sum; intro rho _
    apply actual_total_atLeast
    unfold improvement
    apply atLeast_sum; intro a _
    apply atLeast_sub
    · exact atLeast_mul (q_atLeast_of_embed half M hM a mu nu) (atLeast_raisedV g a rho)
    · exact atLeast_mul (q_atLeast_of_embed half M hM a rho nu) (atLeast_raisedV g a mu)

end LowProlong
end
end YMEYM.ActionHardAdler20261016
