import YMEYM.FixedSumPrimeSetup

/-!
# Irreducibility of the eliminated polynomial `hpp`

`hpp k = t·H₀ − Σ_i t_i (R − k₂) g_i` is linear in `u_{i₁}`: `hpp k = u_{i₁}·a + b` with
`a = t_{i₁}·ℓ`, `ℓ = r_{i₁}(V − k₁) − (R − k₂) v_{i₁}`. We prove that `a` and `b` are coprime, by
showing that no irreducible factor of `a` — the variables `r_l` (`l ≠ i₁`) and the (irreducible,
linear in `v_{i₀}`) polynomial `ℓ` — divides `b`; each non-divisibility is an explicit
specialisation into `K[X]` with a nonzero coefficient. The transverse coordinate `z_{i₁α}`
(`δ ≠ ∅`, i.e. `D ≥ 5`) and the second index `i₀ ≠ i₁` (`a ≥ 3`) are exactly what these
specialisations use. Hence `hpp k` is irreducible, therefore prime (UFD), and it divides no `r_l`.
-/

set_option autoImplicit false

namespace YMEYM.FixedSumPrimeIrreducible

noncomputable section

open MvPolynomial YMEYM.FixedSumGroebner YMEYM.WittLocalization YMEYM.FixedSumPrimeSetup

variable {K ι δ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

/-! ### A. The linear decomposition of `hpp` in `u_{i₁}` -/

/-- `Σ_{i ≠ i₁} u_i`. -/
def Uer (i₁ : ι) : MvPolynomial (Var ι δ) K := ∑ i ∈ Finset.univ.erase i₁, u i

/-- `Σ_{i ≠ i₀} v_i`. -/
def Ver (i₀ : ι) : MvPolynomial (Var ι δ) K := ∑ i ∈ Finset.univ.erase i₀, v i

def Vs : MvPolynomial (Var ι δ) K := ∑ i : ι, v i

/-- `H₀` with `u_{i₁}` removed. -/
def H0er (i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  (C (k (Sum.inl 0)) - Uer i₁) * (C (k (Sum.inl 1)) - Vs) +
    (C (k (Sum.inl 2)) - ∑ i : ι, r i) * C (k (Sum.inl 3)) +
    C (1/2 : K) * ∑ a : δ, (C (k (Sum.inr a)) - ∑ i : ι, z i a) ^ 2

/-- The coefficient of `u_{i₁}` in `hpp`. -/
def aP (i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  FixedSumPrimeSetup.tprod * (Vs - C (k (Sum.inl 1))) - tpart i₁ * Hc k * v i₁

/-- The `u_{i₁}`-free part of `hpp`. -/
def bP (i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  FixedSumPrimeSetup.tprod * H0er i₁ k - (∑ i ∈ Finset.univ.erase i₁, tpart i * Hc k * gp i) -
    tpart i₁ * Hc k * (C (1/2 : K) * ∑ a : δ, z i₁ a * z i₁ a)

/-- `ℓ = r_{i₁}(V − k₁) − (R − k₂) v_{i₁}`. -/
def ell (i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  r i₁ * (Vs - C (k (Sum.inl 1))) - Hc k * v i₁

/-- The `v_{i₀}`-free part of `ℓ`. -/
def b₂ (i₀ i₁ : ι) (k : Coord δ → K) : MvPolynomial (Var ι δ) K :=
  r i₁ * (Ver i₀ - C (k (Sum.inl 1))) - Hc k * v i₁

omit [CharZero K] [LinearOrder δ] in
theorem hpp_eq (i₁ : ι) (k : Coord δ → K) :
    hpp (ι := ι) k = X (i₁, Sum.inl 0) * aP i₁ k + bP i₁ k := by
  unfold hpp H0 aP bP H0er Uer Vs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ (fun i => tpart i * Hc k * gp i) (Finset.mem_univ i₁)]
  simp only [gp, u]
  ring

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem aP_eq (i₁ : ι) (k : Coord δ → K) : aP i₁ k = tpart i₁ * ell i₁ k := by
  unfold aP ell
  rw [tprod_eq i₁]
  ring

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem ell_eq (i₀ i₁ : ι) (k : Coord δ → K) :
    ell i₁ k = X (i₀, Sum.inl 1) * r i₁ + b₂ i₀ i₁ k := by
  unfold ell b₂ Vs Ver
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [v]
  ring

/-! ### B. Freeness of the parts -/

/-- Membership in the subalgebra of polynomials not involving `x`, by structural recursion
(leaves first, constants last, to avoid expensive unification). -/
macro "supp_tac" : tactic => `(tactic| (
  repeat' first
    | (apply Subalgebra.sum_mem; intro _ _)
    | (apply Subalgebra.prod_mem; intro _ _)
    | apply Subalgebra.add_mem
    | apply Subalgebra.sub_mem
    | apply Subalgebra.mul_mem
    | apply Subalgebra.neg_mem
    | apply Subalgebra.pow_mem
    | (rw [X_mem_supported]; simp_all)
    | exact C_mem_supported _ _))

omit [CharZero K] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem tprod_mem (x : Var ι δ) (hx : x.2 ≠ Sum.inl 2) :
    FixedSumPrimeSetup.tprod (K := K) (ι := ι) (δ := δ) ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold FixedSumPrimeSetup.tprod
  simp only [r]
  apply Subalgebra.prod_mem
  intro i _
  rw [X_mem_supported]
  intro h
  apply hx
  rw [Set.mem_singleton_iff] at h
  rw [← h]

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem tpart_mem (i : ι) (x : Var ι δ) (hx : x.2 ≠ Sum.inl 2) :
    tpart (K := K) (δ := δ) i ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold tpart
  simp only [r]
  apply Subalgebra.prod_mem
  intro j _
  rw [X_mem_supported]
  intro h
  apply hx
  rw [Set.mem_singleton_iff] at h
  rw [← h]

omit [CharZero K] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem Hc_mem (k : Coord δ → K) (x : Var ι δ) (hx : x.2 ≠ Sum.inl 2) :
    Hc (ι := ι) k ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold Hc
  simp only [r]
  refine Subalgebra.sub_mem _ (Subalgebra.sum_mem _ fun j _ => ?_) (C_mem_supported _ _)
  rw [X_mem_supported]
  intro h
  apply hx
  rw [Set.mem_singleton_iff] at h
  rw [← h]

omit [CharZero K] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem Vs_mem (x : Var ι δ) (hx : x.2 ≠ Sum.inl 1) :
    Vs (K := K) (ι := ι) (δ := δ) ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold Vs
  simp only [v]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [X_mem_supported]
  intro h
  apply hx
  rw [Set.mem_singleton_iff] at h
  rw [← h]

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem Ver_mem (i₀ : ι) (x : Var ι δ) (hx : ∀ j, j ≠ i₀ → x ≠ (j, Sum.inl 1)) :
    Ver (K := K) (δ := δ) i₀ ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold Ver
  simp only [v]
  refine Subalgebra.sum_mem _ fun j hj => ?_
  rw [X_mem_supported]
  intro h
  rw [Set.mem_singleton_iff] at h
  exact hx j (Finset.mem_erase.mp hj).1 h.symm

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem Uer_mem (i₁ : ι) (x : Var ι δ) (hx : ∀ j, j ≠ i₁ → x ≠ (j, Sum.inl 0)) :
    Uer (K := K) (δ := δ) i₁ ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold Uer
  simp only [u]
  refine Subalgebra.sum_mem _ fun j hj => ?_
  rw [X_mem_supported]
  intro h
  rw [Set.mem_singleton_iff] at h
  exact hx j (Finset.mem_erase.mp hj).1 h.symm

omit [CharZero K] [Fintype ι] [LinearOrder ι] [LinearOrder δ] in
theorem zsq_mem (i : ι) (x : Var ι δ) (hz : ∀ a : δ, x ≠ (i, Sum.inr a)) :
    (∑ a : δ, z (K := K) i a * z i a) ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  simp only [z]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_ <;>
  · rw [X_mem_supported]
    intro h
    rw [Set.mem_singleton_iff] at h
    exact hz a h.symm

omit [CharZero K] [Fintype ι] [LinearOrder ι] [LinearOrder δ] in
theorem gp_mem (i : ι) (x : Var ι δ) (hu : x ≠ (i, Sum.inl 0)) (hv : x ≠ (i, Sum.inl 1))
    (hz : ∀ a : δ, x ≠ (i, Sum.inr a)) :
    gp (K := K) (δ := δ) i ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  unfold gp
  simp only [u, v]
  refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ ?_)
    (Subalgebra.mul_mem _ (C_mem_supported _ _) (zsq_mem i x hz))
  · rw [X_mem_supported]
    intro h
    rw [Set.mem_singleton_iff] at h
    exact hu h.symm
  · rw [X_mem_supported]
    intro h
    rw [Set.mem_singleton_iff] at h
    exact hv h.symm

omit [CharZero K] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem zsumAll_mem (a : δ) (x : Var ι δ) (hx : x.2 ≠ Sum.inr a) :
    (∑ i : ι, z (K := K) i a) ∈ supported K ({x}ᶜ : Set (Var ι δ)) := by
  simp only [z]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [X_mem_supported]
  intro h
  apply hx
  rw [Set.mem_singleton_iff] at h
  rw [← h]

omit [CharZero K] [LinearOrder δ] in
theorem H0er_mem (i₁ : ι) (k : Coord δ → K) :
    H0er (K := K) (δ := δ) i₁ k ∈ supported K ({((i₁, Sum.inl 0) : Var ι δ)}ᶜ : Set (Var ι δ)) := by
  unfold H0er
  refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _
    (Subalgebra.sub_mem _ (C_mem_supported _ _) (Uer_mem i₁ _ ?_))
    (Subalgebra.sub_mem _ (C_mem_supported _ _) (Vs_mem _ (by simp))))
    (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (C_mem_supported _ _) ?_) (C_mem_supported _ _)))
    (Subalgebra.mul_mem _ (C_mem_supported _ _) (Subalgebra.sum_mem _ fun a _ =>
      Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (C_mem_supported _ _)
        (zsumAll_mem a _ (by simp))) _))
  · intro j hj h
    apply hj
    exact (Prod.mk.injEq _ _ _ _ ▸ h).1.symm
  · simp only [r]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [X_mem_supported]
    simp

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem aP_free (i₁ : ι) (k : Coord δ → K) : (i₁, Sum.inl 0) ∉ (aP (K := K) (δ := δ) i₁ k).vars := by
  apply notMem_vars_of_mem_supported
  unfold aP
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (tprod_mem _ (by simp))
    (Subalgebra.sub_mem _ (Vs_mem _ (by simp)) (C_mem_supported _ _)))
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (tpart_mem _ _ (by simp)) (Hc_mem _ _ (by simp))) ?_)
  simp only [v]
  rw [X_mem_supported]
  simp

omit [CharZero K] [LinearOrder δ] in
theorem bP_free (i₁ : ι) (k : Coord δ → K) : (i₁, Sum.inl 0) ∉ (bP (K := K) (δ := δ) i₁ k).vars := by
  apply notMem_vars_of_mem_supported
  unfold bP
  refine Subalgebra.sub_mem _ (Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (tprod_mem _ (by simp)) (H0er_mem i₁ k))
    (Subalgebra.sum_mem _ fun i hi => Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (tpart_mem _ _ (by simp)) (Hc_mem _ _ (by simp)))
      (gp_mem i _ ?_ (by simp) (by simp))))
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (tpart_mem _ _ (by simp)) (Hc_mem _ _ (by simp)))
      (Subalgebra.mul_mem _ (C_mem_supported _ _) (zsq_mem i₁ _ (by simp))))
  have := (Finset.mem_erase.mp hi).1
  simp [Ne.symm this]

omit [CharZero K] [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
theorem r_free (i₀ i₁ : ι) : (i₀, Sum.inl 1) ∉ (r (K := K) (δ := δ) i₁).vars := by
  apply notMem_vars_of_mem_supported
  simp only [r]
  rw [X_mem_supported]
  simp

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem b₂_free (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    (i₀, Sum.inl 1) ∉ (b₂ (K := K) (δ := δ) i₀ i₁ k).vars := by
  apply notMem_vars_of_mem_supported
  unfold b₂
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ?_
    (Subalgebra.sub_mem _ (Ver_mem i₀ _ ?_) (C_mem_supported _ _)))
    (Subalgebra.mul_mem _ (Hc_mem _ _ (by simp)) ?_)
  · simp only [r]; rw [X_mem_supported]; simp
  · intro j hj h
    apply hj
    exact (Prod.mk.injEq _ _ _ _ ▸ h).1.symm
  · simp only [v]; rw [X_mem_supported]; simp [hne.symm]

/-! ### C. Specialisations into `K[X]` -/

omit [CharZero K] [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
/-- Non-divisibility from a specialisation: if `φ p = 0` but `φ q ≠ 0` then `p ∤ q`. -/
theorem not_dvd_of_aeval {p q : MvPolynomial (Var ι δ) K} (φ : Var ι δ → Polynomial K)
    (hp : aeval φ p = 0) (hq : aeval φ q ≠ 0) : ¬ p ∣ q := by
  rintro ⟨c, rfl⟩
  apply hq
  rw [map_mul, hp, zero_mul]

/-- Specialisation for `r_{i₁} ∤ b₂`: `r_{i₁} ↦ 0`, `v_{i₁} ↦ 1`, `r_{i₀} ↦ X`, rest `0`. -/
def φ₁ (i₀ i₁ : ι) (x : Var ι δ) : Polynomial K :=
  if x = (i₁, Sum.inl 2) then 0 else if x = (i₁, Sum.inl 1) then 1
    else if x = (i₀, Sum.inl 2) then Polynomial.X else 0

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₁_r (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (j : ι) :
    φ₁ (K := K) (δ := δ) i₀ i₁ (j, Sum.inl 2) = if j = i₀ then Polynomial.X else 0 := by
  unfold φ₁
  by_cases h : j = i₁
  · subst h; simp [Ne.symm hne]
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₁_v (i₀ i₁ : ι) (j : ι) :
    φ₁ (K := K) (δ := δ) i₀ i₁ (j, Sum.inl 1) = if j = i₁ then 1 else 0 := by
  unfold φ₁
  by_cases h : j = i₁
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype δ] in
theorem φ₁_b₂ (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    aeval (φ₁ i₀ i₁) (b₂ (K := K) (δ := δ) i₀ i₁ k) = Polynomial.C (k (Sum.inl 2)) - Polynomial.X := by
  simp only [b₂, Hc, Ver, r, v, map_sub, map_mul, map_sum, aeval_X, aeval_C, φ₁_r i₀ i₁ hne, φ₁_v,
    Polynomial.algebraMap_eq]
  rw [Finset.sum_ite_eq' Finset.univ i₀]
  simp [Ne.symm hne]

omit [CharZero K] [Fintype δ] in
/-- `ℓ` is irreducible (linear in `v_{i₀}` with coefficient `r_{i₁}`, coprime to the rest). -/
theorem ell_irreducible (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    Irreducible (ell (K := K) (δ := δ) i₁ k) := by
  rw [ell_eq i₀ i₁ k]
  refine irreducible_of_linear _ _ _ (r_free i₀ i₁) (b₂_free i₀ i₁ hne k) (X_ne_zero _) ?_
  refine coprime_of_irreducible_factors _ _ (X_ne_zero _) fun q hq hqa hqb => ?_
  have hassoc : Associated q (r (K := K) (δ := δ) i₁) :=
    hq.associated_of_dvd X_prime.irreducible hqa
  have hX : r (K := K) (δ := δ) i₁ ∣ b₂ i₀ i₁ k := (hassoc.dvd_iff_dvd_left).mp hqb
  refine not_dvd_of_aeval (φ₁ i₀ i₁) ?_ ?_ hX
  · simp [r, φ₁]
  · rw [φ₁_b₂ i₀ i₁ hne k]
    intro h
    have h' : Polynomial.X - Polynomial.C (k (Sum.inl 2)) = (0 : Polynomial K) := by
      rw [← neg_eq_zero, neg_sub]; exact h
    exact Polynomial.X_sub_C_ne_zero _ h'

/-! ### D. `r_l ∤ b` for `l ≠ i₁` -/

/-- Specialisation for `r_l ∤ b`: `r_l ↦ 0`, `r_{i₁} ↦ X`, other `r ↦ 1`, `u_l, v_l ↦ 1`, rest `0`. -/
def φr (l i₁ : ι) (x : Var ι δ) : Polynomial K :=
  if x = (l, Sum.inl 2) then 0 else if x = (i₁, Sum.inl 2) then Polynomial.X
    else if x.2 = Sum.inl 2 then 1 else if x = (l, Sum.inl 0) then 1
    else if x = (l, Sum.inl 1) then 1 else 0

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φr_r (l i₁ j : ι) :
    φr (K := K) (δ := δ) l i₁ (j, Sum.inl 2) =
      if j = l then 0 else if j = i₁ then Polynomial.X else 1 := by
  unfold φr
  by_cases h : j = l
  · subst h; simp
  · by_cases h' : j = i₁
    · subst h'; simp [h]
    · simp [h, h']

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φr_u (l i₁ j : ι) :
    φr (K := K) (δ := δ) l i₁ (j, Sum.inl 0) = if j = l then 1 else 0 := by
  unfold φr
  by_cases h : j = l
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φr_v (l i₁ j : ι) :
    φr (K := K) (δ := δ) l i₁ (j, Sum.inl 1) = if j = l then 1 else 0 := by
  unfold φr
  by_cases h : j = l
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φr_z (l i₁ j : ι) (a : δ) : φr (K := K) l i₁ (j, Sum.inr a) = 0 := by
  simp [φr]

omit [CharZero K] [Fintype δ] in
theorem φr_tprod (l i₁ : ι) :
    aeval (φr (K := K) l i₁) (FixedSumPrimeSetup.tprod (K := K) (ι := ι) (δ := δ)) = 0 := by
  simp only [FixedSumPrimeSetup.tprod, map_prod, r, aeval_X, φr_r]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)

omit [CharZero K] [Fintype δ] in
theorem φr_tpart_ne (l i₁ i : ι) (hi : i ≠ l) :
    aeval (φr (K := K) l i₁) (tpart (K := K) (δ := δ) i) = 0 := by
  simp only [tpart, map_prod, r, aeval_X, φr_r]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ l⟩) (by simp)

omit [CharZero K] [Fintype δ] in
theorem φr_tpart_self (l i₁ : ι) (hl : l ≠ i₁) :
    aeval (φr (K := K) l i₁) (tpart (K := K) (δ := δ) l) = Polynomial.X := by
  simp only [tpart, map_prod, r, aeval_X, φr_r]
  rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1),
    Finset.prod_ite_eq' (Finset.univ.erase l) i₁ (fun _ => Polynomial.X),
    if_pos (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩)]

omit [CharZero K] [Fintype δ] in
theorem φr_Hc (l i₁ : ι) (hl : l ≠ i₁) (k : Coord δ → K) :
    ∃ c : K, aeval (φr (K := K) l i₁) (Hc (ι := ι) k) = Polynomial.X + Polynomial.C c := by
  simp only [Hc, map_sub, map_sum, r, aeval_X, aeval_C, φr_r, Polynomial.algebraMap_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), if_neg hl.symm, if_pos rfl]
  refine ⟨(∑ j ∈ Finset.univ.erase i₁, if j = l then (0 : K) else 1) - k (Sum.inl 2), ?_⟩
  rw [map_sub, map_sum]
  have : ∀ j ∈ Finset.univ.erase i₁,
      (if j = l then (0 : Polynomial K) else if j = i₁ then Polynomial.X else 1) =
        Polynomial.C (if j = l then (0 : K) else 1) := by
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this]
  ring

omit [CharZero K] [Fintype ι] in
theorem φr_gp_self (l i₁ : ι) : aeval (φr (K := K) l i₁) (gp (K := K) (δ := δ) l) = 1 := by
  simp [gp, u, v, z, φr_u, φr_v, φr_z]

omit [CharZero K] in
theorem φr_bP (l i₁ : ι) (hl : l ≠ i₁) (k : Coord δ → K) :
    ∃ c : K, aeval (φr (K := K) l i₁) (bP (K := K) (δ := δ) i₁ k) =
      -(Polynomial.X * (Polynomial.X + Polynomial.C c)) := by
  obtain ⟨c, hc⟩ := φr_Hc l i₁ hl k
  refine ⟨c, ?_⟩
  simp only [bP, map_sub, map_mul, map_sum, φr_tprod, zero_mul, zero_sub, hc,
    φr_tpart_ne l i₁ i₁ hl.symm]
  rw [Finset.sum_eq_single l]
  · rw [φr_tpart_self l i₁ hl, φr_gp_self]
    ring
  · intro i _ hil
    rw [φr_tpart_ne l i₁ i hil]
    simp
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩) h

omit [CharZero K] in
theorem r_not_dvd_bP (l i₁ : ι) (hl : l ≠ i₁) (k : Coord δ → K) :
    ¬ r (K := K) (δ := δ) l ∣ bP i₁ k := by
  refine not_dvd_of_aeval (φr (K := K) l i₁) (by simp [r, φr]) ?_
  obtain ⟨c, hc⟩ := φr_bP l i₁ hl k
  rw [hc]
  exact neg_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_add_C_ne_zero c))

/-! ### E. `ℓ ∤ b` (uses a transverse coordinate `α`) -/

/-- Specialisation for `ℓ ∤ b`: `r_{i₀} ↦ X`, other `r ↦ 1`, `v_{i₀} ↦ k₁`, `z_{i₁α} ↦ X`, rest `0`. -/
def φ₂ (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (x : Var ι δ) : Polynomial K :=
  if x = (i₀, Sum.inl 2) then Polynomial.X else if x.2 = Sum.inl 2 then 1
    else if x = (i₀, Sum.inl 1) then Polynomial.C (k (Sum.inl 1))
    else if x = (i₁, Sum.inr α) then Polynomial.X else 0

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₂_r (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (j : ι) :
    φ₂ i₀ i₁ α k (j, Sum.inl 2) = if j = i₀ then Polynomial.X else 1 := by
  unfold φ₂
  by_cases h : j = i₀
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₂_u (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (j : ι) : φ₂ i₀ i₁ α k (j, Sum.inl 0) = 0 := by
  simp [φ₂]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₂_v (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (j : ι) :
    φ₂ i₀ i₁ α k (j, Sum.inl 1) = if j = i₀ then Polynomial.C (k (Sum.inl 1)) else 0 := by
  unfold φ₂
  by_cases h : j = i₀
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₂_z (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (j : ι) (a : δ) :
    φ₂ i₀ i₁ α k (j, Sum.inr a) = if j = i₁ ∧ a = α then Polynomial.X else 0 := by
  unfold φ₂
  by_cases h : j = i₁ ∧ a = α
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, if_false]
    have : (j, Sum.inr a) ≠ ((i₁, Sum.inr α) : Var ι δ) := by
      intro he
      exact h ⟨(Prod.mk.injEq _ _ _ _ ▸ he).1, Sum.inr.inj (Prod.mk.injEq _ _ _ _ ▸ he).2⟩
    simp [this]

omit [CharZero K] [Fintype δ] in
theorem φ₂_tprod (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) :
    aeval (φ₂ i₀ i₁ α k) (FixedSumPrimeSetup.tprod (K := K) (ι := ι) (δ := δ)) = Polynomial.X := by
  simp only [FixedSumPrimeSetup.tprod, map_prod, r, aeval_X, φ₂_r]
  rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => Polynomial.X), if_pos (Finset.mem_univ _)]

omit [CharZero K] [Fintype δ] in
theorem φ₂_tpart_i₁ (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    aeval (φ₂ i₀ i₁ α k) (tpart (K := K) (δ := δ) i₁) = Polynomial.X := by
  simp only [tpart, map_prod, r, aeval_X, φ₂_r]
  rw [Finset.prod_ite_eq' (Finset.univ.erase i₁) i₀ (fun _ => Polynomial.X),
    if_pos (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]

omit [CharZero K] [Fintype δ] in
theorem φ₂_Hc (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) :
    ∃ c : K, aeval (φ₂ i₀ i₁ α k) (Hc (ι := ι) k) = Polynomial.X + Polynomial.C c := by
  simp only [Hc, map_sub, map_sum, r, aeval_X, aeval_C, φ₂_r, Polynomial.algebraMap_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl]
  refine ⟨((Finset.univ.erase i₀).card : K) - k (Sum.inl 2), ?_⟩
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, map_sub, map_natCast]
  ring

omit [CharZero K] [Fintype δ] in
theorem φ₂_Vs (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) :
    aeval (φ₂ i₀ i₁ α k) (Vs (K := K) (ι := ι) (δ := δ)) = Polynomial.C (k (Sum.inl 1)) := by
  simp only [Vs, map_sum, v, aeval_X, φ₂_v]
  rw [Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]

omit [CharZero K] [Fintype δ] in
theorem φ₂_ell (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    aeval (φ₂ i₀ i₁ α k) (ell (K := K) (δ := δ) i₁ k) = 0 := by
  simp only [ell, map_sub, map_mul, φ₂_Vs, r, v, aeval_X, aeval_C, φ₂_r, φ₂_v,
    Polynomial.algebraMap_eq, if_neg hne.symm]
  ring

omit [CharZero K] [Fintype ι] in
theorem φ₂_gp_ne (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (i : ι) (hi : i ≠ i₁) :
    aeval (φ₂ i₀ i₁ α k) (gp (K := K) (δ := δ) i) = 0 := by
  simp [gp, u, v, z, φ₂_u, φ₂_v, φ₂_z, hi]

omit [CharZero K] [Fintype ι] in
theorem φ₂_zsq (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) :
    aeval (φ₂ i₀ i₁ α k) (∑ a : δ, z (K := K) i₁ a * z i₁ a) = Polynomial.X * Polynomial.X := by
  simp only [map_sum, map_mul, z, aeval_X, φ₂_z, true_and]
  rw [Finset.sum_eq_single α]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ α) h

omit [CharZero K] [Fintype δ] in
theorem φ₂_zsum (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) (a : δ) :
    (∑ i : ι, aeval (φ₂ i₀ i₁ α k) (z (K := K) i a)) = if a = α then Polynomial.X else 0 := by
  simp only [z, aeval_X, φ₂_z]
  by_cases ha : a = α
  · subst ha
    simp only [and_true]
    rw [Finset.sum_ite_eq' Finset.univ i₁]
    simp
  · simp [ha]

omit [CharZero K] in
theorem φ₂_H0er_natDegree (i₀ i₁ : ι) (α : δ) (k : Coord δ → K) :
    (aeval (φ₂ i₀ i₁ α k) (H0er (K := K) (δ := δ) i₁ k)).natDegree ≤ 2 := by
  obtain ⟨c, hc⟩ := φ₂_Hc i₀ i₁ α k
  have hR : aeval (φ₂ i₀ i₁ α k) (∑ i : ι, r (K := K) (δ := δ) i) =
      Polynomial.X + Polynomial.C c + Polynomial.C (k (Sum.inl 2)) := by
    have := hc
    simp only [Hc, map_sub, aeval_C, Polynomial.algebraMap_eq] at this
    linear_combination this
  simp only [H0er, map_add, map_mul, map_sub, map_sum, map_pow, aeval_C, Polynomial.algebraMap_eq,
    φ₂_Vs, φ₂_zsum, hR, sub_self, mul_zero, zero_add]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_X_le.trans (by norm_num)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    split_ifs
    · have := Polynomial.natDegree_sub_le (Polynomial.C (k (Sum.inr a))) (Polynomial.X : Polynomial K)
      have h2 : (Polynomial.C (k (Sum.inr a)) - Polynomial.X : Polynomial K).natDegree ≤ 1 :=
        this.trans (max_le (by simp) Polynomial.natDegree_X_le)
      omega
    · simp

omit [CharZero K] in
theorem φ₂_bP_coeff (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    (aeval (φ₂ i₀ i₁ α k) (bP (K := K) (δ := δ) i₁ k)).coeff 4 = -(1/2 : K) := by
  obtain ⟨c, hc⟩ := φ₂_Hc i₀ i₁ α k
  have hmid : aeval (φ₂ i₀ i₁ α k)
      (∑ i ∈ Finset.univ.erase i₁, tpart i * Hc k * gp (K := K) (δ := δ) i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_mul, φ₂_gp_ne i₀ i₁ α k i (Finset.mem_erase.mp hi).1, mul_zero]
  simp only [bP, map_sub, map_mul, φ₂_tprod, hmid, sub_zero, φ₂_tpart_i₁ i₀ i₁ hne, hc, aeval_C,
    Polynomial.algebraMap_eq, φ₂_zsq]
  rw [Polynomial.coeff_sub]
  have h1 : (Polynomial.X * aeval (φ₂ i₀ i₁ α k) (H0er (K := K) (δ := δ) i₁ k)).coeff 4 = 0 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Polynomial.coeff_X_mul]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (φ₂_H0er_natDegree i₀ i₁ α k) (by norm_num))
  have h2 : (Polynomial.X * (Polynomial.X + Polynomial.C c) *
      (Polynomial.C (1/2 : K) * (Polynomial.X * Polynomial.X)) : Polynomial K) =
      Polynomial.C (1/2 : K) * Polynomial.X ^ 4 + Polynomial.C (c / 2) * Polynomial.X ^ 3 := by
    rw [show Polynomial.C (c / 2) = Polynomial.C c * Polynomial.C (1/2 : K) by
      rw [← Polynomial.C_mul]; congr 1; ring]
    ring
  rw [h1, h2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  norm_num

theorem ell_not_dvd_bP (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    ¬ ell (K := K) (δ := δ) i₁ k ∣ bP i₁ k := by
  refine not_dvd_of_aeval (φ₂ i₀ i₁ α k) (φ₂_ell i₀ i₁ hne α k) ?_
  intro h
  have := φ₂_bP_coeff i₀ i₁ hne α k
  rw [h, Polynomial.coeff_zero] at this
  norm_num at this

/-! ### F. Irreducibility and primality of `hpp` -/

omit [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem tpart_ne_zero (i : ι) : tpart (K := K) (δ := δ) i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

omit [CharZero K] [Fintype δ] in
theorem aP_ne_zero (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    aP (K := K) (δ := δ) i₁ k ≠ 0 := by
  rw [aP_eq]
  exact mul_ne_zero (tpart_ne_zero i₁) (ell_irreducible i₀ i₁ hne k).ne_zero

/-- **`hpp` is irreducible** (given a second index `i₀ ≠ i₁` and a transverse coordinate `α`). -/
theorem hpp_irreducible (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    Irreducible (hpp (K := K) (ι := ι) (δ := δ) k) := by
  rw [hpp_eq i₁ k]
  refine irreducible_of_linear _ _ _ (aP_free i₁ k) (bP_free i₁ k) (aP_ne_zero i₀ i₁ hne k) ?_
  refine coprime_of_irreducible_factors _ _ (aP_ne_zero i₀ i₁ hne k) fun q hq hqa hqb => ?_
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rw [aP_eq] at hqa
  rcases hqp.dvd_or_dvd hqa with h | h
  · unfold tpart at h
    obtain ⟨l, hl, hql⟩ := (Prime.dvd_finsetProd_iff hqp _).mp h
    have hassoc : Associated q (r (K := K) (δ := δ) l) :=
      hq.associated_of_dvd X_prime.irreducible hql
    exact r_not_dvd_bP l i₁ (Finset.mem_erase.mp hl).1 k ((hassoc.dvd_iff_dvd_left).mp hqb)
  · have hassoc : Associated q (ell (K := K) (δ := δ) i₁ k) :=
      hq.associated_of_dvd (ell_irreducible i₀ i₁ hne k) h
    exact ell_not_dvd_bP i₀ i₁ hne α k ((hassoc.dvd_iff_dvd_left).mp hqb)

theorem hpp_prime (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (α : δ) (k : Coord δ → K) :
    Prime (hpp (K := K) (ι := ι) (δ := δ) k) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpp_irreducible i₀ i₁ hne α k)

/-! ### G. `hpp` divides no `r_l` -/

/-- Specialisation with `u_{i₁} ↦ X`, `r ↦ 1`, `v_{i₀} ↦ 1 + k₁`, rest `0`. -/
def φ₃ (i₀ i₁ : ι) (k : Coord δ → K) (x : Var ι δ) : Polynomial K :=
  if x = (i₁, Sum.inl 0) then Polynomial.X else if x.2 = Sum.inl 2 then 1
    else if x = (i₀, Sum.inl 1) then Polynomial.C (1 + k (Sum.inl 1)) else 0

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₃_r (i₀ i₁ : ι) (k : Coord δ → K) (j : ι) : φ₃ i₀ i₁ k (j, Sum.inl 2) = 1 := by
  simp [φ₃]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₃_v (i₀ i₁ : ι) (k : Coord δ → K) (j : ι) :
    φ₃ i₀ i₁ k (j, Sum.inl 1) = if j = i₀ then Polynomial.C (1 + k (Sum.inl 1)) else 0 := by
  unfold φ₃
  by_cases h : j = i₀
  · subst h; simp
  · simp [h]

omit [CharZero K] [Fintype ι] [Fintype δ] in
theorem φ₃_const (i₀ i₁ : ι) (k : Coord δ → K) (x : Var ι δ) (hx : x ≠ (i₁, Sum.inl 0)) :
    ∃ c : K, φ₃ i₀ i₁ k x = Polynomial.C c := by
  unfold φ₃
  rw [if_neg hx]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

omit [CharZero K] [Fintype δ] in
theorem φ₃_aP (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) :
    aeval (φ₃ i₀ i₁ k) (aP (K := K) (δ := δ) i₁ k) = 1 := by
  simp only [aP, map_sub, map_mul, Vs, map_sum, v, aeval_X, aeval_C, φ₃_v, Polynomial.algebraMap_eq,
    if_neg hne.symm, mul_zero, sub_zero]
  rw [Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]
  simp only [FixedSumPrimeSetup.tprod, map_prod, r, aeval_X, φ₃_r, Finset.prod_const_one, one_mul]
  rw [← Polynomial.C_sub, add_sub_cancel_right, Polynomial.C_1]

omit [CharZero K] [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ] in
/-- A polynomial free of `x` specialises to a constant when all other variables do. -/
theorem aeval_eq_C_of_supported {x : Var ι δ} {p : MvPolynomial (Var ι δ) K}
    (hp : p ∈ supported K ({x}ᶜ : Set (Var ι δ))) (φ : Var ι δ → Polynomial K)
    (hφ : ∀ y, y ≠ x → ∃ c : K, φ y = Polynomial.C c) : ∃ c : K, aeval φ p = Polynomial.C c := by
  rw [supported_eq_adjoin_X] at hp
  have hle : Algebra.adjoin K (X '' ({x}ᶜ : Set (Var ι δ))) ≤
      Subalgebra.comap (aeval φ) (⊥ : Subalgebra K (Polynomial K)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, aeval_X, Algebra.mem_bot]
    obtain ⟨c, hc⟩ := hφ y hy
    exact ⟨c, by rw [Polynomial.algebraMap_eq, hc]⟩
  have := hle hp
  rw [Subalgebra.mem_comap, Algebra.mem_bot] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, by rw [← hc, Polynomial.algebraMap_eq]⟩

omit [CharZero K] in
theorem hpp_not_dvd_r (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (k : Coord δ → K) (l : ι) :
    ¬ hpp (K := K) (ι := ι) (δ := δ) k ∣ r l := by
  rintro ⟨e, he⟩
  have hb : ∃ c : K, aeval (φ₃ i₀ i₁ k) (bP (K := K) (δ := δ) i₁ k) = Polynomial.C c := by
    refine aeval_eq_C_of_supported ?_ (φ₃ i₀ i₁ k) (φ₃_const i₀ i₁ k)
    have := bP_free (K := K) (δ := δ) i₁ k
    rw [mem_supported]
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact this hy
  obtain ⟨c, hc⟩ := hb
  have hφ : aeval (φ₃ i₀ i₁ k) (hpp (K := K) (ι := ι) (δ := δ) k) = Polynomial.X + Polynomial.C c := by
    rw [hpp_eq i₁ k, map_add, map_mul, aeval_X, φ₃_aP i₀ i₁ hne k, hc]
    simp [φ₃]
  have h1 : aeval (φ₃ i₀ i₁ k) (r (K := K) (δ := δ) l) = 1 := by simp [r, φ₃_r]
  rw [he, map_mul, hφ] at h1
  have hunit : IsUnit (Polynomial.X + Polynomial.C c : Polynomial K) :=
    (Units.mkOfMulEqOne _ _ h1).isUnit
  obtain ⟨u, -, hu⟩ := Polynomial.isUnit_iff.mp hunit
  have := congrArg (fun p : Polynomial K => p.coeff 1) hu
  simp at this

end

end YMEYM.FixedSumPrimeIrreducible
