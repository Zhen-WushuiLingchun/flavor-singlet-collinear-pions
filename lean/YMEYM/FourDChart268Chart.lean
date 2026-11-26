import YMEYM.FourDChart268Soft

/-!
# Component 268 (task BK), part 2: Cramer shift coefficients and the chart reduction (BK3, BK4)

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it, and no paper statement is
proved here.**

* BK3: four anchor hard labels (029 labels `1, …, 4`), the anchor matrix `anchorMat`, `cramerDet = det`, the
  relations `rel` with `∑_o rel p j o • p o = 0` (`Matrix.mul_adjugate`), the cleared coefficients
  `alpha = ∑_j c_j rel_j` (`c_o = optLabel o + 1`), the identity `∑_o alpha p o • p o = 0`, and the shift
  `∑_o (1 - z · alpha_o / Δ) • p_o = 0` on conserved configurations off `Δ = 0`.
* BK4: the explicit finite factor family `chartFactors h` of component polynomials over `Kbar`, and the chart
  reduction `fourDChart_of_factors`: if `Δ` and every member of `chartFactors h` lie outside the shell ideal, then
  `FourDChart h pc` for every degree-four contact representative `pc`.  The per-factor premise is the named residual.
-/

set_option autoImplicit false

namespace YMEYM.FourDChart268Chart

open MvPolynomial YMEYM.FourDChart268Soft
open scoped Matrix

noncomputable section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-! ## BK3: anchors, Cramer relations and coefficients -/

section

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The anchor index: the hard labels `some i` with `i < 4` (029 labels `1, …, 4`) are the four anchors. -/
def anchorIdx : Option (Fin N) → Option (Fin 4)
  | none => none
  | some i => if h : i.val < 4 then some ⟨i.val, h⟩ else none

/-- The fixed rational constants `c_o = optLabel o + 1` (`c_∅ = 1`, `c_{some i} = i + 2`): pairwise distinct and
non-zero, the same sequence for every `h`. -/
def cConst (o : Option (Fin N)) : R := (optLabel o : R) + 1

/-- The anchor matrix `M(p)`: entry `(μ, t)` is component `μ` of the anchor momentum `k_{t+1}`. -/
def anchorMat (p : Option (Fin N) → Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun μ t => DiskShiftFamily.kOf p (t.val + 1) μ

/-- `Δ = det M(p)`. -/
def cramerDet (p : Option (Fin N) → Fin 4 → R) : R := (anchorMat p).det

/-- The relation `r_j` of a label `j` (used for non-anchor `j`): `r_j(j) = Δ`, `r_j(anchor t) = −(adj M p_j)_t`, zero
at the other non-anchor labels. -/
def rel (p : Option (Fin N) → Fin 4 → R) (j o : Option (Fin N)) : R :=
  match anchorIdx o with
  | some t => -((anchorMat p).adjugate *ᵥ p j) t
  | none => if o = j then cramerDet p else 0

/-- `W = ∑_{non-anchor j} c_j p_j`. -/
def restVec (p : Option (Fin N) → Fin 4 → R) : Fin 4 → R :=
  ∑ o, (if anchorIdx o = none then (cConst o : R) else 0) • p o

/-- The four anchor coefficients `β = −adj(M) W` (polynomial in the components). -/
def beta (p : Option (Fin N) → Fin 4 → R) : Fin 4 → R :=
  -((anchorMat p).adjugate *ᵥ restVec p)

/-- **The cleared shift coefficients** `α = Δ · a`: `α_j = c_j Δ` at the non-anchor labels, `α_{anchor t} = β_t`. -/
def alpha (p : Option (Fin N) → Fin 4 → R) (o : Option (Fin N)) : R :=
  match anchorIdx o with
  | some t => beta p t
  | none => cConst o * cramerDet p

theorem anchorIdx_some_iff (hN : 4 ≤ N) (o : Option (Fin N)) (t : Fin 4) :
    anchorIdx o = some t ↔ o = some ⟨t.val, by omega⟩ := by
  have ht := t.isLt
  cases o with
  | none => simp [anchorIdx]
  | some i =>
    simp only [anchorIdx]
    split_ifs with h
    · simp [Fin.ext_iff]
    · simp only [false_iff, Option.some.injEq, Fin.ext_iff]
      omega

theorem anchorIdx_anchor (hN : 4 ≤ N) (t : Fin 4) :
    anchorIdx (some (⟨t.val, by omega⟩ : Fin N)) = some t :=
  (anchorIdx_some_iff hN _ t).mpr rfl

theorem kOf_anchor {M : Type*} [Zero M] {ι : Type*} (hN : 4 ≤ N) (q : Option (Fin N) → ι → M) (t : Fin 4) :
    DiskShiftFamily.kOf q (t.val + 1) = q (some ⟨t.val, by omega⟩) := by
  have ht := t.isLt
  simp [DiskShiftFamily.kOf, show t.val + 1 ≤ N by omega]

/-- Splitting a sum over labels into the four anchors and the non-anchor labels. -/
theorem sum_split {V : Type*} [AddCommMonoid V] (hN : 4 ≤ N) (f : Option (Fin N) → V) :
    ∑ o, f o = ∑ t : Fin 4, f (some ⟨t.val, by omega⟩) + ∑ o, if anchorIdx o = none then f o else 0 := by
  have h1 : ∀ o, f o = (∑ t : Fin 4, if anchorIdx o = some t then f o else 0) +
      if anchorIdx o = none then f o else 0 := by
    intro o
    rcases anchorIdx o with _ | s
    · simp
    · simp
  rw [Finset.sum_congr rfl fun o _ => h1 o, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [anchorIdx_some_iff hN]
  rw [Finset.sum_ite_eq']
  simp

theorem anchorMat_mulVec (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → R) (v : Fin 4 → R) :
    anchorMat p *ᵥ v = ∑ t : Fin 4, v t • p (some ⟨t.val, by omega⟩) := by
  funext μ
  simp only [Matrix.mulVec, dotProduct, anchorMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    kOf_anchor hN]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `M (adj M v) = Δ v`. -/
theorem anchorMat_adjugate (p : Option (Fin N) → Fin 4 → R) (v : Fin 4 → R) :
    anchorMat p *ᵥ ((anchorMat p).adjugate *ᵥ v) = cramerDet p • v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, cramerDet]

/-- **BK3 (Cramer relation).**  For a non-anchor label `j`, `∑_o r_j(o) • p_o = 0` as a polynomial identity. -/
theorem rel_sum (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → R) (j : Option (Fin N))
    (hj : anchorIdx j = none) : ∑ o, rel p j o • p o = 0 := by
  rw [sum_split hN]
  have h1 : ∀ t : Fin 4, rel p j (some ⟨t.val, by omega⟩) • p (some ⟨t.val, by omega⟩) =
      (-((anchorMat p).adjugate *ᵥ p j)) t • p (some ⟨t.val, by omega⟩) := by
    intro t
    simp only [rel, anchorIdx_anchor hN t, Pi.neg_apply]
  have h2 : ∀ o, (if anchorIdx o = none then rel p j o • p o else 0) =
      if o = j then cramerDet p • p o else 0 := by
    intro o
    by_cases ho : o = j
    · subst ho
      simp [rel, hj]
    · rw [if_neg ho]
      rcases h : anchorIdx o with _ | s
      · simp [rel, h, ho]
      · simp
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_congr rfl fun o _ => h2 o, Finset.sum_ite_eq']
  rw [← anchorMat_mulVec hN, Matrix.mulVec_neg, anchorMat_adjugate]
  simp

theorem alpha_anchor (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → R) (t : Fin 4) :
    alpha p (some ⟨t.val, by omega⟩) = beta p t := by
  simp only [alpha, anchorIdx_anchor hN t]

theorem alpha_of_none (p : Option (Fin N) → Fin 4 → R) {o : Option (Fin N)} (ho : anchorIdx o = none) :
    alpha p o = cConst o * cramerDet p := by
  simp only [alpha, ho]

/-- **BK3 (`a = ∑_j c_j r_j / Δ`).**  The cleared coefficients are the `c`-combination of the relations of the
non-anchor labels. -/
theorem alpha_eq_sum_rel (p : Option (Fin N) → Fin 4 → R) (o : Option (Fin N)) :
    alpha p o = ∑ j, (if anchorIdx j = none then cConst j else 0) * rel p j o := by
  rcases h : anchorIdx o with _ | t
  · rw [alpha_of_none p h, Finset.sum_eq_single o]
    · simp [h, rel]
    · intro j _ hj
      simp [rel, h, Ne.symm hj]
    · simp
  · simp only [alpha, rel, h, beta, restVec, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib, mul_neg]

/-- **BK3 (the cleared shift identity).**  `∑_o α_o • p_o = 0` as a polynomial identity. -/
theorem alpha_sum (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → R) : ∑ o, alpha p o • p o = 0 := by
  rw [sum_split hN]
  have h2 : ∀ o, (if anchorIdx o = none then alpha p o • p o else 0) =
      cramerDet p • ((if anchorIdx o = none then (cConst o : R) else 0) • p o) := by
    intro o
    by_cases h : anchorIdx o = none
    · rw [if_pos h, if_pos h, alpha_of_none p h, smul_smul, mul_comm]
    · rw [if_neg h, if_neg h, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl fun t _ => by rw [alpha_anchor hN p t],
    Finset.sum_congr rfl fun o _ => h2 o, ← Finset.smul_sum, ← restVec, ← anchorMat_mulVec hN, beta,
    Matrix.mulVec_neg, anchorMat_adjugate, neg_add_cancel]

/-- The constants are injective. -/
theorem cConst_injective [CharZero R] : Function.Injective (cConst (R := R) (N := N)) := by
  intro o o' h
  simp only [cConst, add_left_inj, Nat.cast_inj] at h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j => simp [optLabel] at h
  | some i =>
    cases o' with
    | none => simp [optLabel] at h
    | some j =>
      simp only [optLabel, Nat.add_right_cancel_iff] at h
      rw [Fin.ext h]

theorem cConst_ne_zero [CharZero R] (o : Option (Fin N)) : cConst (R := R) o ≠ 0 :=
  Nat.cast_add_one_ne_zero _

end

/-! ## BK3: the shift on a conserved configuration off `Δ = 0` -/

section

variable {K : Type*} [Field K] {N : ℕ}

/-- **BK3 (`hshift`).**  On a conserved configuration with `Δ ≠ 0`, the coefficients `a = α / Δ` give a conserved
all-line shift. -/
theorem cramer_hshift (hN : 4 ≤ N) (p : Option (Fin N) → Fin 4 → K) (hcons : ∑ o, p o = 0) (z : K) :
    ∑ o, (1 - z * (alpha p o / cramerDet p)) • p o = 0 := by
  simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hcons, zero_sub, neg_eq_zero]
  have h : ∀ o, (z * (alpha p o / cramerDet p)) • p o = (z / cramerDet p) • (alpha p o • p o) := by
    intro o
    rw [smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun o _ => h o, ← Finset.smul_sum, alpha_sum hN, smul_zero]

/-- `ha0` for `a = α / Δ` from the cleared coefficients. -/
theorem div_ne_zero_of (p : Option (Fin N) → Fin 4 → K) (hΔ : cramerDet p ≠ 0) (o : Option (Fin N))
    (h : alpha p o ≠ 0) : alpha p o / cramerDet p ≠ 0 :=
  div_ne_zero h hΔ

/-- `hainj` for `a = α / Δ`: anchor/anchor and anchor/non-anchor differences are the residual factors; non-anchor
pairs differ because the constants are distinct. -/
theorem cramer_injective [CharZero K] (p : Option (Fin N) → Fin 4 → K) (hΔ : cramerDet p ≠ 0)
    (hdiff : ∀ o o', o ≠ o' → anchorIdx o ≠ none → alpha p o - alpha p o' ≠ 0) :
    Function.Injective fun o => alpha p o / cramerDet p := by
  intro o o' h
  simp only at h
  have h' : alpha p o = alpha p o' := by
    have := congrArg (· * cramerDet p) h
    simpa [div_mul_cancel₀ _ hΔ] using this
  by_contra hne
  by_cases ho : anchorIdx o = none
  · by_cases ho' : anchorIdx o' = none
    · rw [alpha_of_none p ho, alpha_of_none p ho'] at h'
      exact hne (cConst_injective (mul_right_cancel₀ hΔ h'))
    · exact hdiff o' o (Ne.symm hne) ho' (by rw [h', sub_self])
  · exact hdiff o o' hne ho (by rw [h', sub_self])

end

/-! ## Naturality of the coefficients and the factors under ring homomorphisms -/

section

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {N : ℕ}

theorem kOf_map {ι : Type*} (q : Option (Fin N) → ι → R) (j : ℕ) (μ : ι) :
    DiskShiftFamily.kOf (fun o ν => f (q o ν)) j μ = f (DiskShiftFamily.kOf q j μ) := by
  simp only [DiskShiftFamily.kOf]
  split_ifs <;> simp

theorem anchorMat_map (p : Option (Fin N) → Fin 4 → R) :
    anchorMat (fun o ν => f (p o ν)) = f.mapMatrix (anchorMat p) := by
  ext μ t
  simp [anchorMat, kOf_map]

theorem cramerDet_map (p : Option (Fin N) → Fin 4 → R) :
    cramerDet (fun o ν => f (p o ν)) = f (cramerDet p) := by
  rw [cramerDet, cramerDet, anchorMat_map, RingHom.map_det]

theorem cConst_map (o : Option (Fin N)) : f (cConst o) = cConst o := by
  simp [cConst]

theorem restVec_map (p : Option (Fin N) → Fin 4 → R) (μ : Fin 4) :
    restVec (fun o ν => f (p o ν)) μ = f (restVec p μ) := by
  simp only [restVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, apply_ite f, map_zero,
    cConst_map]

theorem beta_map (p : Option (Fin N) → Fin 4 → R) (t : Fin 4) :
    beta (fun o ν => f (p o ν)) t = f (beta p t) := by
  have hv : restVec (fun o ν => f (p o ν)) = fun μ => f (restVec p μ) := funext (restVec_map f p)
  rw [beta, beta, hv, anchorMat_map, ← RingHom.map_adjugate, Pi.neg_apply, Pi.neg_apply, map_neg,
    RingHom.map_mulVec, RingHom.mapMatrix_apply]
  rfl

theorem alpha_map (p : Option (Fin N) → Fin 4 → R) (o : Option (Fin N)) :
    alpha (fun o ν => f (p o ν)) o = f (alpha p o) := by
  rcases h : anchorIdx o with _ | t
  · rw [alpha_of_none _ h, alpha_of_none _ h, map_mul, cConst_map, cramerDet_map]
  · simp only [alpha, h, beta_map]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quad_map (G : Matrix ι ι R) (v : ι → R) :
    f (quad G v) = quad (G.map f) (fun μ => f (v μ)) := by
  simp [quad, Matrix.toBilin'_apply, map_sum, map_mul]

theorem pairF_map (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (i : Fin N) :
    f (pairF G p i) = pairF (G.map f) (fun o μ => f (p o μ)) i := by
  simp [pairF, Matrix.toBilin'_apply, map_sum, map_mul]

theorem baseHardF_map (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (T : Finset ℕ) :
    f (baseHardF G p T) = baseHardF (G.map f) (fun o μ => f (p o μ)) T := by
  rw [baseHardF, baseHardF, quad_map]
  congr 1
  funext μ
  simp [Finset.sum_apply, map_sum, kOf_map]

theorem baseMixedF_map (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (J : Finset ℕ) :
    f (baseMixedF G p J) = baseMixedF (G.map f) (fun o μ => f (p o μ)) J := by
  rw [baseMixedF, baseMixedF, quad_map]
  congr 1
  funext μ
  simp [Finset.sum_apply, map_sum, kOf_map, map_ofNat]

omit [Fintype ι] [DecidableEq ι] in
theorem softMom_map (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R) (o0 : Option (Fin N)) :
    softMom (fun o ν => f (p o ν)) (fun o => f (a o)) o0 = fun o ν => f (softMom p a o0 o ν) := by
  funext o ν
  simp [softMom, map_sub, map_mul]

theorem softHardF_map (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R)
    (o0 : Option (Fin N)) (T : Finset ℕ) :
    f (softHardF G p a o0 T) = softHardF (G.map f) (fun o μ => f (p o μ)) (fun o => f (a o)) o0 T := by
  rw [softHardF, softHardF, quad_map, softMom_map]
  congr 1
  funext μ
  simp [Finset.sum_apply, map_sum, kOf_map]

theorem softMixedF_map (G : Matrix ι ι R) (p : Option (Fin N) → ι → R) (a : Option (Fin N) → R)
    (i : Fin N) (J : Finset ℕ) :
    f (softMixedF G p a i J) = softMixedF (G.map f) (fun o μ => f (p o μ)) (fun o => f (a o)) i J := by
  rw [softMixedF, softMixedF, quad_map, softMom_map]
  congr 1
  funext μ
  simp [Finset.sum_apply, map_sum, kOf_map, map_ofNat]

end

/-! ## Clearing the denominator `Δ` in the soft factors -/

section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem kOf_smul (c : K) (q : Option (Fin N) → ι → K) (j : ℕ) :
    DiskShiftFamily.kOf (fun o => c • q o) j = c • DiskShiftFamily.kOf q j := by
  simp only [DiskShiftFamily.kOf]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem softMom_div (p : Option (Fin N) → ι → K) (b : Option (Fin N) → K) (d : K) (o0 : Option (Fin N)) :
    softMom p (fun o => b o / d) o0 = fun o => d⁻¹ • softMom p b o0 o := by
  funext o
  simp only [softMom, smul_smul]
  congr 1
  ring

theorem softHardF_div (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (b : Option (Fin N) → K) (d : K)
    (o0 : Option (Fin N)) (T : Finset ℕ) :
    softHardF G p (fun o => b o / d) o0 T = (d⁻¹) ^ 2 * softHardF G p b o0 T := by
  rw [softHardF, softHardF, softMom_div]
  simp only [kOf_smul, ← Finset.smul_sum, quad_smul]

theorem softMixedF_div (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (b : Option (Fin N) → K) (d : K)
    (i : Fin N) (J : Finset ℕ) :
    softMixedF G p (fun o => b o / d) i J = (d⁻¹) ^ 2 * softMixedF G p b i J := by
  rw [softMixedF, softMixedF, softMom_div]
  simp only [kOf_smul, ← Finset.smul_sum]
  rw [smul_comm (2 : K) d⁻¹, ← smul_add, quad_smul]

end

/-! ## BK4: the factor family as component polynomials over `Kbar` -/

section

open EndgameFrame262

/-- The component polynomial ring of level `h` over `Kbar` (009 `Component`, four coordinates per hard leg). -/
abbrev Comp (h : ℕ) : Type := ConstrainedGramActual.Component (K := Kbar) (ι := Fin h) (σ := Fin 4)

/-- The four-dimensional shell ideal (009 `shellIdeal` of the split metric `NullShiftDomain.gram`). -/
abbrev shell (h : ℕ) : Ideal (Comp h) :=
  ConstrainedGramActual.shellIdeal (ι := Fin h) (NullShiftDomain.gram (K := Kbar))

/-- The 009 momenta as component polynomials (`none ↦ −∑ hard`). -/
def mom (h : ℕ) : Option (Fin h) → Fin 4 → Comp h :=
  ConstrainedGramActual.momentum (K := Kbar) (ι := Fin h) (σ := Fin 4)

/-- The split metric with constant polynomial entries. -/
def gramC (h : ℕ) : Matrix (Fin 4) (Fin 4) (Comp h) := (NullShiftDomain.gram (K := Kbar)).map MvPolynomial.C

/-- `Δ` as a component polynomial. -/
def detPoly (h : ℕ) : Comp h := cramerDet (mom h)

/-- The anchor coefficient `β_t` as a component polynomial (`ha0` factor). -/
def coeffPoly (h : ℕ) (t : Fin 4) : Comp h := beta (mom h) t

/-- The cleared coefficient `α_o` as a component polynomial. -/
def alphaPoly (h : ℕ) (o : Option (Fin h)) : Comp h := alpha (mom h) o

def pairPoly (h : ℕ) (i : Fin h) : Comp h := pairF (gramC h) (mom h) i

def baseHardPoly (h : ℕ) (T : Finset ℕ) : Comp h := baseHardF (gramC h) (mom h) T

def baseMixedPoly (h : ℕ) (J : Finset ℕ) : Comp h := baseMixedF (gramC h) (mom h) J

/-- The soft hard factor with the cleared coefficients `α` (equal to `Δ²` times the factor at `a = α / Δ`). -/
def softHardPoly (h : ℕ) (o0 : Option (Fin h)) (T : Finset ℕ) : Comp h :=
  softHardF (gramC h) (mom h) (alphaPoly h) o0 T

def softMixedPoly (h : ℕ) (i : Fin h) (J : Finset ℕ) : Comp h :=
  softMixedF (gramC h) (mom h) (alphaPoly h) i J

open Classical in
/-- **The factor family `𝓕 h`** (BK2 + BK3 as component polynomials): anchor coefficients, coefficient differences
with an anchor, pair factors, base hard/mixed channel factors (230 classes), soft hard factors (`SoftIdx`) and soft
mixed factors (`SoftMixIdx`). -/
def chartFactors (h : ℕ) : Finset (Comp h) :=
  Finset.univ.image (coeffPoly h) ∪
  (((Finset.univ ×ˢ Finset.univ).filter
      (fun q : Option (Fin h) × Option (Fin h) => q.1 ≠ q.2 ∧ anchorIdx q.1 ≠ none)).image
      (fun q => alphaPoly h q.1 - alphaPoly h q.2) ∪
  (Finset.univ.image (pairPoly h) ∪
  (((Finset.Icc 1 h).powerset.filter (ShiftRootClassification230.HardOddClass h)).image (baseHardPoly h) ∪
  (((Finset.Icc 1 h).powerset.filter (ShiftRootClassification230.MixedEvenClass h)).image (baseMixedPoly h) ∪
  ((((Finset.univ : Finset (Option (Fin h))) ×ˢ (Finset.Icc 1 h).powerset).filter
      (fun q => SoftIdx h q.1 q.2)).image (fun q => softHardPoly h q.1 q.2) ∪
  (((Finset.univ : Finset (Fin h)) ×ˢ (Finset.Icc 1 h).powerset).filter
      (fun q => SoftMixIdx h q.1 q.2)).image (fun q => softMixedPoly h q.1 q.2))))))

open Classical in
/-- **Membership in `𝓕 h`, class by class.** -/
theorem forall_chartFactors_iff (h : ℕ) (P : Comp h → Prop) :
    (∀ F ∈ chartFactors h, P F) ↔
      (∀ t, P (coeffPoly h t)) ∧
      (∀ o o', o ≠ o' → anchorIdx o ≠ none → P (alphaPoly h o - alphaPoly h o')) ∧
      (∀ i, P (pairPoly h i)) ∧
      (∀ T, ShiftRootClassification230.HardOddClass h T → P (baseHardPoly h T)) ∧
      (∀ J, ShiftRootClassification230.MixedEvenClass h J → P (baseMixedPoly h J)) ∧
      (∀ o0 T, SoftIdx h o0 T → P (softHardPoly h o0 T)) ∧
      (∀ i J, SoftMixIdx h i J → P (softMixedPoly h i J)) := by
  have hsub : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (h + 2 - 2) → T ∈ (Finset.Icc 1 h).powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    rwa [show h + 2 - 2 = h by omega] at hT
  constructor
  · intro H
    refine ⟨fun t => H _ ?_, fun o o' hne hA => H _ ?_, fun i => H _ ?_, fun T hT => H _ ?_,
      fun J hJ => H _ ?_, fun o0 T hT => H _ ?_, fun i J hJ => H _ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem (coeffPoly h) (a := t) (Finset.mem_univ _))
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image_of_mem (fun q : Option (Fin h) × Option (Fin h) => alphaPoly h q.1 - alphaPoly h q.2)
        (a := (o, o'))
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (pairPoly h) (a := i) (Finset.mem_univ _))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (baseHardPoly h) (a := T)
          (Finset.mem_filter.mpr ⟨hsub T hT.1, hT⟩)))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem (baseMixedPoly h) (a := J) (Finset.mem_filter.mpr ⟨hsub J hJ.1, hJ⟩))))))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))))
      exact Finset.mem_image_of_mem (fun q : Option (Fin h) × Finset ℕ => softHardPoly h q.1 q.2) (a := (o0, T))
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powerset.mpr hT.1⟩, hT⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))))
      exact Finset.mem_image_of_mem (fun q : Fin h × Finset ℕ => softMixedPoly h q.1 q.2) (a := (i, J))
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powerset.mpr hJ.1⟩, hJ⟩)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ F hF
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hF
      exact h1 t
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hF
      have hq' := (Finset.mem_filter.mp hq).2
      exact h2 q.1 q.2 hq'.1 hq'.2
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
      exact h3 i
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
      exact h4 T (Finset.mem_filter.mp hT).2
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hF
      exact h5 J (Finset.mem_filter.mp hJ).2
    rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hF
      exact h6 q.1 q.2 (Finset.mem_filter.mp hq).2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hF
      exact h7 q.1 q.2 (Finset.mem_filter.mp hq).2

/-! ### Evaluation at a component point -/

variable {h : ℕ}

theorem eval_mom (x : Fin h × Fin 4 → Kbar) :
    (fun o ν => (MvPolynomial.aeval x).toRingHom (mom h o ν)) = chartLeg x :=
  funext fun o => aeval_momentum_eq_chartLeg x o

theorem eval_gramC (x : Fin h × Fin 4 → Kbar) :
    (gramC h).map (MvPolynomial.aeval x).toRingHom = NullShiftDomain.gram := by
  ext μ ν
  simp [gramC]

theorem eval_detPoly (x : Fin h × Fin 4 → Kbar) :
    MvPolynomial.aeval x (detPoly h) = cramerDet (chartLeg x) := by
  rw [← eval_mom x, cramerDet_map]
  rfl

theorem eval_alphaPoly (x : Fin h × Fin 4 → Kbar) (o : Option (Fin h)) :
    MvPolynomial.aeval x (alphaPoly h o) = alpha (chartLeg x) o := by
  rw [← eval_mom x, alpha_map]
  rfl

theorem eval_alphaPoly_fun (x : Fin h × Fin 4 → Kbar) :
    (fun o => (MvPolynomial.aeval x).toRingHom (alphaPoly h o)) = alpha (chartLeg x) :=
  funext fun o => eval_alphaPoly x o

theorem eval_coeffPoly (x : Fin h × Fin 4 → Kbar) (t : Fin 4) :
    MvPolynomial.aeval x (coeffPoly h t) = beta (chartLeg x) t := by
  rw [← eval_mom x, beta_map]
  rfl

theorem eval_pairPoly (x : Fin h × Fin 4 → Kbar) (i : Fin h) :
    MvPolynomial.aeval x (pairPoly h i) = pairF NullShiftDomain.gram (chartLeg x) i := by
  have h1 := pairF_map (MvPolynomial.aeval x).toRingHom (gramC h) (mom h) i
  rw [eval_gramC, eval_mom] at h1
  exact h1

theorem eval_baseHardPoly (x : Fin h × Fin 4 → Kbar) (T : Finset ℕ) :
    MvPolynomial.aeval x (baseHardPoly h T) = baseHardF NullShiftDomain.gram (chartLeg x) T := by
  have h1 := baseHardF_map (MvPolynomial.aeval x).toRingHom (gramC h) (mom h) T
  rw [eval_gramC, eval_mom] at h1
  exact h1

theorem eval_baseMixedPoly (x : Fin h × Fin 4 → Kbar) (J : Finset ℕ) :
    MvPolynomial.aeval x (baseMixedPoly h J) = baseMixedF NullShiftDomain.gram (chartLeg x) J := by
  have h1 := baseMixedF_map (MvPolynomial.aeval x).toRingHom (gramC h) (mom h) J
  rw [eval_gramC, eval_mom] at h1
  exact h1

theorem eval_softHardPoly (x : Fin h × Fin 4 → Kbar) (o0 : Option (Fin h)) (T : Finset ℕ) :
    MvPolynomial.aeval x (softHardPoly h o0 T) =
      softHardF NullShiftDomain.gram (chartLeg x) (alpha (chartLeg x)) o0 T := by
  have h1 := softHardF_map (MvPolynomial.aeval x).toRingHom (gramC h) (mom h) (alphaPoly h) o0 T
  rw [eval_gramC, eval_mom, eval_alphaPoly_fun] at h1
  exact h1

theorem eval_softMixedPoly (x : Fin h × Fin 4 → Kbar) (i : Fin h) (J : Finset ℕ) :
    MvPolynomial.aeval x (softMixedPoly h i J) =
      softMixedF NullShiftDomain.gram (chartLeg x) (alpha (chartLeg x)) i J := by
  have h1 := softMixedF_map (MvPolynomial.aeval x).toRingHom (gramC h) (mom h) (alphaPoly h) i J
  rw [eval_gramC, eval_mom, eval_alphaPoly_fun] at h1
  exact h1

/-- A point of the shell zero locus gives null, conserved explicit legs. -/
theorem shell_point (x : Fin h × Fin 4 → Kbar) (hx : x ∈ MvPolynomial.zeroLocus Kbar (shell h)) :
    (∀ o, Matrix.toBilin' NullShiftDomain.gram (chartLeg x o) (chartLeg x o) = 0) ∧
      ∑ o, chartLeg x o = 0 := by
  have hx' := (FixedSumJacobian.mem_zeroLocus (ι := Fin h) (NullShiftDomain.gram (K := Kbar)) 0
    (fun i μ => x (i, μ))).mp hx
  have hfin : FixedSumJacobian.finalMomentum (0 : Fin 4 → Kbar) (fun i μ => x (i, μ)) = chartLeg x none := by
    simp [FixedSumJacobian.finalMomentum, chartLeg]
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => rw [← hfin]; exact hx'.1
    | some i => exact hx'.2 i
  · rw [Fintype.sum_option]
    simp [chartLeg]

/-! ### BK4: the chart reduction -/

/-- **BK4 (the four-dimensional chart, conditional on the per-factor residual).**  For every even `h ≥ 6` and every
rational Mandelstam polynomial `pc` of degree at most four with `ContactRep.{0,0} h pc`: if the Cramer determinant
`Δ` and every member of the explicit factor family `chartFactors h` lie outside the four-dimensional shell ideal, then
`FourDChart h pc`, with chart polynomial `g = Δ · ∏_{F ∈ 𝓕 h} F`.  The premise `hF` is the named residual (a list of
concrete non-membership statements, one per factor). -/
theorem fourDChart_of_factors (h : ℕ) (hh : 6 ≤ h) (he : Even h) (pc : MQ h) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} h pc) (hΔ : detPoly h ∉ shell h)
    (hF : ∀ F ∈ chartFactors h, F ∉ shell h) : FourDChart h pc := by
  have hprime : (shell h).IsPrime :=
    FixedSumThirdLegCoordinates.actual_ideal_isPrime (K := Kbar) (ι := Fin h)
      NullShiftDomain.gram gram_symm gram_separatingLeft (by simp) (by rw [Fintype.card_fin]; omega)
      (0 : Fin 4 → Kbar)
  refine ⟨detPoly h * ∏ F ∈ chartFactors h, F, ?_, ?_⟩
  · intro hmem
    rcases hprime.mul_mem_iff_mem_or_mem.mp hmem with h1 | h1
    · exact hΔ h1
    · obtain ⟨F, hF1, hF2⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hprime)).mp h1
      exact hF F hF1 hF2
  · intro x hx hg
    rw [map_mul, map_prod] at hg
    have hΔx : cramerDet (chartLeg x) ≠ 0 := by
      rw [← eval_detPoly]
      exact left_ne_zero_of_mul hg
    have hFx : ∀ F ∈ chartFactors h, MvPolynomial.aeval x F ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg)
    obtain ⟨hcoef, hdiff, hpair, hbh, hbm, hsh, hsm⟩ := (forall_chartFactors_iff h _).mp hFx
    obtain ⟨hnull, hcons⟩ := shell_point x hx
    rw [aeval_raw_eq_physTable]
    refine softcount_vanishing_of_factors NullShiftDomain.gram (fun u v => gram_symm u v) (by omega) he
      (chartLeg x) hnull (fun o => alpha (chartLeg x) o / cramerDet (chartLeg x)) ?_
      (cramer_injective _ hΔx fun o o' hne hA => ?_) (cramer_hshift (by omega) _ hcons) pc hdeg hrep
      (fun i => ?_) (fun T hT => ?_) (fun J hJ => ?_) (fun o0 T hT => ?_) (fun i J hJ => ?_)
    · intro o
      refine div_ne_zero ?_ hΔx
      rcases hA : anchorIdx o with _ | t
      · rw [alpha_of_none _ hA]
        exact mul_ne_zero (cConst_ne_zero o) hΔx
      · simp only [alpha, hA]
        rw [← eval_coeffPoly]
        exact hcoef t
    · rw [← eval_alphaPoly, ← eval_alphaPoly, ← map_sub]
      exact hdiff o o' hne hA
    · rw [← eval_pairPoly]
      exact hpair i
    · rw [← eval_baseHardPoly]
      exact hbh T hT
    · rw [← eval_baseMixedPoly]
      exact hbm J hJ
    · rw [softHardF_div, ← eval_softHardPoly]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hΔx)) (hsh o0 T hT)
    · rw [softMixedF_div, ← eval_softMixedPoly]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hΔx)) (hsm i J hJ)

/-- **BK4, class by class.**  The same reduction with the residual listed per factor class. -/
theorem fourDChart_of_classes (h : ℕ) (hh : 6 ≤ h) (he : Even h) (pc : MQ h) (hdeg : pc.totalDegree ≤ 4)
    (hrep : ContactRep.{0, 0} h pc) (hΔ : detPoly h ∉ shell h)
    (hcoef : ∀ t, coeffPoly h t ∉ shell h)
    (hdiff : ∀ o o', o ≠ o' → anchorIdx o ≠ none → alphaPoly h o - alphaPoly h o' ∉ shell h)
    (hpair : ∀ i, pairPoly h i ∉ shell h)
    (hbh : ∀ T, ShiftRootClassification230.HardOddClass h T → baseHardPoly h T ∉ shell h)
    (hbm : ∀ J, ShiftRootClassification230.MixedEvenClass h J → baseMixedPoly h J ∉ shell h)
    (hsh : ∀ o0 T, SoftIdx h o0 T → softHardPoly h o0 T ∉ shell h)
    (hsm : ∀ i J, SoftMixIdx h i J → softMixedPoly h i J ∉ shell h) : FourDChart h pc :=
  fourDChart_of_factors h hh he pc hdeg hrep hΔ
    ((forall_chartFactors_iff h _).mpr ⟨hcoef, hdiff, hpair, hbh, hbm, hsh, hsm⟩)

end

end

end YMEYM.FourDChart268Chart
