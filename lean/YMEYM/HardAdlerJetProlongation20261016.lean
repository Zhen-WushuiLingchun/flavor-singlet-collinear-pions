import YMEYM.JetFactorDegree20261014
import YMEYM.JetFourierEvaluation20261014

/-! H, module 1 (cc-physics-20261016). Jet-level prolongation of an evolutionary vector field
`delta pi_b = Q_b` on the actual free jet algebra `TwoClosedSecondJetNoether20261014.Jet`:
the derivation `prolong Q` sending `X (b, I)` to `D^I Q_b`, where `D^I = totalIdx I` is the
iterated actual total derivative `total` (well defined because the totals commute,
`total_commute`). We prove that `prolong Q` commutes with every `total mu`, is additive in `Q`,
and raises the field-factor count (`JetFactorDegree20261014.AtLeast`) by `s` when every `Q_b`
has at least `s + 1` factors. No symmetry, Ward or Euler identity is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open scoped BigOperators
open MvPolynomial

namespace YMEYM.ActionHardAdler20261016
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.PolynomialProperOrder20261014 (degree degree_add degree_single degree_zero)

/-! ## Field-factor counts of products -/

section Degree
variable {R σ : Type*} [CommRing R]

theorem atLeast_mono {k m : ℕ} {f : MvPolynomial σ R} (hkm : k ≤ m) (hf : AtLeast m f) : AtLeast k f :=
  fun d hd => hf d (by omega)

theorem atLeast_mul {a b : ℕ} {f g : MvPolynomial σ R} (hf : AtLeast a f) (hg : AtLeast b g) :
    AtLeast (a + b) (f * g) := by
  classical
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have huv' : uv.1 + uv.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hdeg : degree uv.1 + degree uv.2 = degree d := by rw [← degree_add, huv']
  by_cases hu : degree uv.1 < a
  · rw [hf _ hu, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem atLeast_X (v : σ) : AtLeast 1 (X v : MvPolynomial σ R) := by
  classical
  intro d hd
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [degree_single] at hd; omega
  · rfl

theorem atLeast_C_zero (r : R) : AtLeast 0 (C r : MvPolynomial σ R) := fun d hd => by omega

theorem atLeast_one_of_constant {f : MvPolynomial σ R} (hf : f.coeff 0 = 0) : AtLeast 1 f := by
  intro d hd
  have h0 : d = 0 := (YMEYM.PolynomialProperOrder20261014.degree_eq_zero d).mp (by omega)
  rw [h0, hf]

theorem atLeast_of_mul_X {k : ℕ} {f : MvPolynomial σ R} (v : σ) (hf : AtLeast k (f * X v)) :
    AtLeast (k - 1) f := by
  intro d hd
  have h := hf (d + Finsupp.single v 1) (by rw [degree_add, degree_single]; omega)
  rwa [coeff_mul_X] at h

theorem atLeast_pow {a : ℕ} {f : MvPolynomial σ R} (hf : AtLeast a f) (n : ℕ) :
    AtLeast (a * n) (f ^ n) := by
  induction n with
  | zero => simpa using atLeast_C_zero (σ := σ) (1 : R)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact atLeast_mul ih hf

theorem atLeast_monomial {k : ℕ} (m : σ →₀ ℕ) (c : R) (hm : k ≤ degree m) :
    AtLeast k (monomial m c : MvPolynomial σ R) := by
  classical
  intro d hd
  rw [coeff_monomial]
  split_ifs with h
  · subst h; omega
  · rfl

/-- Linear maps that raise the count on every monomial of count at least `k` raise it on
every polynomial of count at least `k` (decomposition `as_sum`, no cancellation argument). -/
theorem atLeast_of_monomials {τ : Type*} {k k' : ℕ} (F : MvPolynomial σ R →+ MvPolynomial τ R)
    (hF : ∀ (m : σ →₀ ℕ) (c : R), k ≤ degree m → AtLeast k' (F (monomial m c)))
    (f : MvPolynomial σ R) (hf : AtLeast k f) : AtLeast k' (F f) := by
  classical
  rw [f.as_sum, map_sum]
  apply atLeast_sum
  intro m hm
  exact hF m _ ((atLeast_iff_support k f).mp hf m hm)

/-- A derivation whose generator values all have at least `s + 1` factors raises the
factor count by `s`. Monomials are built by `induction_on_monomial`; no homogeneity input. -/
theorem derivation_atLeast (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (s : ℕ)
    (hD : ∀ v, AtLeast (s + 1) (D (X v))) (k : ℕ) (f : MvPolynomial σ R) (hf : AtLeast k f) :
    AtLeast (k + s) (D f) := by
  have hmono : ∀ (m : σ →₀ ℕ) (c : R), ∀ j, AtLeast j (monomial m c : MvPolynomial σ R) →
      AtLeast (j + s) (D (monomial m c)) := by
    intro m c
    refine MvPolynomial.induction_on_monomial
      (motive := fun p => ∀ j, AtLeast j p → AtLeast (j + s) (D p)) ?_ ?_ m c
    · intro a j _; rw [MvPolynomial.derivation_C]; exact atLeast_zero _
    · intro p v hp j hj
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : AtLeast (j - 1) p := atLeast_of_mul_X v hj
      apply atLeast_add
      · exact atLeast_mono (k := j + s) (m := j - 1 + (s + 1)) (by omega) (atLeast_mul h1 (hD v))
      · have := atLeast_mul (atLeast_X (R := R) v) (hp (j - 1) h1)
        exact atLeast_mono (k := j + s) (m := 1 + (j - 1 + s)) (by omega) this
  have : ∀ (m : σ →₀ ℕ) (c : R), k ≤ degree m → AtLeast (k + s) (D.toLinearMap.toAddMonoidHom (monomial m c)) :=
    fun m c hm => hmono m c k (atLeast_monomial m c hm)
  exact atLeast_of_monomials D.toLinearMap.toAddMonoidHom this f hf

end Degree

/-! ## Iterated total derivatives and the prolongation -/

section Prolong
variable {R A ι : Type*} [CommRing R]
local notation "J" => Jet (R := R) (A := A) (ι := ι)

instance total_leftComm : LeftCommutative (fun (mu : ι) (G : J) => total mu G) :=
  ⟨fun mu nu G => total_commute mu nu G⟩

/-- `D^I G`: the actual total derivatives `total mu`, `I mu` times each, in any order. -/
def totalIdx (I : ι →₀ ℕ) (G : J) : J :=
  Multiset.foldr (fun (mu : ι) (H : J) => total mu H) G (Finsupp.toMultiset I)

@[simp] theorem totalIdx_zero (G : J) : totalIdx (0 : ι →₀ ℕ) G = G := by
  simp [totalIdx]

theorem totalIdx_add_single (I : ι →₀ ℕ) (mu : ι) (G : J) :
    totalIdx (I + Finsupp.single mu 1) G = total mu (totalIdx I G) := by
  unfold totalIdx
  rw [map_add, Finsupp.toMultiset_single, one_nsmul, add_comm, Multiset.singleton_add, Multiset.foldr_cons]

theorem totalIdx_single (mu : ι) (G : J) : totalIdx (Finsupp.single mu 1) G = total mu G := by
  have h := totalIdx_add_single (0 : ι →₀ ℕ) mu G
  rwa [zero_add, totalIdx_zero] at h

theorem totalIdx_induction (P : (ι →₀ ℕ) → Prop) (h0 : P 0)
    (hs : ∀ I mu, P I → P (I + Finsupp.single mu 1)) (I : ι →₀ ℕ) : P I := by
  have key : ∀ (a : ι) (f : ι →₀ ℕ), P f → ∀ b : ℕ, P (Finsupp.single a b + f) := by
    intro a f hf b
    induction b with
    | zero => simpa using hf
    | succ b ihb =>
      have h := hs _ a ihb
      have he : Finsupp.single a b + f + Finsupp.single a 1 = Finsupp.single a (b + 1) + f := by
        rw [add_right_comm, ← Finsupp.single_add]
      rwa [he] at h
  induction I using Finsupp.induction with
  | zero => exact h0
  | single_add a b f _ _ ih => exact key a f ih b

theorem totalIdx_add (I : ι →₀ ℕ) (G H : J) : totalIdx I (G + H) = totalIdx I G + totalIdx I H := by
  induction I using totalIdx_induction with
  | h0 => simp
  | hs I mu ih => simp only [totalIdx_add_single, ih, map_add]

theorem totalIdx_C (I : ι →₀ ℕ) (hI : I ≠ 0) (r : R) : totalIdx I (C r : J) = 0 := by
  revert hI
  induction I using totalIdx_induction with
  | h0 => intro h; exact absurd rfl h
  | hs I mu ih =>
    intro _
    rw [totalIdx_add_single]
    by_cases h : I = 0
    · subst h; rw [totalIdx_zero]; exact MvPolynomial.derivation_C _ _
    · rw [ih h, map_zero]

theorem totalIdx_atLeast {k : ℕ} (I : ι →₀ ℕ) {G : J} (hG : AtLeast k G) : AtLeast k (totalIdx I G) := by
  induction I using totalIdx_induction with
  | h0 => simpa using hG
  | hs I mu ih => rw [totalIdx_add_single]; exact actual_total_atLeast ih mu

/-- The prolongation of `delta phi_b = Q_b`: `X (b, I) ↦ D^I Q_b`. -/
def prolong (Q : A → J) : Derivation R J J :=
  MvPolynomial.mkDerivation R (fun x => totalIdx x.2 (Q x.1))

@[simp] theorem prolong_X (Q : A → J) (b : A) (I : ι →₀ ℕ) :
    prolong Q (X (b, I) : J) = totalIdx I (Q b) := by
  simp [prolong]

theorem prolong_total (Q : A → J) (mu : ι) (G : J) :
    prolong Q (total mu G) = total mu (prolong Q G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf =>
    rcases x with ⟨b, I⟩
    have e1 : prolong Q (total mu (f * X (b, I))) = prolong Q (total mu f) * X (b, I) +
        total mu f * totalIdx I (Q b) + (prolong Q f * X (b, I + Finsupp.single mu 1) +
          f * totalIdx (I + Finsupp.single mu 1) (Q b)) := by
      rw [total_mul, total_X, map_add, Derivation.leibniz, Derivation.leibniz, prolong_X, prolong_X]
      simp only [smul_eq_mul]; ring
    have e2 : total mu (prolong Q (f * X (b, I))) = total mu (prolong Q f) * X (b, I) +
        prolong Q f * X (b, I + Finsupp.single mu 1) +
          (total mu f * totalIdx I (Q b) + f * total mu (totalIdx I (Q b))) := by
      rw [Derivation.leibniz, prolong_X, smul_eq_mul, smul_eq_mul, map_add, total_mul, total_mul, total_X]
      ring
    rw [e1, e2, hf, totalIdx_add_single]; ring

theorem prolong_add (Q Q' : A → J) : prolong (Q + Q') = prolong Q + prolong Q' := by
  apply MvPolynomial.derivation_ext
  rintro ⟨b, I⟩
  simp [totalIdx_add]

theorem prolong_atLeast (Q : A → J) (s : ℕ) (hQ : ∀ b, AtLeast (s + 1) (Q b)) (k : ℕ) (G : J)
    (hG : AtLeast k G) : AtLeast (k + s) (prolong Q G) := by
  apply derivation_atLeast _ s _ k G hG
  rintro ⟨b, I⟩
  rw [prolong_X]
  exact totalIdx_atLeast I (hQ b)

end Prolong
end
end YMEYM.ActionHardAdler20261016
