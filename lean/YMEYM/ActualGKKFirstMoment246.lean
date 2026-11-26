import YMEYM.CyclicRowFactorisation243
import YMEYM.ActualBGGKKCoeff122
import YMEYM.ActualCayleyBAS156

/-!
# 246 (part 2) — actual BG / Cayley generalized-KK first moments and scalar moment algebra

Provenance: this module is the frozen exploration source `WrappingLemmas.lean` of the 2026-09-30
Codex-side route exploration (GPT-6.1 Sol max explorer; source SHA-256
`9e0e7d5f778c4c5886e6cab97d2def43ce25a262f382e26cf5a7528ff2446ff5`, saved under
`formal/audits/2026-09-30-theorem1-route/proposals/`), integrated by the Claude coordinator with
two mechanical changes only: the namespace is `YMEYM.ActualGKKFirstMoment246` instead of
`RootWrapping20260930`, and the trailing `#check` / `#print axioms` commands are removed (the
driver audit prints them). No statement or proof was changed.

Contents: bilinear phase transport under momentum conservation (`conservation_transport`,
`conserved_transport`, `reference_transport`), the scalar moment expansion of the literal 029
`K₁`/`K₃` normalisation (`row_residual`), the three-letter moments (`triple_moments`), and the
first generalized-KK moment of the actual BG numerators (`actual_BG_first_moment`, derived from 122
`actual_BG_generalized_KK_explicit`) and of the actual Cayley numerators
(`actual_cayley_GKK_first_moment`, through the 156 BG expansion). The first moment is derived, not
assumed. This file does not prove any all-block cyclic row, the corrected-period dictionary, or
Theorem 1, which remains OPEN. Author-side development, not accepted.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace YMEYM.ActualGKKFirstMoment246

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Exact conservation-defect term before imposing the cut. -/
theorem conservation_transport (B : LinearMap.BilinForm K V)
    (U T M P : V) (I : K) :
    I + 2 * B U P + 2 * B U M =
      I - 2 * B U T + 2 * B U (P + T + M) := by
  simp only [map_add]
  ring

/-- On a conserved point the phase is block-local; the cut is unnecessary here. -/
theorem conserved_transport (B : LinearMap.BilinForm K V)
    (U T M P : V) (I : K) (hcons : P + T + M = 0) :
    I + 2 * B U P + 2 * B U M = I - 2 * B U T := by
  rw [conservation_transport, hcons, map_zero]
  ring

/-- Reference-order form separates the internal shuffle inversion from the cut. -/
theorem reference_transport (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (U T Delta : V) (I : K) :
    I - 2 * B U T + 2 * B U Delta =
      (I - B U U) + B (T - U) (T - U) - B T T + 2 * B U Delta := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [hs T U]
  ring

/-- Complete moment expansion of the literal 029 K1/K3 normalization.
This is an identity even when none of the three moments vanishes. -/
theorem row_residual {A : Type*} (S : List A) (f d bf : A → K)
    (eta q E eps F bbar : K) :
    (S.map fun x => eta * q *
      (-(E + d x) ^ 2 * f x - q ^ 2 * f x / 3 + bf x / 3)).sum -
      eps * eta * q * (-E ^ 2 * F - q ^ 2 * F / 3 + bbar / 3) =
    eta * q *
      (-(E ^ 2 + q ^ 2 / 3) * ((S.map f).sum - eps * F) -
       2 * E * (S.map fun x => d x * f x).sum +
       ((S.map bf).sum - 3 * (S.map fun x => (d x) ^ 2 * f x).sum -
         eps * bbar) / 3) := by
  have hsum : (S.map fun x => eta * q *
      (-(E + d x) ^ 2 * f x - q ^ 2 * f x / 3 + bf x / 3)).sum =
      eta * q * (-(E ^ 2 + q ^ 2 / 3) * (S.map f).sum -
        2 * E * (S.map fun x => d x * f x).sum +
        ((S.map bf).sum - 3 * (S.map fun x => (d x) ^ 2 * f x).sum) / 3) := by
    induction S with
    | nil => simp
    | cons x S ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  rw [hsum]
  ring

/-- Analytic middle-anchored triple moments: f=(−a,−b), delta=(b,−a).
The second corrected moment is a signed scalar, not an average of bf. -/
theorem triple_moments (a b c : K) (hcut : a + b + c = 0) :
    -a + -b = -(-c) ∧
    b * (-a) + (-a) * (-b) = 0 ∧
    a * b * c + a * b * c -
      3 * (b ^ 2 * (-a) + (-a) ^ 2 * (-b)) = -(a * b * c) := by
  constructor
  · linear_combination -hcut
  constructor
  · ring
  · linear_combination 3 * a * b * hcut

open Polynomial YMEYM.TruncatedPhase095 YMEYM.DiskPeriodBG
open YMEYM.ActualBGGKK122 YMEYM.BraidedPhaseDictionary111
open YMEYM.BraidedShuffleCoefficient102
local instance propDecidableWrapping (p : Prop) : Decidable p := Classical.propDecidable p

/-- Equality modulo X^3 retains coefficient one as well as coefficient two. -/
theorem coeff_one_of_quotient_eq {P Q : K[X]}
    (h : (Ideal.Quotient.mk (I3 K)) P =
      (Ideal.Quotient.mk (I3 K)) Q) : P.coeff 1 = Q.coeff 1 := by
  have hm : P - Q ∈ I3 K := Ideal.Quotient.eq.mp h
  have hd : (Polynomial.X : K[X]) ^ 3 ∣ P - Q :=
    Ideal.mem_span_singleton.mp hm
  have hz := (Polynomial.X_pow_dvd_iff.mp hd) 1 (by omega)
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using hz

theorem coeff_one_phase_actual (p u v : K) :
    (phaseActualPoly p u v).coeff 1 = p * u := by
  unfold phaseActualPoly actualPoly
  rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
  have hp : (q3Poly K p).coeff 1 = p := by simp [q3Poly, Polynomial.coeff_one]
  have hz : (q3Poly K p * (Polynomial.X ^ 2 * Polynomial.C (v / 6))).coeff 1 = 0 := by
    rw [← mul_assoc, Polynomial.coeff_mul_C]
    simp [Polynomial.coeff_mul_X_pow']
  rw [hp, hz]
  ring

/-- Leading first moment of finite GKK.  The even numerator supplies no X term. -/
theorem finite_gkk_first_coefficient {A : Type*} (n : ℕ) (S : List A)
    (p f bf : A → K) (F B : K)
    (h : const3 K F - z3 K ^ 2 * const3 K (B / 6) =
      (-1 : R3 K) ^ n * (S.map fun x => q3 K (p x) *
        (const3 K (f x) - z3 K ^ 2 * const3 K (bf x / 6))).sum) :
    (S.map fun x => p x * f x).sum = 0 := by
  let P := actualPoly F B
  let Q := Polynomial.C ((-1 : K) ^ n) *
    (S.map fun x => phaseActualPoly (p x) (f x) (bf x)).sum
  have hq : (Ideal.Quotient.mk (I3 K)) P =
      (Ideal.Quotient.mk (I3 K)) Q := by
    calc
      _ = const3 K F - z3 K ^ 2 * const3 K (B / 6) := map_actualPoly F B
      _ = _ := h
      _ = _ := by
        simp only [Q, map_mul, map_poly_list_sum, map_phaseActualPoly, map_neg_one_pow]
  have hc := coeff_one_of_quotient_eq hq
  have hsum (ys : List A) :
      ((ys.map fun x => phaseActualPoly (p x) (f x) (bf x)).sum).coeff 1 =
        (ys.map fun x => p x * f x).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp [ih, coeff_one_phase_actual]
  have hpcoef : P.coeff 1 = 0 := by
    simp [P, actualPoly]
  have hEq : (0 : K) = (-1 : K) ^ n * (S.map fun x => p x * f x).sum := by
    rw [hpcoef] at hc
    simpa only [Q, Polynomial.coeff_C_mul, hsum] using hc
  exact (mul_eq_zero.mp hEq.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- Actual BG first moment: only proper channels and the zero whole-word root.
This is newly derived from 122, with no first-moment premise. -/
theorem actual_BG_first_moment (s : ℕ → ℕ → K) (a : ℕ)
    (B L U W : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (hBL : B.Perm L)
    (hproper : YMEYM.DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ W).Perm L) :
    (((L.erase a).permutations'.filter fun P => IsListShuffle U W.reverse P).map
      fun P => ((W.map (sp s a)).sum + inversionExponent s P U W) *
        (numer s (P ++ [a]) B).1).sum = 0 := by
  let S := (L.erase a).permutations'.filter fun P => IsListShuffle U W.reverse P
  let w : K := (W.map (sp s a)).sum
  let F : List ℕ → R3 K := fun P =>
    const3 K (numer s (P ++ [a]) B).1 -
      z3 K ^ 2 * const3 K ((numer s (P ++ [a]) B).2 / 6)
  have hsum (xs : List (List ℕ)) :
      q3 K w * (xs.map fun P => q3 K (inversionExponent s P U W) * F P).sum =
        (xs.map fun P => q3 K (w + inversionExponent s P U W) * F P).sum := by
    induction xs with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih, q3_add]
      ring
  have hR3 := actual_BG_generalized_KK_explicit s a B L U W hL ha
    (regular_erased_of_proper_perm s a B L hBL ha hproper) hproper hroot hword
  have hR3' : const3 K (numer s (U ++ [a] ++ W) B).1 -
      z3 K ^ 2 * const3 K ((numer s (U ++ [a] ++ W) B).2 / 6) =
      (-1 : R3 K) ^ W.length *
        (S.map fun P => q3 K (w + inversionExponent s P U W) * F P).sum := by
    calc
      _ = ((-1 : R3 K) ^ W.length * q3 K w) *
          (S.map fun P => q3 K (inversionExponent s P U W) * F P).sum := by
        simpa only [S, w, F] using hR3
      _ = (-1 : R3 K) ^ W.length *
          (q3 K w * (S.map fun P => q3 K (inversionExponent s P U W) * F P).sum) := by ring
      _ = _ := by rw [hsum]
  exact finite_gkk_first_coefficient W.length S
    (fun P => w + inversionExponent s P U W)
    (fun P => (numer s (P ++ [a]) B).1)
    (fun P => (numer s (P ++ [a]) B).2)
    (numer s (U ++ [a] ++ W) B).1 (numer s (U ++ [a] ++ W) B).2 hR3'

/-- Actual Cayley leading generalized-KK first moment on a proper-regular
zero-root hard block.  The 156 expansion supplies actual BG coefficients.
No corrected period/Cv identification and no first-moment premise is used. -/
theorem actual_cayley_GKK_first_moment (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (parent : V) (n : ℕ) (H U W : List ℕ) (a b : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : YMEYM.CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → YMEYM.CayleyTrees.prop B T ≠ 0)
    (hregular : YMEYM.DiskAmputatedSine085.ProperRegular
      (YMEYM.DiskSource.mandelstam B k parent n) H)
    (hroot : sA (YMEYM.DiskSource.mandelstam B k parent n) H = 0)
    (hword : (U ++ [a] ++ W).Perm H) :
    (((H.erase a).permutations'.filter fun P => IsListShuffle U W.reverse P).map
      fun P => ((W.map (sp (YMEYM.DiskSource.mandelstam B k parent n) a)).sum +
          inversionExponent (YMEYM.DiskSource.mandelstam B k parent n) P U W) *
        YMEYM.CayleyTrees.numer B ((P ++ [a]).map k)).sum = 0 := by
  let s := YMEYM.DiskSource.mandelstam B k parent n
  let S := (H.erase a).permutations'.filter fun P => IsListShuffle U W.reverse P
  let G := (YMEYM.ActualCayleyBAS156.middle H b a).permutations'
  let p : List ℕ → K := fun P => (W.map (sp s a)).sum + inversionExponent s P U W
  let coeff := YMEYM.ActualCayleyBAS156.cayleyCoefficient B k s H b a
  have hCPerm (gamma : List ℕ) (hgamma : gamma ∈ G) : (a :: gamma ++ [b]).Perm H := by
    have hp : gamma.Perm ((H.erase b).erase a) := List.mem_permutations'.mp hgamma
    have hae : a ∈ H.erase b := (hnd.mem_erase_iff).mpr ⟨hab, ha⟩
    have hbase : (b :: a :: gamma).Perm H :=
      ((hp.cons a).cons b).trans
        (((List.perm_cons_erase hae).symm.cons b).trans (List.perm_cons_erase hb).symm)
    exact (List.perm_append_comm (l₁ := a :: gamma) (l₂ := [b])).trans hbase
  have hlocal (gamma : List ℕ) (hgamma : gamma ∈ G) :
      (S.map fun P => p P * (numer s (P ++ [a]) (a :: gamma ++ [b])).1).sum = 0 := by
    have hc := hCPerm gamma hgamma
    have hrC := YMEYM.ActualPeriodReconstruction137.proper_regular_perm s hc.symm hregular
    have hzC : sA s (a :: gamma ++ [b]) = 0 := by
      rw [YMEYM.DiskLeadingDuality.sA_perm s hc, hroot]
    exact actual_BG_first_moment s a (a :: gamma ++ [b]) H U W hnd ha hc hrC hzC hword
  have hex (P : List ℕ) (hP : P ∈ S) :
      YMEYM.CayleyTrees.numer B ((P ++ [a]).map k) =
        YMEYM.ActualCayleyBAS156.bgCombination B k s H b a (P ++ [a]) := by
    have hp : P.Perm (H.erase a) := List.mem_permutations'.mp (List.mem_filter.mp hP).1
    have hpH : (P ++ [a]).Perm H :=
      (List.perm_append_comm (l₁ := P) (l₂ := [a])).trans
        ((hp.cons a).trans (List.perm_cons_erase ha).symm)
    exact YMEYM.ActualCayleyBAS156.actual_cayley_BG_expansion B k parent n H b a
      hsymm hnd h3 ho hb ha hab hhard hnull hprop hodd hregular hroot (P ++ [a]) hpH
  change (S.map fun P => p P * YMEYM.CayleyTrees.numer B ((P ++ [a]).map k)).sum = 0
  rw [List.map_congr_left fun P hP => congrArg (p P * ·) (hex P hP)]
  have hswap (xs ys : List (List ℕ)) (F : List ℕ → List ℕ → K) :
      (xs.map fun x => (ys.map fun y => F x y).sum).sum =
        (ys.map fun y => (xs.map fun x => F x y).sum).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← List.sum_map_add]
  have hexpand : (S.map fun P => p P *
      YMEYM.ActualCayleyBAS156.bgCombination B k s H b a (P ++ [a])).sum =
      (S.map fun P => (G.map fun gamma => coeff gamma *
        (p P * (numer s (P ++ [a]) (a :: gamma ++ [b])).1)).sum).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro P _
    unfold YMEYM.ActualCayleyBAS156.bgCombination
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro gamma _
    ring
  rw [hexpand, hswap]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨gamma, hgamma, rfl⟩ := List.mem_map.mp hv
  rw [List.sum_map_mul_left, hlocal gamma hgamma, mul_zero]

end
end YMEYM.ActualGKKFirstMoment246
