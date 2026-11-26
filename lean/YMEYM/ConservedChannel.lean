import YMEYM.ConservedShift
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-!
# Conserved shifts avoiding every leading channel zero

Paper v1.14 `eq:soft-shift`, the large-z step before `eq:soft-degree-count`.
Starting from a separating conservation-kernel vector b, vary a=1+t b.
Every original regular channel has a nonzero constant term as a polynomial
in t. Finitely many such polynomials and soft-factor constraints can be
avoided simultaneously over an infinite field. This proves the required
regularity at infinity rather than assuming it for the chosen shift.
Channels may be any fixed linear combinations of the external momenta,
including a half-weight parent momentum at the equal-split endpoint.

Simplicity, mutual separation and soft-point coincidences of finite channel
roots are distinct conditions and are not claimed here.
-/

namespace YMEYM.ConservedChannel

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

theorem common_nonroot [Infinite K] {J : Type*} [Fintype J]
    (q : J → K[X]) (hq : ∀ j, q j ≠ 0) : ∃ t : K, ∀ j, (q j).eval t ≠ 0 := by
  have hp : (∏ j, q j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hq j)
  have he : ∃ t : K, (∏ j, q j).eval t ≠ 0 := by
    by_contra h
    push Not at h
    apply hp
    apply Polynomial.funext
    intro t
    simpa using h t
  obtain ⟨t,ht⟩ := he
  refine ⟨t,?_⟩
  have ht' : (∏ j, (q j).eval t) ≠ 0 := by simpa only [eval_prod] using ht
  exact fun j => Finset.prod_ne_zero_iff.mp ht' j (Finset.mem_univ j)

variable {V : Type*} [AddCommGroup V] [Module K V]

def channelPolynomial (g : LinearMap.BilinForm K V) (u v : V) : K[X] :=
  C (g v v)*X^2+C (g u v+g v u)*X+C (g u u)

theorem eval_channelPolynomial (g : LinearMap.BilinForm K V) (u v : V) (t : K) :
    (channelPolynomial g u v).eval t = g (u+t • v) (u+t • v) := by
  simp [channelPolynomial, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

theorem channelPolynomial_ne_zero (g : LinearMap.BilinForm K V) (u v : V)
    (hu : g u u ≠ 0) : channelPolynomial g u v ≠ 0 := by
  intro hz
  have h := congrArg (fun q : K[X] => q.eval 0) hz
  simp [channelPolynomial] at h
  exact hu h

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem affine_channel_sum (p : I → V) (b : I → K) (S : Finset I) (t : K) :
    (∑ i ∈ S, (1+t*b i) • p i) =
      (∑ i ∈ S, p i)+t • (∑ i ∈ S, b i • p i) := by
  simp only [add_smul, one_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

omit [DecidableEq I] in
theorem weighted_affine_channel_sum (p : I → V) (b μ : I → K) (t : K) :
    (∑ i, (μ i*(1+t*b i)) • p i) =
      (∑ i, μ i • p i)+t • (∑ i, (μ i*b i) • p i) := by
  have hf : ∀ i, μ i*(1+t*b i)=μ i+t*(μ i*b i) := by intro i; ring
  simp only [hf, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- A conserved shift with distinct nonzero coefficients and all prescribed
leading channel norms nonzero, for every finite channel family. -/
theorem exists_shift_regular_at_infinity [Infinite K] {J : Type*} [Fintype J]
    (g : LinearMap.BilinForm K V) (p : I → V)
    (hsum : ∑ i, p i = 0) (hspan : ConservedShift.ComplementsSpan K p)
    (channels : J → I → K)
    (hreg : ∀ j, g (∑ i, channels j i • p i) (∑ i, channels j i • p i) ≠ 0) :
    ∃ a : I → K, (∑ i, a i • p i = 0) ∧ (∀ i, a i ≠ 0) ∧
      Function.Injective a ∧
      (∀ j, g (∑ i, (channels j i*a i) • p i) (∑ i, (channels j i*a i) • p i) ≠ 0) ∧
      ∀ z : K, ∑ i, (1-z*a i) • p i = 0 := by
  classical
  obtain ⟨b,hb,_hb0,hbinj,_⟩ := ConservedShift.exists_conserved_shift p hsum hspan
  let Q : (I ⊕ (J ⊕ Unit)) → K[X] := fun index => match index with
    | Sum.inl i => 1+C (b i)*X
    | Sum.inr (Sum.inl j) => channelPolynomial g
        (∑ i, channels j i • p i) (∑ i, (channels j i*b i) • p i)
    | Sum.inr (Sum.inr _) => X
  have hQ : ∀ index, Q index ≠ 0 := by
    intro index
    rcases index with i | (j | u)
    · intro hz
      have h := congrArg (fun q : K[X] => q.eval 0) hz
      simp [Q] at h
    · exact channelPolynomial_ne_zero g _ _ (hreg j)
    · exact X_ne_zero
  obtain ⟨t,ht⟩ := common_nonroot Q hQ
  have ht0 : t ≠ 0 := by simpa [Q] using ht (Sum.inr (Sum.inr ()))
  let a : I → K := fun i => 1+t*b i
  have ha : ∑ i, a i • p i = 0 := by
    simpa [a, hsum, hb] using affine_channel_sum p b Finset.univ t
  refine ⟨a,ha,?_,?_,?_,?_⟩
  · intro i
    have hn := ht (Sum.inl i)
    change (1+C (b i)*X).eval t ≠ 0 at hn
    change 1+t*b i ≠ 0
    simpa only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_comm (b i) t] using hn
  · intro i j hij
    apply hbinj
    have he : t*b i=t*b j := add_left_cancel hij
    exact mul_left_cancel₀ ht0 he
  · intro j
    have hn := ht (Sum.inr (Sum.inl j))
    change (channelPolynomial g _ _).eval t ≠ 0 at hn
    rw [eval_channelPolynomial] at hn
    simpa [a,weighted_affine_channel_sum] using hn
  · exact ConservedShift.sum_shifted_smul_eq_zero hsum ha

end

end YMEYM.ConservedChannel
