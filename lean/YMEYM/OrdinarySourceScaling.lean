import YMEYM.DiskOrdinaryAllN
import YMEYM.DiskOrdinaryNormalized

set_option autoImplicit false

/-!
# Homogeneous cross terms and the correctly normalized ordinary source

The general result still assumes the actual cross term vanishes at P. Its value
at c P follows from bilinearity and is no longer a second obligation. The
prefixed auxiliary row then vanishes at every collinear split, not only 1/2.
This is an algebraic extension of the row statement; no general-split string
dictionary is asserted. Physical rational functions retain their nonzero
propagator domain. The equal-split paper entry is H1 C = 2 K1 C.
-/

namespace YMEYM.OrdinarySourceScaling

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity
open YMEYM.DiskKernelRows YMEYM.DiskOrdinaryAllN

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The open cross term is a homogeneous quadratic expression in its probe. -/
theorem crossTermVanishes_smul {S : List V} {a : V}
    (h : CrossTermVanishes B S a) (c : K) :
    CrossTermVanishes B S (c • a) := by
  unfold CrossTermVanishes at h ⊢
  have heq : ((cuts1 S).map fun t =>
      (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 (c • a) *
        B (c • a) (Yvec B t.1 t.2.1 t.2.2)).sum
      = c ^ 2 * ((cuts1 S).map fun t =>
      (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
        B a (Yvec B t.1 t.2.1 t.2.2)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, h, mul_zero]

/-- One probe suffices for the two probe hypotheses in component 037. -/
theorem crossTerm_at_parent_and_half {S : List V} {P : V}
    (h : CrossTermVanishes B S P) :
    CrossTermVanishes B S P ∧ CrossTermVanishes B S ((1 / 2 : K) • P) :=
  ⟨h, crossTermVanishes_smul B h (1 / 2)⟩

/-- Root Adler plus the actual row decomposition propagates to every c P.
The cross-term hypothesis remains explicit at P for every even infix. -/
theorem rowSumNumerPre_smul_eq_zero {x : V} {S : List V} {P : V} (c : K)
    (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (hodd : S.length % 2 = 1) (hrowreg : RowReg B S)
    (hregE0 : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2,
      Reg B ((x :: r) ++ [(0 : V)]))
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2,
      Reg B ((r ++ [P]) ++ [(0 : V)]))
    (hcons : x + S.sum + P = 0)
    (hcross : ∀ S' : List V, S' <:+: S → Even S'.length → CrossTermVanishes B S' P) :
    rowSumNumerPre B x S (c • P) = 0 := by
  have hnullc : B (c • P) (c • P) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  have hzeroP := rowSumNumerPre_conserved_eq_zero B hcons hP hnull hodd hregSoft
  have hQP : (4 : K) * Qpre B x S P = 0 := by
    rw [← rowSumNumerPre_eq_quadratic B hsymm hx hnull hP hodd hrowreg hregE0 hcross]
    exact hzeroP
  rw [rowSumNumerPre_eq_quadratic B hsymm hx hnull hnullc hodd hrowreg hregE0
    (fun S' hS' hev => crossTermVanishes_smul B (hcross S' hS' hev) c), Qpre_smul]
  calc
    (4 : K) * (c ^ 2 * Qpre B x S P) = c ^ 2 * (4 * Qpre B x S P) := by ring
    _ = 0 := by rw [hQP, mul_zero]

/-- Paper-normalized ordinary zero, with only one cross-term probe per infix.
This is a conditional all-n theorem; it does not prove the remaining L2 input. -/
theorem ordinarySource_eq_zero_of_cross [CharZero K]
    (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels n, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels n).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels n).map k))
    (hregE0 : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (r.map k ++ [P] ++ [(0 : V)]))
    (hcross : ∀ S' : List V, S' <:+: (hardLabels n).map k → Even S'.length →
      CrossTermVanishes B S' P) :
    DiskOrdinaryNormalized.ordinarySource B k P n = 0 := by
  rw [DiskOrdinaryNormalized.ordinarySource_eq_two_raw]
  rw [diskOrdinarySource_eq_zero B n hn heven k P hsymm hx hnull hP hcons hrowreg hregE0 hregSoft
    (fun S' hS' hev => crossTerm_at_parent_and_half B (hcross S' hS' hev)), mul_zero]

/-- The eight-input theorem in the paper normalization. All regularity
hypotheses are explicit; no cross-term identity is assumed in this corollary. -/
theorem ordinarySource_eight_of_kinematics [CharZero K] (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels 8, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels 8).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels 8).map k))
    (hregE0 : ∀ l ∈ hardLabels 8, ∀ r ∈ orderings 8 l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels 8, ∀ r ∈ orderings 8 l, Reg B (r.map k ++ [P] ++ [(0 : V)]))
    (d234 : B (k 2 + k 3 + k 4) (k 2 + k 3 + k 4) ≠ 0)
    (d235 : B (k 2 + k 3 + k 5) (k 2 + k 3 + k 5) ≠ 0)
    (d245 : B (k 2 + k 4 + k 5) (k 2 + k 4 + k 5) ≠ 0)
    (d345 : B (k 3 + k 4 + k 5) (k 3 + k 4 + k 5) ≠ 0)
    (d346 : B (k 3 + k 4 + k 6) (k 3 + k 4 + k 6) ≠ 0)
    (d356 : B (k 3 + k 5 + k 6) (k 3 + k 5 + k 6) ≠ 0)
    (d456 : B (k 4 + k 5 + k 6) (k 4 + k 5 + k 6) ≠ 0) :
    DiskOrdinaryNormalized.ordinarySource B k P 8 = 0 := by
  rw [DiskOrdinaryNormalized.ordinarySource_eq_two_raw,
    diskOrdinarySource_eight_of_kinematics B k P hsymm hx hnull hP hcons hrowreg hregE0 hregSoft
      d234 d235 d245 d345 d346 d356 d456, mul_zero]

end YMEYM.OrdinarySourceScaling
