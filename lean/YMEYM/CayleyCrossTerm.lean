/-
# The actual Cayley cross term on a regular kinematic domain

The scalar probe is arbitrary. No momentum-conservation, null-probe, or
cross-term hypothesis enters the theorem. Regularity is explicitly retained.
-/
import YMEYM.CayleyShuffleTail

set_option autoImplicit false

namespace YMEYM.CayleyCrossTerm
open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity
  YMEYM.DiskKernelRows YMEYM.CayleyShuffleSplits YMEYM.CayleyShuffleReverse
  YMEYM.CayleyShuffleCharacter YMEYM.CayleyShuffleTail

section Main
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem four_Yvec (hsymm : ∀ v w, B v w = B w v) (A : List V) (x : V) (C : List V)
    (heven : (A ++ x :: C).length % 2 = 0)
    (hnull : ∀ v ∈ A ++ x :: C, B v v = 0) (hreg : SubwordReg B (A ++ x :: C)) :
    (4 : K) • Yvec B A x C = (-1 : K)^C.length • lvec B (A ++ x :: C)
      + tailSum (u B) A x C • total (A ++ x :: C) := by
  have point : ∀ r ∈ ordAt A x C,
      (4 : K) • Yword B r = lvec B r + u B r • total (A ++ x :: C) := by
    intro r hr
    have hlen := length_mem_ordAt hr
    have hne : r ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    rw [← phiVec_eq_Yword B (by omega) hne, lvec_eq,
      u_of_ne_nil B hne, ← total_mem_ordAt hr]
    module
  calc
    (4 : K) • Yvec B A x C = ((ordAt A x C).map fun r =>
        lvec B r + u B r • total (A ++ x :: C)).sum := by
      rw [Yvec, List.smul_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left point)
    _ = tailSum (lvec B) A x C + tailSum (u B) A x C • total (A ++ x :: C) := by
      rw [sum_map_add]
      congr 1
      · simp only [ordAt, tailSum, List.map_map, Function.comp_def]
      · simp only [ordAt, tailSum, List.map_map, Function.comp_def]
        rw [List.sum_smul, List.map_map]
        rfl
    _ = _ := by rw [tail_primitive B hsymm A x C hnull hreg]

omit [AddCommGroup V] [Module K V] in
theorem even_sign {m : ℕ} (hm : m % 2 = 0) : (-1 : K)^m = 1 := by
  obtain ⟨j, hj⟩ := Nat.even_iff.mpr hm
  rw [show m = 2 * j by omega, pow_mul, neg_one_sq, one_pow]

theorem sum_cuts1_linear (S : List V) (a : V) :
    ((cuts1 S).map fun t => B t.2.1 a).sum = B (total S) a := by
  induction S with
  | nil => simp [cuts1_nil, total]
  | cons x S ih =>
    simp only [cuts1_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      total, List.sum_cons, map_add, LinearMap.add_apply] at ih ⊢
    rw [ih]

theorem weighted_tail (hsymm : ∀ v w, B v w = B w v) {S : List V} (a : V)
    (heven : S.length % 2 = 0) (hne : S ≠ [])
    (hnull : ∀ v ∈ S, B v v = 0) (hreg : SubwordReg B S) :
    ((cuts1 S).map fun t => (-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a *
      tailSum (u B) t.1 t.2.1 t.2.2).sum = - B (lvec B S) a := by
  let F := fun A x C Q => cutCoeff B (A ++ x :: C) Q * B x a
  have point : ∀ t ∈ cuts1 S,
      (-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a *
          tailSum (u B) t.1 t.2.1 t.2.2 =
        ((cuts t.2.2).map fun cv => F t.1 t.2.1 cv.1 cv.2).sum := by
    intro t ht
    have htS := mem_cuts1.mp ht
    rw [tail_character B hsymm _ _ _ (by simpa [htS] using hnull)
      (by simpa [htS] using hreg), ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun cv _ => ?_)
    have hs : (-1 : K)^(S.length + t.1.length + 1) * (-1 : K)^cv.1.length
        = (-1 : K)^(t.1 ++ t.2.1 :: cv.1).length := by
      rw [show S.length + t.1.length + 1 = S.length + (t.1.length + 1) by omega,
        pow_add, even_sign heven, one_mul, ← pow_add]
      congr 1
      simp only [List.length_append, List.length_cons]
      omega
    dsimp [F, cutCoeff, ubar]
    calc
      _ = ((-1 : K)^(S.length + t.1.length + 1) * (-1 : K)^cv.1.length) *
          (eps K (t.1 ++ t.2.1 :: cv.1) cv.2 * u B (t.1 ++ t.2.1 :: cv.1) * u B cv.2 * B t.2.1 a) := by ring
      _ = _ := by rw [hs]; ring
  rw [List.map_congr_left point]
  change regroupL F S = _
  rw [regroupL_eq_regroupR, regroupR]
  have inner : ∀ cv ∈ cuts S,
      ((cuts1 cv.1).map fun t => F t.1 t.2.1 t.2.2 cv.2).sum =
        cutCoeff B cv.1 cv.2 * B (total cv.1) a := by
    intro cv _
    have hp : ∀ t ∈ cuts1 cv.1,
        F t.1 t.2.1 t.2.2 cv.2 = cutCoeff B cv.1 cv.2 * B t.2.1 a := by
      intro t ht
      dsimp [F]
      rw [mem_cuts1.mp ht]
    rw [List.map_congr_left hp, List.sum_map_mul_left, sum_cuts1_linear]
  rw [List.map_congr_left inner]
  have hsum : ((cuts S).map fun cv => cutCoeff B cv.1 cv.2 * B (total cv.1) a).sum =
      B (((cuts S).map fun cv => cutCoeff B cv.1 cv.2 • total cv.1).sum) a := by
    rw [map_sum_left, List.map_map]
    simp only [Function.comp_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsum, show ((cuts S).map fun cv => cutCoeff B cv.1 cv.2 • total cv.1).sum =
      -lvec B S from sum_cuts_ubar_u_smul_left B hne]
  simp

/-- The previously open cross term vanishes for every even word in the explicit
regular domain, for an arbitrary probe and without momentum conservation. -/
theorem crossTermVanishes_of_subwordReg [CharZero K]
    (hsymm : ∀ v w, B v w = B w v) (S : List V) (a : V)
    (heven : S.length % 2 = 0) (hnull : ∀ v ∈ S, B v v = 0)
    (hreg : SubwordReg B S) : CrossTermVanishes B S a := by
  by_cases hne : S = []
  · subst S; simp [CrossTermVanishes, cuts1_nil]
  have point : ∀ t ∈ cuts1 S,
      4 * ((-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a * B a (Yvec B t.1 t.2.1 t.2.2))
      = B t.2.1 a * B a (lvec B S) +
        ((-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a *
          tailSum (u B) t.1 t.2.1 t.2.2) * B a (total S) := by
    intro t ht
    have htS := mem_cuts1.mp ht
    have hy := congrArg (fun v => B a v) (four_Yvec B hsymm t.1 t.2.1 t.2.2
      (by simpa [htS] using heven) (by simpa [htS] using hnull) (by simpa [htS] using hreg))
    simp only [map_add, map_smul, smul_eq_mul, htS] at hy
    have hs : (-1 : K)^(S.length + t.1.length + 1) * (-1 : K)^t.2.2.length = 1 := by
      rw [← pow_add]
      have hl : t.1.length + (t.2.2.length + 1) = S.length := by
        simpa only [List.length_append, List.length_cons] using congrArg List.length htS
      rw [show S.length + t.1.length + 1 + t.2.2.length = 2 * S.length by omega,
        pow_mul, neg_one_sq, one_pow]
    calc
      _ = (-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a *
          (4 * B a (Yvec B t.1 t.2.1 t.2.2)) := by ring
      _ = _ := by rw [hy]; linear_combination B t.2.1 a * B a (lvec B S) * hs
  have hfour : 4 * ((cuts1 S).map fun t =>
      (-1 : K)^(S.length + t.1.length + 1) * B t.2.1 a * B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 := by
    rw [← List.sum_map_mul_left, List.map_congr_left point, sum_map_add,
      List.sum_map_mul_right, List.sum_map_mul_right, sum_cuts1_linear,
      weighted_tail B hsymm a heven hne hnull hreg, hsymm (lvec B S) a,
      hsymm (total S) a]
    ring
  exact (mul_eq_zero.mp hfour).resolve_left (by norm_num)

theorem crossTermVanishes_on_infixes [CharZero K]
    (hsymm : ∀ v w, B v w = B w v) {S : List V}
    (hnull : ∀ v ∈ S, B v v = 0) (hreg : SubwordReg B S) (a : V) :
    ∀ c : List V, c <:+: S → c.length % 2 = 0 → CrossTermVanishes B c a := by
  intro c hc heven
  exact crossTermVanishes_of_subwordReg B hsymm c a heven
    (fun v hv => hnull v (hc.sublist.subset hv)) (hreg.mono B hc.sublist.subperm)

end Main
end YMEYM.CayleyCrossTerm
