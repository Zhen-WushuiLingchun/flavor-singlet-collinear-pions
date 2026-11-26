import YMEYM.CayleyRowExtension
/-! The actual fixed-hard-leg row, without RowReg or zero-appended E0 assumptions.
The final root-Adler endpoint regularity is retained explicitly. -/
set_option autoImplicit false
namespace YMEYM.DiskOrdinaryExtension
open CayleyTrees CayleySingleSoft CayleyRowIdentity CayleyShuffleReverse
  CayleyPairingSpecialization DiskKernelRows DiskOrdinaryAllN
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)
theorem partA_pre_eq {x : V} {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (ha : B a a = 0) (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0)
    (hodd : S.length % 2 = 1)
    (hregE0 : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, OddReg B (x :: r)) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum).sum
      = 4 * Qpre B x S a := by
  rw [Qpre]
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum
        = 4 * ((-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
            B (YvecPre B x t.1 t.2.1 t.2.2) a) := by
    intro t ht
    have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum
        = 2 * B (YvecPre B x t.1 t.2.1 t.2.2) a := by
      rw [YvecPre, map_sum_left, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      simp only [Function.comp_def]
      refine CayleyRowExtension.blockFactor_eq_cross B hsymm ha ?_ ?_ (hregE0 t ht r hr)
      · have hl := length_mem_ordAt hr
        rw [hS] at hl
        simp only [List.length_cons]
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · have hsub := subset_mem_ordAt hr
          rw [hS] at hsub
          exact hnull y (hsub hy')
    rw [h1]
    ring
  rw [List.map_congr_left key, List.sum_map_mul_left]

/-- **The prefixed row sum is a quadratic form in `a`.**  Part B′ vanishes by the row identity for
the strictly shorter contiguous sub-words, and part A′ is `4 Qpre`. -/
theorem rowSumNumerPre_eq_quadratic {x : V} {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (ha : B a a = 0)
    (hodd : S.length % 2 = 1) (hreg : OddSubwords B id (x :: S)) :
    rowSumNumerPre B x S a = 4 * Qpre B x S a := by
  have ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0 := by
    intro S' hS' _
    rcases Nat.even_or_odd S'.length with hpar | hpar
    · apply CayleyRowExtension.rowSumCurr_eq_zero B hsymm
        (fun y hy => hnull y (hS'.subset hy)) ha hpar
      exact hreg.mono B id (hS'.sublist.trans (List.sublist_cons_self x S)).subperm
    · exact rowSumCurr_eq_zero_of_odd B (Nat.odd_iff.mp hpar)
  rw [rowSumNumerPre]
  have hsplit : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B ((x :: r) ++ [a])).sum
        = ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r =>
              ((cutsNE r).map fun cv =>
                blockFactor B (x :: cv.1) (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum)
          + ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B (x :: r) a).sum) := by
    intro t ht
    rw [← mul_add, ← sum_map_add]
    exact congrArg (fun z => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) * z)
      (congrArg List.sum (List.map_congr_left fun r _ => numer_cons_append_split B x r a))
  rw [List.map_congr_left hsplit, sum_map_add, partB_pre_eq_zero B ih, zero_add,
    partA_pre_eq B hsymm ha hx hnull hodd (fun t ht r hr => by
      apply CayleyRowExtension.oddReg_of_oddSubwords B
      apply hreg.mono B id
      have hp := (perm_mem_ordAt hr).cons x
      rw [mem_cuts1.mp ht] at hp
      exact hp.subperm)]


theorem rowSumNumerPre_smul_eq_zero {x : V} {S : List V} {P : V} (c : K)
    (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (hodd : S.length % 2 = 1) (hreg : OddSubwords B id (x :: S))
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2,
      Reg B ((r ++ [P]) ++ [(0 : V)]))
    (hcons : x + S.sum + P = 0) : rowSumNumerPre B x S (c • P) = 0 := by
  have hnullc : B (c • P) (c • P) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  have hzeroP := rowSumNumerPre_conserved_eq_zero B hcons hP hnull hodd hregSoft
  have hQP : (4 : K) * Qpre B x S P = 0 := by
    rw [← rowSumNumerPre_eq_quadratic B hsymm hx hnull hP hodd hreg]
    exact hzeroP
  rw [rowSumNumerPre_eq_quadratic B hsymm hx hnull hnullc hodd hreg, Qpre_smul]
  calc
    (4 : K) * (c ^ 2 * Qpre B x S P) = c ^ 2 * (4 * Qpre B x S P) := by ring
    _ = 0 := by rw [hQP, mul_zero]

theorem ordinarySource_eq_zero
    (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels n, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels n).map k).sum + P = 0)
    (hreg : OddSubwords B id (k 1 :: (hardLabels n).map k))
    (hregSoft : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l,
      Reg B (r.map k ++ [P] ++ [(0 : V)])) :
    DiskOrdinaryNormalized.ordinarySource B k P n = 0 := by
  rw [DiskOrdinaryNormalized.ordinarySource_eq_two_raw,
    diskOrdinarySource_eq_rowSumNumerPre B k P n hn]
  have hz : rowSumNumerPre B (k 1) ((hardLabels n).map k) ((1 / 2 : K) • P) = 0 := by
    apply rowSumNumerPre_smul_eq_zero B (1 / 2) hsymm hx _ hP _ hreg _ hcons
    · intro y hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
      exact hnull l hl
    · obtain ⟨m, hm⟩ := heven
      simp only [List.length_map, hardLabels, List.length_range']
      omega
    · intro t ht r hr
      obtain ⟨l, hl, heq⟩ := ordAt_of_mem_cuts1_hardLabels n hn k ht
      rw [heq] at hr
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
      exact hregSoft l hl ρ hρ
  rw [hz, mul_zero]

end YMEYM.DiskOrdinaryExtension
