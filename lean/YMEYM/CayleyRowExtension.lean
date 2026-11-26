import YMEYM.CayleyCrossTermExtension

/-! Replace the soft-endpoint E0 proof by the actual recursion EOM.
No RowReg or CrossTermVanishes premise remains in the public R1 theorem.
The endpoint odd recursive subword norms remain nonzero. -/
set_option autoImplicit false
namespace YMEYM.CayleyRowExtension
open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse
  CayleyPairingSpecialization
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

omit [CharZero K] in
theorem oddReg_of_oddSubwords {w : List V} (h : OddSubwords B id w) : OddReg B w := by
  intro c hc ho h3
  simpa using h c hc.sublist.subperm h3 ho

omit [CharZero K] in
theorem E0 (W : List V) (hnull : ∀ x ∈ W, B x x = 0) (hreg : OddReg B W)
    (hW : W.length % 2 = 0) :
    ((evenSplits W).map fun q =>
      (-1 : K) ^ (q.length / 2) * B (oddSum q) (oddSum q) * (q.map (curr B)).prod).sum = 0 := by
  by_cases he : W = []
  · subst W; simp [evenSplits_nil]
  have h := E_oddSum B hnull hreg
  rw [cOS_eq_evenSplits hW he] at h
  convert h using 1
  congr 1
  apply List.map_congr_left
  intro q _
  dsimp [wt]
  ring

theorem blockFactor_eq_cross (hsymm : ∀ v w, B v w = B w v) {a : V} (ha : B a a = 0)
    {r : List V} (hr : r.length % 2 = 0) (hrnull : ∀ y ∈ r, B y y = 0)
    (hrreg : OddReg B r) :
    blockFactor B r a = 2 * B (Yword B r) a := by
  rw [blockFactor]
  have hexpand : ∀ q : List (List V),
      (-1 : K) ^ (q.length / 2) * B (oddSum q + a) (oddSum q + a) * (q.map (curr B)).prod
        = ((-1 : K) ^ (q.length / 2) * B (oddSum q) (oddSum q) * (q.map (curr B)).prod)
          + 2 * (((-1 : K) ^ (q.length / 2) * (q.map (curr B)).prod) * B (oddSum q) a) := by
    intro q
    have h1 : B (oddSum q + a) (oddSum q + a) = B (oddSum q) (oddSum q) + 2 * B (oddSum q) a := by
      simp only [map_add, LinearMap.add_apply]
      rw [hsymm a (oddSum q), ha]
      ring
    rw [h1]
    ring
  rw [List.map_congr_left fun q _ => hexpand q, sum_map_add, E0 B r hrnull hrreg hr, zero_add,
    Yword, map_sum_left, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_def, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem sum_blockFactor_ordAt (hsymm : ∀ v w, B v w = B w v) {a : V} (ha : B a a = 0)
    {A C : List V} {x : V} (hlen : ∀ r ∈ ordAt A x C, r.length % 2 = 0)
    (hnull : ∀ r ∈ ordAt A x C, ∀ y ∈ r, B y y = 0)
    (hreg : ∀ r ∈ ordAt A x C, OddReg B r) :
    ((ordAt A x C).map fun r => blockFactor B r a).sum = 2 * B (Yvec B A x C) a := by
  rw [Yvec, map_sum_left, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  simp only [Function.comp_def]
  exact blockFactor_eq_cross B hsymm ha (hlen r hr) (hnull r hr) (hreg r hr)

/-- **Part A**: the singleton-`a`-block terms.  `E0` kills the `(oddSum p)²` part and what is
left is exactly `CrossTermVanishes`. -/
theorem partA_eq_zero {S : List V} {a : V} (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0) (hm : S.length % 2 = 0)
    (hreg : OddSubwords B id S) (hcross : CrossTermVanishes B S a) :
    ((cuts1 S).map fun t => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
      ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum).sum = 0 := by
  have hc : ((cuts1 S).map fun t =>
      (-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a * B a (Yvec B t.1 t.2.1 t.2.2)).sum = 0 :=
    hcross
  have key : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum
        = 4 * ((-1 : K) ^ (S.length + t.1.length + 1) * B t.2.1 a *
            B a (Yvec B t.1 t.2.1 t.2.2)) := by
    intro t ht
    have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
    have h1 : ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum
        = 2 * B (Yvec B t.1 t.2.1 t.2.2) a := by
      refine sum_blockFactor_ordAt B hsymm ha ?_ ?_ ?_
      · intro r hr
        have hl := length_mem_ordAt hr
        rw [hS] at hl
        omega
      · intro r hr y hy
        have hsub := subset_mem_ordAt hr
        rw [hS] at hsub
        exact hnull y (hsub hy)
      · intro r hr
        apply oddReg_of_oddSubwords B
        apply hreg.mono B id
        simpa [hS] using (perm_mem_ordAt hr).subperm
    rw [h1, hsymm (Yvec B t.1 t.2.1 t.2.2) a]
    ring
  rw [List.map_congr_left key, List.sum_map_mul_left, hc, mul_zero]

theorem rowSumNumer_of_IH {S : List V} {a : V}
    (ih : ∀ S' : List V, S' <:+: S → S'.length < S.length → rowSumCurr B S' a = 0)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0)
    (hm : S.length % 2 = 0) (hreg : OddSubwords B id S) (hcross : CrossTermVanishes B S a) :
    rowSumNumer B S a = 0 := by
  rw [rowSumNumer]
  have hsplit : ∀ t ∈ cuts1 S,
      (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
          ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B (r ++ [a])).sum
        = ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r =>
              ((cutsNE r).map fun cv =>
                blockFactor B cv.1 (total cv.2 + a) * curr B (cv.2 ++ [a])).sum).sum)
          + ((-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) *
            ((ordAt t.1 t.2.1 t.2.2).map fun r => blockFactor B r a).sum) := by
    intro t ht
    rw [← mul_add, ← sum_map_add]
    exact congrArg (fun z => (-1 : K) ^ (S.length + t.1.length + 1) * (2 * B t.2.1 a) * z)
      (congrArg List.sum (List.map_congr_left fun r _ => numer_append_split B r a))
  rw [List.map_congr_left hsplit, sum_map_add, partB_eq_zero B ih,
    partA_eq_zero B hsymm hnull ha hm hreg hcross, add_zero]

theorem rowSumNumer_eq_zero_aux : ∀ (N : ℕ) (S : List V) (a : V), S.length ≤ N →
    (∀ v w, B v w = B w v) → (∀ x ∈ S, B x x = 0) → B a a = 0 → S.length % 2 = 0 →
    OddSubwords B id S → (∀ S' : List V, S' <:+: S → S'.length % 2 = 0 → CrossTermVanishes B S' a) →
    rowSumNumer B S a = 0 := by
  intro N
  induction N with
  | zero =>
    intro S a hN _ _ _ _ _ _
    have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hS
    rw [rowSumNumer, cuts1_nil]
    simp
  | succ N ihN =>
    intro S a hN hsymm hnull ha hm hreg hcross
    refine rowSumNumer_of_IH B ?_ hsymm hnull ha hm hreg (hcross S (List.infix_refl S) hm)
    intro S' hS' hlt
    rcases Nat.even_or_odd S'.length with hpar | hpar
    · rcases eq_or_ne S' [] with h0 | h0
      · rw [h0]
        exact rowSumCurr_nil B a
      · refine rowSumCurr_eq_zero_of_numer B h0 ?_
        refine ihN S' a (by omega) hsymm (fun x hx => hnull x (hS'.subset hx)) ha
          (Nat.even_iff.mp hpar) (hreg.mono B id hS'.sublist.subperm) ?_
        intro S'' hS'' hm''
        exact hcross S'' (hS''.trans hS') hm''
    · exact rowSumCurr_eq_zero_of_odd B (Nat.odd_iff.mp hpar)


theorem rowSumNumer_eq_zero {S : List V} {a : V}
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ x ∈ S, B x x = 0)
    (ha : B a a = 0) (heven : Even S.length) (hr : OddSubwords B id S) :
    rowSumNumer B S a = 0 := by
  apply rowSumNumer_eq_zero_aux B S.length S a le_rfl hsymm hnull ha
    (Nat.even_iff.mp heven) hr
  exact CayleyCrossTermExtension.crossTermVanishes_on_infixes B hsymm hnull hr a

theorem rowSumCurr_eq_zero {S : List V} {a : V}
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ x ∈ S, B x x = 0)
    (ha : B a a = 0) (heven : Even S.length) (hr : OddSubwords B id S) :
    rowSumCurr B S a = 0 := by
  rcases eq_or_ne S [] with rfl | hne
  · exact rowSumCurr_nil B a
  · exact rowSumCurr_eq_zero_of_numer B hne (rowSumNumer_eq_zero B hsymm hnull ha heven hr)

end YMEYM.CayleyRowExtension
