import YMEYM.DiskOrdinaryExtension

/-! Endpoint Adler cancellation from the actual recursion.
Only odd intervals of the hard word are inverted; no appended-zero denominator
is assumed nonzero. Zero soft subcurrents are obtained before division. -/
set_option autoImplicit false
namespace YMEYM.CayleyRootSoftExtension
open CayleyTrees CayleyRowIdentity CayleyShuffleReverse CayleySingleSoft
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem numer_append_zero (w : List V) (hnull : ∀ v ∈ w, B v v = 0)
    (hreg : OddReg B w) (heven : w.length % 2 = 0) :
    numer B (w ++ [0]) = 0 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [numer_append_split]
    have hb : blockFactor B w 0 = 0 := by
      simpa [blockFactor] using CayleyRowExtension.E0 B w hnull hreg heven
    rw [hb, add_zero]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨cv, hc, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hcv, hne⟩ := mem_cutsNE.mp hc
    by_cases he : cv.1 = []
    · rw [he, blockFactor_nil, zero_mul]
    have hlen := congrArg List.length hcv
    simp only [List.length_append] at hlen
    have hpos := List.length_pos_of_ne_nil he
    have hlt : cv.2.length < n := by omega
    have hc0 : curr B (cv.2 ++ [(0 : V)]) = 0 := by
      by_cases hp : cv.2.length % 2 = 0
      · have hs : cv.2 <:+: w := ⟨cv.1, [], by simpa using hcv⟩
        have hnum := ih cv.2.length hlt cv.2
          (fun v hv => hnull v (hs.subset hv)) (OddReg.mono B hreg hs) hp rfl
        rw [curr_of_length_ne_one B (by
          simp only [List.length_append, List.length_singleton]
          have := List.length_pos_of_ne_nil hne
          omega), hnum, neg_zero, zero_div]
      · exact curr_of_even B (by simp only [List.length_append, List.length_singleton]; omega)
    rw [hc0, mul_zero]

open DiskOrdinaryAllN DiskKernelRows CayleyPairingSpecialization

theorem rowSumNumerPre_conserved_eq_zero {x : V} {S : List V} {a : V}
    (hcons : x + S.sum + a = 0) (ha : B a a = 0) (hnull : ∀ y ∈ S, B y y = 0)
    (hodd : S.length % 2 = 1)
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2, OddReg B (r ++ [a])) :
    rowSumNumerPre B x S a = 0 := by
  rw [rowSumNumerPre]
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have hS : t.1 ++ t.2.1 :: t.2.2 = S := mem_cuts1.mp ht
  have hin : ((ordAt t.1 t.2.1 t.2.2).map fun r => numer B ((x :: r) ++ [a])).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have hlen : r.length = S.length := by
      have hl := length_mem_ordAt hr
      rw [hS] at hl
      exact hl
    have hsum : r.sum = S.sum := by
      have hs := total_mem_ordAt hr
      rw [hS] at hs
      exact hs
    have hsub : r ⊆ S := by
      have hs := subset_mem_ordAt hr
      rw [hS] at hs
      exact hs
    have hw2 : (r ++ [a]).length % 2 = 0 := by
      simp only [List.length_append, List.length_singleton, hlen]
      omega
    have hcons' : x + (r ++ [a]).sum = 0 := by
      rw [List.sum_append, List.sum_singleton, hsum, ← add_assoc]
      exact hcons
    have h1 : numer B ((x :: r) ++ [a]) = numer B ((r ++ [a]) ++ [(0 : V)]) := by
      rw [List.cons_append]
      exact CayleyReroot.numer_reroot_zero B x (r ++ [a]) hw2 hcons'
    rw [h1]
    apply numer_append_zero B (r ++ [a]) _ (hregSoft t ht r hr) hw2
    intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hnull v (hsub hv)
    · exact ha
  rw [hin, mul_zero]

theorem rowSumNumerPre_smul_eq_zero {x : V} {S : List V} {P : V} (c : K)
    (hsymm : ∀ v w, B v w = B w v)
    (hx : B x x = 0) (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (hodd : S.length % 2 = 1) (hreg : OddSubwords B id (x :: S))
    (hregSoft : ∀ t ∈ cuts1 S, ∀ r ∈ ordAt t.1 t.2.1 t.2.2,
      OddReg B (r ++ [P]))
    (hcons : x + S.sum + P = 0) : rowSumNumerPre B x S (c • P) = 0 := by
  have hnullc : B (c • P) (c • P) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  have hzeroP := rowSumNumerPre_conserved_eq_zero B hcons hP hnull hodd hregSoft
  have hQP : (4 : K) * Qpre B x S P = 0 := by
    rw [← DiskOrdinaryExtension.rowSumNumerPre_eq_quadratic B hsymm hx hnull hP hodd hreg]
    exact hzeroP
  rw [DiskOrdinaryExtension.rowSumNumerPre_eq_quadratic B hsymm hx hnull hnullc hodd hreg, Qpre_smul]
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
      OddReg B (r.map k ++ [P])) :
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

end YMEYM.CayleyRootSoftExtension

