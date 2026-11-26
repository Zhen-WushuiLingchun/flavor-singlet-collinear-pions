import YMEYM.ConservingGramRegular
import YMEYM.DiskQuadraticSpecialization

namespace YMEYM.DiskOrdinaryConserving
noncomputable section
open YMEYM.CayleyTrees YMEYM.CayleySoftRegular YMEYM.CayleyRowIdentity
open YMEYM.CayleyPairingSpecialization YMEYM.DiskOrdinaryAllN
open YMEYM.ConservingGramMetric YMEYM.ConservingGramRegular

variable {K α V : Type*} [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (p : α → V)

theorem Qpre_labeled_eq_zero (u v : α) (huv : u ≠ v) (x : α) (S : List α) (P : V)
    (hB : ∀ y z, B y z = B z y) (hw : (x :: S).Nodup)
    (hfull : (x :: S).toFinset = Finset.univ)
    (ho : S.length % 2 = 1) (hnull : ∀ i, B (p i) (p i) = 0)
    (hP : B P P = 0) (hcons : p x + (S.map p).sum + P = 0)
    (hr : OddSubwords B p (x :: S)) : Qpre B (p x) (S.map p) P = 0 := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  have hlen : S.length + 1 = Fintype.card α := by
    have hc := congrArg Finset.card hfull
    rw [List.toFinset_card_of_nodup hw, Finset.card_univ] at hc
    simpa using hc
  have heven : Fintype.card α % 2 = 0 := by omega
  have hsumQ : (∑ i : α, letter (K := K) i) = letter x + (S.map letter).sum := by
    rw [← hfull, List.sum_toFinset _ hw]
    simp
  have hsumP : (∑ i : α, p i) = p x + (S.map p).sum := by
    rw [← hfull, List.sum_toFinset _ hw]
    simp
  have hPeq : P = -(∑ i : α, p i) := by
    rw [hsumP]
    exact eq_neg_of_add_eq_zero_right hcons
  have hDsym := metric_symmetric B p u v hB
  have hDP : metric B p u v (parent (K := K)) parent = 0 := by
    apply parent_null B p u v
    have he : (∑ i : α, p i) = -P := by rw [hPeq, neg_neg]
    rw [he]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hP
  have hDcons : letter x + (S.map letter).sum + (parent (K := K)) = 0 := by
    rw [← hsumQ]
    exact conservation
  have hDreg : OddSubwords (metric B p u v) id (letter x :: S.map letter) := by
    simpa only [List.map_cons] using hard_oddSubwords B p u v (x :: S) hw (by simp; omega) heven
  have hDsoft : ∀ t ∈ cuts1 (S.map (letter (K := K))),
      ∀ r ∈ ordAt t.1 t.2.1 t.2.2,
        YMEYM.CayleyShuffleReverse.OddReg (metric B p u v) (r ++ [parent]) := by
    intro t ht r hrr
    have hperm : r.Perm (S.map letter) := by
      have h := perm_mem_ordAt hrr
      rwa [mem_cuts1.mp ht] at h
    have hex : ∃ l : List α, r = l.map letter ∧ l.Perm S := by
      change Relation.Comp (fun a b => a = List.map (letter (K := K)) b) List.Perm r S
      rw [List.eq_map_comp_perm]
      exact hperm
    obtain ⟨l, rfl, hl⟩ := hex
    exact root_oddReg B p u v l (hl.nodup_iff.mpr (List.nodup_cons.mp hw).2)
      (by rw [hl.length_eq]; exact hlen) heven
  have hrow := YMEYM.CayleyRootSoftExtension.rowSumNumerPre_smul_eq_zero (metric B p u v)
    (1 : LaurentSeries K) hDsym (letter_null B p u v huv x (hnull x))
    (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact letter_null B p u v huv i (hnull i)) hDP
    (by simpa using ho) hDreg hDsoft hDcons
  simp only [one_smul] at hrow
  rw [YMEYM.DiskOrdinaryExtension.rowSumNumerPre_eq_quadratic (metric B p u v) hDsym
    (letter_null B p u v huv x (hnull x))
    (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact letter_null B p u v huv i (hnull i)) hDP
    (by simpa using ho) hDreg] at hrow
  have hzero : Qpre (metric B p u v) (letter x) (S.map letter) parent = 0 :=
    (mul_eq_zero.mp hrow).resolve_left (by norm_num)
  have hprobe : ∀ i, Specializes (metric B p u v parent (letter i)) (B P (p i)) := by
    intro i
    have hs := pairing_sum_specializes B (metric B p u v) p letter
      (pair_specializes B p u v) (x :: S) [i]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    rw [← hsumQ, ← hsumP] at hs
    rw [parent, hPeq]
    simpa only [map_neg, LinearMap.neg_apply] using specializes_neg hs
  have hs := YMEYM.DiskQuadraticSpecialization.Qpre_probe_specializes B (metric B p u v)
    p letter P parent hB hDsym (pair_specializes B p u v) hprobe x S hr
  rw [hzero] at hs
  exact specializes_unique hs specializes_zero

/-- The quadratic coefficient vanishes on the actual hard odd-current domain;
no auxiliary even-subset or zero-root regularity premise remains. -/
theorem Qpre_eq_zero {x : V} {S : List V} {P : V}
    (hB : ∀ y z, B y z = B z y) (hx : B x x = 0)
    (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (ho : S.length % 2 = 1) (hcons : x + S.sum + P = 0)
    (hr : OddSubwords B id (x :: S)) : Qpre B x S P = 0 := by
  let p₀ : Option (Fin S.length) → V := fun i => match i with
    | none => x
    | some j => S[j]
  let s₀ : List (Option (Fin S.length)) := (List.finRange S.length).map some
  have hmap : s₀.map p₀ = S := by
    simp only [s₀, List.map_map, Function.comp_def, p₀]
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hw : (none :: s₀).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp [s₀]
    · exact (List.nodup_finRange S.length).map (Option.some_injective _)
  have hfull : (none :: s₀).toFinset = Finset.univ := by
    ext i
    cases i <;> simp [s₀]
  let j : Fin S.length := ⟨0, by omega⟩
  have hz := Qpre_labeled_eq_zero B p₀ none (some j) (by simp) none s₀ P hB hw hfull
    (by simpa [s₀] using ho)
    (by
      intro i; cases i with
      | none => exact hx
      | some i => exact hnull S[i] (List.getElem_mem _)) hP
    (by simpa only [hmap, p₀] using hcons)
    (by
      intro c hc h3 hcodd
      have hsub := YMEYM.CayleyCrossTermExtension.subperm_map p₀ hc
      simp only [List.map_cons, hmap, p₀] at hsub
      simpa only [List.map_id] using hr (c.map p₀) hsub
        (by simpa using h3) (by simpa using hcodd))
  simpa only [hmap, p₀] using hz

theorem rowSumNumerPre_smul_eq_zero {x : V} {S : List V} {P : V} (c : K)
    (hB : ∀ y z, B y z = B z y) (hx : B x x = 0)
    (hnull : ∀ y ∈ S, B y y = 0) (hP : B P P = 0)
    (ho : S.length % 2 = 1) (hcons : x + S.sum + P = 0)
    (hr : OddSubwords B id (x :: S)) : rowSumNumerPre B x S (c • P) = 0 := by
  have hc : B (c • P) (c • P) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero]
  rw [YMEYM.DiskOrdinaryExtension.rowSumNumerPre_eq_quadratic B hB hx hnull hc ho hr,
    Qpre_smul, Qpre_eq_zero B hB hx hnull hP ho hcons hr, mul_zero, mul_zero]

/-- The actual normalized ordinary source `H1 C = 2 K1 C` on every even
input multiplicity, with only hard odd recursive denominators excluded. -/
theorem ordinarySource_eq_zero
    (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (k : ℕ → V) (P : V)
    (hB : ∀ y z, B y z = B z y) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ YMEYM.DiskKernelRows.hardLabels n, B (k l) (k l) = 0)
    (hP : B P P = 0)
    (hcons : k 1 + ((YMEYM.DiskKernelRows.hardLabels n).map k).sum + P = 0)
    (hr : OddSubwords B id (k 1 :: (YMEYM.DiskKernelRows.hardLabels n).map k)) :
    YMEYM.DiskOrdinaryNormalized.ordinarySource B k P n = 0 := by
  rw [YMEYM.DiskOrdinaryNormalized.ordinarySource_eq_two_raw,
    diskOrdinarySource_eq_rowSumNumerPre B k P n hn]
  have hz : rowSumNumerPre B (k 1) ((YMEYM.DiskKernelRows.hardLabels n).map k)
      ((1 / 2 : K) • P) = 0 := by
    apply rowSumNumerPre_smul_eq_zero B (1 / 2) hB hx _ hP _ hcons hr
    · intro y hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
      exact hnull l hl
    · obtain ⟨m, hm⟩ := heven
      simp only [List.length_map, YMEYM.DiskKernelRows.hardLabels, List.length_range']
      omega
  rw [hz, mul_zero]

end
end YMEYM.DiskOrdinaryConserving
