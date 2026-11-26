import YMEYM.CayleyRowExtension
import YMEYM.ActualCayleyPrimitive153
import YMEYM.ShuffleMomentTelescope114
import YMEYM.DiskWeightedInsertion
import YMEYM.DiskSource

/-! The literal Cayley row sum is the ordinary fundamental weighted insertion
operator after a primitive-word KK conversion.  This module first proves the
finite-word identity for arbitrary weights and word coefficients, then applies
the already proved actual Cayley row equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.CayleyRowBCJ152

open CayleyRowIdentity CayleyRowExtension CayleyShuffleSplits CayleyShuffleTail
open DiskKernelRows DiskShufflePrimitive DiskWeightedInsertion
open DiskPeriodBG
open ShuffleMomentTelescope114
open ActualCayleyPrimitive153

noncomputable section

variable {K α : Type*} [Field K]

private theorem insert_cuts_generic (x : α) (f : List α → K) (B : List α) :
    insert x f B = ((cuts B).map fun p => f (p.1 ++ x :: p.2)).sum := by
  induction B generalizing f with
  | nil => simp [DiskWeightedInsertion.insert, cuts_nil]
  | cons b B ih =>
    simp only [DiskWeightedInsertion.insert, cuts_cons, List.map_cons, List.sum_cons,
      List.map_map, List.nil_append, List.cons_append, Function.comp_def]
    rw [ih]

theorem weighted_cuts_generic (wt : α → K) (x : α)
    (f : List α → K) (B : List α) :
    weighted wt x f B = ((cuts B).map fun p =>
      (p.1.map wt).sum * f (p.1 ++ x :: p.2)).sum := by
  induction B generalizing f with
  | nil => simp [weighted, cuts_nil]
  | cons b B ih =>
    simp only [weighted, cuts_cons, List.map_cons, List.sum_cons,
      List.map_map, List.nil_append, List.cons_append, Function.comp_def,
      List.map_nil, List.sum_nil, zero_mul, zero_add]
    rw [ih, insert_cuts_generic]
    simp only [add_mul, CayleyRowIdentity.sum_map_add, List.sum_map_mul_left]
    ring

theorem weighted_congr_on_word (wt wt' : α → K) (x : α)
    (f : List α → K) (S : List α)
    (hwt : ∀ i ∈ S, wt i = wt' i) :
    weighted wt x f S = weighted wt' x f S := by
  induction S generalizing f with
  | nil => rfl
  | cons b S ih =>
    simp only [weighted]
    rw [ih (fun W => f (b :: W)) (fun i hi => hwt i (by simp [hi])),
      hwt b (by simp)]

private theorem primitive_tail_identity_local (f : List α → K)
    (hf : Primitive f) (A : List α) (x : α) (C : List α) :
    tailSum f A x C = (-1 : K) ^ C.length * f (A ++ x :: C) := by
  rw [tailSum_eq_scalar, cuts_eq_cutsNE_concat,
    List.map_append, List.sum_append]
  have hz : ((cutsNE C).map fun cv => (-1 : K) ^ cv.1.length *
      ((shuffles (A ++ x :: cv.1) cv.2.reverse).map f).sum).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hz
    have hnonempty := (mem_cutsNE.mp hcv).2
    change (-1 : K) ^ cv.1.length *
      shuffleSum f (A ++ x :: cv.1) cv.2.reverse = 0
    rw [hf.2 (A ++ x :: cv.1) cv.2.reverse
      (by simp) (by simpa using hnonempty)]
    simp
  rw [hz]
  simp

/-- Pure word-algebra identity.  A primitive coefficient on words turns
the signed row moment of its right-endpoint values into the fundamental BCJ
weighted insertion.  No kinematic assumption is used. -/
theorem rowMoment_eq_weighted (wt : α → K) (a : α) (f : List α → K)
    (hf : Primitive f) (S : List α) :
    rowMoment (fun P => (P.map wt).sum) (fun W => f (W ++ [a])) S =
      weighted wt a f S := by
  rw [rowMoment_eq_cuts]
  rw [weighted_cuts_generic]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pq _
  have ht := primitive_tail_identity_local f hf pq.1 a pq.2
  change ((shuffles pq.1 pq.2.reverse).map fun W => f (W ++ [a])).sum =
    (-1 : K) ^ pq.2.length * f (pq.1 ++ a :: pq.2) at ht
  simp only [List.map_nil, List.sum_nil, sub_zero]
  rw [ht]
  have hs : (-1 : K) ^ pq.2.length * (-1 : K) ^ pq.2.length = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : K) ^ pq.2.length * (pq.1.map wt).sum *
        ((-1 : K) ^ pq.2.length * f (pq.1 ++ a :: pq.2)) =
      ((-1 : K) ^ pq.2.length * (-1 : K) ^ pq.2.length) *
        ((pq.1.map wt).sum * f (pq.1 ++ a :: pq.2)) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The row moment preserves positional multiplicities under any relabelling
of its letters.  Injectivity of the relabelling is unnecessary. -/
theorem rowMoment_map {β : Type*} (k : α → β) (wt : β → K)
    (F : List β → K) (S : List α) :
    rowMoment (fun P : List α => (P.map fun i => wt (k i)).sum)
        (fun W : List α => F (W.map k)) S =
      rowMoment (fun P : List β => (P.map wt).sum) F (S.map k) := by
  unfold rowMoment
  rw [cuts1_map]
  simp only [List.map_map, Function.comp_def, List.length_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [List.map_append, List.map_singleton]
  congr 1
  · simp [List.map_map, Function.comp_def]
  · simp only [tailSum, ← List.map_reverse, shuffles_map,
      List.map_map, Function.comp_def, List.map_append,
      List.map_singleton]

/-- A row moment only reads coefficient words that permute its input word.
This records the exact support needed for masked physical numerators. -/
theorem rowMoment_congr_on_perms (H : List α → K)
    (G₁ G₂ : List α → K) (S : List α)
    (hG : ∀ W, W.Perm S → G₁ W = G₂ W) :
    rowMoment H G₁ S = rowMoment H G₂ S := by
  rw [rowMoment_eq_cuts, rowMoment_eq_cuts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pq hpq
  have hword := mem_cuts.mp hpq
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro W hW
  have hperm : W.Perm S := by
    have h := perm_of_mem_shuffles pq.1 pq.2.reverse W hW
    have hrev : (pq.1 ++ pq.2.reverse).Perm (pq.1 ++ pq.2) :=
      (List.reverse_perm pq.2).append_left pq.1
    exact h.trans (hrev.trans (by rw [hword]))
  exact hG W hperm

private theorem subperm_map_any {β γ : Type*} {P Q : List β}
    (h : P.Subperm Q) (f : β → γ) : (P.map f).Subperm (Q.map f) := by
  obtain ⟨R, hp, hs⟩ := h
  exact ⟨R.map f, hp.map f, hs.map f⟩

section Cayley

variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The exact 041 row sum and the primitive-word row moment agree termwise.
The displayed sign uses the suffix length of each positional cut. -/
theorem rowSumNumer_eq_rowMoment (S : List V) (a : V) :
    rowSumNumer B S a =
      rowMoment (fun P => (P.map fun v => 2 * B v a).sum)
        (fun W => CayleyTrees.numer B (W ++ [a])) S := by
  unfold rowSumNumer rowMoment
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hword := mem_cuts1.mp ht
  have hlen := congrArg List.length hword
  simp only [List.length_append, List.length_cons] at hlen
  have hsign : (-1 : K) ^ (S.length + t.1.length + 1) =
      (-1 : K) ^ t.2.2.length := by
    rw [show S.length + t.1.length + 1 =
      t.2.2.length + 2 * (t.1.length + 1) by omega,
      neg_one_pow_add_two_mul]
  have hwt : ((t.1 ++ [t.2.1]).map fun v => 2 * B v a).sum -
      (t.1.map fun v => 2 * B v a).sum = 2 * B t.2.1 a := by
    simp only [List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    ring
  rw [hsign]
  simp only [hwt, tailSum, ordAt, List.map_map, Function.comp_def]

/-- For a fixed label word `H`, the actual 041 vector row is the fundamental
weighted insertion of the 153 masked Cayley numerator.  All words read by
the row are permutations of `H`, so the mask is removed only on its support. -/
theorem rowSumNumer_eq_weighted_masked (k : ℕ → V)
    (H S : List ℕ) (a : ℕ)
    (ha : a ∈ H) (hS : S.Perm (H.erase a))
    (hprim : Primitive (maskedNumer B k H)) :
    rowSumNumer B (S.map k) (k a) =
      weighted (fun i => 2 * B (k i) (k a)) a
        (maskedNumer B k H) S := by
  let wtV : V → K := fun v => 2 * B v (k a)
  let wtL : ℕ → K := fun i => wtV (k i)
  let F : List V → K := fun W => CayleyTrees.numer B (W ++ [k a])
  let G : List ℕ → K := fun W => CayleyTrees.numer B ((W.map k) ++ [k a])
  let M : List ℕ → K := fun W => maskedNumer B k H (W ++ [a])
  have hagree : ∀ W, W.Perm S → M W = G W := by
    intro W hW
    have hsupport : (W ++ [a]).Perm H := by
      calc
        (W ++ [a]).Perm (S ++ [a]) := hW.append_right [a]
        _ ≈ H.erase a ++ [a] := hS.append_right [a]
        _ ≈ a :: H.erase a := List.perm_append_comm
        _ ≈ H := (List.perm_cons_erase ha).symm
    simp only [M, G, maskedNumer_on_support B k H (W ++ [a]) hsupport,
      List.map_append, List.map_singleton]
  have hm := rowMoment_map k wtV F S
  have hc := rowMoment_congr_on_perms
    (fun P : List ℕ => (P.map wtL).sum) M G S hagree
  have hp := rowMoment_eq_weighted wtL a (maskedNumer B k H) hprim S
  calc
    rowSumNumer B (S.map k) (k a) =
        rowMoment (fun P : List V => (P.map wtV).sum) F (S.map k) :=
      rowSumNumer_eq_rowMoment B (S.map k) (k a)
    _ = rowMoment (fun P : List ℕ => (P.map wtL).sum) G S := by
      simpa only [wtL, G, F, wtV] using hm.symm
    _ = rowMoment (fun P : List ℕ => (P.map wtL).sum) M S := hc.symm
    _ = weighted wtL a (maskedNumer B k H) S := by
      simpa only [M] using hp
    _ = weighted (fun i => 2 * B (k i) (k a)) a
        (maskedNumer B k H) S := rfl

/-- The 041 actual row equation in ordinary BCJ-insertion notation.  The
primitive hypothesis is deliberately explicit here; the fixed-word masked
primitive from component 153 will discharge it for physical Cayley data. -/
theorem weighted_actual_of_primitive [CharZero K]
    (S : List V) (a : V)
    (hf : Primitive (CayleyTrees.numer B))
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ x ∈ S, B x x = 0) (ha : B a a = 0)
    (heven : Even S.length)
    (hr : CayleyPairingSpecialization.OddSubwords B id S) :
    weighted (fun v => 2 * B v a) a (CayleyTrees.numer B) S = 0 := by
  rw [← rowMoment_eq_weighted (fun v => 2 * B v a) a
    (CayleyTrees.numer B) hf S]
  rw [← rowSumNumer_eq_rowMoment B S a]
  exact CayleyRowExtension.rowSumNumer_eq_zero B hsymm hnull ha heven hr

/-- The first actual lower-Cayley BCJ equation, with no BCJ or Ward relation
among the hypotheses.  The numerator is the 153 fixed-support function and
the weight is exactly `2 B(k i,k a)`.  The only channel exclusion is on
strictly shorter odd subwords of the hard word. -/
theorem actual_cayley_weighted_BCJ [CharZero K] (k : ℕ → V)
    (H S : List ℕ) (a : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (ha : a ∈ H) (hS : S.Perm (H.erase a))
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (H.map k) = 0)
    (hr : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
        CayleyTrees.prop B T ≠ 0) :
    weighted (fun i => 2 * B (k i) (k a)) a
      (maskedNumer B k H) S = 0 := by
  have hrLabel : ∀ T : List ℕ, T.Subperm H → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
        CayleyTrees.prop B (T.map k) ≠ 0 := by
    intro T hT hT3 hTl hTo
    exact hr (T.map k) (subperm_map_any hT k) (by simpa using hT3)
      (by simpa using hTl) (by simpa using hTo)
  have hprim := maskedNumer_primitive B k hsymm H hnd h3 ho hn hz hrLabel
  have he : (H.erase a).Sublist H := List.erase_sublist
  have hSH : S.Subperm H := hS.subperm.trans he.subperm
  have hSHmap : (S.map k).Subperm (H.map k) := subperm_map_any hSH k
  have hnullS : ∀ v ∈ S.map k, B v v = 0 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact hn i (hSH.subset hi)
  have hlen : S.length + 1 = H.length := by
    have hh := hS.length_eq
    rw [List.length_erase_of_mem ha] at hh
    omega
  have heven : Even (S.map k).length := by
    apply Nat.even_iff.mpr
    simp only [List.length_map]
    omega
  have hrS : CayleyPairingSpecialization.OddSubwords B id (S.map k) := by
    intro T hT hT3 hTo
    have hlenT : T.length < H.length := by
      have hh := hT.length_le
      simp only [List.length_map] at hh
      omega
    simpa only [List.map_id] using
      hr T (hT.trans hSHmap) hT3 hlenT hTo
  have hrow := CayleyRowExtension.rowSumNumer_eq_zero B
    hsymm hnullS (hn a ha) heven hrS
  rwa [rowSumNumer_eq_weighted_masked B k H S a ha hS hprim] at hrow

/-- The literal 029 Mandelstam table gives precisely the 041 row weight
on two hard labels.  The sorted access in `sp` is accounted for explicitly. -/
theorem sp_mandelstam_hard (k : ℕ → V) (P : V) (n a i : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (ha : 1 ≤ a ∧ a ≤ n - 2) (hi : 1 ≤ i ∧ i ≤ n - 2) :
    sp (DiskSource.mandelstam B k P n) a i =
      2 * B (k i) (k a) := by
  have hla : DiskSource.endpointLegN K k P n a = k a := by
    simp [DiskSource.endpointLegN, ha]
  have hli : DiskSource.endpointLegN K k P n i = k i := by
    simp [DiskSource.endpointLegN, hi]
  by_cases h : a ≤ i
  · simp only [sp, if_pos h, DiskSource.mandelstam, hla, hli]
    rw [hsymm (k a) (k i)]
  · simp only [sp, if_neg h, DiskSource.mandelstam, hla, hli]

/-- Actual lower-Cayley fundamental BCJ equation in the exact 029/137
Mandelstam normalization.  The final source word is fixed by `H`; all
regularity and on-shell assumptions refer to the actual Cayley recursion. -/
theorem actual_cayley_weighted_BCJ_mandelstam [CharZero K]
    (k : ℕ → V) (P : V) (n : ℕ)
    (H S : List ℕ) (a : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (ha : a ∈ H) (hS : S.Perm (H.erase a))
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (H.map k) = 0)
    (hr : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 →
        CayleyTrees.prop B T ≠ 0) :
    weighted (sp (DiskSource.mandelstam B k P n) a) a
      (maskedNumer B k H) S = 0 := by
  have hSH : S.Subperm H :=
    hS.subperm.trans (show (H.erase a).Sublist H from List.erase_sublist).subperm
  have hwt : ∀ i ∈ S,
      sp (DiskSource.mandelstam B k P n) a i =
        2 * B (k i) (k a) := by
    intro i hi
    exact sp_mandelstam_hard B k P n a i hsymm
      (hhard a ha) (hhard i (hSH.subset hi))
  rw [weighted_congr_on_word
    (sp (DiskSource.mandelstam B k P n) a)
    (fun i => 2 * B (k i) (k a)) a
    (maskedNumer B k H) S hwt]
  exact actual_cayley_weighted_BCJ B k H S a hsymm hnd h3 ho
    ha hS hn hz hr

end Cayley

end
end YMEYM.CayleyRowBCJ152
