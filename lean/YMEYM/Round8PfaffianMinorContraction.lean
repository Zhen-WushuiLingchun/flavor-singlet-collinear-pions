import YMEYM.Round8PfaffianMinorCore

/-! Contraction of the signed Pfaffian cofactors with a kernel vector. -/
set_option autoImplicit false

namespace PionProjection.TracePair.PfaffianOrder

open scoped BigOperators
open PionProjection.PfaffianPhase

def labels (n : ℕ) : List ℕ := (List.range n).map (· + 1)

private theorem labels_range' (n : ℕ) : labels n = List.range' 1 n := by
  rw [labels, List.range_eq_range', ← List.range'_succ_left]

private theorem mem_labels {a n : ℕ} : a ∈ labels n ↔ 1 ≤ a ∧ a ≤ n := by
  rw [labels_range', List.mem_range'_1]
  omega

private theorem labels_nodup (n : ℕ) : (labels n).Nodup := by
  rw [labels_range']
  exact List.nodup_range'

def pairWord (n a b : ℕ) : List ℕ := (labels n).filter (fun c => c ≠ a ∧ c ≠ b)

private theorem erase_erase_eq_filter {L : List ℕ} (hn : L.Nodup) (a b : ℕ) :
    (L.erase a).erase b = L.filter (fun c => c ≠ a ∧ c ≠ b) := by
  rw [(hn.erase a).erase_eq_filter, hn.erase_eq_filter, List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases ha : c = a <;> by_cases hb : c = b <;> simp [ha, hb]

private theorem split_at_label {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    labels n = List.range' 1 (a - 1) ++ a :: List.range' (a + 1) (n - a) := by
  rw [labels_range']
  symm
  have hs : a :: List.range' (a + 1) (n - a) = List.range' (1+(a-1)) (n-a+1) := by
    rw [show 1 + (a - 1) = a by omega, List.range'_succ]
  rw [hs, List.range'_append_1]
  congr 1
  omega

private theorem pf_insert_into_pairWord {K : Type*} [CommRing K] (M : ℕ → ℕ → K)
    (hM : ∀ i j, M i j = -M j i) (n a b c : ℕ) (ha : 1 ≤ a) (han : a ≤ n)
    (hab : a ≠ b) (hac : a ≠ c) (he : n % 2 = 0)
    (hlen : ((((labels n).erase a).erase b).erase c).length = n - 3) (hn3 : 3 ≤ n) :
    pf M (a :: (((labels n).erase a).erase b).erase c) =
      (-1 : K) ^ (((List.range' 1 (a - 1)).erase b).erase c).length * pf M (pairWord n b c) := by
  let U := ((List.range' 1 (a - 1)).erase b).erase c
  let V := ((List.range' (a + 1) (n - a)).erase b).erase c
  let T := (((labels n).erase a).erase b).erase c
  have hpair : pairWord n b c = U ++ a :: V := by
    unfold pairWord
    rw [split_at_label ha han, List.filter_append, List.filter_cons]
    have hkeep : decide (a ≠ b ∧ a ≠ c) = true := decide_eq_true ⟨hab, hac⟩
    simp only [hkeep, ite_true, U, V]
    rw [← erase_erase_eq_filter List.nodup_range' b c, ← erase_erase_eq_filter List.nodup_range' b c]
  have hnot : a ∉ U := by
    intro haU
    have hh := List.mem_range'_1.mp (List.mem_of_mem_erase (List.mem_of_mem_erase haU))
    omega
  have hTail : T = U ++ V := by
    change (((labels n).erase a).erase b).erase c = U ++ V
    rw [List.erase_comm a b, List.erase_comm a c, erase_erase_eq_filter (labels_nodup n),
      ← pairWord, hpair, List.erase_append_right _ hnot, List.erase_cons_head]
  have hnodup : (a :: T).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (((labels_nodup n).erase a).erase b).erase c⟩
    intro haT
    have hmem := List.mem_of_mem_erase (List.mem_of_mem_erase haT)
    exact ((labels_nodup n).mem_erase_iff.mp hmem).1 rfl
  have heven : (a :: T).length % 2 = 0 := by
    change T.length = n - 3 at hlen
    change (T.length + 1) % 2 = 0
    omega
  have hmove := pf_move_insert M hM [] U V a (by simpa [← hTail] using heven)
    (by simpa [← hTail] using hnodup)
  simpa only [List.nil_append, ← hTail, ← hpair] using hmove

private theorem sum_first_row_zero {K : Type*} [Field K] (M : ℕ → ℕ → K)
    (hM : ∀ a b, M a b = -M b a) (x : ℕ → K) (n : ℕ) (T : List ℕ)
    (hT : T.Nodup) (he : (T.length + 1) % 2 = 0)
    (hbnd : ∀ b ∈ T, 1 ≤ b ∧ b ≤ n)
    (hker : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, M a b * x b = 0) :
    ∑ a ∈ Finset.Icc 1 n, x a * pf M (a :: T) = 0 := by
  have hexp (a : ℕ) := pf_cons_terms M a T he hT
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨hb1, hbn⟩ := hbnd b (List.mem_toFinset.mp hb)
  calc
    _ = ((-1 : K) ^ T.idxOf b * pf M (T.erase b)) *
        (∑ a ∈ Finset.Icc 1 n, -(M b a * x a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hM a b]
      ring
    _ = 0 := by rw [Finset.sum_neg_distrib, hker b hb1 hbn, neg_zero, mul_zero]

def signedMinor {K : Type*} [CommRing K] (M : ℕ → ℕ → K) (n a b : ℕ) : K :=
  (-1 : K) ^ (a + b) * pf M (pairWord n a b)

def cofactor {K : Type*} [CommRing K] (M : ℕ → ℕ → K) (n a b : ℕ) : K :=
  if a < b then signedMinor M n a b else if b < a then -signedMinor M n b a else 0

theorem cofactor_of_lt {K : Type*} [CommRing K] (M : ℕ → ℕ → K) (n : ℕ)
    {a b : ℕ} (hab : a < b) : cofactor M n a b = signedMinor M n a b := by simp [cofactor, hab]

@[simp] theorem cofactor_self {K : Type*} [CommRing K] (M : ℕ → ℕ → K) (n a : ℕ) :
    cofactor M n a a = 0 := by simp [cofactor]

theorem cofactor_skew {K : Type*} [CommRing K] (M : ℕ → ℕ → K) (n a b : ℕ) :
    cofactor M n a b = -cofactor M n b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [cofactor, h, h.asymm]
  · simp
  · simp [cofactor, h, h.asymm]

/-- For three increasing labels, the signed cofactor column bivector wedges
to zero with every kernel vector. -/
theorem cofactor_wedge_of_lt {K : Type*} [Field K] [CharZero K] (M : ℕ → ℕ → K) (n : ℕ)
    (hM : ∀ a b, M a b = -M b a) (x : ℕ → K)
    (hker : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, M a b * x b = 0)
    (he : n % 2 = 0) (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ n) :
    x a * cofactor M n b c - x b * cofactor M n a c + x c * cofactor M n a b = 0 := by
  let L := labels n
  let T := ((L.erase a).erase b).erase c
  have hn : L.Nodup := labels_nodup n
  have haL : a ∈ L := mem_labels.mpr ⟨ha, by omega⟩
  have hbL : b ∈ L := mem_labels.mpr ⟨by omega, by omega⟩
  have hcL : c ∈ L := mem_labels.mpr ⟨by omega, hc⟩
  have hac := hab.trans hbc
  have hb' : b ∈ L.erase a := hn.mem_erase_iff.mpr ⟨hab.ne', hbL⟩
  have hc' : c ∈ (L.erase a).erase b := (hn.erase a).mem_erase_iff.mpr
    ⟨hbc.ne', hn.mem_erase_iff.mpr ⟨hac.ne', hcL⟩⟩
  have hT : T.Nodup := ((hn.erase a).erase b).erase c
  have hlen : T.length = n - 3 := by
    change (((L.erase a).erase b).erase c).length = n - 3
    rw [List.length_erase_of_mem hc', List.length_erase_of_mem hb', List.length_erase_of_mem haL]
    simp [L, labels]
    omega
  have hTN {v : ℕ} (hv : v ∈ T) : v ∈ L :=
    List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hv))
  have hzero : 0 ∉ T := fun h => by have := (mem_labels.mp (hTN h)).1; omega
  have hne : (T.length + 1) % 2 = 0 := by omega
  have hsum := sum_first_row_zero M hM x n T hT hne (fun _ hv => mem_labels.mp (hTN hv)) hker
  have hsub : ({a, b, c} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    simp [Finset.insert_subset_iff, Finset.mem_Icc, ha, hc, show b ≤ n by omega,
      show a ≤ n by omega, show 1 ≤ b by omega, show 1 ≤ c by omega]
  have hremainder (v : ℕ) (hv : v ∈ Finset.Icc 1 n) (hout : v ∉ ({a,b,c} : Finset ℕ)) :
      x v * pf M (v :: T) = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    have hvL : v ∈ L := mem_labels.mpr (Finset.mem_Icc.mp hv)
    have hvT : v ∈ T := ((hn.erase a).erase b).mem_erase_iff.mpr
      ⟨hout.2.2, (hn.erase a).mem_erase_iff.mpr ⟨hout.2.1, hn.mem_erase_iff.mpr ⟨hout.1, hvL⟩⟩⟩
    rw [pf_cons_duplicate M hM v T hT hzero hvT hne, mul_zero]
  rw [← Finset.sum_subset hsub hremainder] at hsum
  simp only [Finset.sum_insert (by simp [hab.ne, hac.ne] : a ∉ ({b,c} : Finset ℕ)),
    Finset.sum_insert (by simp [hbc.ne] : b ∉ ({c} : Finset ℕ)),
    Finset.sum_singleton] at hsum
  have hpa := pf_insert_into_pairWord M hM n a b c ha (by omega) hab.ne hac.ne he hlen (by omega)
  have hbT : (((L.erase b).erase a).erase c) = T := by
    dsimp [T]
    rw [List.erase_comm b a]
  have hcT : (((L.erase c).erase a).erase b) = T := by
    dsimp [T]
    rw [List.erase_comm c a, List.erase_comm c b]
  have hpb := pf_insert_into_pairWord M hM n b a c (by omega) (by omega) hab.ne' hbc.ne he
    (by change (((L.erase b).erase a).erase c).length = _; rw [hbT, hlen]) (by omega)
  have hpc := pf_insert_into_pairWord M hM n c a b (by omega) hc hac.ne' hbc.ne' he
    (by change (((L.erase c).erase a).erase b).length = _; rw [hcT, hlen]) (by omega)
  change pf M (b :: (((L.erase b).erase a).erase c)) = _ at hpb
  change pf M (c :: (((L.erase c).erase a).erase b)) = _ at hpc
  rw [hbT] at hpb
  rw [hcT] at hpc
  have hpA : (((List.range' 1 (a - 1)).erase b).erase c).length = a - 1 := by
    have h₁ : b ∉ List.range' 1 (a - 1) := by simp only [List.mem_range'_1]; omega
    have h₂ : c ∉ List.range' 1 (a - 1) := by simp only [List.mem_range'_1]; omega
    simp [List.erase_of_not_mem h₁, List.erase_of_not_mem h₂]
  have hpB : (((List.range' 1 (b - 1)).erase a).erase c).length = b - 2 := by
    have h₁ : a ∈ List.range' 1 (b - 1) := by simp only [List.mem_range'_1]; omega
    have h₂ : c ∉ (List.range' 1 (b - 1)).erase a := by
      intro h
      have := List.mem_range'_1.mp (List.mem_of_mem_erase h)
      omega
    rw [List.erase_of_not_mem h₂, List.length_erase_of_mem h₁, List.length_range']
    omega
  have hpC : (((List.range' 1 (c - 1)).erase a).erase b).length = c - 3 := by
    have h₁ : a ∈ List.range' 1 (c - 1) := by simp only [List.mem_range'_1]; omega
    have h₂ : b ∈ (List.range' 1 (c - 1)).erase a := by
      have hn : (List.range' 1 (c - 1)).Nodup := List.nodup_range'
      apply hn.mem_erase_iff.mpr
      exact ⟨hab.ne', List.mem_range'_1.mpr ⟨by omega, by omega⟩⟩
    rw [List.length_erase_of_mem h₂, List.length_erase_of_mem h₁, List.length_range']
    omega
  change pf M (a :: T) = _ at hpa
  rw [hpA] at hpa
  rw [hpB] at hpb
  rw [hpC] at hpc
  rw [hpa, hpb, hpc] at hsum
  let d : K := (-1 : K) ^ (a + b + c + 1)
  have sdA : d * (-1 : K) ^ (a - 1) = (-1 : K) ^ (b + c) := by
    dsimp only [d]
    rw [← pow_add, show a+b+c+1+(a-1)=b+c+2*a by omega, pow_add, pow_mul]
    norm_num
  have sdB : d * (-1 : K) ^ (b - 2) = -(-1 : K) ^ (a + c) := by
    dsimp only [d]
    rw [← pow_add, show a+b+c+1+(b-2)=a+c+2*(b-1)+1 by omega, pow_succ, pow_add, pow_mul]
    norm_num
  have sdC : d * (-1 : K) ^ (c - 3) = (-1 : K) ^ (a + b) := by
    dsimp only [d]
    rw [← pow_add, show a+b+c+1+(c-3)=a+b+2*(c-1) by omega, pow_add, pow_mul]
    norm_num
  have sdB' : (-1 : K) ^ (a + c) = -(d * (-1 : K) ^ (b - 2)) := by rw [sdB, neg_neg]
  rw [cofactor_of_lt M n hbc, cofactor_of_lt M n hac, cofactor_of_lt M n hab]
  unfold signedMinor
  rw [← sdA, sdB', ← sdC]
  linear_combination d * hsum

end PionProjection.TracePair.PfaffianOrder
