/-
# Odd-block splits, the stripped Cayley coefficients `phi`, and the twisted convolution identities

Part 1 of the H3 continuation (corrected route).  Everything here is *formal bookkeeping* on the
ordered partitions of a word into odd blocks; no kinematic hypothesis enters.

* `cOS w` — all ordered partitions of `w` into blocks of odd length (`cOS [] = [[]]`).
* `wt B p = (-1)^(|p|/2) ∏ curr`, `phi B w = Σ_{p ∈ cOS w} wt p`,
  `phiVec B w = Σ_{p ∈ cOS w} wt p • oddSum p` (equal to `CayleyRowIdentity.Yword` for even `w ≠ []`).
* The split-concatenation bijection `sum_cuts_cOS`:
  `Σ_{w = a ++ b} Σ_{q ∈ cOS a} Σ_{r ∈ cOS b} F q r = Σ_{p ∈ cOS w} Σ_{p = q ++ r} F q r`.
* The parity twists `eps a b` (`-1` iff both odd) and `eps' a b` (`-1` iff `a` odd and `b` even).
* (S) `Σ_{w = a ++ b} eps' a b * phi a * phi b = [|w| even] * phi w`,
  (V) `Σ_{w = a ++ b} (eps' a b * phi a * phi b) • total b = phiVec w`.
* `u`, `ubar`, `lvec`; `lvec_eq : lvec w = 4 • phiVec w - (2 phi w) • total w`;
  the **twisted** inverse series `Σ_{w = a ++ b} eps a b * ubar a * u b = [w = []]`.
* The two-letter counterexample to the *plain* (untwisted) convolution and the repaired check.
-/
import Mathlib.Tactic
import YMEYM.CayleyRowIdentity

set_option autoImplicit false

namespace YMEYM.CayleyShuffleSplits

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity

/-! ### A. Odd-block splits -/

section OddSplits

variable {α : Type*}

/-- All ordered partitions of a word into blocks of odd length (any number of blocks;
`cOS [] = [[]]`). -/
def cOS (w : List α) : List (List (List α)) :=
  (splits w).filter fun p => p.all fun b => b.length % 2 = 1

/-- **Exact semantics of `cOS`.** -/
theorem mem_cOS_iff {w : List α} {p : List (List α)} :
    p ∈ cOS w ↔ p.flatten = w ∧ ∀ b ∈ p, b.length % 2 = 1 := by
  simp only [cOS, List.mem_filter, mem_splits_iff, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hf, -⟩, hodd⟩
    exact ⟨hf, hodd⟩
  · rintro ⟨hf, hodd⟩
    refine ⟨⟨hf, fun b hb => ?_⟩, hodd⟩
    intro h
    have := hodd b hb
    rw [h] at this
    simp at this

theorem nodup_cOS (w : List α) : (cOS w).Nodup := (nodup_splits w).filter _

theorem cOS_nil : cOS ([] : List α) = [[]] := rfl

theorem flatten_of_mem_cOS {w : List α} {p : List (List α)} (hp : p ∈ cOS w) : p.flatten = w :=
  (mem_cOS_iff.mp hp).1

theorem odd_of_mem_cOS {w : List α} {p : List (List α)} (hp : p ∈ cOS w) :
    ∀ b ∈ p, b.length % 2 = 1 := (mem_cOS_iff.mp hp).2

/-- The number of blocks of an odd-block split has the parity of the word. -/
theorem length_mod_two_of_mem_cOS {w : List α} {p : List (List α)} (hp : p ∈ cOS w) :
    p.length % 2 = w.length % 2 := by
  obtain ⟨hf, hodd⟩ := mem_cOS_iff.mp hp
  have h1 : w.length = (p.map List.length).sum := by rw [← hf, List.length_flatten]
  have h2 := length_mod_two_of_odd_blocks p hodd
  omega

theorem cOS_singleton (x : α) : cOS [x] = [[[x]]] := rfl

/-- For an even nonempty word, `cOS` is `CayleyRowIdentity.evenSplits`. -/
theorem cOS_eq_evenSplits {w : List α} (hw : w.length % 2 = 0) (hne : w ≠ []) :
    cOS w = evenSplits w := by
  unfold cOS evenSplits
  apply List.filter_congr
  intro p hp
  obtain ⟨hf, hne'⟩ := mem_splits_iff.mp hp
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro hodd
    have h1 : w.length = (p.map List.length).sum := by rw [← hf, List.length_flatten]
    have h2 := length_mod_two_of_odd_blocks p hodd
    have hp0 : p ≠ [] := by
      rintro rfl
      exact hne (by simpa using hf.symm)
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hp0
    refine ⟨⟨by omega, by omega⟩, hodd⟩
  · rintro ⟨-, hodd⟩
    exact hodd

end OddSplits

/-! ### B. Sums over flat-maps and over cuts -/

section SumLemmas

variable {α : Type*} {M : Type*} [AddCommMonoid M]

/-- The cut with empty prefix, isolated. -/
theorem sum_cuts_ite_nil_left (w : List α) (f : List α × List α → M) :
    ((cuts w).map fun ab => if ab.1 = [] then f ab else 0).sum = f ([], w) := by
  cases w with
  | nil => simp [cuts_nil]
  | cons x l =>
    rw [cuts_cons, List.map_cons, List.sum_cons, List.map_map]
    simp only [if_true]
    have h0 : ((List.map (fun cv => (x :: cv.1, cv.2)) (cuts l)).map
        fun ab => if ab.1 = [] then f ab else 0).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hz
      obtain ⟨cv', -, rfl⟩ := List.mem_map.mp hcv
      exact if_neg (List.cons_ne_nil _ _)
    rw [List.map_map] at h0
    rw [h0, add_zero]

/-- The cut with empty suffix, isolated. -/
theorem sum_cuts_ite_nil_right (w : List α) (f : List α × List α → M) :
    ((cuts w).map fun ab => if ab.2 = [] then f ab else 0).sum = f (w, []) := by
  rw [cuts_eq_cutsNE_concat, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_true]
  have h0 : ((cutsNE w).map fun ab => if ab.2 = [] then f ab else 0).sum = 0 := by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hz
    simp [(mem_cutsNE.mp hcv).2]
  rw [h0, zero_add]

/-- The alternating sum of the prefix signs over all cuts: `[|p| even]`. -/
theorem sum_cuts_neg_one_pow {K : Type*} [CommRing K] (p : List α) :
    ((cuts p).map fun qr => (-1 : K) ^ qr.1.length).sum
      = if p.length % 2 = 0 then 1 else 0 := by
  induction p with
  | nil => simp [cuts_nil]
  | cons b p ih =>
    rw [cuts_cons, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, List.length_nil, pow_zero, List.length_cons, pow_succ]
    rw [List.sum_map_mul_right, ih]
    by_cases h : p.length % 2 = 0
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg h, if_pos (by omega)]; ring

end SumLemmas

/-! ### C. The split-concatenation bijection -/

section SplitConcat

variable {α : Type*} {M : Type*} [AddCommMonoid M]

/-- The list of pairs `(q, r)` with `q ∈ cOS a`, `r ∈ cOS b`, over all cuts `w = a ++ b`. -/
def cutPairs (w : List α) : List (List (List α) × List (List α)) :=
  (cuts w).flatMap fun ab => (cOS ab.1).flatMap fun q => (cOS ab.2).map fun r => (q, r)

/-- The list of pairs `(q, r)` with `q ++ r = p`, over all `p ∈ cOS w`. -/
def splitCuts (w : List α) : List (List (List α) × List (List α)) :=
  (cOS w).flatMap cuts

theorem mem_cutPairs {w : List α} {qr : List (List α) × List (List α)} :
    qr ∈ cutPairs w ↔ qr.1.flatten ++ qr.2.flatten = w ∧
      (∀ b ∈ qr.1, b.length % 2 = 1) ∧ ∀ b ∈ qr.2, b.length % 2 = 1 := by
  obtain ⟨q, r⟩ := qr
  simp only [cutPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨ab, hab, q', hq', r', hr', rfl, rfl⟩
    obtain ⟨hqf, hqo⟩ := mem_cOS_iff.mp hq'
    obtain ⟨hrf, hro⟩ := mem_cOS_iff.mp hr'
    exact ⟨by rw [hqf, hrf]; exact mem_cuts.mp hab, hqo, hro⟩
  · rintro ⟨hf, hqo, hro⟩
    exact ⟨(q.flatten, r.flatten), mem_cuts.mpr hf, q, mem_cOS_iff.mpr ⟨rfl, hqo⟩, r,
      mem_cOS_iff.mpr ⟨rfl, hro⟩, rfl, rfl⟩

theorem mem_splitCuts {w : List α} {qr : List (List α) × List (List α)} :
    qr ∈ splitCuts w ↔ qr.1.flatten ++ qr.2.flatten = w ∧
      (∀ b ∈ qr.1, b.length % 2 = 1) ∧ ∀ b ∈ qr.2, b.length % 2 = 1 := by
  obtain ⟨q, r⟩ := qr
  simp only [splitCuts, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hqr⟩
    have hp' : q ++ r = p := mem_cuts.mp hqr
    subst hp'
    obtain ⟨hf, hodd⟩ := mem_cOS_iff.mp hp
    rw [List.flatten_append] at hf
    exact ⟨hf, fun b hb => hodd b (List.mem_append_left _ hb),
      fun b hb => hodd b (List.mem_append_right _ hb)⟩
  · rintro ⟨hf, hqo, hro⟩
    refine ⟨q ++ r, mem_cOS_iff.mpr ⟨by rw [List.flatten_append]; exact hf, ?_⟩, mem_cuts.mpr rfl⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hqo b hb
    · exact hro b hb

theorem nodup_splitCuts (w : List α) : (splitCuts w).Nodup := by
  rw [splitCuts, List.nodup_flatMap]
  refine ⟨fun p _ => nodup_cuts p, ?_⟩
  refine (nodup_cOS w).pairwise_of_forall_ne fun p _ p' _ hne => ?_
  simp only [Function.onFun]
  intro qr h1 h2
  exact hne ((mem_cuts.mp h1).symm.trans (mem_cuts.mp h2))

theorem nodup_cutPairs (w : List α) : (cutPairs w).Nodup := by
  rw [cutPairs, List.nodup_flatMap]
  constructor
  · intro ab _
    rw [List.nodup_flatMap]
    refine ⟨fun q _ => (nodup_cOS ab.2).map fun r r' h => ?_, ?_⟩
    · simpa using h
    · refine (nodup_cOS ab.1).pairwise_of_forall_ne fun q _ q' _ hne => ?_
      simp only [Function.onFun]
      intro qr h1 h2
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp h1
      obtain ⟨r', -, h⟩ := List.mem_map.mp h2
      exact hne (by simpa using (congrArg Prod.fst h).symm)
  · refine (nodup_cuts w).pairwise_of_forall_ne fun ab _ ab' _ hne => ?_
    simp only [Function.onFun]
    intro qr h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨q, hq, r, hr, rfl⟩ := h1
    obtain ⟨q', hq', r', hr', h⟩ := h2
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine hne (Prod.ext ?_ ?_)
    · exact (flatten_of_mem_cOS hq).symm.trans (flatten_of_mem_cOS hq')
    · exact (flatten_of_mem_cOS hr).symm.trans (flatten_of_mem_cOS hr')

theorem perm_cutPairs_splitCuts (w : List α) : (cutPairs w).Perm (splitCuts w) := by
  refine (List.perm_ext_iff_of_nodup (nodup_cutPairs w) (nodup_splitCuts w)).mpr fun qr => ?_
  rw [mem_cutPairs, mem_splitCuts]

/-- **Split-concatenation bijection.**  Cutting the word and splitting the two parts is the same
as splitting the word and cutting the split at a block boundary. -/
theorem sum_cuts_cOS (w : List α) (F : List (List α) → List (List α) → M) :
    ((cuts w).map fun ab => ((cOS ab.1).map fun q => ((cOS ab.2).map fun r => F q r).sum).sum).sum
      = ((cOS w).map fun p => ((cuts p).map fun qr => F qr.1 qr.2).sum).sum := by
  have h := ((perm_cutPairs_splitCuts w).map fun qr => F qr.1 qr.2).sum_eq
  rw [cutPairs, splitCuts, sum_map_flatMap, sum_map_flatMap] at h
  simp only [sum_map_flatMap, List.map_map, Function.comp_def] at h
  exact h

end SplitConcat

/-! ### D. Parity twists -/

section Twists

variable {α : Type*} (K : Type*) [CommRing K]

/-- `eps a b = -1` iff both words have odd length: the phase of `i^{[a odd]} i^{[b odd]}`
relative to `i^{[ab odd]}`. -/
def eps (a b : List α) : K := if a.length % 2 = 1 ∧ b.length % 2 = 1 then -1 else 1

/-- `eps' a b = -1` iff `a` is odd and `b` even: `eps a b * (-1)^|a|`. -/
def eps' (a b : List α) : K := if a.length % 2 = 1 ∧ b.length % 2 = 0 then -1 else 1

theorem eps_nil_left (b : List α) : eps K [] b = 1 := by simp [eps]

theorem eps_nil_right (a : List α) : eps K a [] = 1 := by simp [eps]

theorem eps'_nil_left (b : List α) : eps' K [] b = 1 := by simp [eps']

theorem eps'_nil_right (a : List α) : eps' K a [] = if a.length % 2 = 1 then -1 else 1 := by
  simp [eps']

theorem eps_comm (a b : List α) : eps K a b = eps K b a := by
  unfold eps
  by_cases h : a.length % 2 = 1 ∧ b.length % 2 = 1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem eps_mul_neg_one_pow (a b : List α) :
    eps K a b * (-1 : K) ^ a.length = eps' K a b := by
  unfold eps eps'
  rcases Nat.even_or_odd' a.length with ⟨m, hm | hm⟩ <;> rw [hm]
  · have h1 : (-1 : K) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [h1, if_neg (by omega), if_neg (by omega), one_mul]
  · have h1 : (-1 : K) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h1]
    by_cases hb : b.length % 2 = 1
    · rw [if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_pos (by omega)]; ring

/-- Only the lengths matter. -/
theorem eps_of_length {a a' b b' : List α} (ha : a.length = a'.length)
    (hb : b.length = b'.length) : eps K a b = eps K a' b' := by
  unfold eps; rw [ha, hb]

theorem eps'_of_length {a a' b b' : List α} (ha : a.length = a'.length)
    (hb : b.length = b'.length) : eps' K a b = eps' K a' b' := by
  unfold eps'; rw [ha, hb]

/-- **Parity cocycle.**  The four-fold product of twists appearing in the cut/shuffle
factorisation equals the product of the three twists of the cuts. -/
theorem eps_cocycle (u₁ u₂ v₁ v₂ : List α) :
    eps K (u₁ ++ v₁) (u₂ ++ v₂) * eps K u₁ v₁ * eps K u₂ v₂
      = eps K (u₁ ++ u₂) (v₁ ++ v₂) * eps K u₁ u₂ * eps K v₁ v₂ := by
  unfold eps
  simp only [List.length_append]
  rcases Nat.even_or_odd' u₁.length with ⟨a, ha | ha⟩ <;>
    rcases Nat.even_or_odd' u₂.length with ⟨b, hb | hb⟩ <;>
    rcases Nat.even_or_odd' v₁.length with ⟨c, hc | hc⟩ <;>
    rcases Nat.even_or_odd' v₂.length with ⟨d, hd | hd⟩ <;>
    simp only [ha, hb, hc, hd] <;> norm_num [Nat.add_mod, Nat.mul_mod_right]

/-- The parity sign identity behind (S) and (V). -/
theorem neg_one_pow_half_add (a b : ℕ) :
    (if a % 2 = 1 ∧ b % 2 = 0 then (-1 : K) else 1) * (-1) ^ (a / 2) * (-1) ^ (b / 2)
      = (-1) ^ ((a + b) / 2) * (-1) ^ a := by
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨n, rfl | rfl⟩
  · rw [if_neg (by omega), show 2 * m / 2 = m by omega, show 2 * n / 2 = n by omega,
      show (2 * m + 2 * n) / 2 = m + n by omega, pow_add, pow_mul, neg_one_sq, one_pow]
    ring
  · rw [if_neg (by omega), show 2 * m / 2 = m by omega, show (2 * n + 1) / 2 = n by omega,
      show (2 * m + (2 * n + 1)) / 2 = m + n by omega, pow_add, pow_mul, neg_one_sq, one_pow]
    ring
  · rw [if_pos (by omega), show (2 * m + 1) / 2 = m by omega, show 2 * n / 2 = n by omega,
      show (2 * m + 1 + 2 * n) / 2 = m + n by omega, pow_add, pow_succ, pow_mul, neg_one_sq,
      one_pow]
    ring
  · rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega, show (2 * n + 1) / 2 = n by omega,
      show (2 * m + 1 + (2 * n + 1)) / 2 = m + n + 1 by omega, pow_add, pow_add, pow_succ,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

end Twists

/-! ### E. Odd-position sums along the cuts of a split -/

section AltCuts

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem oddSum_add_oddSum_tail : ∀ p : List (List V), oddSum p + oddSum p.tail = total p.flatten
  | [] => by simp [oddSum, total, alt_nil]
  | c :: p => by
    have ih := oddSum_add_oddSum_tail p
    simp only [oddSum, alt_cons, List.flatten_cons, List.sum_append, List.tail_cons, total] at ih ⊢
    rw [add_assoc, add_comm (alt p.tail).flatten.sum, ih]

/-- `Σ_{p = q ++ r} (-1)^|q| • total (flatten r) = oddSum p`. -/
theorem sum_cuts_alt : ∀ p : List (List V),
    ((cuts p).map fun qr => ((-1 : K) ^ qr.1.length) • total qr.2.flatten).sum = oddSum p
  | [] => by simp [cuts_nil, oddSum, total, alt_nil]
  | b :: p => by
    rw [cuts_cons, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, List.length_nil, pow_zero, one_smul, List.length_cons, pow_succ',
      mul_smul]
    have h3 : ((cuts p).map fun x => (-1 : K) • ((-1 : K) ^ x.1.length • total x.2.flatten)).sum
        = (-1 : K) • ((cuts p).map fun qr => ((-1 : K) ^ qr.1.length) • total qr.2.flatten).sum := by
      rw [List.smul_sum, List.map_map]; rfl
    rw [h3, sum_cuts_alt p, neg_one_smul]
    have h1 : total (b :: p).flatten = total b + (oddSum p + oddSum p.tail) := by
      rw [oddSum_add_oddSum_tail, List.flatten_cons, total, total, total, List.sum_append]
    have h2 : oddSum (b :: p) = total b + oddSum p.tail := by
      rw [oddSum, alt_cons, List.flatten_cons, List.sum_append]; rfl
    rw [h1, h2]; abel

end AltCuts

/-! ### F. `phi`, `phiVec` and the convolution identities (S), (V) -/

section Phi

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The weight `(-1)^(|p|/2) ∏ curr` of an odd-block split. -/
noncomputable def wt (p : List (List V)) : K := (-1 : K) ^ (p.length / 2) * (p.map (curr B)).prod

/-- The stripped Cayley coefficient `phi w = Σ_{p ∈ cOS w} wt p` (`phi [] = 1`). -/
noncomputable def phi (w : List V) : K := ((cOS w).map (wt B)).sum

/-- The stripped vector coefficient `phiVec w = Σ_{p ∈ cOS w} wt p • oddSum p`. -/
noncomputable def phiVec (w : List V) : V := ((cOS w).map fun p => wt B p • oddSum p).sum

theorem wt_nil : wt B [] = 1 := by simp [wt]

theorem phi_nil : phi B [] = 1 := by simp [phi, cOS_nil, wt_nil]

theorem phiVec_nil : phiVec B [] = 0 := by simp [phiVec, cOS_nil, oddSum, alt_nil]

theorem phi_singleton (x : V) : phi B [x] = 1 := by
  simp [phi, cOS_singleton, wt, curr_singleton]

theorem phiVec_singleton (x : V) : phiVec B [x] = x := by
  simp [phiVec, cOS_singleton, wt, curr_singleton, oddSum, alt]

/-- For even nonempty words `phiVec` is H1's `Yword`. -/
theorem phiVec_eq_Yword {w : List V} (hw : w.length % 2 = 0) (hne : w ≠ []) :
    phiVec B w = Yword B w := by
  rw [phiVec, Yword, cOS_eq_evenSplits hw hne]
  rfl

theorem wt_append_sign {q r : List (List V)} (hq : ∀ b ∈ q, b.length % 2 = 1)
    (hr : ∀ b ∈ r, b.length % 2 = 1) :
    eps' K q.flatten r.flatten * wt B q * wt B r = wt B (q ++ r) * (-1 : K) ^ q.length := by
  have hq' : q.flatten.length % 2 = q.length % 2 := by
    rw [List.length_flatten]; exact length_mod_two_of_odd_blocks q hq
  have hr' : r.flatten.length % 2 = r.length % 2 := by
    rw [List.length_flatten]; exact length_mod_two_of_odd_blocks r hr
  have hc : eps' K q.flatten r.flatten
      = if q.length % 2 = 1 ∧ r.length % 2 = 0 then (-1 : K) else 1 := by
    unfold eps'; rw [hq', hr']
  rw [hc, wt, wt, wt, List.length_append, List.map_append, List.prod_append]
  have := neg_one_pow_half_add K q.length r.length
  calc (if q.length % 2 = 1 ∧ r.length % 2 = 0 then (-1 : K) else 1)
        * ((-1) ^ (q.length / 2) * (q.map (curr B)).prod)
        * ((-1) ^ (r.length / 2) * (r.map (curr B)).prod)
      = ((if q.length % 2 = 1 ∧ r.length % 2 = 0 then (-1 : K) else 1)
          * (-1) ^ (q.length / 2) * (-1) ^ (r.length / 2))
        * ((q.map (curr B)).prod * (r.map (curr B)).prod) := by ring
    _ = _ := by rw [this]; ring

theorem double_sum_mul {ι κ : Type*} (l : List ι) (m : List κ) (f : ι → K) (g : κ → K) (e : K) :
    (l.map fun i => (m.map fun j => e * f i * g j).sum).sum
      = e * (l.map f).sum * (m.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    have : (m.map fun j => e * f i * g j).sum = e * f i * (m.map g).sum := by
      rw [List.sum_map_mul_left]
    rw [this]; ring

theorem double_sum_smul {ι κ : Type*} (l : List ι) (m : List κ) (f : ι → K) (g : κ → K) (e : K)
    (t : V) :
    (l.map fun i => (m.map fun j => (e * f i * g j) • t).sum).sum
      = (e * (l.map f).sum * (m.map g).sum) • t := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    have : (m.map fun j => (e * f i * g j) • t).sum = (e * f i * (m.map g).sum) • t := by
      rw [← List.sum_map_mul_left, List.sum_smul, List.map_map]
      rfl
    rw [this, mul_add, add_mul, add_smul]

/-- **(V)**: `Σ_{w = a ++ b} (eps' a b * phi a * phi b) • total b = phiVec w`. -/
theorem sum_cuts_phi_smul (w : List V) :
    ((cuts w).map fun ab => (eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2) • total ab.2).sum
      = phiVec B w := by
  have h1 : ∀ ab : List V × List V, (eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2) • total ab.2
      = ((cOS ab.1).map fun q => ((cOS ab.2).map fun r =>
          (eps' K q.flatten r.flatten * wt B q * wt B r) • total r.flatten).sum).sum := by
    intro ab
    rw [phi, phi, ← double_sum_smul (cOS ab.1) (cOS ab.2) (wt B) (wt B) (eps' K ab.1 ab.2)
      (total ab.2)]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [flatten_of_mem_cOS hq, flatten_of_mem_cOS hr]
  rw [List.map_congr_left fun ab _ => h1 ab, sum_cuts_cOS, phiVec]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hodd := odd_of_mem_cOS hp
  rw [← sum_cuts_alt (K := K) p, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun qr hqr => ?_)
  have hqr' : qr.1 ++ qr.2 = p := mem_cuts.mp hqr
  simp only [Function.comp_def]
  rw [smul_smul, wt_append_sign B (fun b hb => hodd b (hqr' ▸ List.mem_append_left _ hb))
    (fun b hb => hodd b (hqr' ▸ List.mem_append_right _ hb)), hqr']

/-- **(S)**: `Σ_{w = a ++ b} eps' a b * phi a * phi b = [|w| even] * phi w`. -/
theorem sum_cuts_phi (w : List V) :
    ((cuts w).map fun ab => eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2).sum
      = if w.length % 2 = 0 then phi B w else 0 := by
  have h1 : ∀ ab : List V × List V, eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2
      = ((cOS ab.1).map fun q => ((cOS ab.2).map fun r =>
          eps' K q.flatten r.flatten * wt B q * wt B r).sum).sum := by
    intro ab
    rw [phi, phi, ← double_sum_mul (cOS ab.1) (cOS ab.2) (wt B) (wt B) (eps' K ab.1 ab.2)]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [flatten_of_mem_cOS hq, flatten_of_mem_cOS hr]
  rw [List.map_congr_left fun ab _ => h1 ab, sum_cuts_cOS]
  have h2 : ∀ p ∈ cOS w, ((cuts p).map fun qr =>
      eps' K qr.1.flatten qr.2.flatten * wt B qr.1 * wt B qr.2).sum
        = (if w.length % 2 = 0 then wt B p else 0) := by
    intro p hp
    have hodd := odd_of_mem_cOS hp
    have hpar := length_mod_two_of_mem_cOS hp
    have h3 : ∀ qr ∈ cuts p, eps' K qr.1.flatten qr.2.flatten * wt B qr.1 * wt B qr.2
        = wt B p * (-1 : K) ^ qr.1.length := by
      intro qr hqr
      have hqr' : qr.1 ++ qr.2 = p := mem_cuts.mp hqr
      rw [wt_append_sign B (fun b hb => hodd b (hqr' ▸ List.mem_append_left _ hb))
        (fun b hb => hodd b (hqr' ▸ List.mem_append_right _ hb)), hqr']
    rw [List.map_congr_left h3, List.sum_map_mul_left, sum_cuts_neg_one_pow, hpar]
    split_ifs <;> simp
  rw [List.map_congr_left h2]
  split_ifs
  · rfl
  · simp

end Phi

/-! ### G. `u`, `ubar`, `lvec` and the twisted inverse series -/

section SumHelpers

variable {α : Type*} {G : Type*} [AddCommGroup G]

theorem sum_map_sub (l : List α) (f g : α → G) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem sum_map_smul {K : Type*} [Field K] [Module K G] (l : List α) (c : K) (f : α → G) :
    (l.map fun x => c • f x).sum = c • (l.map f).sum := by
  rw [List.smul_sum, List.map_map]; rfl

end SumHelpers

section Inverse

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The stripped coefficient of the Cayley transform `U = (1+C)/(1-C)`: `u [] = 1`,
`u w = 2 phi w` otherwise. -/
noncomputable def u (w : List V) : K := if w = [] then 1 else 2 * phi B w

/-- The stripped coefficient of `U⁻¹ = (1-C)/(1+C)`: `ubar w = (-1)^|w| u w`. -/
noncomputable def ubar (w : List V) : K := (-1 : K) ^ w.length * u B w

/-- The stripped coefficient of `L = U⁻¹ ∂U`: the **twisted** convolution
`Σ_{w = a ++ b} (eps a b * ubar a * u b) • total b`. -/
noncomputable def lvec (w : List V) : V :=
  ((cuts w).map fun ab => (eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2) • total ab.2).sum

/-- The twisted convolution `Σ_{w = a ++ b} eps a b * ubar a * u b` (the coefficient of
`U⁻¹ U`). -/
noncomputable def conv (w : List V) : K :=
  ((cuts w).map fun ab => eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2).sum

theorem u_nil : u B [] = 1 := by simp [u]

theorem ubar_nil : ubar B [] = 1 := by simp [ubar, u]

theorem u_of_ne_nil {w : List V} (h : w ≠ []) : u B w = 2 * phi B w := by simp [u, h]

theorem u_eq (w : List V) : u B w = 2 * phi B w - if w = [] then 1 else 0 := by
  by_cases h : w = []
  · subst h; simp [u, phi_nil]; norm_num
  · simp [u, h]

theorem ubar_eq (w : List V) : ubar B w = (-1 : K) ^ w.length * u B w := rfl

theorem eps_ubar_u (a b : List V) :
    eps K a b * ubar B a * u B b = eps' K a b * u B a * u B b := by
  rw [ubar_eq, ← eps_mul_neg_one_pow]; ring

/-- **`lvec` in terms of `phiVec` (H3.4(a)).** -/
theorem lvec_eq (w : List V) : lvec B w = (4 : K) • phiVec B w - (2 * phi B w) • total w := by
  have hpt : ∀ ab : List V × List V,
      (eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2) • total ab.2
        = (4 : K) • ((eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2) • total ab.2)
          - (if ab.1 = [] then (2 * eps' K ab.1 ab.2 * phi B ab.2) • total ab.2 else 0) := by
    intro ab
    rw [eps_ubar_u, u_eq, u_eq]
    by_cases hb : ab.2 = []
    · rw [hb]; simp [total]
    · rw [if_neg hb, sub_zero]
      by_cases ha : ab.1 = []
      · rw [if_pos ha, if_pos ha, ha, phi_nil, smul_smul, ← sub_smul]
        congr 1; ring
      · simp only [if_neg ha, sub_zero, smul_smul]
        congr 1; ring
  rw [lvec, List.map_congr_left fun ab _ => hpt ab, sum_map_sub, sum_map_smul, sum_cuts_phi_smul,
    sum_cuts_ite_nil_left w (fun ab => (2 * eps' K ab.1 ab.2 * phi B ab.2) • total ab.2),
    eps'_nil_left, mul_one]

/-- **Twisted inverse series (corrected H3.4(b)).**  `Σ_{w = a ++ b} eps a b * ubar a * u b`
is `1` for `w = []` and `0` otherwise. -/
theorem conv_eq (w : List V) : conv B w = if w = [] then 1 else 0 := by
  have hpt : ∀ ab : List V × List V,
      eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2
        = 4 * (eps' K ab.1 ab.2 * phi B ab.1 * phi B ab.2)
          - (if ab.1 = [] then 2 * eps' K ab.1 ab.2 * phi B ab.2 else 0)
          - (if ab.2 = [] then 2 * eps' K ab.1 ab.2 * phi B ab.1 else 0)
          + (if ab.1 = [] then (if ab.2 = [] then eps' K ab.1 ab.2 else 0) else 0) := by
    intro ab
    rw [eps_ubar_u, u_eq, u_eq]
    by_cases ha : ab.1 = [] <;> by_cases hb : ab.2 = [] <;>
      simp only [ha, hb, if_true, if_false, phi_nil] <;> ring
  rw [conv, List.map_congr_left fun ab _ => hpt ab, sum_map_add, sum_map_sub, sum_map_sub,
    List.sum_map_mul_left, sum_cuts_phi,
    sum_cuts_ite_nil_left w (fun ab => 2 * eps' K ab.1 ab.2 * phi B ab.2),
    sum_cuts_ite_nil_right w (fun ab => 2 * eps' K ab.1 ab.2 * phi B ab.1),
    sum_cuts_ite_nil_left w (fun ab => if ab.2 = [] then eps' K ab.1 ab.2 else 0),
    eps'_nil_left, eps'_nil_right]
  by_cases h0 : w = []
  · subst h0; simp [phi_nil]; norm_num
  · rw [if_neg h0]
    dsimp only
    have hlen := List.length_pos_of_ne_nil h0
    rcases Nat.even_or_odd' w.length with ⟨m, hm | hm⟩
    · rw [if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_pos (by omega)]; ring

theorem conv_of_ne_nil {w : List V} (h : w ≠ []) : conv B w = 0 := by
  rw [conv_eq, if_neg h]

/-- The convolution weighted by the *prefix* momentum is `-lvec`. -/
theorem sum_cuts_ubar_u_smul_left {w : List V} (h : w ≠ []) :
    ((cuts w).map fun ab => (eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2) • total ab.1).sum
      = -lvec B w := by
  have h1 : ((cuts w).map fun ab => (eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2) • total ab.1).sum
      + lvec B w = (conv B w) • total w := by
    rw [lvec, conv, ← sum_map_add, List.sum_smul, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ab hab => ?_)
    simp only [Function.comp_def]
    rw [← smul_add, ← mem_cuts.mp hab, total, total, total, List.sum_append]
  rw [conv_of_ne_nil B h, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

end Inverse

/-! ### H. The two-letter counterexample and the repaired check -/

section TwoLetter

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

omit [AddCommGroup V] in
theorem cOS_pair (x y : V) : cOS [x, y] = [[[x], [y]]] := by
  simp [cOS, splits_cons, splits_nil]

theorem phi_pair (x y : V) : phi B [x, y] = -1 := by
  simp [phi, cOS_pair, wt, curr_singleton]

/-- The **plain** (untwisted) convolution `Σ ubar a * u b` on a two-letter word is `-8`, not `0`:
the proposal's H3.4(b) as stated is false. -/
theorem plain_convolution_pair_ne (x y : V) [CharZero K] :
    ((cuts [x, y]).map fun ab => ubar B ab.1 * u B ab.2).sum = -8 ∧ (-8 : K) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  have hc : cuts [x, y] = [([], [x, y]), ([x], [y]), ([x, y], [])] := rfl
  rw [hc]
  simp [ubar, u, phi_pair, phi_singleton]
  norm_num

/-- The **twisted** convolution on the same word vanishes (the repaired identity, instance of
`conv_eq`). -/
theorem twisted_convolution_pair (x y : V) :
    ((cuts [x, y]).map fun ab => eps K ab.1 ab.2 * ubar B ab.1 * u B ab.2).sum = 0 := by
  have hc : cuts [x, y] = [([], [x, y]), ([x], [y]), ([x, y], [])] := rfl
  rw [hc]
  simp [ubar, u, eps, phi_pair, phi_singleton]
  norm_num

end TwoLetter

end YMEYM.CayleyShuffleSplits
