/-
# Reversal invariance of the Cayley current, and the vertex identities (EOM)

Part 2 of the H3 continuation (corrected route).

* `revSplit p = (p.reverse).map List.reverse` maps the splits of `w` to the splits of `w.reverse`;
  `oddSum` is preserved for an odd number of blocks and becomes the even-position sum for an even
  number of blocks.
* `numer_reverse`, `curr_reverse`, `wt_revSplit`, `phi_reverse`, `u_reverse`.
* The vertex identities under nullness and odd-interval regularity `OddReg B w`
  (`prop B c ≠ 0` for every odd interval `c` of `w` of length `≥ 3`):
  `E_oddSum : Σ_{p ∈ cOS w} wt p * B (oddSum p) (oddSum p) = 0` and
  `E_evenSum : Σ_{p ∈ cOS w} wt p * B (evenSum p) (evenSum p) = 0`,
  hence the equation of motion `B (total w) (lvec B w) = 0` for symmetric `B`.
-/
import Mathlib.Tactic
import YMEYM.CayleyShuffleSplits

set_option autoImplicit false

namespace YMEYM.CayleyShuffleReverse

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity YMEYM.CayleyShuffleSplits

/-! ### A. Reversal of splits -/

section RevSplit

variable {α : Type*}

/-- Reverse a split: reverse the order of the blocks and each block. -/
def revSplit (p : List (List α)) : List (List α) := (p.reverse).map List.reverse

theorem revSplit_revSplit (p : List (List α)) : revSplit (revSplit p) = p := by
  simp [revSplit, List.map_reverse, List.map_map]

theorem revSplit_injective : Function.Injective (revSplit (α := α)) := by
  intro p q h
  rw [← revSplit_revSplit p, h, revSplit_revSplit]

theorem length_revSplit (p : List (List α)) : (revSplit p).length = p.length := by
  simp [revSplit]

theorem flatten_revSplit (p : List (List α)) : (revSplit p).flatten = p.flatten.reverse := by
  rw [revSplit, List.map_reverse, List.reverse_flatten]

theorem mem_revSplit_iff {p : List (List α)} {b : List α} :
    b ∈ revSplit p ↔ b.reverse ∈ p := by
  simp only [revSplit, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨c, hc, rfl⟩; simpa using hc
  · intro h; exact ⟨b.reverse, h, by simp⟩

theorem revSplit_mem_cOS_iff {w : List α} {p : List (List α)} :
    revSplit p ∈ cOS w.reverse ↔ p ∈ cOS w := by
  rw [mem_cOS_iff, mem_cOS_iff, flatten_revSplit]
  constructor
  · rintro ⟨hf, hodd⟩
    refine ⟨List.reverse_injective hf, fun b hb => ?_⟩
    have := hodd b.reverse (mem_revSplit_iff.mpr (by simpa using hb))
    simpa using this
  · rintro ⟨hf, hodd⟩
    refine ⟨by rw [hf], fun b hb => ?_⟩
    have := hodd b.reverse (mem_revSplit_iff.mp hb)
    simpa using this

theorem revSplit_mem_oddSplits_iff {w : List α} {p : List (List α)} :
    revSplit p ∈ oddSplits w.reverse ↔ p ∈ oddSplits w := by
  rw [mem_oddSplits_iff, mem_oddSplits_iff, flatten_revSplit, length_revSplit]
  constructor
  · rintro ⟨hf, hne, hl, h3, hodd⟩
    refine ⟨List.reverse_injective hf, fun b hb => ?_, hl, h3, fun b hb => ?_⟩
    · have := hne b.reverse (mem_revSplit_iff.mpr (by simpa using hb))
      intro h; exact this (by simp [h])
    · have := hodd b.reverse (mem_revSplit_iff.mpr (by simpa using hb))
      simpa using this
  · rintro ⟨hf, hne, hl, h3, hodd⟩
    refine ⟨by rw [hf], fun b hb => ?_, hl, h3, fun b hb => ?_⟩
    · have := hne b.reverse (mem_revSplit_iff.mp hb)
      intro h; exact this (by simp [h])
    · have := hodd b.reverse (mem_revSplit_iff.mp hb)
      simpa using this

theorem perm_cOS_reverse (w : List α) : (cOS w.reverse).Perm ((cOS w).map revSplit) := by
  refine (List.perm_ext_iff_of_nodup (nodup_cOS _) ((nodup_cOS w).map revSplit_injective)).mpr
    fun q => ?_
  rw [List.mem_map]
  constructor
  · intro hq
    exact ⟨revSplit q, revSplit_mem_cOS_iff.mp (by rw [revSplit_revSplit]; exact hq),
      revSplit_revSplit q⟩
  · rintro ⟨p, hp, rfl⟩
    exact revSplit_mem_cOS_iff.mpr hp

theorem perm_oddSplits_reverse (w : List α) :
    (oddSplits w.reverse).Perm ((oddSplits w).map revSplit) := by
  refine (List.perm_ext_iff_of_nodup (nodup_oddSplits _)
    ((nodup_oddSplits w).map revSplit_injective)).mpr fun q => ?_
  rw [List.mem_map]
  constructor
  · intro hq
    exact ⟨revSplit q, revSplit_mem_oddSplits_iff.mp (by rw [revSplit_revSplit]; exact hq),
      revSplit_revSplit q⟩
  · rintro ⟨p, hp, rfl⟩
    exact revSplit_mem_oddSplits_iff.mpr hp

/-- `alt` of a reversed list of odd length. -/
theorem alt_reverse_odd : ∀ (l : List α), l.length % 2 = 1 → alt l.reverse = (alt l).reverse
  | [], h => by simp at h
  | [a], _ => rfl
  | a :: b :: rest, h => by
    have hr : rest.length % 2 = 1 := by simp at h; omega
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, alt_append, alt_reverse_odd rest hr,
      List.length_reverse, if_neg (by omega), alt_cons_cons, List.reverse_cons]
    rfl

/-- `alt` of a reversed list of even length. -/
theorem alt_reverse_even : ∀ (l : List α), l.length % 2 = 0 → alt l.reverse = (alt l.tail).reverse
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: rest, h => by
    have hr : rest.length % 2 = 0 := by simp at h; omega
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, alt_append, alt_reverse_even rest hr,
      List.length_reverse, if_pos hr, List.tail_cons, alt_cons, List.reverse_cons]
    rfl

end RevSplit

/-! ### B. Reversal invariance of `numer`, `curr`, `wt`, `phi`, `u` -/

section Reverse

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem total_reverse (w : List V) : total w.reverse = total w := by
  simp [total, List.sum_reverse]

theorem prop_reverse (w : List V) : prop B w.reverse = prop B w := by
  rw [prop, prop, total_reverse]

/-- The even-position sum of a split. -/
noncomputable def evenSum (p : List (List V)) : V := total p.flatten - oddSum p

theorem oddSum_revSplit_odd {p : List (List V)} (hp : p.length % 2 = 1) :
    oddSum (revSplit p) = oddSum p := by
  rw [oddSum, oddSum, revSplit, alt_map, alt_reverse_odd p hp, List.map_reverse,
    ← List.reverse_flatten, List.sum_reverse]

theorem oddSum_revSplit_even {p : List (List V)} (hp : p.length % 2 = 0) :
    oddSum (revSplit p) = evenSum p := by
  rw [evenSum, ← oddSum_add_oddSum_tail p, add_sub_cancel_left, oddSum, oddSum, revSplit, alt_map,
    alt_reverse_even p hp, List.map_reverse, ← List.reverse_flatten, List.sum_reverse]

omit [AddCommGroup V] [Module K V] in
theorem prod_map_revSplit (f : List V → K) (p : List (List V)) :
    ((revSplit p).map f).prod = (p.map fun b => f b.reverse).prod := by
  rw [revSplit, List.map_map, List.map_reverse, List.prod_reverse]
  rfl

/-- `numer` and `curr` are reversal invariant. -/
theorem curr_reverse_aux : ∀ (n : ℕ) (w : List V), w.length ≤ n →
    numer B w.reverse = numer B w ∧ curr B w.reverse = curr B w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have h0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp
  | succ n ih =>
    intro w hw
    have hnum : numer B w.reverse = numer B w := by
      rw [numer_eq, numer_eq, ((perm_oddSplits_reverse w).map _).sum_eq, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      simp only [Function.comp_def]
      have hodd := odd_card_of_mem_oddSplits hp
      rw [vertex, vertex, length_revSplit, oddSum_revSplit_odd (Nat.odd_iff.mp hodd),
        prod_map_revSplit]
      congr 2
      refine List.map_congr_left fun b hb => ?_
      have hlt := length_lt_of_mem_oddSplits hp hb
      exact (ih b (by omega)).2
    refine ⟨hnum, ?_⟩
    rw [curr_eq, curr_eq, List.length_reverse, hnum, prop_reverse]

theorem numer_reverse (w : List V) : numer B w.reverse = numer B w :=
  (curr_reverse_aux B w.length w le_rfl).1

theorem curr_reverse (w : List V) : curr B w.reverse = curr B w :=
  (curr_reverse_aux B w.length w le_rfl).2

theorem wt_revSplit (p : List (List V)) : wt B (revSplit p) = wt B p := by
  rw [wt, wt, length_revSplit, prod_map_revSplit]
  congr 2
  exact List.map_congr_left fun b _ => curr_reverse B b

theorem phi_reverse (w : List V) : phi B w.reverse = phi B w := by
  rw [phi, phi, ((perm_cOS_reverse w).map _).sum_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_def, wt_revSplit]

theorem u_reverse (w : List V) : u B w.reverse = u B w := by
  simp only [u, phi_reverse, List.reverse_eq_nil_iff]

theorem ubar_reverse (w : List V) : ubar B w.reverse = ubar B w := by
  rw [ubar, ubar, u_reverse, List.length_reverse]

/-- For an even number of blocks, `phiVec` of the reversed word is the even-position vector. -/
theorem phiVec_reverse_even {w : List V} (hw : w.length % 2 = 0) :
    phiVec B w.reverse = ((cOS w).map fun p => wt B p • evenSum p).sum := by
  rw [phiVec, ((perm_cOS_reverse w).map _).sum_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_def, wt_revSplit]
  rw [oddSum_revSplit_even ((length_mod_two_of_mem_cOS hp).trans hw)]

end Reverse

/-! ### C. The last-block recursion for `cOS` -/

section LastBlock

variable {α : Type*} {M : Type*} [AddCommMonoid M]

theorem sum_cuts_ite_last {p : List α} (hp : p ≠ []) (G : List α → M) :
    ((cuts p).map fun qr => if qr.2.length = 1 then G (qr.1 ++ qr.2) else 0).sum = G p := by
  rcases List.eq_nil_or_concat p with rfl | ⟨q, v, rfl⟩
  · exact absurd rfl hp
  · rw [List.concat_eq_append, cuts_concat, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_nil,
      zero_ne_one, if_false, Function.comp_def]
    have hpt : ∀ ab : List α × List α,
        (if (ab.2 ++ [v]).length = 1 then G (ab.1 ++ (ab.2 ++ [v])) else 0)
          = if ab.2 = [] then G (ab.1 ++ ab.2 ++ [v]) else 0 := by
      intro ab
      by_cases h : ab.2 = []
      · rw [if_pos h, if_pos (by simp [h]), h]; simp
      · rw [if_neg h, if_neg]
        intro h1
        rw [List.length_append, List.length_singleton] at h1
        exact h (List.eq_nil_of_length_eq_zero (by omega))
    rw [List.map_congr_left fun ab _ => hpt ab,
      sum_cuts_ite_nil_right q (fun ab => G (ab.1 ++ ab.2 ++ [v]))]
    simp

theorem sum_cOS_ite_singleton (b : List α) (H : List (List α) → M) :
    ((cOS b).map fun r => if r.length = 1 then H r else 0).sum
      = if b.length % 2 = 1 then H [b] else 0 := by
  classical
  have hpt : ∀ r ∈ cOS b, (if r.length = 1 then H r else 0) = if r = [b] then H [b] else 0 := by
    intro r hr
    by_cases h1 : r.length = 1
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1
      have hc : c = b := by simpa using flatten_of_mem_cOS hr
      subst hc
      simp
    · rw [if_neg h1, if_neg]
      rintro rfl
      exact h1 rfl
  rw [List.map_congr_left hpt, ← List.sum_toFinset _ (nodup_cOS b), Finset.sum_ite_eq']
  simp only [List.mem_toFinset]
  by_cases hb : b.length % 2 = 1
  · rw [if_pos hb, if_pos]
    rw [mem_cOS_iff]
    refine ⟨by simp, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact hb
  · rw [if_neg hb, if_neg]
    intro h
    exact hb ((mem_cOS_iff.mp h).2 b (List.mem_singleton_self b))

/-- **Last-block recursion**: for `w ≠ []`, a sum over `cOS w` is a sum over the cuts
`w = c ++ v` with `v` odd of sums over `cOS c` of the split extended by the block `v`. -/
theorem sum_cOS_lastBlock {w : List α} (hw : w ≠ []) (G : List (List α) → M) :
    ((cOS w).map G).sum
      = ((cuts w).map fun ab => if ab.2.length % 2 = 1 then
          ((cOS ab.1).map fun q => G (q ++ [ab.2])).sum else 0).sum := by
  have h := sum_cuts_cOS w fun q r => if r.length = 1 then G (q ++ r) else 0
  have hR : ∀ p ∈ cOS w,
      ((cuts p).map fun qr => if qr.2.length = 1 then G (qr.1 ++ qr.2) else 0).sum = G p := by
    intro p hp
    have hp0 : p ≠ [] := by
      rintro rfl
      exact hw (by simpa using (flatten_of_mem_cOS hp).symm)
    exact sum_cuts_ite_last hp0 G
  have hL : ∀ ab ∈ cuts w,
      ((cOS ab.1).map fun q => ((cOS ab.2).map fun r =>
          if r.length = 1 then G (q ++ r) else 0).sum).sum
        = if ab.2.length % 2 = 1 then ((cOS ab.1).map fun q => G (q ++ [ab.2])).sum else 0 := by
    intro ab _
    have hin : ∀ q, ((cOS ab.2).map fun r => if r.length = 1 then G (q ++ r) else 0).sum
        = if ab.2.length % 2 = 1 then G (q ++ [ab.2]) else 0 :=
      fun q => sum_cOS_ite_singleton ab.2 fun r => G (q ++ r)
    simp only [hin]
    split_ifs <;> simp
  rw [List.map_congr_left hR] at h
  rw [← h]
  exact congrArg List.sum (List.map_congr_left hL)

end LastBlock

/-! ### D. The vertex identities (EOM) -/

section EOM

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- **Odd-interval regularity**: every odd interval of length `≥ 3` has a nonzero propagator
(the word itself included). -/
def OddReg (w : List V) : Prop :=
  ∀ c : List V, c <:+: w → c.length % 2 = 1 → 3 ≤ c.length → prop B c ≠ 0

theorem OddReg.mono {w c : List V} (h : OddReg B w) (hc : c <:+: w) : OddReg B c :=
  fun d hd ho h3 => h d (hd.trans hc) ho h3

theorem OddReg.reverse {w : List V} (h : OddReg B w) : OddReg B w.reverse := by
  intro c hc ho h3
  have hc' : c.reverse <:+: w := by
    have := List.reverse_infix.mpr hc
    rwa [List.reverse_reverse] at this
  rw [← List.reverse_reverse c, prop_reverse]
  exact h c.reverse hc' (by simpa using ho) (by simpa using h3)

theorem B_sum_right (v : V) {ι : Type*} (l : List ι) (g : ι → V) :
    B v (l.map g).sum = (l.map fun x => B v (g x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

omit [AddCommGroup V] [Module K V] in
theorem sum_cOS_odd {w : List V} (hw : w.length % 2 = 1) (G : List (List V) → K) :
    ((cOS w).map G).sum = G [w] + ((oddSplits w).map G).sum := by
  have hperm : (cOS w).Perm (oddParts w) := by
    refine (List.perm_ext_iff_of_nodup (nodup_cOS w) (nodup_oddParts w)).mpr fun q => ?_
    rw [mem_oddParts_iff hw]
    constructor
    · intro hq
      obtain ⟨hf, hodd⟩ := mem_cOS_iff.mp hq
      refine ⟨hf, fun b hb => ?_, ?_, hodd⟩
      · intro h; have := hodd b hb; rw [h] at this; simp at this
      · have := length_mod_two_of_mem_cOS hq; omega
    · rintro ⟨hf, -, -, hodd⟩; exact mem_cOS_iff.mpr ⟨hf, hodd⟩
  rw [(hperm.map G).sum_eq, oddParts, List.map_cons, List.sum_cons]

theorem wt_concat (q : List (List V)) (v : List V) :
    wt B (q ++ [v]) = (-1 : K) ^ ((q.length + 1) / 2) * (q.map (curr B)).prod * curr B v := by
  rw [wt, List.length_append, List.length_singleton, List.map_append, List.prod_append]
  simp [mul_assoc]

theorem oddSum_concat_odd {q : List (List V)} (hq : q.length % 2 = 1) (v : List V) :
    oddSum (q ++ [v]) = oddSum q := by
  rw [oddSum, oddSum, alt_append, if_neg (by omega)]
  simp [alt_nil]

theorem evenSum_nil : evenSum ([] : List (List V)) = 0 := by
  simp [evenSum, total, oddSum, alt_nil]

theorem evenSum_concat_even {q : List (List V)} (hq : q.length % 2 = 0) (v : List V) :
    evenSum (q ++ [v]) = evenSum q := by
  rw [evenSum, evenSum, oddSum_concat hq, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, total, total, List.sum_append]
  rw [total]; abel

/-- **E for odd words**: `Σ_{p ∈ cOS w} wt p * B(oddSum p)² = prop w * curr w + numer w = 0`. -/
theorem E_oddSum_of_odd {w : List V} (hw : w.length % 2 = 1) (hnull : ∀ x ∈ w, B x x = 0)
    (hprop : 3 ≤ w.length → prop B w ≠ 0) :
    ((cOS w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum = 0 := by
  rw [sum_cOS_odd hw]
  have h1 : wt B [w] * B (oddSum [w]) (oddSum [w]) = curr B w * prop B w := by
    simp [wt, oddSum, alt, prop, total]
  have h2 : ((oddSplits w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum = numer B w := by
    rw [numer_eq]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hodd := odd_card_of_mem_oddSplits hp
    rw [wt, vertex, show (p.length - 1) / 2 = p.length / 2 by obtain ⟨k, hk⟩ := hodd; omega]
    ring
  rw [h1, h2]
  by_cases h3 : 3 ≤ w.length
  · rw [curr_of_length_ne_one B (by omega), neg_div, neg_mul, div_mul_cancel₀ _ (hprop h3)]
    ring
  · have hw1 : w.length = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw1
    rw [curr_singleton, numer_eq, oddSplits_of_length_lt_three (by simp), prop, total]
    simp [hnull x (List.mem_singleton_self x)]

/-- **E for even nonempty words**, by the last-block recursion. -/
theorem E_oddSum_of_even {w : List V} (hw : w.length % 2 = 0) (hne : w ≠ [])
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    ((cOS w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum = 0 := by
  rw [sum_cOS_lastBlock hne]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hz
  have hab' : ab.1 ++ ab.2 = w := mem_cuts.mp hab
  by_cases hv : ab.2.length % 2 = 1
  · rw [if_pos hv]
    have hc : ab.1.length % 2 = 1 := by
      have := congrArg List.length hab'
      rw [List.length_append] at this
      omega
    have key : ∀ q ∈ cOS ab.1,
        wt B (q ++ [ab.2]) * B (oddSum (q ++ [ab.2])) (oddSum (q ++ [ab.2]))
          = (-(curr B ab.2)) * (wt B q * B (oddSum q) (oddSum q)) := by
      intro q hq
      have hq' := (length_mod_two_of_mem_cOS hq).trans hc
      rw [oddSum_concat_odd hq', wt_concat, wt,
        show (q.length + 1) / 2 = q.length / 2 + 1 by omega, pow_succ]
      ring
    rw [List.map_congr_left key, List.sum_map_mul_left,
      E_oddSum_of_odd B hc (fun x hx => hnull x (hab' ▸ List.mem_append_left _ hx))
        (fun h3 => hreg ab.1 ⟨[], ab.2, by simpa using hab'⟩ hc h3), mul_zero]
  · rw [if_neg hv]

/-- **E** for every word of null letters with odd-interval regularity. -/
theorem E_oddSum {w : List V} (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    ((cOS w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum = 0 := by
  rcases eq_or_ne w [] with rfl | hne
  · simp [cOS_nil, oddSum, alt_nil]
  · rcases Nat.even_or_odd w.length with hpar | hpar
    · exact E_oddSum_of_even B (Nat.even_iff.mp hpar) hne hnull hreg
    · exact E_oddSum_of_odd B (Nat.odd_iff.mp hpar) hnull
        (fun h3 => hreg w (List.infix_refl w) (Nat.odd_iff.mp hpar) h3)

/-- **E' for even words**, by reversal. -/
theorem E_evenSum_of_even {w : List V} (hw : w.length % 2 = 0)
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    ((cOS w).map fun p => wt B p * B (evenSum p) (evenSum p)).sum = 0 := by
  have h := E_oddSum B (w := w.reverse) (fun x hx => hnull x (List.mem_reverse.mp hx))
    (OddReg.reverse B hreg)
  rw [((perm_cOS_reverse w).map _).sum_eq, List.map_map] at h
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_def, wt_revSplit]
  rw [oddSum_revSplit_even ((length_mod_two_of_mem_cOS hp).trans hw)]

/-- **E' for odd words**, by the last-block recursion and `E'` for even prefixes. -/
theorem E_evenSum_of_odd {w : List V} (hw : w.length % 2 = 1)
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    ((cOS w).map fun p => wt B p * B (evenSum p) (evenSum p)).sum = 0 := by
  have hne : w ≠ [] := by rintro rfl; simp at hw
  rw [sum_cOS_lastBlock hne]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hz
  have hab' : ab.1 ++ ab.2 = w := mem_cuts.mp hab
  by_cases hv : ab.2.length % 2 = 1
  · rw [if_pos hv]
    have hc : ab.1.length % 2 = 0 := by
      have := congrArg List.length hab'
      rw [List.length_append] at this
      omega
    have key : ∀ q ∈ cOS ab.1,
        wt B (q ++ [ab.2]) * B (evenSum (q ++ [ab.2])) (evenSum (q ++ [ab.2]))
          = curr B ab.2 * (wt B q * B (evenSum q) (evenSum q)) := by
      intro q hq
      have hq' := (length_mod_two_of_mem_cOS hq).trans hc
      rw [evenSum_concat_even hq', wt_concat, wt, show (q.length + 1) / 2 = q.length / 2 by omega]
      ring
    rw [List.map_congr_left key, List.sum_map_mul_left,
      E_evenSum_of_even B hc (fun x hx => hnull x (hab' ▸ List.mem_append_left _ hx))
        (OddReg.mono B hreg ⟨[], ab.2, by simpa using hab'⟩), mul_zero]
  · rw [if_neg hv]

/-- **E'** for every word of null letters with odd-interval regularity. -/
theorem E_evenSum {w : List V} (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    ((cOS w).map fun p => wt B p * B (evenSum p) (evenSum p)).sum = 0 := by
  rcases Nat.even_or_odd w.length with hpar | hpar
  · exact E_evenSum_of_even B (Nat.even_iff.mp hpar) hnull hreg
  · exact E_evenSum_of_odd B (Nat.odd_iff.mp hpar) hnull hreg

/-- `2 B(P_w, phiVec w) = phi w * prop w` (from `E` and `E'`, symmetric `B`). -/
theorem two_B_total_phiVec (hsymm : ∀ v w, B v w = B w v) {w : List V}
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    2 * B (total w) (phiVec B w) = phi B w * prop B w := by
  have hE := E_oddSum B hnull hreg
  have hE' := E_evenSum B hnull hreg
  have hexp : ∀ p ∈ cOS w, wt B p * B (evenSum p) (evenSum p)
      = wt B p * prop B w - 2 * (wt B p * B (total w) (oddSum p))
        + wt B p * B (oddSum p) (oddSum p) := by
    intro p hp
    rw [evenSum, flatten_of_mem_cOS hp, prop]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm (oddSum p) (total w)]
    ring
  rw [List.map_congr_left hexp, sum_map_add, sum_map_sub, hE, add_zero, List.sum_map_mul_right,
    List.sum_map_mul_left, ← phi, sub_eq_zero] at hE'
  rw [phiVec, B_sum_right]
  simp only [map_smul, smul_eq_mul]
  exact hE'.symm

/-- **Equation of motion for `lvec`**: `B (total w) (lvec B w) = 0`. -/
theorem B_total_lvec (hsymm : ∀ v w, B v w = B w v) {w : List V}
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : OddReg B w) :
    B (total w) (lvec B w) = 0 := by
  rw [lvec_eq]
  simp only [map_sub, map_smul, smul_eq_mul]
  have h := two_B_total_phiVec B hsymm hnull hreg
  rw [← prop]
  linear_combination 2 * h

end EOM

end YMEYM.CayleyShuffleReverse
