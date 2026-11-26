import Mathlib.Tactic
import YMEYM.CayleySingleSoft
import YMEYM.SourceCyclicTrees
import YMEYM.ChiralVertexSoft
import YMEYM.ChiralDegree

/-!
# The pion Adler zero of the local scalar-source tree sum at the exact endpoint

`ChiralAction.treeSum B P w` is the actual local single-source tree sum (`eq:alln-action`) built
from the action-derived vertex `V_{φ,r}` (`Vlist`) and the actual Cayley currents. We prove that it
vanishes when one hard pion is exactly soft (its letter is `0`), for a hard word of arbitrary length,
all other pions null and the proper odd channels regular (`CayleySingleSoft.Reg`).

* Section A: a *transversal* of the `r`-fold cyclic representation adapted to a position `q`: the
  presentations `(j, p)` whose first block contains the original position `q` (`Anch`). Exactly one
  of the `r` readings of every diagram is anchored, so `treeSum = ∑_{anchored} weight`
  (`treeSum_eq_sum_anchSet`); this uses the proved fibre structure of `SourceCyclicTrees`, not an
  assumed symmetry.
* Section B: with the soft pion at position `s` and the anchor `q = s - 1 (mod n)`, an anchored
  presentation has the soft pion either alone as the second block `A :: [0] :: C :: Y` (class α₁),
  first in a longer second block `A :: (0 :: C) :: Y` (α₂), or strictly inside the first block
  `(A ++ 0 :: C) :: Y` (β). By the exact current soft theorem, α₂ and the even-`|A|` part of β
  vanish; α₁ with `r ≥ 6` and the odd-`|A|` part of β cancel pairwise through the merge identity
  `Vlist_merge` (`mergeP`/`splitP`, same start `j`, positions preserved); α₁ with `r = 4` vanishes
  by `Vlist_merge` + `Vlist_two`.
* Main theorem `treeSum_soft_zero`.
-/

namespace YMEYM.ChiralPionSoft

open YMEYM.CayleyTrees YMEYM.ChiralAction YMEYM.SourceCyclicTrees YMEYM.ChiralVertexSoft
  YMEYM.CayleySingleSoft

/-! ### A. The anchored transversal -/

section Anchor

variable {α : Type*} [DecidableEq α]

/-- The index of the original position `q` inside `w.rotate j` (for `j < n = |w|`). -/
def posIn (n q j : ℕ) : ℕ := (q + n - j) % n

/-- Anchored at `q`: the block containing the original position `q` is the first block. -/
def Anch (n q : ℕ) (x : Pres α) : Prop := posIn n q x.1 < off x.2 1

instance instDecidableAnch (n q : ℕ) (x : Pres α) : Decidable (Anch n q x) := by
  unfold Anch; infer_instance

/-- The anchored presentations of `w`. -/
def anchSet (q : ℕ) (w : List α) : Finset (Pres α) := (presSet w).filter (Anch w.length q)

theorem mem_anchSet_iff {q : ℕ} {w : List α} {x : Pres α} :
    x ∈ anchSet q w ↔ x ∈ presSet w ∧ Anch w.length q x := by
  simp [anchSet]

omit [DecidableEq α] in
/-- The first block of the `k`-th reading has length `off p (k+1) - off p k`. -/
theorem off_rotate_one (p : List (List α)) {k : ℕ} (hk : k < p.length) :
    off (p.rotate k) 1 = off p (k + 1) - off p k := by
  rw [List.rotate_eq_drop_append_take hk.le, off_append_left _ _ (by simp; omega), off_add]
  omega

/-- The arithmetic of the anchor condition: for `o < v < 2n`, `o < o' ≤ n`,
`(v - o) % n < o' - o ↔ o ≤ v % n < o'`. -/
theorem anch_arith {n v o o' : ℕ} (hv : v < 2 * n) (ho : o < v) (hoo' : o < o') (ho' : o' ≤ n) :
    (v - o) % n < o' - o ↔ (o ≤ v % n ∧ v % n < o') := by
  have hn : 0 < n := by omega
  rcases lt_or_ge v n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [mod_eq_sub_of_between h1 hv]
    rcases lt_or_ge (v - o) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · rw [mod_eq_sub_of_between h2 (by omega)]
      omega

omit [DecidableEq α] in
/-- The offsets of a nonempty-block list partition `[0, |flatten|)`: every `u` lies in exactly one
block. -/
theorem existsUnique_block (p : List (List α)) (hne : ∀ b ∈ p, b ≠ []) {u : ℕ}
    (hu : u < p.flatten.length) :
    ∃! k, k < p.length ∧ off p k ≤ u ∧ u < off p (k + 1) := by
  classical
  have hp : p ≠ [] := by
    rintro rfl; simp at hu
  have hlen : 0 < p.length := List.length_pos_of_ne_nil hp
  have hex : ∃ k, u < off p (k + 1) := ⟨p.length - 1, by
    rw [show p.length - 1 + 1 = p.length by omega, off_length]; exact hu⟩
  refine ⟨Nat.find hex, ⟨?_, ?_, Nat.find_spec hex⟩, ?_⟩
  · have := Nat.find_min' hex (m := p.length - 1)
      (by rw [show p.length - 1 + 1 = p.length by omega, off_length]; exact hu)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, off_zero]; exact Nat.zero_le _
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  · intro k ⟨hk, hk1, hk2⟩
    rcases lt_trichotomy k (Nat.find hex) with h | h | h
    · have := Nat.find_min hex h
      exact absurd hk2 this
    · exact h
    · have h1 := off_mono p (show Nat.find hex + 1 ≤ k by omega)
      have h2 := Nat.find_spec hex
      omega

/-- **Exactly one anchored reading.** For a canonical presentation `c` and a position `q < n`,
exactly one of the `r` readings `rotPres c k` is anchored at `q`. -/
theorem anch_filter_eq_singleton {w : List α} {c : Pres α} (hc : c ∈ canonSet w) {q : ℕ}
    (hq : q < w.length) :
    ∃ k₀, (Finset.range c.2.length).filter (fun k => Anch w.length q (rotPres c k)) = {k₀} := by
  obtain ⟨hcP, hC⟩ := mem_canonSet_iff.mp hc
  have hj := (mem_presSet_iff.mp hcP).1
  have hn := flatten_length_of_mem hcP
  have hne := blocks_ne_nil_of_mem hcP
  set n := w.length with hnw
  set v := q + n - c.1 with hv
  have hu : v % n < c.2.flatten.length := by rw [hn]; exact Nat.mod_lt _ (by omega)
  obtain ⟨k₀, ⟨hk₀, hk₀1, hk₀2⟩, huniq⟩ := existsUnique_block c.2 hne hu
  refine ⟨k₀, ?_⟩
  -- the anchor condition of the `k`-th reading is `off k ≤ v % n < off (k+1)`
  have key : ∀ k, k < c.2.length →
      (Anch n q (rotPres c k) ↔ (off c.2 k ≤ v % n ∧ v % n < off c.2 (k + 1))) := by
    intro k hk
    have hCk := hC k hk
    have hlt := off_lt c.2 hne (Nat.lt_succ_self k) hk
    have hle : off c.2 (k + 1) ≤ n := by rw [← hn]; exact off_le _ _
    unfold Anch
    rw [rotPres_fst, rotPres_snd, off_rotate_one _ hk, posIn,
      show q + n - (c.1 + off c.2 k) = v - off c.2 k by omega]
    exact anch_arith (by omega) (by omega) hlt hle
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hA⟩
    exact huniq k ⟨hk, (key k hk).mp hA⟩
  · intro h
    rw [h]
    exact ⟨hk₀, (key k₀ hk₀).mpr ⟨hk₀1, hk₀2⟩⟩

end Anchor

section Transversal

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

open scoped Classical in
/-- **The anchored transversal of the tree sum.** For every position `q < |w|`, the literal
`treeSum` equals the sum of the weights over the presentations anchored at `q` (each planar
source-rooted partition contributes exactly once, through its reading starting at the block
containing `q`). -/
theorem treeSum_eq_sum_anchSet [CharZero K] (P : V) (w : List V) {q : ℕ} (hq : q < w.length) :
    treeSum B P w = ∑ x ∈ anchSet q w, weight B P x.2 := by
  rw [treeSum_eq_canonSum, canonSum_eq_sum_canonSet, anchSet, Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := canon w.length) (t := canonSet w)
      (fun x hx => canon_mem hx)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [sum_fiber hc]
  have hr : ∀ k, (if Anch w.length q (rotPres c k) then weight B P (rotPres c k).2 else 0) =
      if Anch w.length q (rotPres c k) then weight B P c.2 else 0 := by
    intro k; rw [rotPres_snd, weight_rotate]
  simp only [hr]
  obtain ⟨k₀, hk₀⟩ := anch_filter_eq_singleton hc hq
  rw [← Finset.sum_filter, hk₀, Finset.sum_singleton]

end Transversal

/-! ### B. The soft pion: classes of anchored presentations -/

section SoftArith

theorem mod_cases (a n : ℕ) (ha : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · exact mod_eq_sub_of_between (by omega) ha

/-- The index of the soft position `s` is one more than that of the anchor `q = s - 1 (mod n)`,
modulo `n`. -/
theorem posIn_succ {n s j : ℕ} (hs : s < n) (hj : j < n) :
    posIn n s j = (posIn n ((s + n - 1) % n) j + 1) % n := by
  unfold posIn
  have hq := mod_cases (s + n - 1) n (by omega)
  set q := (s + n - 1) % n with hqdef
  have h1 := mod_cases (s + n - j) n (by omega)
  set a := (s + n - j) % n with hadef
  have hqn : q < n := Nat.mod_lt _ (by omega)
  have h2 := mod_cases (q + n - j) n (by omega)
  set b := (q + n - j) % n with hbdef
  have hbn : b < n := Nat.mod_lt _ (by omega)
  have h3 := mod_cases (b + 1) n (by omega)
  set c := (b + 1) % n with hcdef
  split_ifs at hq h1 h2 h3 <;> omega

/-- The anchor for the soft position `s`: the position just before it, cyclically. -/
def softAnchor (n s : ℕ) : ℕ := (s + n - 1) % n

theorem softAnchor_lt {n s : ℕ} (hn : 0 < n) : softAnchor n s < n := Nat.mod_lt _ hn

variable {V : Type*}

/-- Soft strictly inside the first block. -/
def Inside (n q : ℕ) (x : Pres V) : Prop := posIn n q x.1 + 1 < off x.2 1

/-- Soft alone as the second block. -/
def Alone (n q : ℕ) (x : Pres V) : Prop :=
  off x.2 1 = posIn n q x.1 + 1 ∧ off x.2 2 = off x.2 1 + 1

instance instDecidableInside (n q : ℕ) (x : Pres V) : Decidable (Inside n q x) := by
  unfold Inside; infer_instance

instance instDecidableAlone (n q : ℕ) (x : Pres V) : Decidable (Alone n q x) := by
  unfold Alone; infer_instance

end SoftArith

section SoftWord

variable {V : Type*} [AddCommGroup V]

/-- Rotating the soft word: `(L ++ 0 :: R).rotate j = L' ++ 0 :: R'` with `|L'| = posIn n s j`, and
the letters of `L' ++ R'` are letters of `L ++ R`. -/
theorem rotate_soft (L R : List V) {j : ℕ} (hj : j < (L ++ 0 :: R).length) :
    ∃ L' R' : List V, (L ++ 0 :: R).rotate j = L' ++ 0 :: R' ∧
      L'.length = posIn (L ++ 0 :: R).length L.length j ∧ ∀ v ∈ L' ++ R', v ∈ L ++ R := by
  rw [List.rotate_eq_drop_append_take hj.le]
  simp only [List.length_append, List.length_cons] at hj ⊢
  unfold posIn
  rcases le_or_gt j L.length with hjL | hjL
  · refine ⟨L.drop j, R ++ L.take j, ?_, ?_, ?_⟩
    · rw [List.drop_append_of_le_length hjL, List.take_append_of_le_length hjL]
      simp
    · rw [List.length_drop, show L.length + (L.length + (R.length + 1)) - j =
        (L.length - j) + (L.length + (R.length + 1)) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · intro v hv
      simp only [List.mem_append] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inl (List.drop_subset _ _ h)
      · exact Or.inr h
      · exact Or.inl (List.take_subset _ _ h)
  · obtain ⟨k, rfl⟩ : ∃ k, j = L.length + 1 + k := ⟨j - L.length - 1, by omega⟩
    refine ⟨R.drop k ++ L, R.take k, ?_, ?_, ?_⟩
    · rw [List.drop_append, List.take_append,
        List.drop_of_length_le (by omega), List.take_of_length_le (by omega),
        show L.length + 1 + k - L.length = k + 1 by omega, List.drop_succ_cons, List.take_succ_cons]
      simp
    · rw [List.length_append, List.length_drop, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro v hv
      simp only [List.mem_append] at hv ⊢
      rcases hv with (h | h) | h
      · exact Or.inr (List.drop_subset _ _ h)
      · exact Or.inl h
      · exact Or.inr (List.take_subset _ _ h)

/-- **Structure of an anchored presentation of the soft word.** The first block `B₁` starts
`u + 1 = posIn n s j` letters before the soft letter or ends exactly there. -/
theorem anch_data [DecidableEq V] (L R : List V) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)) :
    ∃ L' R' B₁ T, x.2 = B₁ :: T ∧ B₁ ++ T.flatten = L' ++ 0 :: R' ∧
      L'.length = posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 ∧
      L'.length ≤ B₁.length ∧ (∀ v ∈ L' ++ R', v ∈ L ++ R) ∧ 3 ≤ T.length ∧
      x.2 ∈ srcSplits (L' ++ 0 :: R') ∧ (L ++ 0 :: R).rotate x.1 = L' ++ 0 :: R' ∧
      posIn (L ++ 0 :: R).length L.length x.1 =
        posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 := by
  obtain ⟨hxP, hA⟩ := mem_anchSet_iff.mp hx
  obtain ⟨hj, hpS⟩ := mem_presSet_iff.mp hxP
  have hne := blocks_ne_nil_of_mem hxP
  have h4 := four_le_of_mem hxP
  have hn := flatten_length_of_mem hxP
  obtain ⟨L', R', hrot, hL', hmem⟩ := rotate_soft L R hj
  set n := (L ++ 0 :: R).length with hnw
  have hn1 : 0 < n := by simp [hnw]
  have hs : L.length < n := by simp [hnw]
  have hflat : x.2.flatten = L' ++ 0 :: R' := by
    rw [(mem_srcSplits_iff.mp hpS).1, hrot]
  obtain ⟨j, p⟩ := x
  simp only at hA hpS hne h4 hn hj hL' hflat hrot ⊢
  obtain ⟨B₁, T, rfl⟩ : ∃ B₁ T, p = B₁ :: T := by
    cases p with
    | nil => simp at h4
    | cons B₁ T => exact ⟨B₁, T, rfl⟩
  have hoff1 : off (B₁ :: T) 1 = B₁.length := by simp [off]
  unfold Anch at hA
  simp only at hA
  rw [hoff1] at hA
  -- the soft index is `u + 1`
  have hlt : B₁.length < n := by
    rw [← hn, List.flatten_cons, List.length_append]
    have : T.flatten ≠ [] := by
      cases T with
      | nil => simp at h4
      | cons B₂ T' =>
        simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro h; exact absurd h (hne B₂ (by simp))
    have := List.length_pos_of_ne_nil this
    omega
  have hA' : posIn n ((L.length + n - 1) % n) j < B₁.length := hA
  have hsucc : posIn n L.length j = posIn n (softAnchor n L.length) j + 1 := by
    rw [posIn_succ hs hj, Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨L', R', B₁, T, rfl, by simpa using hflat, by rw [hL', hsucc], by omega, hmem, ?_,
    by rwa [hrot] at hpS, hrot, hsucc⟩
  simp only [List.length_cons] at h4
  omega

end SoftWord

section SoftClasses

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- **Cyclic channel regularity**: every odd cyclic interval of the hard word of length between
`3` and `n - 3` (the lengths carried by source blocks and their sub-intervals) has a nonzero
propagator. Intervals of length `n - 1` are *not* required. -/
def CycReg (w : List V) : Prop :=
  ∀ j < w.length, ∀ u : List V, u <:+: w.rotate j → u.length % 2 = 1 → 3 ≤ u.length →
    u.length + 3 ≤ w.length → prop B u ≠ 0

theorem CycReg.of_reg {w : List V} (h : ∀ j < w.length, Reg B (w.rotate j)) : CycReg B w :=
  fun j hj u hu ho h3 hl => h j hj u hu ho h3 (by rw [List.length_rotate]; omega)

/-- Regularity of a source block of a rotated word from cyclic channel regularity. -/
theorem block_prop_ne_zero {w : List V} (hreg : CycReg B w) {j : ℕ} (hj : j < w.length)
    {p : List (List V)} (hp : p ∈ srcSplits (w.rotate j)) {b : List V} (hb : b ∈ p)
    (h3 : 3 ≤ b.length) : prop B b ≠ 0 ∧ Reg B b := by
  obtain ⟨hfl, hne, h4, hev, hodd⟩ := mem_srcSplits_iff.mp hp
  have hinf : b <:+: w.rotate j := by rw [← hfl]; exact List.infix_of_mem_flatten hb
  have hbl : b.length + 3 ≤ w.length := by
    have := ChiralDegree.source_block_length hp hb
    rwa [List.length_rotate] at this
  refine ⟨hreg j hj b hinf (hodd b hb) h3 hbl, ?_⟩
  intro u hu ho hu3 hul
  exact hreg j hj u (hu.trans hinf) ho hu3 (by omega)

end SoftClasses

/-! ### C. The three classes, their weights, and the pairing -/

section SoftMain

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

theorem tBlock_soft_singleton (P : V) : tBlock B P [0] = 0 := by
  simp [tBlock, total]

theorem tBlock_merge (P : V) (A C : List V) :
    tBlock B P (A ++ 0 :: C) = tBlock B P A + tBlock B P C := by
  simp only [tBlock, total, List.sum_append, List.sum_cons, zero_add, map_add, LinearMap.add_apply]
  ring

omit [Field K] [AddCommGroup V] [Module K V] in
theorem off_one_cons (A : List V) (T : List (List V)) : off (A :: T) 1 = A.length := by
  simp [off]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem off_two_cons (A D : List V) (T : List (List V)) :
    off (A :: D :: T) 2 = A.length + D.length := by
  simp [off]

variable [DecidableEq V]

/-- **Class β (soft inside the first block).** `x.2 = (A ++ 0 :: C) :: T` with `|A| = u + 1`, and the
exact current soft theorem gives `J(A ++ 0 :: C) = J(A) J(C)` for odd `|A|`, `0` for even `|A|`. -/
theorem inside_data (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x) :
    ∃ A C T, x.2 = (A ++ 0 :: C) :: T ∧
      A.length = posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 ∧
      A.length % 2 = C.length % 2 ∧
      curr B (A ++ 0 :: C) = (if A.length % 2 = 1 then curr B A * curr B C else 0) ∧
      3 ≤ T.length ∧ T.length % 2 = 1 ∧ (∀ b ∈ T, b ≠ [] ∧ b.length % 2 = 1) ∧
      (∀ v ∈ A ++ C, v ∈ L ++ R) ∧ (∀ v ∈ T.flatten, v ∈ L ++ R) ∧
      (L ++ 0 :: R).rotate x.1 = (A ++ 0 :: C) ++ T.flatten ∧
      posIn (L ++ 0 :: R).length L.length x.1 =
        posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 := by
  obtain ⟨L', R', B₁, T, hx2, hBT, hL', hle, hmem, hT3, hpS, hrot, hsucc⟩ := anch_data L R hx
  have hj := (mem_presSet_iff.mp (mem_anchSet_iff.mp hx).1).1
  have hpS' : x.2 ∈ srcSplits ((L ++ 0 :: R).rotate x.1) := by rw [hrot]; exact hpS
  obtain ⟨hfl, hne, h4, hev, hodd⟩ := mem_srcSplits_iff.mp hpS
  unfold Inside at hI
  rw [hx2] at hI hne h4 hev hodd hfl
  rw [off_one_cons] at hI
  -- `B₁ = L' ++ 0 :: C`
  obtain ⟨d, hd⟩ : ∃ d, B₁.length = L'.length + (d + 1) := ⟨B₁.length - L'.length - 1, by omega⟩
  have hB₁ : B₁ = L' ++ 0 :: R'.take d := by
    have h1 : (B₁ ++ T.flatten).take B₁.length = B₁ := List.take_left
    rw [hBT, List.take_append, List.take_of_length_le (by omega), hd,
      Nat.add_sub_cancel_left, List.take_succ_cons] at h1
    exact h1.symm
  have hTf : T.flatten = R'.drop d := by
    apply List.append_cancel_left (as := B₁)
    rw [hBT]
    conv_rhs => rw [hB₁, List.append_assoc, List.cons_append, List.take_append_drop]
  have hB₁odd := hodd B₁ (by simp)
  have hnull' : ∀ v ∈ L' ++ R'.take d, B v v = 0 := by
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact hnull v (hmem v (by simp [h]))
    · exact hnull v (hmem v (by simp [List.take_subset _ _ h]))
  have h3 : 3 ≤ B₁.length := by
    rw [hB₁, List.length_append, List.length_cons, List.length_take] at hB₁odd ⊢
    rw [hB₁, List.length_append, List.length_cons, List.length_take] at hd
    omega
  obtain ⟨hprop, hreg'⟩ := block_prop_ne_zero B hreg hj hpS' (b := B₁) (by rw [hx2]; simp) h3
  rw [hB₁] at hprop hreg' hB₁odd
  have hcurr := curr_soft L' (R'.take d) hnull' hreg' hB₁odd (hB₁ ▸ h3) hprop
  refine ⟨L', R'.take d, T, by rw [hx2, hB₁], hL', ?_, hcurr, hT3, ?_, ?_, ?_, ?_, ?_, hsucc⟩
  · simp only [List.length_append, List.length_cons] at hB₁odd; omega
  · simp only [List.length_cons] at hev; omega
  · intro b hb; exact ⟨hne b (by simp [hb]), hodd b (by simp [hb])⟩
  · intro v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact hmem v (by simp [h])
    · exact hmem v (by simp [List.take_subset _ _ h])
  · intro v hv
    rw [hTf] at hv
    exact hmem v (by simp [List.drop_subset _ _ hv])
  · rw [hrot, ← hBT, hB₁]

/-- **Classes α (soft first in the second block).** `x.2 = A :: (0 :: C) :: T'` with `|A| = u + 1`;
`C = []` iff `Alone`; for `C ≠ []` the current of the second block vanishes. -/
theorem outside_data (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x) :
    ∃ A C T', x.2 = A :: (0 :: C) :: T' ∧
      A.length = posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 ∧
      A.length % 2 = 1 ∧ C.length % 2 = 0 ∧
      (C = [] ↔ Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x) ∧
      2 ≤ T'.length ∧ T'.length % 2 = 0 ∧ (∀ b ∈ T', b ≠ [] ∧ b.length % 2 = 1) ∧
      (∀ v ∈ A ++ C, v ∈ L ++ R) ∧ (∀ v ∈ T'.flatten, v ∈ L ++ R) ∧
      (L ++ 0 :: R).rotate x.1 = A ++ 0 :: (C ++ T'.flatten) ∧
      (C ≠ [] → curr B (0 :: C) = 0) ∧
      posIn (L ++ 0 :: R).length L.length x.1 =
        posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 + 1 := by
  obtain ⟨L', R', B₁, T, hx2, hBT, hL', hle, hmem, hT3, hpS, hrot, hsucc⟩ := anch_data L R hx
  have hj := (mem_presSet_iff.mp (mem_anchSet_iff.mp hx).1).1
  have hpS' : x.2 ∈ srcSplits ((L ++ 0 :: R).rotate x.1) := by rw [hrot]; exact hpS
  obtain ⟨hfl, hne, h4, hev, hodd⟩ := mem_srcSplits_iff.mp hpS
  unfold Inside at hI
  rw [hx2] at hI hne h4 hev hodd hfl
  rw [off_one_cons] at hI
  have hlen : B₁.length = L'.length := by omega
  obtain ⟨rfl, hTf⟩ := List.append_inj hBT hlen
  obtain ⟨B₂, T', rfl⟩ : ∃ B₂ T', T = B₂ :: T' := by
    cases T with
    | nil => simp at hT3
    | cons B₂ T' => exact ⟨B₂, T', rfl⟩
  rw [List.flatten_cons] at hTf
  obtain ⟨b, C, rfl⟩ : ∃ b C, B₂ = b :: C := by
    cases B₂ with
    | nil => exact absurd rfl (hne [] (by simp))
    | cons b C => exact ⟨b, C, rfl⟩
  rw [List.cons_append, List.cons.injEq] at hTf
  obtain ⟨rfl, hCT⟩ := hTf
  have hB₂odd := hodd (0 :: C) (by simp)
  have hAodd := hodd B₁ (by simp)
  refine ⟨B₁, C, T', hx2, hL', hAodd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsucc⟩
  · simp only [List.length_cons] at hB₂odd; omega
  · unfold Alone
    rw [hx2, off_one_cons, off_two_cons, hL']
    constructor
    · intro hC
      subst hC
      exact ⟨rfl, by simp⟩
    · rintro ⟨-, h⟩
      have : C.length = 0 := by simp only [List.length_cons] at h; omega
      exact List.length_eq_zero_iff.mp this
  · simp only [List.length_cons] at hT3; omega
  · simp only [List.length_cons] at hev; omega
  · intro b hb; exact ⟨hne b (by simp [hb]), hodd b (by simp [hb])⟩
  · intro v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact hmem v (by simp [h])
    · exact hmem v (by rw [← hCT]; simp [h])
  · intro v hv
    exact hmem v (by rw [← hCT]; simp [hv])
  · rw [hrot, ← hCT]
  · intro hC
    have hClen := List.length_pos_of_ne_nil hC
    have h3 : 3 ≤ (0 :: C).length := by simp only [List.length_cons] at hB₂odd ⊢; omega
    obtain ⟨hprop, hreg'⟩ := block_prop_ne_zero B hreg hj hpS' (b := 0 :: C) (by rw [hx2]; simp) h3
    have hnull' : ∀ v ∈ ([] : List V) ++ C, B v v = 0 := by
      intro v hv
      rw [List.nil_append] at hv
      exact hnull v (hmem v (by rw [← hCT]; simp [hv]))
    have := curr_soft [] C hnull' (by simpa using hreg') (by simpa using hB₂odd) (by simpa using h3)
      (by simpa using hprop)
    simpa using this

/-- Merging the blocks `A, [0], C` of a presentation into one block (the partner of class α₁). -/
def mergeL : List (List V) → List (List V)
  | A :: _ :: C :: Y => (A ++ 0 :: C) :: Y
  | p => p

def mergeP (x : Pres V) : Pres V := ⟨x.1, mergeL x.2⟩

/-- Splitting the first block at the soft index `i` (the partner of class β₁). -/
def splitL (i : ℕ) : List (List V) → List (List V)
  | B₁ :: Y => B₁.take i :: [0] :: B₁.drop (i + 1) :: Y
  | [] => []

def splitP (n s : ℕ) (x : Pres V) : Pres V := ⟨x.1, splitL (posIn n s x.1) x.2⟩

omit [DecidableEq V] in
theorem mergeL_cons (A D C : List V) (Y : List (List V)) :
    mergeL (A :: D :: C :: Y) = (A ++ 0 :: C) :: Y := rfl

omit [DecidableEq V] in
theorem splitL_cons (i : ℕ) (B₁ : List V) (Y : List (List V)) :
    splitL i (B₁ :: Y) = B₁.take i :: [0] :: B₁.drop (i + 1) :: Y := rfl

omit [DecidableEq V] in
theorem splitL_merge (A C : List V) (Y : List (List V)) :
    splitL A.length ((A ++ 0 :: C) :: Y) = A :: [0] :: C :: Y := by
  rw [splitL_cons, List.take_left]
  congr 3
  rw [show A ++ 0 :: C = (A ++ [0]) ++ C by simp, List.drop_left' (by simp)]

/-- **Class α₁ with `r ≥ 6` pairs with class β₁**: the merged presentation is anchored, inside,
with even `u`, and the weights are opposite (`Vlist_merge`, `curr_soft`). -/
theorem alone_pair (P : V) (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)
    (hAl : Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)
    (h6 : 6 ≤ x.2.length) :
    mergeP x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R) ∧
    Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) (mergeP x) ∧
    posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) (mergeP x).1 % 2 = 0 ∧
    splitP (L ++ 0 :: R).length L.length (mergeP x) = x ∧
    weight B P x.2 = -weight B P (mergeP x).2 := by
  obtain ⟨A, C, T', hx2, hA, hAodd, hCev, hCiff, hT2, hTev, hTb, hmemAC, hmemT, hrot, -, hsucc⟩ :=
    outside_data B L R hnull hreg hx hI
  have hC : C = [] := hCiff.mpr hAl
  subst hC
  have hj := (mem_presSet_iff.mp (mem_anchSet_iff.mp hx).1).1
  obtain ⟨j, p⟩ := x
  simp only at hx2 hA hsucc hrot h6 hj ⊢
  subst hx2
  obtain ⟨D, T, rfl⟩ : ∃ D T, T' = D :: T := by
    cases T' with
    | nil => simp at hT2
    | cons D T => exact ⟨D, T, rfl⟩
  have hDb := hTb D (by simp)
  have hDpos := List.length_pos_of_ne_nil hDb.1
  have hTb' : ∀ b ∈ T, b ≠ [] ∧ b.length % 2 = 1 := fun b hb => hTb b (by simp [hb])
  have hTodd : T.length % 2 = 1 := by simp only [List.length_cons] at hTev; omega
  simp only [List.length_cons] at h6
  have hlenAD : (A ++ 0 :: D).length = A.length + 1 + D.length := by simp; omega
  have hmergeP : mergeP ⟨j, A :: (0 :: []) :: D :: T⟩ = ⟨j, (A ++ 0 :: D) :: T⟩ := rfl
  rw [hmergeP]
  -- the merged presentation
  have hmem' : (⟨j, (A ++ 0 :: D) :: T⟩ : Pres V) ∈
      anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R) := by
    rw [mem_anchSet_iff, mem_presSet_iff, mem_srcSplits_iff]
    refine ⟨⟨hj, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hrot]; simp
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp
      · exact (hTb' b hb).1
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [hlenAD]; omega
      · exact (hTb' b hb).2
    · unfold Anch
      simp only
      rw [off_one_cons, hlenAD]
      omega
  -- the current of the merged block
  have hnullAD : ∀ v ∈ A ++ D, B v v = 0 := by
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact hnull v (hmemAC v (by simp [h]))
    · exact hnull v (hmemT v (by simp [h]))
  have hpS' : ((A ++ 0 :: D) :: T) ∈ srcSplits ((L ++ 0 :: R).rotate j) :=
    (mem_presSet_iff.mp (mem_anchSet_iff.mp hmem').1).2
  have hADodd : (A ++ 0 :: D).length % 2 = 1 := by rw [hlenAD]; omega
  have h3 : 3 ≤ (A ++ 0 :: D).length := by rw [hlenAD]; omega
  obtain ⟨hprop, hreg'⟩ := block_prop_ne_zero B hreg hj hpS' (b := A ++ 0 :: D) (by simp) h3
  have hcurr := curr_soft A D hnullAD hreg' hADodd h3 hprop
  rw [if_pos hAodd] at hcurr
  refine ⟨hmem', ?_, ?_, ?_, ?_⟩
  · unfold Inside
    simp only
    rw [off_one_cons, hlenAD]
    omega
  · simp only; omega
  · simp only [splitP, hsucc, ← hA, splitL_merge]
  · simp only [weight, List.map_cons, List.prod_cons, tBlock_soft_singleton, curr_singleton,
      tBlock_merge, one_mul, hcurr]
    rw [Vlist_merge _ _ _ (by rw [List.length_map]; exact hTodd)]
    ring

/-- **Class β₁ splits back to class α₁ with `r ≥ 6`.** -/
theorem inside_pair (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {y : Pres V}
    (hy : y ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) y)
    (hev : posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) y.1 % 2 = 0) :
    splitP (L ++ 0 :: R).length L.length y ∈
        anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R) ∧
    ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)
        (splitP (L ++ 0 :: R).length L.length y) ∧
    Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)
        (splitP (L ++ 0 :: R).length L.length y) ∧
    6 ≤ (splitP (L ++ 0 :: R).length L.length y).2.length ∧
    mergeP (splitP (L ++ 0 :: R).length L.length y) = y := by
  obtain ⟨A, C, T, hy2, hA, hAC, -, hT3, hTodd, hTb, hmemAC, -, hrot, hsucc⟩ :=
    inside_data B L R hnull hreg hy hI
  have hAodd : A.length % 2 = 1 := by omega
  have hCodd : C.length % 2 = 1 := by omega
  have hCne : C ≠ [] := by
    intro h; rw [h] at hCodd; simp at hCodd
  have hAne : A ≠ [] := by
    intro h; rw [h] at hAodd; simp at hAodd
  have hj := (mem_presSet_iff.mp (mem_anchSet_iff.mp hy).1).1
  obtain ⟨j, p⟩ := y
  simp only at hy2 hA hsucc hrot hev hj ⊢
  subst hy2
  have hsplit : splitP (L ++ 0 :: R).length L.length ⟨j, (A ++ 0 :: C) :: T⟩ =
      ⟨j, A :: [0] :: C :: T⟩ := by
    simp only [splitP, hsucc, ← hA, splitL_merge]
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [mem_anchSet_iff, mem_presSet_iff, mem_srcSplits_iff]
    refine ⟨⟨hj, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hrot]; simp
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb
      · exact hAne
      · simp
      · exact hCne
      · exact (hTb b hb).1
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb
      · exact hAodd
      · simp
      · exact hCodd
      · exact (hTb b hb).2
    · unfold Anch
      simp only
      rw [off_one_cons]
      omega
  · unfold Inside
    simp only
    rw [off_one_cons]
    omega
  · unfold Alone
    simp only
    rw [off_one_cons, off_two_cons]
    simp only [List.length_singleton, and_true]
    omega
  · simp only [List.length_cons]; omega

end SoftMain

/-! ### D. The vanishing classes and the main theorem -/

section SoftTheorem

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)
variable [DecidableEq V]

/-- Class α₂ (soft first in a longer second block): the current of that block vanishes. -/
theorem weight_notAlone_zero (P : V) (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)
    (hAl : ¬ Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x) :
    weight B P x.2 = 0 := by
  obtain ⟨A, C, T', hx2, -, -, -, hCiff, -, -, -, -, -, -, hcurr, -⟩ :=
    outside_data B L R hnull hreg hx hI
  have hC : C ≠ [] := fun h => hAl (hCiff.mp h)
  rw [hx2]
  simp only [weight, List.map_cons, List.prod_cons, hcurr hC, zero_mul, mul_zero]

/-- Class α₁ with `r = 4`: the four-valent vertex with a zero slot vanishes (`Vlist_merge` +
`Vlist_two`). -/
theorem weight_alone_four_zero (P : V) (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {x : Pres V}
    (hx : x ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)
    (hAl : Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)
    (h6 : ¬ 6 ≤ x.2.length) : weight B P x.2 = 0 := by
  obtain ⟨A, C, T', hx2, -, -, -, hCiff, hT2, hTev, -, -, -, -, -, -⟩ :=
    outside_data B L R hnull hreg hx hI
  have hC : C = [] := hCiff.mpr hAl
  subst hC
  rw [hx2] at h6 ⊢
  simp only [List.length_cons] at h6 hT2 hTev
  rcases T' with _ | ⟨D, _ | ⟨E, _ | ⟨F, rest⟩⟩⟩
  · simp at hT2
  · simp at hT2
  · simp only [weight, List.map_cons, List.map_nil, tBlock_soft_singleton]
    rw [Vlist_merge _ _ _ (by simp), Vlist_two, neg_zero, zero_mul]
  · exfalso
    simp only [List.length_cons] at h6 hTev
    omega

/-- Class β₂ (soft inside the first block at an odd offset `u`, i.e. even `|A|`): the current of the
first block vanishes. -/
theorem weight_inside_odd_zero (P : V) (L R : List V) (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) {y : Pres V}
    (hy : y ∈ anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
    (hI : Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) y)
    (hev : ¬ posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) y.1 % 2 = 0) :
    weight B P y.2 = 0 := by
  obtain ⟨A, C, T, hy2, hA, -, hcurr, -⟩ := inside_data B L R hnull hreg hy hI
  have hAev : ¬ A.length % 2 = 1 := by omega
  rw [if_neg hAev] at hcurr
  rw [hy2]
  simp only [weight, List.map_cons, List.prod_cons, hcurr, zero_mul, mul_zero]

end SoftTheorem

section Main

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

open scoped Classical in
/-- **Pion Adler zero of the local scalar-source tree sum at the exact endpoint.** For a hard word
`L ++ 0 :: R` of arbitrary length with one exactly soft pion (letter `0`, at any position), all
other pions null and every proper odd cyclic interval of length `≥ 3` with nonzero propagator, the
actual `eq:alln-action` tree sum vanishes:
`treeSum B P (L ++ 0 :: R) = 0`. No assumption is made on the source momentum `P`, on the word
length parity, or on the values of the hard momenta beyond nullness and channel regularity. -/
theorem treeSum_soft_zero [CharZero K] (P : V) (L R : List V)
    (hnull : ∀ v ∈ L ++ R, B v v = 0)
    (hreg : CycReg B (L ++ 0 :: R)) :
    treeSum B P (L ++ 0 :: R) = 0 := by
  have hn1 : 0 < (L ++ 0 :: R).length := by simp
  rw [treeSum_eq_sum_anchSet B P (L ++ 0 :: R) (softAnchor_lt (s := L.length) hn1)]
  rw [← Finset.sum_filter_add_sum_filter_not
      (anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R))
      (Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)),
    ← Finset.sum_filter_add_sum_filter_not
      ((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
        (Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)))
      (fun x => posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 % 2 = 0),
    ← Finset.sum_filter_add_sum_filter_not
      ((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
        (fun x => ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x))
      (Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)),
    ← Finset.sum_filter_add_sum_filter_not
      (((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
        (fun x => ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)).filter
        (Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length)))
      (fun x => 6 ≤ x.2.length)]
  have hβ2 : ∑ x ∈ ((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
      (Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length))).filter
      (fun x => ¬ posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 % 2 = 0),
      weight B P x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact weight_inside_odd_zero B P L R hnull hreg hx.1.1 hx.1.2 hx.2
  have hα2 : ∑ x ∈ ((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
      (fun x => ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)).filter
      (fun x => ¬ Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x),
      weight B P x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact weight_notAlone_zero B P L R hnull hreg hx.1.1 hx.1.2 hx.2
  have hα4 : ∑ x ∈ (((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
      (fun x => ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)).filter
      (Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length))).filter
      (fun x => ¬ 6 ≤ x.2.length), weight B P x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact weight_alone_four_zero B P L R hnull hreg hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
  have hpair : ∑ x ∈ (((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
      (fun x => ¬ Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x)).filter
      (Alone (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length))).filter
      (fun x => 6 ≤ x.2.length), weight B P x.2 =
      ∑ y ∈ ((anchSet (softAnchor (L ++ 0 :: R).length L.length) (L ++ 0 :: R)).filter
      (Inside (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length))).filter
      (fun x => posIn (L ++ 0 :: R).length (softAnchor (L ++ 0 :: R).length L.length) x.1 % 2 = 0),
      -weight B P y.2 := by
    refine Finset.sum_nbij' mergeP (splitP (L ++ 0 :: R).length L.length) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      obtain ⟨h1, h2, h3, -, -⟩ := alone_pair B P L R hnull hreg hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
      exact ⟨⟨h1, h2⟩, h3⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      obtain ⟨h1, h2, h3, h4, -⟩ := inside_pair B L R hnull hreg hy.1.1 hy.1.2 hy.2
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx
      exact (alone_pair B P L R hnull hreg hx.1.1.1 hx.1.1.2 hx.1.2 hx.2).2.2.2.1
    · intro y hy
      simp only [Finset.mem_filter] at hy
      exact (inside_pair B L R hnull hreg hy.1.1 hy.1.2 hy.2).2.2.2.2
    · intro x hx
      simp only [Finset.mem_filter] at hx
      exact (alone_pair B P L R hnull hreg hx.1.1.1 hx.1.1.2 hx.1.2 hx.2).2.2.2.2
  rw [hβ2, hα2, hα4, hpair, Finset.sum_neg_distrib]
  ring

/-- Positional form: the soft letter at index `i` of the hard word `w`. -/
theorem treeSum_soft_zero_at [CharZero K] (P : V) (w : List V) (i : ℕ) (hi : i < w.length)
    (h0 : w[i] = 0) (hnull : ∀ v ∈ w.take i ++ w.drop (i + 1), B v v = 0)
    (hreg : CycReg B w) : treeSum B P w = 0 := by
  have hw : w = w.take i ++ 0 :: w.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i w, List.drop_eq_getElem_cons hi, h0]
  rw [hw] at hreg ⊢
  exact treeSum_soft_zero B P _ _ hnull hreg

end Main

end YMEYM.ChiralPionSoft
