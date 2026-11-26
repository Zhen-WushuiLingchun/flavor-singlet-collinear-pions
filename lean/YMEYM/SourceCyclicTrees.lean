import Mathlib.Tactic
import YMEYM.CayleyTrees
import YMEYM.ChiralAction

/-!
# The cyclic `1/r` overcount of the single-source tree sum

`ChiralAction.treeSum B P w` implements `eq:alln-action` literally: a sum over the `n` cyclic
starts `j` of the hard word `w`, over the ordered cuts `p ∈ srcSplits (w.rotate j)` of the rotated
word into `r` (even, `≥ 4`) odd-length blocks, of `(1/r) · V_{φ,r}(t_{B₁},…,t_{B_r}) ∏ J(B_i)`.
This module proves the overcount statement: every *planar source-rooted partition* (a set of `r`
cyclic block boundaries on the positions of `w`, the source being the unique `φ` insertion) is
presented by exactly `r` pairs `(j, p)`, all of the same weight, so that

`treeSum B P w = ∑_{canonical (j, p)} V_{φ,r}(…) ∏ J(B_i)`,

where a presentation is *canonical* when its start `j` is the least boundary position
(`Canon`). Positions, not momentum values, label everything, so repeated momenta are harmless.

* Section A: cyclic invariance of the vertex `V_{φ,r}` (`Vphi_shift`, `Vlist_rotate`) derived from
  the odd-gap sum (translation invariance of `cyc4` plus the proved fourfold multiplicity), and
  rotation invariance of the full weight (`weight_rotate`).
* Section B: block offsets `off`, the wrap split `splitWrap`, and its exact specification.
* Section C: presentations, the canonical map `canon`, the `r` presentations `rotPres` of a
  canonical one, and the fibre bijection.
* Section D: the overcount theorem `treeSum_eq_canonSum` and the semantic characterisation of
  `Canon` as "least boundary position".
-/

namespace YMEYM.SourceCyclicTrees

open YMEYM.CayleyTrees YMEYM.ChiralAction
open scoped Fin.NatCast Fin.CommRing

/-! ### A. Cyclic invariance of `V_{φ,r}` and of the weight -/

section Shift

variable {n : ℕ} [NeZero n]

theorem gap_add_right (a b s : Fin n) : gap n (a + s) (b + s) = gap n a b := by
  rw [gap, gap, add_sub_add_right_eq_sub]

/-- Translation of a 4-tuple of positions. -/
def tshift (s : Fin n) (p : Tup n) : Tup n := (p.1 + s, p.2.1 + s, p.2.2.1 + s, p.2.2.2 + s)

theorem tshift_mem_cyc4 {p : Tup n} (hp : p ∈ cyc4 n) (s : Fin n) : tshift s p ∈ cyc4 n := by
  obtain ⟨a, b, c, d⟩ := p
  rw [mem_cyc4_iff] at hp
  show (a + s, b + s, c + s, d + s) ∈ cyc4 n
  rw [mem_cyc4_iff]
  simpa only [gap_add_right] using hp

theorem tshift_tshift_neg (s : Fin n) (p : Tup n) : tshift (-s) (tshift s p) = p := by
  obtain ⟨a, b, c, d⟩ := p
  simp [tshift, add_neg_cancel_right]

theorem tshift_neg_tshift (s : Fin n) (p : Tup n) : tshift s (tshift (-s) p) = p := by
  obtain ⟨a, b, c, d⟩ := p
  simp [tshift, neg_add_cancel_right]

/-- The cyclically ordered odd-gap tuples are translation invariant. -/
theorem sum_cyc4_tshift {M : Type*} [AddCommMonoid M] (F : Tup n → M) (s : Fin n) :
    ∑ p ∈ cyc4 n, F (tshift s p) = ∑ p ∈ cyc4 n, F p :=
  Finset.sum_nbij' (tshift s) (tshift (-s)) (fun _ hp => tshift_mem_cyc4 hp s)
    (fun _ hp => tshift_mem_cyc4 hp (-s)) (fun p _ => tshift_tshift_neg s p)
    (fun p _ => tshift_neg_tshift s p) (fun _ _ => rfl)

/-- `4 ∑_{𝒬} ∏ t_{i+s} = 4 ∑_{𝒬} ∏ t_i`, via the fourfold multiplicity and the translation
invariance of `cyc4`. -/
theorem four_mul_oddGapSum_shift {K : Type*} [CommRing K] (t : Fin n → K) (s : Fin n) :
    4 * oddGapSum n (fun i => t (i + s)) = 4 * oddGapSum n t := by
  rw [oddGapSum_eq, oddGapSum_eq, ← sum_cyc4_eq_four_mul n _ (quad_rot _),
    ← sum_cyc4_eq_four_mul n _ (quad_rot _)]
  have : ∀ p : Tup n, quad (fun i => t (i + s)) p = quad t (tshift s p) := by
    intro p; obtain ⟨a, b, c, d⟩ := p; rfl
  simp only [this]
  exact sum_cyc4_tshift (quad t) s

/-- **Cyclic invariance of `V_{φ,n}`** in every characteristic (in characteristic `2` or `3` the
vertex vanishes identically because of the factor `1/12`). -/
theorem Vphi_shift {K : Type*} [Field K] (t : Fin n → K) (s : Fin n) :
    Vphi n (fun i => t (i + s)) = Vphi n t := by
  by_cases h4 : (4 : K) = 0
  · have h12 : (12 : K) = 0 := by
      have : (12 : K) = 3 * 4 := by norm_num
      rw [this, h4, mul_zero]
    simp [Vphi, h12]
  · unfold Vphi
    congr 1
    exact mul_left_cancel₀ h4 (four_mul_oddGapSum_shift t s)

end Shift

section Rotate

variable {K : Type*} [Field K]

/-- `V_{φ,r}` on a rotated list of block variables. -/
theorem Vlist_rotate (ts : List K) (k : ℕ) : Vlist (ts.rotate k) = Vlist ts := by
  rcases ts.eq_nil_or_concat with rfl | ⟨_, _, hts⟩
  · rw [List.rotate_nil]
  · have hne : ts ≠ [] := by rw [hts]; simp
    have : NeZero ts.length := ⟨List.length_pos_of_ne_nil hne |>.ne'⟩
    unfold Vlist
    rw [List.length_rotate]
    have h : (fun i : Fin ts.length => (ts.rotate k).getD i 0) =
        fun i : Fin ts.length => ts.getD ((i + (k : Fin ts.length) : Fin ts.length) : ℕ) 0 := by
      funext i
      have hi : (i : ℕ) < (ts.rotate k).length := by rw [List.length_rotate]; exact i.isLt
      have hj : ((i + (k : Fin ts.length) : Fin ts.length) : ℕ) < ts.length := Fin.isLt _
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_rotate]
      congr 1
      rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
    rw [h]
    exact Vphi_shift (fun i => ts.getD i 0) (k : Fin ts.length)

variable {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- The weight of a presentation: the source vertex on the block variables times the product of
the attached Cayley currents. -/
noncomputable def weight (P : V) (p : List (List V)) : K :=
  Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod

/-- **Rotation invariance of the weight.** Rotating the block list does not change the vertex
(cyclic invariance) nor the product of currents (commutativity); the internal order of each
block is untouched. -/
theorem weight_rotate (P : V) (p : List (List V)) (k : ℕ) :
    weight B P (p.rotate k) = weight B P p := by
  unfold weight
  rw [List.map_rotate, List.map_rotate, Vlist_rotate, (List.rotate_perm _ _).prod_eq]

end Rotate

/-! ### B. Block offsets and the wrap split -/

section Offsets

variable {α : Type*}

/-- The offset (start position inside the flattened word) of block `k`: the total length of the
first `k` blocks. -/
def off (p : List (List α)) (k : ℕ) : ℕ := (p.take k).flatten.length

theorem off_zero (p : List (List α)) : off p 0 = 0 := by simp [off]

theorem off_length (p : List (List α)) : off p p.length = p.flatten.length := by
  simp [off]

theorem off_cons (b : List α) (p : List (List α)) (k : ℕ) :
    off (b :: p) (k + 1) = b.length + off p k := by
  simp [off]

theorem off_add (p : List (List α)) (k i : ℕ) : off p (k + i) = off p k + off (p.drop k) i := by
  simp [off, List.take_add]

theorem off_append_left (X Y : List (List α)) {k : ℕ} (hk : k ≤ X.length) :
    off (X ++ Y) k = off X k := by
  simp [off, List.take_append_of_le_length hk]

theorem off_append_right (X Y : List (List α)) (k : ℕ) :
    off (X ++ Y) (X.length + k) = X.flatten.length + off Y k := by
  rw [off, off, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.flatten_append, List.length_append]

theorem off_mono (p : List (List α)) {k l : ℕ} (h : k ≤ l) : off p k ≤ off p l := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [off_add]; omega

theorem off_le (p : List (List α)) (k : ℕ) : off p k ≤ p.flatten.length := by
  rcases le_or_gt k p.length with h | h
  · rw [← off_length]; exact off_mono p h
  · simp [off, List.take_of_length_le h.le]

/-- With nonempty blocks the offsets are strictly increasing on `[0, |p|]`. -/
theorem off_lt (p : List (List α)) (hne : ∀ b ∈ p, b ≠ []) {k l : ℕ} (hkl : k < l)
    (hl : l ≤ p.length) : off p k < off p l := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  rw [show k + i + 1 = k + (i + 1) by ring, off_add]
  have hd : p.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this; omega
  obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hd
  rw [hb, off_cons]
  have hbne : b ≠ [] := hne b (by rw [← List.take_append_drop k p, hb]; simp)
  have := List.length_pos_of_ne_nil hbne
  omega

theorem off_lt_length (p : List (List α)) (hne : ∀ b ∈ p, b ≠ []) {k : ℕ} (hk : k < p.length) :
    off p k < p.flatten.length := by
  rw [← off_length]; exact off_lt p hne hk le_rfl

/-- Split a block list into the blocks whose offset is `< m` and the rest. -/
def splitWrap : ℕ → List (List α) → List (List α) × List (List α)
  | _, [] => ([], [])
  | m, b :: rest =>
    if m = 0 then ([], b :: rest)
    else (b :: (splitWrap (m - b.length) rest).1, (splitWrap (m - b.length) rest).2)

theorem splitWrap_nil (m : ℕ) : splitWrap m ([] : List (List α)) = ([], []) := by simp [splitWrap]

theorem splitWrap_zero (p : List (List α)) : splitWrap 0 p = ([], p) := by
  cases p <;> simp [splitWrap]

theorem splitWrap_cons_pos (m : ℕ) (hm : m ≠ 0) (b : List α) (rest : List (List α)) :
    splitWrap m (b :: rest) =
      (b :: (splitWrap (m - b.length) rest).1, (splitWrap (m - b.length) rest).2) := by
  simp [splitWrap, hm]

/-- Exact specification of the wrap split. -/
theorem splitWrap_spec (m : ℕ) (p : List (List α)) :
    (splitWrap m p).1 ++ (splitWrap m p).2 = p ∧
    (∀ k < (splitWrap m p).1.length, off p k < m) ∧
    ((splitWrap m p).2 ≠ [] → m ≤ (splitWrap m p).1.flatten.length) := by
  induction p generalizing m with
  | nil => simp [splitWrap_nil]
  | cons b rest ih =>
    by_cases hm : m = 0
    · subst hm
      simp [splitWrap_zero]
    · rw [splitWrap_cons_pos m hm]
      obtain ⟨h1, h2, h3⟩ := ih (m - b.length)
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => rw [off_zero]; omega
        | succ k =>
          rw [off_cons]
          simp only [List.length_cons] at hk
          have := h2 k (by omega)
          omega
      · intro hne
        have := h3 hne
        simp only [List.flatten_cons, List.length_append]
        omega

/-- Converse: the wrap split of `X ++ Y` at a threshold lying strictly above all offsets of `X`
and (if `Y ≠ []`) at most the length of `X` is `(X, Y)`. -/
theorem splitWrap_eq (m : ℕ) (X Y : List (List α)) (hX : ∀ k < X.length, off (X ++ Y) k < m)
    (hY : Y ≠ [] → m ≤ X.flatten.length) : splitWrap m (X ++ Y) = (X, Y) := by
  induction X generalizing m with
  | nil =>
    cases Y with
    | nil => simp [splitWrap_nil]
    | cons b rest =>
      have : m = 0 := by have := hY (by simp); simpa using this
      subst this
      simp [splitWrap_zero]
  | cons b X' ih =>
    have hm : m ≠ 0 := by
      have := hX 0 (by simp)
      rw [off_zero] at this; omega
    rw [List.cons_append, splitWrap_cons_pos m hm, ih (m - b.length)]
    · intro k hk
      have := hX (k + 1) (by simp; omega)
      rw [List.cons_append, off_cons] at this
      omega
    · intro hne
      have := hY hne
      simp only [List.flatten_cons, List.length_append] at this
      omega

end Offsets

/-! ### C. Presentations, the canonical map and the `r` presentations of a diagram -/

section Present

variable {α : Type*} [DecidableEq α]

/-- A presentation of a source diagram: a cyclic start `j` and a cut `p` of `w.rotate j`. -/
abbrev Pres (α : Type*) := Σ _ : ℕ, List (List α)

/-- All presentations `(j, p)`, `j < |w|`, `p ∈ srcSplits (w.rotate j)`, appearing in `treeSum`. -/
def presSet (w : List α) : Finset (Pres α) :=
  (Finset.range w.length).sigma fun j => (srcSplits (w.rotate j)).toFinset

theorem mem_presSet_iff {w : List α} {x : Pres α} :
    x ∈ presSet w ↔ x.1 < w.length ∧ x.2 ∈ srcSplits (w.rotate x.1) := by
  obtain ⟨j, p⟩ := x
  simp [presSet, Finset.mem_sigma]

/-- **Canonical presentation**: no block boundary wraps past the end of the word, i.e. the start
`j` is the least boundary position (see `Canon_iff_least`). -/
def Canon (n j : ℕ) (p : List (List α)) : Prop := ∀ k < p.length, j + off p k < n

instance instDecidableCanon (n j : ℕ) (p : List (List α)) : Decidable (Canon n j p) := by
  unfold Canon; infer_instance

/-- The canonical presentations of the word `w`. -/
def canonSet (w : List α) : Finset (Pres α) :=
  (presSet w).filter fun x => Canon w.length x.1 x.2

theorem mem_canonSet_iff {w : List α} {x : Pres α} :
    x ∈ canonSet w ↔ x ∈ presSet w ∧ Canon w.length x.1 x.2 := by
  simp [canonSet]

/-- **The canonical map**: move the blocks that start after wrapping (`splitWrap`) to the front
and start the word at the least boundary. -/
def canon (n : ℕ) (x : Pres α) : Pres α :=
  ⟨x.1 + (splitWrap (n - x.1) x.2).1.flatten.length - n,
    (splitWrap (n - x.1) x.2).2 ++ (splitWrap (n - x.1) x.2).1⟩

/-- The presentation of the same diagram read from its `k`-th block. -/
def rotPres (x : Pres α) (k : ℕ) : Pres α := ⟨x.1 + off x.2 k, x.2.rotate k⟩

omit [DecidableEq α] in
theorem rotPres_fst (x : Pres α) (k : ℕ) : (rotPres x k).1 = x.1 + off x.2 k := rfl

omit [DecidableEq α] in
theorem rotPres_snd (x : Pres α) (k : ℕ) : (rotPres x k).2 = x.2.rotate k := rfl

omit [DecidableEq α] in
theorem flatten_rotate (p : List (List α)) {k : ℕ} (hk : k ≤ p.length) :
    (p.rotate k).flatten = p.flatten.rotate (off p k) := by
  rw [List.rotate_eq_drop_append_take hk, List.flatten_append, off]
  have h : p.flatten = (p.take k).flatten ++ (p.drop k).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [h, List.rotate_append_length_eq]

theorem flatten_length_of_mem {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    x.2.flatten.length = w.length := by
  rw [mem_presSet_iff, mem_srcSplits_iff] at hx
  rw [hx.2.1, List.length_rotate]

theorem blocks_ne_nil_of_mem {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    ∀ b ∈ x.2, b ≠ [] := by
  rw [mem_presSet_iff, mem_srcSplits_iff] at hx
  exact hx.2.2.1

theorem four_le_of_mem {w : List α} {x : Pres α} (hx : x ∈ presSet w) : 4 ≤ x.2.length := by
  rw [mem_presSet_iff, mem_srcSplits_iff] at hx
  exact hx.2.2.2.1

/-- The `r` rotated readings of a canonical presentation are presentations. -/
theorem rotPres_mem {w : List α} {x : Pres α} (hx : x ∈ canonSet w) {k : ℕ}
    (hk : k < x.2.length) : rotPres x k ∈ presSet w := by
  rw [mem_canonSet_iff] at hx
  obtain ⟨hxP, hC⟩ := hx
  have hP := hxP
  rw [mem_presSet_iff, mem_srcSplits_iff] at hP
  obtain ⟨hj, hfl, hne, h4, hev, hodd⟩ := hP
  rw [mem_presSet_iff, mem_srcSplits_iff, rotPres_fst, rotPres_snd]
  refine ⟨hC k hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatten_rotate _ hk.le, hfl, List.rotate_rotate]
  · intro b hb; exact hne b (List.mem_rotate.mp hb)
  · rwa [List.length_rotate]
  · rwa [List.length_rotate]
  · intro b hb; exact hodd b (List.mem_rotate.mp hb)

/-- The wrap split of a rotated canonical presentation recovers the rotation. -/
theorem splitWrap_rotPres {w : List α} {x : Pres α} (hx : x ∈ canonSet w) {k : ℕ}
    (hk : k < x.2.length) :
    splitWrap (w.length - (x.1 + off x.2 k)) (x.2.rotate k) = (x.2.drop k, x.2.take k) := by
  rw [mem_canonSet_iff] at hx
  obtain ⟨hxP, hC⟩ := hx
  have hn := flatten_length_of_mem hxP
  rw [List.rotate_eq_drop_append_take hk.le]
  have hsum : off x.2 k + (x.2.drop k).flatten.length = w.length := by
    have h1 := off_add x.2 k (x.2.length - k)
    rw [show k + (x.2.length - k) = x.2.length by omega, off_length,
      show x.2.length - k = (x.2.drop k).length by simp, off_length] at h1
    omega
  refine splitWrap_eq _ _ _ ?_ ?_
  · intro i hi
    rw [off_append_left _ _ hi.le]
    have h1 := off_add x.2 k i
    have h2 := hC (k + i) (by simp at hi; omega)
    omega
  · intro _
    omega

theorem canon_rotPres {w : List α} {x : Pres α} (hx : x ∈ canonSet w) {k : ℕ}
    (hk : k < x.2.length) : canon w.length (rotPres x k) = x := by
  have hxP := (mem_canonSet_iff.mp hx).1
  have hn := flatten_length_of_mem hxP
  have hsum : off x.2 k + (x.2.drop k).flatten.length = w.length := by
    have h1 := off_add x.2 k (x.2.length - k)
    rw [show k + (x.2.length - k) = x.2.length by omega, off_length,
      show x.2.length - k = (x.2.drop k).length by simp, off_length] at h1
    omega
  obtain ⟨j, p⟩ := x
  simp only [canon, rotPres_fst, rotPres_snd, splitWrap_rotPres hx hk]
  simp only at hsum ⊢
  rw [List.take_append_drop]
  congr 1
  omega

theorem splitWrap_length_rotPres {w : List α} {x : Pres α} (hx : x ∈ canonSet w) {k : ℕ}
    (hk : k < x.2.length) :
    (splitWrap (w.length - (rotPres x k).1) (rotPres x k).2).2.length = k := by
  rw [rotPres_fst, rotPres_snd, splitWrap_rotPres hx hk, List.length_take]
  omega

/-- Data of the wrap split of a presentation. -/
theorem splitWrap_data {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    (splitWrap (w.length - x.1) x.2).1 ++ (splitWrap (w.length - x.1) x.2).2 = x.2 ∧
    (∀ k < (splitWrap (w.length - x.1) x.2).1.length, x.1 + off x.2 k < w.length) ∧
    w.length ≤ x.1 + (splitWrap (w.length - x.1) x.2).1.flatten.length ∧
    (splitWrap (w.length - x.1) x.2).1.flatten.length +
      (splitWrap (w.length - x.1) x.2).2.flatten.length = w.length ∧
    (splitWrap (w.length - x.1) x.2).1 ≠ [] := by
  have hj := (mem_presSet_iff.mp hx).1
  have hn := flatten_length_of_mem hx
  have h4 := four_le_of_mem hx
  obtain ⟨h1, h2, h3⟩ := splitWrap_spec (w.length - x.1) x.2
  set X := (splitWrap (w.length - x.1) x.2).1 with hX
  set Y := (splitWrap (w.length - x.1) x.2).2 with hY
  have hXY : X.flatten.length + Y.flatten.length = w.length := by
    rw [← List.length_append, ← List.flatten_append, h1, hn]
  have hXne : X ≠ [] := by
    intro hXn
    rw [hXn, List.nil_append] at h1
    rcases Y.eq_nil_or_concat with hYn | ⟨_, _, hYc⟩
    · rw [hYn] at h1; rw [← h1] at h4; simp at h4
    · have := h3 (by rw [hYc]; simp)
      rw [hXn] at this; simp at this; omega
  refine ⟨h1, fun k hk => by have := h2 k hk; omega, ?_, hXY, hXne⟩
  rcases Y.eq_nil_or_concat with hYn | ⟨_, _, hYc⟩
  · rw [hYn, List.flatten_nil, List.length_nil, add_zero] at hXY; omega
  · have := h3 (by rw [hYc]; simp); omega

/-- `n ≤ a < 2n` gives `a % n = a - n`. -/
theorem mod_eq_sub_of_between {a n : ℕ} (h1 : n ≤ a) (h2 : a < 2 * n) : a % n = a - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- **The canonical map lands in the canonical presentations.** -/
theorem canon_mem {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    canon w.length x ∈ canonSet w := by
  have hj := (mem_presSet_iff.mp hx).1
  have hn := flatten_length_of_mem hx
  have hne := blocks_ne_nil_of_mem hx
  have hP := hx
  rw [mem_presSet_iff, mem_srcSplits_iff] at hP
  obtain ⟨-, hfl, -, h4, hev, hodd⟩ := hP
  obtain ⟨h1, h2, h3, hXY, hXne⟩ := splitWrap_data hx
  set X := (splitWrap (w.length - x.1) x.2).1 with hX
  set Y := (splitWrap (w.length - x.1) x.2).2 with hY
  have hcanon : canon w.length x = ⟨x.1 + X.flatten.length - w.length, Y ++ X⟩ := rfl
  rw [hcanon, mem_canonSet_iff, mem_presSet_iff, mem_srcSplits_iff]
  dsimp only
  have hoffX : ∀ k, off x.2 (X.length + k) = X.flatten.length + off Y k := by
    intro k; rw [← h1, off_append_right]
  have hoffY : ∀ k ≤ X.length, off x.2 k = off X k := by
    intro k hk; rw [← h1, off_append_left _ _ hk]
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the flattened word is the rotation of `w` by the new start
    have hrot : w.rotate (x.1 + X.flatten.length - w.length) = w.rotate (x.1 + X.flatten.length) := by
      rw [← List.rotate_mod w (x.1 + X.flatten.length), mod_eq_sub_of_between h3 (by omega)]
    rw [List.flatten_append, hrot, ← List.rotate_rotate, ← hfl, ← h1, List.flatten_append,
      List.rotate_append_length_eq]
  · intro b hb; exact hne b (by rw [← h1]; simpa [or_comm] using hb)
  · rw [List.length_append, add_comm, ← List.length_append, h1]; exact h4
  · rw [List.length_append, add_comm, ← List.length_append, h1]; exact hev
  · intro b hb; exact hodd b (by rw [← h1]; simpa [or_comm] using hb)
  · -- canonical: no boundary wraps
    intro k hk
    rw [List.length_append] at hk
    rcases lt_or_ge k Y.length with hkY | hkY
    · rw [off_append_left _ _ hkY.le]
      have hlt := off_lt_length x.2 hne (k := X.length + k)
        (by rw [← h1, List.length_append]; omega)
      rw [hoffX, hn] at hlt
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkY
      rw [off_append_right, ← hoffY i (by omega)]
      have := h2 i (by omega)
      omega

/-- **Every presentation is a rotated reading of its canonical presentation**, namely from the
block index `|Y|` = number of blocks moved to the front. -/
theorem rotPres_canon {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    rotPres (canon w.length x) (splitWrap (w.length - x.1) x.2).2.length = x := by
  obtain ⟨h1, h2, h3, hXY, hXne⟩ := splitWrap_data hx
  have hj := (mem_presSet_iff.mp hx).1
  set X := (splitWrap (w.length - x.1) x.2).1 with hX
  set Y := (splitWrap (w.length - x.1) x.2).2 with hY
  have hcanon : canon w.length x = ⟨x.1 + X.flatten.length - w.length, Y ++ X⟩ := rfl
  obtain ⟨j, p⟩ := x
  simp only at h1 h3 hj hcanon ⊢
  rw [hcanon, rotPres, List.rotate_append_length_eq, off_append_left _ _ le_rfl, off_length, h1]
  simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
  omega

theorem splitWrap_length_lt {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    (splitWrap (w.length - x.1) x.2).2.length < (canon w.length x).2.length := by
  obtain ⟨h1, -, -, -, hXne⟩ := splitWrap_data hx
  show _ < ((splitWrap (w.length - x.1) x.2).2 ++ (splitWrap (w.length - x.1) x.2).1).length
  rw [List.length_append]
  have := List.length_pos_of_ne_nil hXne
  omega

/-- **The fibre of a canonical presentation `c` consists of its `|c.2|` rotated readings.** -/
theorem sum_fiber {M : Type*} [AddCommMonoid M] {w : List α} {c : Pres α} (hc : c ∈ canonSet w)
    (f : Pres α → M) :
    ∑ x ∈ (presSet w).filter (fun x => canon w.length x = c), f x =
      ∑ k ∈ Finset.range c.2.length, f (rotPres c k) := by
  refine Finset.sum_nbij' (fun x => (splitWrap (w.length - x.1) x.2).2.length) (rotPres c)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_range, ← hx.2]
    exact splitWrap_length_lt hx.1
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter]
    exact ⟨rotPres_mem hc hk, canon_rotPres hc hk⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [← hx.2]
    exact rotPres_canon hx.1
  · intro k hk
    rw [Finset.mem_range] at hk
    exact splitWrap_length_rotPres hc hk
  · intro x hx
    rw [Finset.mem_filter] at hx
    conv_lhs => rw [← rotPres_canon hx.1, hx.2]

/-- **Exactly `r` presentations.** A canonical presentation with `r` blocks is presented exactly
`r` times among the pairs `(j, p)` of `treeSum`. -/
theorem card_fiber {w : List α} {c : Pres α} (hc : c ∈ canonSet w) :
    ((presSet w).filter (fun x => canon w.length x = c)).card = c.2.length := by
  rw [Finset.card_eq_sum_ones, sum_fiber hc (fun _ => 1), Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]

/-- **Least boundary position.** For a presentation, `Canon` says exactly that the start `j` is
`≤` every cyclic boundary position `(j + off p k) % n`. -/
theorem Canon_iff_least {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    Canon w.length x.1 x.2 ↔ ∀ k < x.2.length, x.1 ≤ (x.1 + off x.2 k) % w.length := by
  have hj := (mem_presSet_iff.mp hx).1
  have hn := flatten_length_of_mem hx
  have hne := blocks_ne_nil_of_mem hx
  constructor
  · intro hC k hk
    rw [Nat.mod_eq_of_lt (hC k hk)]
    exact Nat.le_add_right _ _
  · intro h k hk
    by_contra hcon
    push Not at hcon
    have hoff : off x.2 k < w.length := hn ▸ off_lt_length x.2 hne hk
    have := h k hk
    rw [mod_eq_sub_of_between hcon (by omega)] at this
    omega

end Present

/-! ### D. The overcount theorem -/

section Main

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- **`eq:alln-action` with every planar source-rooted partition counted once**: the literal sum
over the canonical presentations `(j, p)` (start `j` = least boundary position), with coefficient
one instead of `1/r`. -/
noncomputable def canonSum (P : V) (w : List V) : K :=
  ((List.range w.length).map fun j =>
    (((srcSplits (w.rotate j)).filter fun p => decide (Canon w.length j p)).map fun p =>
      Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod).sum).sum

theorem treeSum_nil (P : V) : treeSum B P [] = 0 := by simp [treeSum]

theorem canonSum_nil (P : V) : canonSum B P [] = 0 := by simp [canonSum]

open scoped Classical in
/-- `treeSum` as a finite sum over all presentations. -/
theorem treeSum_eq_sum_presSet (P : V) (w : List V) :
    treeSum B P w = ∑ x ∈ presSet w, (1 / (x.2.length : K)) * weight B P x.2 := by
  unfold treeSum presSet
  rw [Finset.sum_sigma, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.sum_toFinset _ (nodup_srcSplits _)]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [weight, mul_assoc]

open scoped Classical in
/-- `canonSum` as a finite sum over the canonical presentations. -/
theorem canonSum_eq_sum_canonSet (P : V) (w : List V) :
    canonSum B P w = ∑ x ∈ canonSet w, weight B P x.2 := by
  unfold canonSum canonSet presSet
  rw [Finset.sum_filter, Finset.sum_sigma, ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.sum_toFinset _ (nodup_srcSplits _), List.sum_map_ite]
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero]
  rfl

/-- All presentations of one diagram have the same number of blocks and the same weight. -/
theorem weight_eq_canon {P : V} {w : List V} {x : Pres V} [DecidableEq V] (hx : x ∈ presSet w) :
    x.2.length = (canon w.length x).2.length ∧
      weight B P x.2 = weight B P (canon w.length x).2 := by
  have h := rotPres_canon hx
  constructor
  · conv_lhs => rw [← h]
    rw [rotPres_snd, List.length_rotate]
  · conv_lhs => rw [← h]
    rw [rotPres_snd, weight_rotate]

open scoped Classical in
/-- **The cyclic `1/r` overcount.** The literal `treeSum` (`eq:alln-action` with the weight
`1/r` and all `n` cyclic starts) equals the sum over every planar source-rooted partition of
the hard word counted exactly once (`canonSum`): each canonical presentation with `r` blocks has
exactly `r` presentations (`card_fiber`), all of weight `weight B P c.2` (`weight_rotate`), and
`r · (1/r) = 1`. Characteristic zero is needed only for `(r : K) ≠ 0` (with `1/r = 0` in
characteristic `p ∣ r` the literal `treeSum` would drop those diagrams). -/
theorem treeSum_eq_canonSum [CharZero K] (P : V) (w : List V) :
    treeSum B P w = canonSum B P w := by
  rw [treeSum_eq_sum_presSet, canonSum_eq_sum_canonSet,
    ← Finset.sum_fiberwise_of_maps_to (g := canon w.length) (t := canonSet w)
      (fun x hx => canon_mem hx)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [sum_fiber hc]
  have hr : ∀ k, (1 / ((rotPres c k).2.length : K)) * weight B P (rotPres c k).2 =
      (1 / (c.2.length : K)) * weight B P c.2 := by
    intro k; rw [rotPres_snd, List.length_rotate, weight_rotate]
  simp only [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 := four_le_of_mem (mem_canonSet_iff.mp hc).1
  have hne : (c.2.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul]

end Main

end YMEYM.SourceCyclicTrees
