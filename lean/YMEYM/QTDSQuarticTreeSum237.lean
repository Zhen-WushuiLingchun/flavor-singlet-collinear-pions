import YMEYM.QTDSChiralDictionary236
import YMEYM.SourceCyclicTrees
import YMEYM.QTDSQuarticAction238

/-!
# Component 237: the quartic-side source tree sum and the finite source representation in words

QTDS steps Q-B and Q-C (paper v1.15 `prop:finite-source`, `eq:qtds-alln`, `eq:qtds-operator`,
`eq:qtds-vertices`).

Objects.
* `wVertex ts pos` — the three source vertices of `eq:qtds-vertices`, hard-coded from the display:
  `W₄ = t₁t₂t₃t₄/12`, `W₆ = (Π_{+} t)(Σ_{−} t)/12`, `W₈ = (Π_{+} t)/6`, `0` otherwise; `pos` is the
  polarity pattern of the blocks (`true` = positive = `X` type).
* `opVertex ts` — the ordered source coefficient read from the literal operator
  `(U + V)^2 = UU + UV + VU + VV` of component 119 (`U = (D X)(D B)`, `V = (D X) B (D X) B`), blocks
  alternating `X, B, X, …` from a positive start. The `W` coefficients are **derived** from it
  (`wVertex_eq_opSym`): `wVertex ts pos = (1/24) Σ_{positive starts i} opVertex (ts.rotate i)`.
* `quarticSourceTreeSum G P A M s w` — the right side `F^{Q+W₄+W₆+W₈}` of `eq:qtds-alln`: all cyclic
  starts `j < |w|`, the cuts `srcSplits (w.rotate j)`, weight `1/r` (exactly the counting of
  `eq:alln-action`), vertex `wVertex` and currents `A` (positive blocks) / `M` (negative blocks). The global
  alternating assignment `s` makes position `i` of `w` positive iff `i % 2 = s`; the first block of
  `w.rotate j` then has polarity `decide (j % 2 = s)` and, all blocks being odd, the block polarities
  alternate (`altPattern`). This is the paper's "a negative first leg shifts the polarity pattern".

Main results.
* W2 `quartic_operator_eq_W`: `(1/24) Σ_{j<|w|, j%2=s} wc ((U+V)^2) (w.rotate j)
  = quarticSourceTreeSum G P (curr G) (negCurrent G) s (w.map k)`; `opVertex_eq_zero` (no source vertex
  outside four, six and eight blocks).
* W3 `rotation_sum_eq_two_parity` (the two parity classes of rotations agree) and
  `finite_source_words`: `ChiralAction.treeSum G P w = quarticSourceTreeSum G P (curr G) (negCurrent G) s w`
  for every word `w` and `s < 2`, with no kinematic hypothesis.
* W4 `finite_source`: the same with the currents of component 238 (`quarticCurrents g im`, the
  Berends–Giele currents of the ordered couplings of `L_Q`), under 238's domain (`g` symmetric,
  `im ≠ 0`, massless letters, nonvanishing propagators on the odd cyclic infixes of length `≥ 3`).

Scope. Exact identities of formal word series and finite sums. The block trace `|_alt`, the `(2ia)^4`
stripping, `eq:five-state-normalization`, the Euler–Lagrange/perturbiner prescription and
`eq:qtds-action` as a Lagrangian identity are not formalized; no paper statement is proved;
Theorem 1 is not addressed.
-/

set_option autoImplicit false

namespace YMEYM.QTDSQuarticTreeSum237

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSFormalSeries120
  YMEYM.QTDSWordDerivation121 YMEYM.QTDSCurrentMap129 YMEYM.QTDSQuarticRecursion131
  YMEYM.QTDSQuarticBridge131 YMEYM.QTDSChiralDictionary236

/-! ## 1. Polarity patterns and selection products -/

section
variable {α β γ : Type*}

/-- Polarity of block `i` when block `0` has polarity `b` (odd blocks alternate). -/
def altBit (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b

/-- The alternating polarity pattern of `r` blocks whose first block has polarity `b`. -/
def altPattern (b : Bool) (r : ℕ) : List Bool := (List.range r).map (altBit b)

theorem length_altPattern (b : Bool) (r : ℕ) : (altPattern b r).length = r := by
  simp [altPattern]

theorem getElem_altPattern (b : Bool) (r i : ℕ) (h : i < (altPattern b r).length) :
    (altPattern b r)[i] = altBit b i := by
  simp [altPattern]

/-- Rotating an alternating pattern of even length gives the alternating pattern starting at the
new first block. -/
theorem altPattern_rotate (b : Bool) {r : ℕ} (hr : r % 2 = 0) (i : ℕ) :
    (altPattern b r).rotate i = altPattern (altBit b i) r := by
  refine List.ext_getElem (by simp [length_altPattern]) fun j h1 h2 => ?_
  rw [List.getElem_rotate, getElem_altPattern, getElem_altPattern]
  rw [length_altPattern]
  have hmod : (j + i) % r % 2 = (j + i) % 2 := Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hr)
  unfold altBit
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    · have hji : (j + i) % 2 = (j % 2 + i % 2) % 2 := Nat.add_mod _ _ _
      simp [hj, hi, hji]

/-- `zipWith` commutes with a common rotation of two lists of equal length. -/
theorem zipWith_rotate (f : α → β → γ) (l : List α) (l' : List β) (h : l.length = l'.length)
    (i : ℕ) : List.zipWith f (l.rotate i) (l'.rotate i) = (List.zipWith f l l').rotate i := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  simp only [List.getElem_zipWith, List.getElem_rotate, List.length_zipWith, h, Nat.min_self]

end

section
variable {K : Type*} [Field K] {β : Type*}

/-- Product of the entries of `ts` whose polarity in `pos` is positive. -/
def selProd (ts : List K) (pos : List Bool) : K :=
  (List.zipWith (fun t q => if q then t else 1) ts pos).prod

/-- Sum of the entries of `ts` whose polarity in `pos` is negative. -/
def unselSum (ts : List K) (pos : List Bool) : K :=
  (List.zipWith (fun t q => if q then 0 else t) ts pos).sum

/-- Product of the attached currents: `A` on positive blocks, `M` on negative blocks. -/
def polProd (A M : β → K) (p : List β) (pos : List Bool) : K :=
  (List.zipWith (fun b q => if q then A b else M b) p pos).prod

theorem selProd_rotate (ts : List K) (pos : List Bool) (h : ts.length = pos.length) (i : ℕ) :
    selProd (ts.rotate i) (pos.rotate i) = selProd ts pos := by
  unfold selProd
  rw [zipWith_rotate _ _ _ h, (List.rotate_perm _ _).prod_eq]

theorem unselSum_rotate (ts : List K) (pos : List Bool) (h : ts.length = pos.length) (i : ℕ) :
    unselSum (ts.rotate i) (pos.rotate i) = unselSum ts pos := by
  unfold unselSum
  rw [zipWith_rotate _ _ _ h, (List.rotate_perm _ _).sum_eq]

theorem polProd_rotate (A M : β → K) (p : List β) (pos : List Bool) (h : p.length = pos.length)
    (i : ℕ) : polProd A M (p.rotate i) (pos.rotate i) = polProd A M p pos := by
  unfold polProd
  rw [zipWith_rotate _ _ _ h, (List.rotate_perm _ _).prod_eq]

theorem polProd_map {γ : Type*} (A M : β → K) (f : γ → β) (p : List γ) (pos : List Bool) :
    polProd A M (p.map f) pos = polProd (fun b => A (f b)) (fun b => M (f b)) p pos := by
  unfold polProd
  rw [List.zipWith_map_left]

/-- **Locality of the current product**: only the currents of the blocks are evaluated. -/
theorem polProd_congr (A M A' M' : β → K) (p : List β) (pos : List Bool)
    (h : ∀ b ∈ p, A b = A' b ∧ M b = M' b) : polProd A M p pos = polProd A' M' p pos := by
  induction p generalizing pos with
  | nil => simp [polProd]
  | cons b p ih =>
    cases pos with
    | nil => simp [polProd]
    | cons q pos =>
      have hb := h b (by simp)
      have ih' := ih pos (fun c hc => h c (by simp [hc]))
      unfold polProd at ih' ⊢
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.prod_cons, List.prod_cons, ih',
        hb.1, hb.2]

/-- A block on which both currents vanish kills the current product. -/
theorem polProd_eq_zero_of_mem (A M : β → K) (p : List β) (pos : List Bool)
    (hl : p.length ≤ pos.length) {b : β} (hb : b ∈ p) (hA : A b = 0) (hM : M b = 0) :
    polProd A M p pos = 0 := by
  induction p generalizing pos with
  | nil => simp at hb
  | cons c p ih =>
    cases pos with
    | nil => simp at hl
    | cons q pos =>
      unfold polProd at ih ⊢
      rw [List.zipWith_cons_cons, List.prod_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · cases q <;> simp [hA, hM]
      · rw [ih pos (by simpa using hl) hb', mul_zero]

/-! ## 2. The source vertices -/

/-- **The source vertices of paper `eq:qtds-vertices`**, hard-coded from the display: on the block
charges `ts` with polarity pattern `pos`,
`W₄ = t₁t₂t₃t₄/12`, `W₆ = (Π_{+} t)(Σ_{−} t)/12`, `W₈ = (Π_{+} t)/6`, and no other source vertex.
Their derivation from the literal operator is `wVertex_eq_opSym`. -/
noncomputable def wVertex (ts : List K) (pos : List Bool) : K :=
  if ts.length = 4 then ts.prod / 12
  else if ts.length = 6 then selProd ts pos * unselSum ts pos / 12
  else if ts.length = 8 then selProd ts pos / 6
  else 0

/-- The vertices are invariant under a common rotation of the charges and the pattern. -/
theorem wVertex_rotate (ts : List K) (pos : List Bool) (h : ts.length = pos.length) (i : ℕ) :
    wVertex (ts.rotate i) (pos.rotate i) = wVertex ts pos := by
  unfold wVertex
  rw [List.length_rotate, (List.rotate_perm _ _).prod_eq, selProd_rotate _ _ h,
    unselSum_rotate _ _ h]

/-- Derivative flags of the two factors of `U = (D X)(D B)` (component 119). -/
def uFlags : List Bool := [true, true]

/-- Derivative flags of the four factors of `V = (D X) B (D X) B` (component 119). -/
def vFlags : List Bool := [true, false, true, false]

/-- The derivative flags of the four ordered monomials `UU, UV, VU, VV` of `(U + V)^2`. -/
def sqFlags : List (List Bool) := [uFlags ++ uFlags, uFlags ++ vFlags, vFlags ++ uFlags, vFlags ++ vFlags]

/-- **Ordered source coefficient of the literal operator `(U + V)^2`** on `|ts|` consecutive blocks
with charges `ts` (a charge `t_B` for every differentiated factor). -/
def opVertex (ts : List K) : K :=
  (sqFlags.map fun fl => if ts.length = fl.length then selProd ts fl else 0).sum

/-- **No other source vertex**: the operator `(U + V)^2` has ordered coefficients only on four, six
and eight blocks (paper `eq:qtds-vertices`: "there are no higher source vertices"). -/
theorem opVertex_eq_zero (ts : List K) (h4 : ts.length ≠ 4) (h6 : ts.length ≠ 6)
    (h8 : ts.length ≠ 8) : opVertex ts = 0 := by
  simp [opVertex, sqFlags, uFlags, vFlags, h4, h6, h8]

theorem opVertex_four (t1 t2 t3 t4 : K) : opVertex [t1, t2, t3, t4] = t1 * t2 * t3 * t4 := by
  simp [opVertex, sqFlags, uFlags, vFlags, selProd]
  ring

theorem opVertex_six (t1 t2 t3 t4 t5 t6 : K) :
    opVertex [t1, t2, t3, t4, t5, t6] = t1 * t2 * t3 * t5 + t1 * t3 * t5 * t6 := by
  simp [opVertex, sqFlags, uFlags, vFlags, selProd]
  ring

theorem opVertex_eight (t1 t2 t3 t4 t5 t6 t7 t8 : K) :
    opVertex [t1, t2, t3, t4, t5, t6, t7, t8] = t1 * t3 * t5 * t7 := by
  simp [opVertex, sqFlags, uFlags, vFlags, selProd]
  ring

/-- **Derivation of the `W` coefficients from the operator.** For an alternating pattern starting
with polarity `b`, the vertex is `1/24` times the sum of the ordered operator coefficients over the
positive starts. With `ts = [t₁, …, t_r]` this is `W₄ = t₁t₂t₃t₄/12`, `W₆ = t₁t₃t₅(t₂+t₄+t₆)/12`,
`W₈ = t₁t₃t₅t₇/6` for `b = true` and the shifted patterns for `b = false`. -/
theorem wVertex_eq_opSym [CharZero K] (ts : List K) (b : Bool) :
    wVertex ts (altPattern b ts.length) =
      (1 / 24 : K) * ∑ i ∈ Finset.range ts.length,
        (if altBit b i then opVertex (ts.rotate i) else 0) := by
  by_cases h4 : ts.length = 4
  · obtain ⟨t1, t2, t3, t4, rfl⟩ : ∃ t1 t2 t3 t4 : K, ts = [t1, t2, t3, t4] := by
      match ts, h4 with
      | [t1, t2, t3, t4], _ => exact ⟨t1, t2, t3, t4, rfl⟩
    cases b <;>
      simp [wVertex, altBit, Finset.sum_range_succ, List.rotate, opVertex_four] <;>
      ring
  by_cases h6 : ts.length = 6
  · obtain ⟨t1, t2, t3, t4, t5, t6, rfl⟩ :
        ∃ t1 t2 t3 t4 t5 t6 : K, ts = [t1, t2, t3, t4, t5, t6] := by
      match ts, h6 with
      | [t1, t2, t3, t4, t5, t6], _ => exact ⟨t1, t2, t3, t4, t5, t6, rfl⟩
    have e : altPattern b 6 = [altBit b 0, altBit b 1, altBit b 2, altBit b 3, altBit b 4,
        altBit b 5] := rfl
    cases b <;>
      simp [wVertex, e, altBit, Finset.sum_range_succ, List.rotate, opVertex_six,
        selProd, unselSum] <;>
      ring
  by_cases h8 : ts.length = 8
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, rfl⟩ :
        ∃ t1 t2 t3 t4 t5 t6 t7 t8 : K, ts = [t1, t2, t3, t4, t5, t6, t7, t8] := by
      match ts, h8 with
      | [t1, t2, t3, t4, t5, t6, t7, t8], _ => exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, rfl⟩
    have e : altPattern b 8 = [altBit b 0, altBit b 1, altBit b 2, altBit b 3, altBit b 4,
        altBit b 5, altBit b 6, altBit b 7] := rfl
    cases b <;>
      simp [wVertex, e, altBit, Finset.sum_range_succ, List.rotate, opVertex_eight,
        selProd] <;>
      ring
  · have hw : wVertex ts (altPattern b ts.length) = 0 := by simp [wVertex, h4, h6, h8]
    rw [hw]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [opVertex_eq_zero _ (by rwa [List.length_rotate]) (by rwa [List.length_rotate])
      (by rwa [List.length_rotate])]
    simp

/-- `eq:qtds-vertices`, four blocks. -/
theorem wVertex_four (t1 t2 t3 t4 : K) (pos : List Bool) :
    wVertex [t1, t2, t3, t4] pos = t1 * t2 * t3 * t4 / 12 := by
  simp [wVertex, mul_assoc]

/-- `eq:qtds-vertices`, six blocks, positive first leg: `W₆ = t₁t₃t₅(t₂+t₄+t₆)/12`. -/
theorem wVertex_six_pos (t1 t2 t3 t4 t5 t6 : K) :
    wVertex [t1, t2, t3, t4, t5, t6] (altPattern true 6) = t1 * t3 * t5 * (t2 + t4 + t6) / 12 := by
  have e : altPattern true 6 = [true, false, true, false, true, false] := rfl
  simp [wVertex, e, selProd, unselSum]
  ring

/-- `eq:qtds-vertices`, six blocks, negative first leg (the paper's example):
`W₆ = t₂t₄t₆(t₁+t₃+t₅)/12`. -/
theorem wVertex_six_neg (t1 t2 t3 t4 t5 t6 : K) :
    wVertex [t1, t2, t3, t4, t5, t6] (altPattern false 6) = t2 * t4 * t6 * (t1 + t3 + t5) / 12 := by
  have e : altPattern false 6 = [false, true, false, true, false, true] := rfl
  simp [wVertex, e, selProd, unselSum]
  ring

/-- `eq:qtds-vertices`, eight blocks, positive first leg: `W₈ = t₁t₃t₅t₇/6`. -/
theorem wVertex_eight_pos (t1 t2 t3 t4 t5 t6 t7 t8 : K) :
    wVertex [t1, t2, t3, t4, t5, t6, t7, t8] (altPattern true 8) = t1 * t3 * t5 * t7 / 6 := by
  have e : altPattern true 8 = [true, false, true, false, true, false, true, false] := rfl
  simp [wVertex, e, selProd]
  ring

/-- **The coefficient `1/12` of `W₄` read off the operator**: `1/24` times the sum of the ordered
coefficients of `(U + V)^2` over the positive starts of four blocks. -/
theorem opSym_four [CharZero K] (t1 t2 t3 t4 : K) :
    (1 / 24 : K) * ∑ i ∈ Finset.range 4,
      (if altBit true i then opVertex ([t1, t2, t3, t4].rotate i) else 0) =
      t1 * t2 * t3 * t4 / 12 := by
  simp [altBit, Finset.sum_range_succ, List.rotate, opVertex_four]
  ring

/-- **The coefficient of `W₆` read off the operator** (positive start). -/
theorem opSym_six [CharZero K] (t1 t2 t3 t4 t5 t6 : K) :
    (1 / 24 : K) * ∑ i ∈ Finset.range 6,
      (if altBit true i then opVertex ([t1, t2, t3, t4, t5, t6].rotate i) else 0) =
      t1 * t3 * t5 * (t2 + t4 + t6) / 12 := by
  simp [altBit, Finset.sum_range_succ, List.rotate, opVertex_six]
  ring

/-- **The coefficient `1/6` of `W₈` read off the operator** (positive start). -/
theorem opSym_eight [CharZero K] (t1 t2 t3 t4 t5 t6 t7 t8 : K) :
    (1 / 24 : K) * ∑ i ∈ Finset.range 8,
      (if altBit true i then opVertex ([t1, t2, t3, t4, t5, t6, t7, t8].rotate i) else 0) =
      t1 * t3 * t5 * t7 / 6 := by
  simp [altBit, Finset.sum_range_succ, List.rotate, opVertex_eight]
  ring

end

/-! ## 3. Generic finite sums and ordered products of graded word series -/

section
variable {α β γ M : Type*}

theorem forall_mem_zipWith (g : α → β → γ) (Q : γ → Prop) (hQ : ∀ a b, Q (g a b)) :
    ∀ (l1 : List α) (l2 : List β), ∀ c ∈ List.zipWith g l1 l2, Q c
  | [], _, c, hc => by simp at hc
  | _ :: _, [], c, hc => by simp at hc
  | a :: l1, b :: l2, c, hc => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hQ a b
    · exact forall_mem_zipWith g Q hQ l1 l2 c hc

theorem sum_comm_list [AddCommMonoid M] (l1 : List α) (l2 : List β) (F : α → β → M) :
    (l1.map fun x => (l2.map fun y => F x y).sum).sum =
      (l2.map fun y => (l1.map fun x => F x y).sum).sum := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => simp [ih, List.sum_map_add]

/-- A split that is not a source cut, but has an even number `≥ 4` of blocks, has an even block. -/
theorem exists_even_block_of_not_mem_srcSplits {u : List α} {p : List (List α)}
    (hp : p ∈ splits u) (hns : p ∉ ChiralAction.srcSplits u) (h4 : 4 ≤ p.length)
    (he : p.length % 2 = 0) : ∃ b ∈ p, b.length % 2 = 0 := by
  by_contra hc
  push Not at hc
  apply hns
  rw [ChiralAction.mem_srcSplits_iff]
  obtain ⟨h1, h2⟩ := mem_splits_iff.mp hp
  exact ⟨h1, h2, h4, he, fun b hb => by have := hc b hb; omega⟩

/-- Restricting a sum over the splits to the source cuts `srcSplits`. -/
theorem sum_splits_eq_sum_srcSplits [AddCommMonoid M] (u : List α) (g : List (List α) → M)
    (hg : ∀ p ∈ splits u, p ∉ ChiralAction.srcSplits u → g p = 0) :
    ((splits u).map g).sum = ((ChiralAction.srcSplits u).map g).sum := by
  have e : ((ChiralAction.srcSplits u).map g).sum = ((splits u).map fun p =>
      if (4 ≤ p.length && p.length % 2 = 0 && p.all fun b => b.length % 2 = 1) then g p
        else 0).sum :=
    sum_filter_eq_sum_ite _ _ _
  rw [e]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  split_ifs with h
  · rfl
  · exact hg p hp fun hm => h (List.mem_filter.mp hm).2

end

section
variable {K ι : Type*} [Field K]

theorem wc_add (f g : WordSeries K ι) (u : List ι) : wc (f + g) u = wc f u + wc g u := by
  unfold wc
  rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem wc_zero (u : List ι) : wc (0 : WordSeries K ι) u = 0 := by
  unfold wc
  simp

theorem wc_sum_map {β : Type*} (l : List β) (f : β → WordSeries K ι) (u : List ι) :
    wc (l.map f).sum u = (l.map fun x => wc (f x) u).sum := by
  induction l with
  | nil => simp [wc_zero]
  | cons x l ih => simp [wc_add, ih]

theorem graded_list_prod (fs : List (WordSeries K ι)) (hg : ∀ f ∈ fs, Graded f) :
    Graded fs.prod := by
  induction fs with
  | nil => rw [List.prod_nil]; exact graded_one
  | cons f fs ih =>
    rw [List.prod_cons]
    exact graded_mul (hg f (by simp)) (ih fun g hg' => hg g (by simp [hg']))

/-- **Word coefficient of an ordered product of graded series**: the sum over the decompositions of
the word into `|fs|` nonempty consecutive blocks of the product of the factor coefficients. -/
theorem wc_list_prod (fs : List (WordSeries K ι)) (hg : ∀ f ∈ fs, Graded f)
    (h0 : ∀ f ∈ fs, wc f [] = 0) (u : List ι) :
    wc fs.prod u = ((splits u).map fun p =>
      if p.length = fs.length then (List.zipWith wc fs p).prod else 0).sum := by
  induction fs generalizing u with
  | nil =>
    rw [List.prod_nil, wc_one]
    have h := cauchyCoeff_zero (K := K) (fun _ : List ι => (1 : K)) u
    rw [cauchyCoeff_eq_sum_ite] at h
    rw [← h]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    by_cases hp : p.length = 0
    · rw [List.eq_nil_of_length_eq_zero hp]
      simp
    · simp [hp]
  | cons f fs ih =>
    have hgf : Graded f := hg f (by simp)
    have hgs : ∀ g ∈ fs, Graded g := fun g hg' => hg g (by simp [hg'])
    have h0f : wc f [] = 0 := h0 f (by simp)
    have h0s : ∀ g ∈ fs, wc g [] = 0 := fun g hg' => h0 g (by simp [hg'])
    rw [List.prod_cons, wc_mul hgf (graded_list_prod fs hgs)]
    set H : List (List ι) → K := fun p => (List.zipWith wc (f :: fs) p).prod with hH
    have h1 : ∀ p ∈ splits u, (if p.length = (f :: fs).length then H p else 0) =
        ((cuts2 p).map fun t => if t.1.length = 1 ∧ t.2.length = fs.length then
          H (t.1 ++ t.2) else 0).sum := by
      intro p _
      rw [sum_cuts2_lengths p 1 fs.length (fun t => H (t.1 ++ t.2)), List.take_append_drop,
        List.length_cons, Nat.add_comm]
    have hf : ∀ a c : List (List ι),
        (if a.length = 1 ∧ c.length = fs.length then H (a ++ c) else 0) =
          (if a.length = 1 then wc f (a.headD []) else 0) *
            (if c.length = fs.length then (List.zipWith wc fs c).prod else 0) := by
      intro a c
      by_cases ha : a.length = 1
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
        by_cases hc : c.length = fs.length
        · simp [hH, hc]
        · simp [hc]
      · simp [ha]
    rw [List.map_congr_left h1, sum_splits_cuts2]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [hf]
    rw [ih hgs h0s t.2]
    have ha : ((splits t.1).map fun a => if a.length = 1 then wc f (a.headD []) else 0).sum =
        wc f t.1 := by
      rw [sum_splits_length_one t.1 (fun a => wc f (a.headD [])) (by simpa using h0f)]
      simp
    rw [← ha, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [← List.sum_map_mul_left]

end

/-! ## 4. The literal operator `(U + V)^2` on the actual current map -/

section
variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (P : V)

omit [Fintype ι] [DecidableEq ι] in
theorem graded_deriv (t : ι → K) {f : WordSeries K ι} (hf : Graded f) :
    Graded ((seriesDeriv t).apply f) := by
  intro n w hn
  rw [coeff_word_seriesDeriv, hf n w hn, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The source derivative multiplies a word coefficient by the block charge `t_B = 2 G(P_B, P)`. -/
theorem wc_deriv (f : WordSeries K ι) (u : List ι) :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply f) u =
      ChiralAction.tBlock G P (u.map k) * wc f u := by
  unfold wc
  rw [coeff_word_seriesDeriv, wordWeight_ofList_eq_tBlock]

theorem wc_currentMap_X (u : List ι) : wc (currentMap G k).X u = curr G (u.map k) :=
  wc_currentSeries G k u

/-- The negative-polarity field `B = J (1 + J J)⁻¹` has the literal `J_Q^-` coefficients (131 B0). -/
theorem wc_currentMap_B (u : List ι) : wc (currentMap G k).B u = negCurrent G (u.map k) :=
  mappedCurrent_eq_negCurrent G k u

/-- The four factor series `D X`, `X`, `D B`, `B` of the actual current map, indexed by the derivative
flag `d` and the polarity `q` (`true` = positive = `X`). -/
noncomputable def factorSeries (d q : Bool) : WordSeries K ι :=
  if q then
    (if d then (seriesDeriv (fun i => 2 * G (k i) P)).apply (currentMap G k).X else (currentMap G k).X)
  else
    (if d then (seriesDeriv (fun i => 2 * G (k i) P)).apply (currentMap G k).B else (currentMap G k).B)

/-- The ordered product of factors with derivative flags `fl` and alternating polarities `X, B, X, …`. -/
noncomputable def factorProd (fl : List Bool) : WordSeries K ι :=
  (List.zipWith (factorSeries G k P) fl (altPattern true fl.length)).prod

theorem wc_factorSeries (d q : Bool) (u : List ι) :
    wc (factorSeries G k P d q) u = (if d then ChiralAction.tBlock G P (u.map k) else 1) *
      (if q then curr G (u.map k) else negCurrent G (u.map k)) := by
  cases d <;> cases q <;> simp [factorSeries, wc_deriv, wc_currentMap_X, wc_currentMap_B]

theorem graded_factorSeries (d q : Bool) : Graded (factorSeries G k P d q) := by
  have hX : Graded (currentMap G k).X := graded_currentSeries G k
  have hB : Graded (currentMap G k).B := graded_currentMap_B G k
  cases d <;> cases q
  · exact hB
  · exact hX
  · exact graded_deriv _ hB
  · exact graded_deriv _ hX

theorem wc_factorSeries_nil (d q : Bool) : wc (factorSeries G k P d q) [] = 0 := by
  rw [wc_factorSeries]
  cases q <;> simp [curr_nil, negCurrent_nil]

omit [Fintype ι] [DecidableEq ι] in
theorem altPattern_append (b : Bool) (m n : ℕ) (hm : m % 2 = 0) :
    altPattern b (m + n) = altPattern b m ++ altPattern b n := by
  unfold altPattern
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, altBit]
  have h : (m + i) % 2 = i % 2 := by omega
  rw [h]

theorem factorProd_append (fl fl' : List Bool) (h : fl.length % 2 = 0) :
    factorProd G k P (fl ++ fl') = factorProd G k P fl * factorProd G k P fl' := by
  unfold factorProd
  rw [List.length_append, altPattern_append true _ _ h,
    List.zipWith_append (by rw [length_altPattern]), List.prod_append]

/-- `U = (D X)(D B)` is the factor product of `uFlags`. -/
theorem U_eq_factorProd :
    QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) =
      factorProd G k P uFlags := by
  show _ = (List.zipWith (factorSeries G k P) [true, true] [true, false]).prod
  simp [factorSeries, QTDSBlockTrace119.U]

/-- `V = (D X) B (D X) B` is the factor product of `vFlags`. -/
theorem V_eq_factorProd :
    QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) =
      factorProd G k P vFlags := by
  show _ = (List.zipWith (factorSeries G k P) [true, false, true, false]
    [true, false, true, false]).prod
  simp [factorSeries, QTDSBlockTrace119.V, mul_assoc]

/-- `(U + V)^2 = UU + UV + VU + VV` as a sum of the four ordered factor products. -/
theorem UV_sq_eq_sum_factorProd :
    (QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
      QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2 =
      (sqFlags.map (factorProd G k P)).sum := by
  rw [U_eq_factorProd, V_eq_factorProd]
  have hu : uFlags.length % 2 = 0 := rfl
  have hv : vFlags.length % 2 = 0 := rfl
  simp only [sqFlags, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    factorProd_append G k P _ _ hu, factorProd_append G k P _ _ hv]
  noncomm_ring

/-- Product of the factor coefficients on a split. -/
theorem prod_zipWith_wc_factor (fl pat : List Bool) (hl : fl.length = pat.length)
    (p : List (List ι)) :
    (List.zipWith wc (List.zipWith (factorSeries G k P) fl pat) p).prod =
      selProd (p.map fun b => ChiralAction.tBlock G P (b.map k)) fl *
        polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) p pat := by
  induction p generalizing fl pat with
  | nil => simp [selProd, polProd]
  | cons b p ih =>
    cases fl with
    | nil =>
      have hp : pat = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
      subst hp
      simp [selProd, polProd]
    | cons d fl =>
      cases pat with
      | nil => simp at hl
      | cons q pat =>
        have ih' := ih fl pat (by simpa using hl)
        rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.prod_cons, ih', wc_factorSeries]
        unfold selProd polProd
        simp only [List.map_cons, List.zipWith_cons_cons, List.prod_cons]
        cases d <;> cases q <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring

theorem wc_factorProd (fl : List Bool) (u : List ι) :
    wc (factorProd G k P fl) u = ((splits u).map fun p => if p.length = fl.length then
      selProd (p.map fun b => ChiralAction.tBlock G P (b.map k)) fl *
        polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) p
          (altPattern true p.length) else 0).sum := by
  unfold factorProd
  rw [wc_list_prod _ (forall_mem_zipWith _ _ (graded_factorSeries G k P) _ _)
    (forall_mem_zipWith _ _ (wc_factorSeries_nil G k P) _ _)]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.length_zipWith, length_altPattern, Nat.min_self]
  by_cases hp : p.length = fl.length
  · rw [iteT hp, iteT hp, prod_zipWith_wc_factor G k P fl _ (length_altPattern _ _).symm, hp]
  · rw [iteF hp, iteF hp]

/-- **The word coefficient of the literal operator `(U + V)^2`**: a sum over all splits of the word
of the ordered source coefficient `opVertex` on the block charges times the currents `J_C` on the
positive blocks and `J_Q^-` on the negative blocks (pattern `X, B, X, …`). -/
theorem wc_UV_sq (u : List ι) :
    wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
      QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2) u =
      ((splits u).map fun p => opVertex (p.map fun b => ChiralAction.tBlock G P (b.map k)) *
        polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) p
          (altPattern true p.length)).sum := by
  rw [UV_sq_eq_sum_factorProd, wc_sum_map]
  simp only [wc_factorProd]
  rw [sum_comm_list]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  unfold opVertex
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun fl _ => ?_
  rw [List.length_map]
  by_cases h : p.length = fl.length
  · rw [iteT h, iteT h]
  · rw [iteF h, iteF h, zero_mul]

/-- The same coefficient as a sum over the source cuts only (even number `≥ 4` of odd blocks):
off the source cuts either the operator coefficient or a current vanishes. -/
theorem wc_UV_sq_srcSplits (u : List ι) :
    wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
      QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2) u =
      ((ChiralAction.srcSplits u).map fun p =>
        opVertex (p.map fun b => ChiralAction.tBlock G P (b.map k)) *
          polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) p
            (altPattern true p.length)).sum := by
  rw [wc_UV_sq, sum_splits_eq_sum_srcSplits]
  intro p hp hns
  by_cases h468 : p.length = 4 ∨ p.length = 6 ∨ p.length = 8
  · obtain ⟨b, hb, hbe⟩ := exists_even_block_of_not_mem_srcSplits hp hns (by omega) (by omega)
    rw [polProd_eq_zero_of_mem _ _ _ _ (by rw [length_altPattern]) hb
      (curr_of_even G (by simpa using hbe)) (negCurrent_of_even G (by simpa using hbe)), mul_zero]
  · rw [opVertex_eq_zero _ (by simp only [List.length_map]; omega)
      (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), zero_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- `Kcoeff` vanishes on words of even length. -/
theorem Kcoeff_map_of_even (u : List ι) (h : u.length % 2 = 0) :
    CyclicK4Direct.Kcoeff G P (u.map k) = 0 := by
  rw [Kcoeff_map_eq]
  refine sum_map_eq_zero_of _ fun p hp => ?_
  split_ifs with ho
  · obtain ⟨b, hb, hbe⟩ := exists_even_block hp (by omega)
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, curr_of_even G (by simpa using hbe)⟩),
      mul_zero, mul_zero]
  · rfl

/-- The chiral quartic word coefficient as a sum over the four-block source cuts. -/
theorem wc_sourceK_four_srcSplits (u : List ι) :
    wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
      (currentMap G k).RX) ^ 4) u =
      ((ChiralAction.srcSplits u).map fun p => if p.length = 4 then
        (p.map fun b => CyclicK4Direct.Kcoeff G P (b.map k)).prod else 0).sum := by
  rw [wc_sourceK_pow, cauchyCoeff_map, cauchyCoeff_eq_sum_ite, sum_splits_eq_sum_srcSplits]
  intro p hp hns
  split_ifs with h4
  · obtain ⟨b, hb, hbe⟩ := exists_even_block_of_not_mem_srcSplits hp hns (by omega) (by omega)
    exact List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, Kcoeff_map_of_even G k P b hbe⟩)
  · rfl

end

/-! ## 5. The quartic-side source tree sum `F^{Q+W₄+W₆+W₈}` -/

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- **The quartic-side one-source tree sum `F^{Q+W₄+W₆+W₈}_{2m}(w;P)` (right side of `eq:qtds-alln`).**
For the global alternating assignment `s` (position `i` of `w` positive iff `i % 2 = s`): the sum over
all cyclic starts `j < |w|` and all cuts `p ∈ srcSplits (w.rotate j)` (an even number `r ≥ 4` of odd
blocks) of `(1/r) · W_r(t_{B₁},…,t_{B_r}; pattern) · Π_{positive} A(B) · Π_{negative} M(B)`, with
`t_B = ChiralAction.tBlock G P B = 2 G(P_B, P)` and the block pattern alternating from the polarity
`decide (j % 2 = s)` of the first block. The counting (all starts, weight `1/r`) is literally that of
`eq:alln-action` (`ChiralAction.treeSum`). With `A = J_C = curr G`, `M = J_Q^- = negCurrent G`
(or the quartic currents of component 238) this is the paper's quartic representation. -/
noncomputable def quarticSourceTreeSum (A M : List V → K) (s : ℕ) (w : List V) : K :=
  ((List.range w.length).map fun j =>
    ((ChiralAction.srcSplits (w.rotate j)).map fun p =>
      (1 / (p.length : K)) *
        wVertex (p.map (ChiralAction.tBlock G P)) (altPattern (decide (j % 2 = s)) p.length) *
          polProd A M p (altPattern (decide (j % 2 = s)) p.length)).sum).sum

/-- **Locality.** The tree sum evaluates the currents only on the blocks of the source cuts of the
rotations `w.rotate j`, `j < |w|`, i.e. on infixes of the cyclic word. -/
theorem quarticSourceTreeSum_congr (A M A' M' : List V → K) (s : ℕ) (w : List V)
    (h : ∀ j < w.length, ∀ u : List V, u <:+: w.rotate j → A u = A' u ∧ M u = M' u) :
    quarticSourceTreeSum G P A M s w = quarticSourceTreeSum G P A' M' s w := by
  unfold quarticSourceTreeSum
  congr 1
  refine List.map_congr_left fun j hj => ?_
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hf := (ChiralAction.mem_srcSplits_iff.mp hp).1
  rw [polProd_congr A M A' M' p _ fun b hb =>
    h j (List.mem_range.mp hj) b (hf ▸ List.infix_of_mem_flatten hb)]

end

/-! ## 6. Cyclic reindexing of the presentations (frozen `SourceCyclicTrees`) -/

section
variable {α : Type*} [DecidableEq α]

/-- **Presentations of the planar source partitions.** A sum over all starts `j < |w|` and all source
cuts of `w.rotate j` is a sum over the canonical presentations `c` (start = least boundary) of the
sum over the `|c.2|` rotated readings `(c.1 + off c.2 i, c.2.rotate i)` (frozen `sum_fiber`). -/
theorem sum_presentations {M : Type*} [AddCommMonoid M] (w : List α)
    (F : ℕ → List (List α) → M) :
    ((List.range w.length).map fun j =>
      ((ChiralAction.srcSplits (w.rotate j)).map fun p => F j p).sum).sum =
      ∑ c ∈ SourceCyclicTrees.canonSet w, ∑ i ∈ Finset.range c.2.length,
        F (c.1 + SourceCyclicTrees.off c.2 i) (c.2.rotate i) := by
  have hL : ((List.range w.length).map fun j =>
      ((ChiralAction.srcSplits (w.rotate j)).map fun p => F j p).sum).sum =
      ∑ x ∈ SourceCyclicTrees.presSet w, F x.1 x.2 := by
    unfold SourceCyclicTrees.presSet
    rw [Finset.sum_sigma, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [List.sum_toFinset _ (ChiralAction.nodup_srcSplits _)]
  rw [hL, ← Finset.sum_fiberwise_of_maps_to (g := SourceCyclicTrees.canon w.length)
    (t := SourceCyclicTrees.canonSet w) (fun x hx => SourceCyclicTrees.canon_mem hx)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [SourceCyclicTrees.sum_fiber hc (fun x => F x.1 x.2)]
  rfl

omit [DecidableEq α] in
/-- With odd blocks, the offset of block `i` has the parity of `i`. -/
theorem off_mod_two (p : List (List α)) (hodd : ∀ b ∈ p, b.length % 2 = 1) {i : ℕ}
    (hi : i ≤ p.length) : SourceCyclicTrees.off p i % 2 = i % 2 := by
  unfold SourceCyclicTrees.off
  rw [length_flatten_mod_two (p.take i) (fun b hb => hodd b (List.mem_of_mem_take hb)),
    List.length_take, Nat.min_eq_left hi]

/-- A canonical presentation has odd blocks, an even number of them, and at least four. -/
theorem canon_blocks {w : List α} {c : SourceCyclicTrees.Pres α}
    (hc : c ∈ SourceCyclicTrees.canonSet w) :
    (∀ b ∈ c.2, b.length % 2 = 1) ∧ c.2.length % 2 = 0 ∧ 4 ≤ c.2.length := by
  have h := (SourceCyclicTrees.mem_presSet_iff.mp (SourceCyclicTrees.mem_canonSet_iff.mp hc).1).2
  rw [ChiralAction.mem_srcSplits_iff] at h
  exact ⟨h.2.2.2.2, h.2.2.2.1, h.2.2.1⟩

end

/-- The polarity of the start `c₁ + i` in the assignment `s` is the `i`-th entry of the alternating
pattern starting from the polarity of `c₁`. -/
theorem decide_parity (c1 s : ℕ) (hs : s < 2) (i : ℕ) :
    decide ((c1 + i) % 2 = s) = altBit (decide (c1 % 2 = s)) i := by
  unfold altBit
  have hci : (c1 + i) % 2 = (c1 % 2 + i % 2) % 2 := Nat.add_mod _ _ _
  rcases Nat.mod_two_eq_zero_or_one c1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;>
    interval_cases s <;> simp [hci, h1, h2]

/-! ## 7. W2: the quartic operator dictionary -/

section
variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (P : V)

omit [Fintype ι] in
/-- **Each planar source partition counted once.** The quartic tree sum of a relabelled word is the
sum over the canonical presentations `c` of the position word of `W_r · Π currents`, with the block
pattern fixed by the global assignment (`decide (c.1 % 2 = s)` is the polarity of the first block):
the `r` presentations of a partition carry `1/r` each, as in `eq:alln-action`. Any currents `A, M`. -/
theorem quarticSourceTreeSum_map_eq_canon [CharZero K] (A M : List V → K) (w : List ι) (s : ℕ)
    (hs : s < 2) :
    quarticSourceTreeSum G P A M s (w.map k) =
      ∑ c ∈ SourceCyclicTrees.canonSet w,
        wVertex (c.2.map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide (c.1 % 2 = s)) c.2.length) *
          polProd (fun b => A (b.map k)) (fun b => M (b.map k)) c.2
            (altPattern (decide (c.1 % 2 = s)) c.2.length) := by
  have hR : quarticSourceTreeSum G P A M s (w.map k) =
      ((List.range w.length).map fun j => ((ChiralAction.srcSplits (w.rotate j)).map fun p =>
        (1 / (p.length : K)) * wVertex (p.map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide (j % 2 = s)) p.length) *
          polProd (fun b => A (b.map k)) (fun b => M (b.map k)) p
            (altPattern (decide (j % 2 = s)) p.length)).sum).sum := by
    unfold quarticSourceTreeSum
    rw [List.length_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [← List.map_rotate, ChiralAction.srcSplits_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, List.length_map, List.map_map, polProd_map, Function.comp_def]
  rw [hR]
  refine (sum_presentations w _).trans (Finset.sum_congr rfl fun c hc => ?_)
  obtain ⟨hodd, heven, h4⟩ := canon_blocks hc
  have hne : (c.2.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ Finset.range c.2.length,
      (1 / ((c.2.rotate i).length : K)) *
          wVertex ((c.2.rotate i).map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s))
              (c.2.rotate i).length) *
        polProd (fun b => A (b.map k)) (fun b => M (b.map k)) (c.2.rotate i)
          (altPattern (decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s))
            (c.2.rotate i).length) =
      (1 / (c.2.length : K)) *
        (wVertex (c.2.map fun b => ChiralAction.tBlock G P (b.map k))
            (altPattern (decide (c.1 % 2 = s)) c.2.length) *
          polProd (fun b => A (b.map k)) (fun b => M (b.map k)) c.2
            (altPattern (decide (c.1 % 2 = s)) c.2.length)) := by
    intro i hi
    have hoff := off_mod_two c.2 hodd (Finset.mem_range.mp hi).le
    have hpar : decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s) =
        altBit (decide (c.1 % 2 = s)) i := by
      rw [show (c.1 + SourceCyclicTrees.off c.2 i) % 2 = (c.1 + i) % 2 by omega]
      exact decide_parity c.1 s hs i
    rw [hpar, List.length_rotate, ← altPattern_rotate _ heven, List.map_rotate,
      wVertex_rotate _ _ (by rw [List.length_map, length_altPattern]),
      polProd_rotate _ _ _ _ (by rw [length_altPattern])]
    ring
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hne,
    one_mul]

/-- **W2 (quartic operator dictionary).** One parity class `s` of rotations of the literal block
operator `(1/24) (U + V)^2` on the actual current map equals the quartic source tree sum with the
positive current `J_C = curr G` and the negative current `J_Q^- = negCurrent G`. No kinematic
hypothesis; `s < 2` selects one of the two global alternating assignments. -/
theorem quartic_operator_eq_W [CharZero K] (w : List ι) (s : ℕ) (hs : s < 2) :
    (1 / 24 : K) * (((List.range w.length).filter (· % 2 = s)).map fun j =>
      wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
        QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2)
          (w.rotate j)).sum =
      quarticSourceTreeSum G P (curr G) (negCurrent G) s (w.map k) := by
  rw [quarticSourceTreeSum_map_eq_canon G k P _ _ w s hs, sum_filter_eq_sum_ite,
    ← List.sum_map_mul_left]
  have hj : ∀ j ∈ List.range w.length,
      (1 / 24 : K) * (if decide (j % 2 = s) = true then
        wc ((QTDSBlockTrace119.U (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P)) +
          QTDSBlockTrace119.V (currentMap G k) (seriesDeriv (fun i => 2 * G (k i) P))) ^ 2)
            (w.rotate j) else 0) =
      ((ChiralAction.srcSplits (w.rotate j)).map fun p => (1 / 24 : K) * (if j % 2 = s then
        opVertex (p.map fun b => ChiralAction.tBlock G P (b.map k)) *
          polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) p
            (altPattern true p.length) else 0)).sum := by
    intro j _
    by_cases h : j % 2 = s
    · rw [iteT (decide_eq_true h), wc_UV_sq_srcSplits, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [iteT h]
    · rw [iteF (by simpa using h), mul_zero]
      refine (sum_map_eq_zero_of _ fun p _ => ?_).symm
      rw [iteF h, mul_zero]
  refine (congrArg List.sum (List.map_congr_left hj)).trans ?_
  refine (sum_presentations w _).trans (Finset.sum_congr rfl fun c hc => ?_)
  obtain ⟨hodd, heven, h4⟩ := canon_blocks hc
  have hW := wVertex_eq_opSym (c.2.map fun b => ChiralAction.tBlock G P (b.map k))
    (decide (c.1 % 2 = s))
  rw [List.length_map] at hW
  have hterm : ∀ i ∈ Finset.range c.2.length,
      (1 / 24 : K) * (if (c.1 + SourceCyclicTrees.off c.2 i) % 2 = s then
        opVertex ((c.2.rotate i).map fun b => ChiralAction.tBlock G P (b.map k)) *
          polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) (c.2.rotate i)
            (altPattern true (c.2.rotate i).length) else 0) =
      ((1 / 24 : K) * (if altBit (decide (c.1 % 2 = s)) i then
        opVertex ((c.2.map fun b => ChiralAction.tBlock G P (b.map k)).rotate i) else 0)) *
        polProd (fun b => curr G (b.map k)) (fun b => negCurrent G (b.map k)) c.2
          (altPattern (decide (c.1 % 2 = s)) c.2.length) := by
    intro i hi
    have hoff := off_mod_two c.2 hodd (Finset.mem_range.mp hi).le
    have hpar : decide ((c.1 + SourceCyclicTrees.off c.2 i) % 2 = s) =
        altBit (decide (c.1 % 2 = s)) i := by
      rw [show (c.1 + SourceCyclicTrees.off c.2 i) % 2 = (c.1 + i) % 2 by omega]
      exact decide_parity c.1 s hs i
    by_cases hb : altBit (decide (c.1 % 2 = s)) i = true
    · have hcond : (c.1 + SourceCyclicTrees.off c.2 i) % 2 = s :=
        of_decide_eq_true (hpar.trans hb)
      have hpat : altPattern true c.2.length =
          (altPattern (decide (c.1 % 2 = s)) c.2.length).rotate i := by
        rw [altPattern_rotate _ heven, hb]
      rw [iteT hcond, iteT hb, List.length_rotate, hpat,
        polProd_rotate _ _ _ _ (by rw [length_altPattern]), List.map_rotate]
      ring
    · have hb' : altBit (decide (c.1 % 2 = s)) i = false := by simpa using hb
      have hcond : ¬(c.1 + SourceCyclicTrees.off c.2 i) % 2 = s :=
        of_decide_eq_false (hpar.trans hb')
      rw [iteF hcond, iteF hb]
      ring
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← hW]

/-! ## 8. W3: the two parity classes of rotations and the finite source representation -/

/-- **Parity of the rotations.** For either parity class `s < 2`, the sum over the starts
`j ≡ s (mod 2)` of the chiral quartic word coefficient is twice the sum over the canonical
four-block partitions: each such partition has exactly two starts of each parity (its blocks are
odd), and the product of the four `Kcoeff` is invariant under rotation. -/
theorem parity_sum_eq_canon (w : List ι) (s : ℕ) (hs : s < 2) :
    ((List.range w.length).map fun j => if j % 2 = s then
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j) else 0).sum =
      2 * ∑ c ∈ SourceCyclicTrees.canonSet w, (if c.2.length = 4 then
        (c.2.map fun b => CyclicK4Direct.Kcoeff G P (b.map k)).prod else 0) := by
  have hj : ∀ j ∈ List.range w.length, (if j % 2 = s then
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j) else 0) =
      ((ChiralAction.srcSplits (w.rotate j)).map fun p => if j % 2 = s then
        (if p.length = 4 then (p.map fun b => CyclicK4Direct.Kcoeff G P (b.map k)).prod
          else 0) else 0).sum := by
    intro j _
    by_cases h : j % 2 = s
    · rw [iteT h, wc_sourceK_four_srcSplits]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [iteT h]
    · rw [iteF h]
      exact (sum_map_eq_zero_of _ fun p _ => iteF h).symm
  refine (congrArg List.sum (List.map_congr_left hj)).trans ?_
  refine (sum_presentations w _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hodd, heven, h4⟩ := canon_blocks hc
  by_cases hr : c.2.length = 4
  · have hprod : ∀ i, ((c.2.rotate i).map fun b => CyclicK4Direct.Kcoeff G P (b.map k)).prod =
        (c.2.map fun b => CyclicK4Direct.Kcoeff G P (b.map k)).prod := fun i => by
      rw [List.map_rotate, (List.rotate_perm _ _).prod_eq]
    have o1 := off_mod_two c.2 hodd (i := 1) (by omega)
    have o2 := off_mod_two c.2 hodd (i := 2) (by omega)
    have o3 := off_mod_two c.2 hodd (i := 3) (by omega)
    simp only [List.length_rotate, hr, hprod, ↓reduceIte]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, SourceCyclicTrees.off_zero]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [iteF hr, mul_zero]
    exact Finset.sum_eq_zero fun i _ => by simp [hr]

/-- **The two parity classes agree**: the sum over all rotations is twice the sum over either parity
class (`1/48 · all = 1/24 · one class`). No evenness hypothesis is needed: on an odd word both sides
vanish. -/
theorem rotation_sum_eq_two_parity (w : List ι) (s : ℕ) (hs : s < 2) :
    ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j)).sum =
      2 * ((List.range w.length).map fun j => if j % 2 = s then
        wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
          (currentMap G k).RX) ^ 4) (w.rotate j) else 0).sum := by
  have hsplit : ((List.range w.length).map fun j =>
      wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) (w.rotate j)).sum =
      ((List.range w.length).map fun j => if j % 2 = 0 then
        wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
          (currentMap G k).RX) ^ 4) (w.rotate j) else 0).sum +
      ((List.range w.length).map fun j => if j % 2 = 1 then
        wc (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
          (currentMap G k).RX) ^ 4) (w.rotate j) else 0).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
  rw [hsplit, parity_sum_eq_canon G k P w 0 (by norm_num),
    parity_sum_eq_canon G k P w 1 (by norm_num), parity_sum_eq_canon G k P w s hs]
  ring

end

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- **W3: `prop:finite-source` in words.** For every word `w` of pion momenta and either global
alternating assignment `s < 2`, the literal chiral one-source tree sum `eq:alln-action` equals the
quartic source tree sum with the positive current `J_C` and the negative current `J_Q^-`. The word is
realised on the positions `Fin |w|` with `k = w.get` (repeated momenta allowed). No kinematic
hypothesis: both sides use the same totalized currents. -/
theorem finite_source_words [CharZero K] (w : List V) (s : ℕ) (hs : s < 2) :
    ChiralAction.treeSum G P w = quarticSourceTreeSum G P (curr G) (negCurrent G) s w := by
  have h1 := block_operator_eq_treeSum G w.get P (List.finRange w.length)
  rw [List.map_get_finRange, UV_rotation_sum_eq, rotation_sum_eq_two_parity G w.get P _ s hs,
    List.length_finRange] at h1
  have h2 := quartic_operator_eq_W G w.get P (List.finRange w.length) s hs
  rw [List.map_get_finRange, sum_filter_eq_sum_ite, UV_sq_eq_sourceK_pow_four,
    List.length_finRange] at h2
  simp only [decide_eq_true_eq] at h2
  rw [← h1, ← h2]
  ring

end

/-! ## 9. W4: the quartic currents of the literal quartic action (component 238) -/

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **W4: `prop:finite-source` with the quartic currents of `L_Q`.** For a symmetric metric `g`, a
nonzero Fourier factor `im`, massless letters and nonvanishing propagators on the odd cyclic infixes
of length `≥ 3` (the domain of component 134/238), the literal chiral one-source tree sum equals the
quartic source tree sum whose currents are the Berends–Giele currents built from the ordered
couplings of `L_Q = Tr[∂X ∂B] + Tr[∂X B ∂X B]` (238 `quarticCurrents`), for either global alternating
assignment. Route: W3, locality of the tree sum, 238 `quarticCurrents_eq_cyclic`. -/
theorem finite_source [CharZero K] {g : Matrix ι ι K} (hg : g.IsSymm) {im : K} (him : im ≠ 0)
    (P : ι → K) (w : List (ι → K))
    (hmass : ∀ v ∈ w, Matrix.toBilin' g v v = 0)
    (hprop : ∀ j : ℕ, ∀ u : List (ι → K), u <:+: w.rotate j → 3 ≤ u.length →
      u.length % 2 = 1 → prop (Matrix.toBilin' g) u ≠ 0)
    (s : ℕ) (hs : s < 2) :
    ChiralAction.treeSum (Matrix.toBilin' g) P w =
      quarticSourceTreeSum (Matrix.toBilin' g) P
        (fun u => (QTDSQuarticAction238.quarticCurrents g im u).1)
        (fun u => (QTDSQuarticAction238.quarticCurrents g im u).2) s w := by
  rw [finite_source_words (Matrix.toBilin' g) P w s hs]
  refine quarticSourceTreeSum_congr _ _ _ _ _ _ _ _ fun j _ u hu => ?_
  rw [QTDSQuarticAction238.quarticCurrents_eq_cyclic hg him w hmass hprop j u hu]
  exact ⟨rfl, rfl⟩

end

end YMEYM.QTDSQuarticTreeSum237
