import YMEYM.CayleyRowBCJ152
import YMEYM.HardCutResidueFormula229
import YMEYM.ActualPeriodRegular138
import YMEYM.BGIntervalLocality172
import YMEYM.ActualPeriodCutPath146
import YMEYM.ActualPeriodAnchorExtension151
import YMEYM.PhysicalMassDictionary160

/-!
# 233 — KLT cut annihilation (N1) of the literal 029 period kernel, and N2(a)

**N1.** The literal 029 KLT kernel `DiskPeriodBG.Smat n s γ δ = - SrecAux s γ.reverse δ`
annihilates the cut vector of an odd on-shell hard block `T`: for every word `γ` and every position
of the block inside the column word,

  `Σ_{τ ∈ T.permutations'} Smat n s γ (L ++ τ ++ R) · numer(τ) = 0`,

where `numer(τ) = CayleyTrees.numer B (τ.map k)` is the actual Cayley numerator of the block and
`s` agrees with the Mandelstam table `2 B(k a, k b)` on pairs of distinct block labels. The block
is on shell (`prop B (T.map k) = 0`, i.e. `s_T = 0`), its legs are null, and its proper odd
sub-channels are regular (exactly the hypotheses of the frozen 152/153 Cayley theorems). The
transposed orientation (`Smat (L ++ τ ++ R) γ`, `γ` a permutation of the column word) and the
anchored position (`1 ∈ T`: the block is the prefix `1 :: τ` of the root-last word, only the
orderings starting with `1` occur) are proved as well (sections D–G).

Route. Unfold `SrecAux` letter by letter. Letters of `L`, of `R` and letters absent from the column
contribute factors independent of the block order (a sum over all of `τ` is permutation
invariant). The first processed letter `j ∈ T` contributes `x + Σ_{b before j in τ} s_{bj}`, while
the remaining kernel depends only on `τ.erase j`; summing over the insertion positions of `j`
gives `x · (U(1) shuffle zero, 153) + (fundamental BCJ, 152) = 0`. The transposed orientation
follows from the symmetry `Srec s A B = Srec s B A` for permutations without repetition, proved
here from a right-recursion lemma.

**N2(a)** (sections H–J). For the **actual** period `per₀ = actualPeriod K n s₀` (081/083) and a
row `β` on which no permutation of `T` is a contiguous block of the domain word
`1 :: β ++ [n - 1]`, `Σ_τ per₀ β (L ++ τ ++ R) · numer(τ) = 0` (and the anchored analogue). Route:
an interval-only identification `actualPeriod = P2BG` on rows whose proper domain intervals are
regular (138 + 172 + 083 along a constructed path), applied over `LaurentSeries K` along a
constructed path that stays on the cut and regularizes every other interval, then specialized
(083). At the 229 endpoint the only regularity used is 223's `HardGenericExcept`; the full hard
word may be on shell (`P² = 0`).

Scope. Author-side development, not accepted. No paper statement is proved here. The `P2BG`/`ZS`
statements of section G are about the literal (totalized) 029 matrices at the given table; the
actual-period statements are those of sections I and J. N2(b), N3, N4, node D2
(`NonCyclicCutVanishing`) and 031 `hres` are not proved here. Theorem 1 of the paper remains open.
-/

set_option autoImplicit false

namespace YMEYM.KLTCutAnnihilation233

open DiskPeriodBG CayleyRowIdentity DiskShufflePrimitive DiskWeightedInsertion
open ActualCayleyPrimitive153 CayleyRowBCJ152

noncomputable section

/-! ### A. List combinatorics -/

section

variable {α : Type*} {M : Type*} [AddCommMonoid M]

/-- Summing over the insertions `permutations'Aux j τ` is summing over the cuts of `τ`. -/
theorem sum_insertions_eq_cuts (j : α) : ∀ (τ : List α) (F : List α → M),
    ((List.permutations'Aux j τ).map F).sum = ((cuts τ).map fun p => F (p.1 ++ j :: p.2)).sum
  | [], F => by simp [cuts_nil]
  | y :: ys, F => by
    have ih := sum_insertions_eq_cuts j ys (fun w => F (y :: w))
    simp only [List.permutations'Aux, cuts_cons, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, List.nil_append, List.cons_append]
    rw [ih]

/-- The sum of a function over a `flatMap`. -/
theorem sum_map_flatMap {β γ : Type*} (l : List β) (f : β → List γ) (F : γ → M) :
    ((l.flatMap f).map F).sum = (l.map fun b => ((f b).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- `permutations'` of `j :: l`, summed: insert `j` into every permutation of `l`. -/
theorem sum_permutations_cons (F : List α → M) (j : α) (l : List α) :
    ((j :: l).permutations'.map F).sum =
      (l.permutations'.map fun τ => ((cuts τ).map fun p => F (p.1 ++ j :: p.2)).sum).sum := by
  change ((l.permutations'.flatMap (List.permutations'Aux j)).map F).sum = _
  rw [sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  intro τ _
  exact sum_insertions_eq_cuts j τ F

/-- Summing over the permutations of `T` = inserting a chosen letter `j ∈ T` into every
permutation of `T.erase j`. -/
theorem sum_permutations_of_mem [DecidableEq α] (F : List α → M) {j : α} {T : List α}
    (hj : j ∈ T) :
    (T.permutations'.map F).sum =
      ((T.erase j).permutations'.map fun τ => ((cuts τ).map fun p => F (p.1 ++ j :: p.2)).sum).sum := by
  rw [(((List.perm_cons_erase hj).permutations').map F).sum_eq]
  exact sum_permutations_cons F j (T.erase j)

/-- The first occurrence of a letter splits a word. -/
theorem exists_first_split [DecidableEq α] {j : α} :
    ∀ {L : List α}, j ∈ L → ∃ P S : List α, L = P ++ j :: S ∧ j ∉ P
  | [], h => by simp at h
  | a :: L, h => by
    by_cases ha : a = j
    · exact ⟨[], L, by simp [ha], by simp⟩
    · have hL : j ∈ L := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨P, S, rfl, hP⟩ := exists_first_split hL
      exact ⟨a :: P, S, rfl, by simp [hP, Ne.symm ha]⟩

theorem idxOf_append_cons [DecidableEq α] {j : α} {P : List α} (S : List α) (hj : j ∉ P) :
    (P ++ j :: S).idxOf j = P.length := by
  rw [List.idxOf_append]
  simp only [hj, ↓reduceIte, List.idxOf_cons_self, zero_add]

theorem take_idxOf_append_cons [DecidableEq α] {j : α} {P : List α} (S : List α) (hj : j ∉ P) :
    (P ++ j :: S).take ((P ++ j :: S).idxOf j) = P := by
  rw [idxOf_append_cons S hj]
  exact List.take_left

theorem erase_append_cons [DecidableEq α] {j : α} {P : List α} (S : List α) (hj : j ∉ P) :
    (P ++ j :: S).erase j = P ++ S := by
  rw [List.erase_append_right _ hj, List.erase_cons_head]

/-- Exchange of two finite list sums. -/
theorem sum_comm_lists {β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_map_add]

end

/-! ### B. One step of the literal 029 recursion `SrecAux` -/

section

variable {K : Type*} [Field K]

/-- One step of `SrecAux` at the first occurrence of the processed letter. -/
theorem srecAux_cons_append (s : ℕ → ℕ → K) (j : ℕ) (t P S : List ℕ) (hj : j ∉ P) :
    SrecAux s (j :: t) (P ++ j :: S) =
      (sp s 1 j + (P.map fun b => sp s b j).sum) * SrecAux s t (P ++ S) := by
  have hmem : j ∈ P ++ j :: S := by simp
  rw [SrecAux]
  simp only [hmem, ↓reduceIte]
  rw [take_idxOf_append_cons S hj, erase_append_cons S hj]

/-- A processed letter absent from the second word kills `SrecAux`. -/
theorem srecAux_cons_of_not_mem (s : ℕ → ℕ → K) (j : ℕ) (t Bw : List ℕ) (hj : j ∉ Bw) :
    SrecAux s (j :: t) Bw = 0 := by
  rw [SrecAux]
  simp only [hj, ↓reduceIte]

/-- Local copy of the private 152 lemma `insert_cuts_generic` (049 `insert` in cut form). -/
theorem insert_eq_cuts {β : Type*} (x : β) (f : List β → K) (τ : List β) :
    DiskWeightedInsertion.insert x f τ = ((cuts τ).map fun p => f (p.1 ++ x :: p.2)).sum := by
  induction τ generalizing f with
  | nil => simp [DiskWeightedInsertion.insert, cuts_nil]
  | cons b τ ih =>
    simp only [DiskWeightedInsertion.insert, cuts_cons, List.map_cons, List.sum_cons,
      List.map_map, List.nil_append, List.cons_append, Function.comp_def]
    rw [ih]

/-- `Srec` of a word with a last letter: that letter is processed first. -/
theorem srec_append_singleton (s : ℕ → ℕ → K) (A : List ℕ) (x : ℕ) (Bw : List ℕ) :
    Srec s (A ++ [x]) Bw = SrecAux s (x :: A.reverse) Bw := by
  simp [Srec, List.reverse_append]

end

/-! ### C. The two insertion zeros of the on-shell Cayley block (153 U(1), 152 BCJ) -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- The vector-form regularity of proper odd sub-channels (the 152 form) implies the label form
(the 153 form). -/
theorem label_regular (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0) :
    ∀ c : List ℕ, c.Subperm T → 3 ≤ c.length → c.length < T.length → c.length % 2 = 1 →
      CayleyTrees.prop B (c.map k) ≠ 0 := by
  intro c hc hc3 hcl hco
  obtain ⟨R, hp, hs⟩ := hc
  exact hr (c.map k) ⟨R.map k, hp.map k, hs.map k⟩ (by simpa using hc3) (by simpa using hcl)
    (by simpa using hco)

/-- **U(1) zero.** Inserting a block letter `j` at every position of a permutation `τ` of the
other block letters and summing the actual Cayley numerators gives zero on the block cut. -/
theorem insertion_sum_zero (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    {j : ℕ} (hj : j ∈ T) {τ : List ℕ} (hτ : τ.Perm (T.erase j)) :
    ((cuts τ).map fun p => CayleyTrees.numer B ((p.1 ++ j :: p.2).map k)).sum = 0 := by
  have hlen : τ.length + 1 = T.length := by
    rw [hτ.length_eq, List.length_erase_of_mem hj]
    omega
  have hτne : τ ≠ [] := by
    intro h
    rw [h] at hlen
    simp only [List.length_nil, zero_add] at hlen
    omega
  have hperm : ([j] ++ τ).Perm T := (hτ.cons j).trans (List.perm_cons_erase hj).symm
  have h1 : ((cuts τ).map fun p => CayleyTrees.numer B ((p.1 ++ j :: p.2).map k)).sum =
      shuffleSum (fun w => CayleyTrees.numer B (w.map k)) [j] τ := by
    rw [← insert_eq_shuffle, insert_eq_cuts]
  rw [h1]
  exact numerator_shuffle_zero_nat B k hsymm T hnd h3 ho hn hz (label_regular B k T hr) [j] τ
    (by simp) hτne hperm

/-- **Fundamental BCJ zero.** The same insertion sum weighted by the prefix Mandelstam sum
`Σ_{b before j} s_{bj}` vanishes on the block cut (152 `actual_cayley_weighted_BCJ`). -/
theorem insertion_weighted_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    {j : ℕ} (hj : j ∈ T) {τ : List ℕ} (hτ : τ.Perm (T.erase j)) :
    ((cuts τ).map fun p => (p.1.map fun b => sp s b j).sum *
      CayleyTrees.numer B ((p.1 ++ j :: p.2).map k)).sum = 0 := by
  have hbcj := actual_cayley_weighted_BCJ B k T τ j hsymm hnd h3 ho hj hτ hn hz hr
  rw [weighted_cuts_generic] at hbcj
  refine Eq.trans ?_ hbcj
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hcut : p.1 ++ p.2 = τ := mem_cuts.mp hp
  have hsub : ∀ b ∈ p.1, b ∈ T ∧ b ≠ j := by
    intro b hb
    have hbτ : b ∈ τ := by
      rw [← hcut]
      exact List.mem_append_left _ hb
    have hbe : b ∈ T.erase j := hτ.subset hbτ
    exact ⟨(hnd.mem_erase_iff.mp hbe).2, (hnd.mem_erase_iff.mp hbe).1⟩
  have hw : (p.1.map fun b => sp s b j).sum = (p.1.map fun i => 2 * B (k i) (k j)).sum := by
    congr 1
    apply List.map_congr_left
    intro b hb
    exact hs b (hsub b hb).1 j hj (hsub b hb).2
  have hτ' : (p.1 ++ p.2).Perm (T.erase j) := by
    rw [hcut]
    exact hτ
  have hsupp : (p.1 ++ j :: p.2).Perm T :=
    List.perm_middle.trans ((hτ'.cons j).trans (List.perm_cons_erase hj).symm)
  rw [hw, maskedNumer_on_support B k T _ hsupp]

end

/-! ### D. S1: the block sum of the literal recursion kernel vanishes on the cut -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- **S1, abstract form.** The block sum of the literal 029 recursion `SrecAux s A` over the column
words `L ++ τ ++ R` (`τ` running over the permutations of `T`) vanishes for **every** processed word
`A` and every `L`, `R`, as soon as the block function `N` satisfies the two insertion zeros: the
U(1) zero and the fundamental BCJ zero with the weights `sp s b j` of the table itself. -/
theorem srecAux_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K) (T : List ℕ)
    (hnd : T.Nodup) (hT : T ≠ [])
    (hU : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => N (p.1 ++ j :: p.2)).sum = 0)
    (hW : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => (p.1.map fun b => sp s b j).sum * N (p.1 ++ j :: p.2)).sum = 0) :
    ∀ A L R : List ℕ,
      (T.permutations'.map fun τ => SrecAux s A (L ++ τ ++ R) * N τ).sum = 0 := by
  intro A
  induction A with
  | nil =>
    intro L R
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil T hT
    simp only [SrecAux, one_mul]
    rw [sum_permutations_of_mem _ hj]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    exact hU j hj τ (List.mem_permutations'.mp hτ)
  | cons j t ih =>
    intro L R
    by_cases hjL : j ∈ L
    · -- the processed letter sits in the left part: the factor does not see the block
      obtain ⟨P, S, rfl, hjP⟩ := exists_first_split hjL
      have hstep : ∀ τ ∈ T.permutations',
          SrecAux s (j :: t) (P ++ j :: S ++ τ ++ R) * N τ =
            (sp s 1 j + (P.map fun b => sp s b j).sum) *
              (SrecAux s t (P ++ S ++ τ ++ R) * N τ) := by
        intro τ _
        have e1 : P ++ j :: S ++ τ ++ R = P ++ j :: (S ++ τ ++ R) := by simp
        have e2 : P ++ (S ++ τ ++ R) = P ++ S ++ τ ++ R := by simp
        rw [e1, srecAux_cons_append s j t P _ hjP, e2, mul_assoc]
      refine Eq.trans (congrArg List.sum (List.map_congr_left hstep)) ?_
      rw [List.sum_map_mul_left, ih (P ++ S) R, mul_zero]
    · by_cases hjT : j ∈ T
      · -- the first block letter processed: U(1) + fundamental BCJ
        rw [sum_permutations_of_mem _ hjT]
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
        have hτp : τ.Perm (T.erase j) := List.mem_permutations'.mp hτ
        have hjτ : j ∉ τ := fun h => List.Nodup.not_mem_erase hnd (hτp.subset h)
        have hterm : ∀ p ∈ cuts τ,
            SrecAux s (j :: t) (L ++ (p.1 ++ j :: p.2) ++ R) *
                N (p.1 ++ j :: p.2) =
              SrecAux s t (L ++ τ ++ R) *
                  ((sp s 1 j + (L.map fun b => sp s b j).sum) *
                    N (p.1 ++ j :: p.2)) +
                SrecAux s t (L ++ τ ++ R) *
                  ((p.1.map fun b => sp s b j).sum *
                    N (p.1 ++ j :: p.2)) := by
          intro p hp
          have hcut : p.1 ++ p.2 = τ := mem_cuts.mp hp
          have hjp : j ∉ L ++ p.1 := by
            simp only [List.mem_append, not_or]
            refine ⟨hjL, fun h => hjτ ?_⟩
            rw [← hcut]
            exact List.mem_append_left _ h
          have e1 : L ++ (p.1 ++ j :: p.2) ++ R = (L ++ p.1) ++ j :: (p.2 ++ R) := by simp
          have e2 : (L ++ p.1) ++ (p.2 ++ R) = L ++ τ ++ R := by
            rw [← hcut]
            simp
          rw [e1, srecAux_cons_append s j t _ _ hjp, e2, List.map_append, List.sum_append]
          ring
        refine Eq.trans (congrArg List.sum (List.map_congr_left hterm)) ?_
        rw [sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left,
          hU j hjT τ hτp,
          hW j hjT τ hτp]
        ring
      · by_cases hjR : j ∈ R
        · -- the processed letter sits in the right part: the factor sees all of the block
          obtain ⟨P, S, rfl, hjP⟩ := exists_first_split hjR
          have hstep : ∀ τ ∈ T.permutations',
              SrecAux s (j :: t) (L ++ τ ++ (P ++ j :: S)) * N τ =
                (sp s 1 j + ((L ++ T ++ P).map fun b => sp s b j).sum) *
                  (SrecAux s t (L ++ τ ++ (P ++ S)) * N τ) := by
            intro τ hτ
            have hτp : τ.Perm T := List.mem_permutations'.mp hτ
            have hjτ : j ∉ τ := fun h => hjT (hτp.subset h)
            have hj' : j ∉ L ++ τ ++ P := by
              simp only [List.mem_append, not_or]
              exact ⟨⟨hjL, hjτ⟩, hjP⟩
            have e1 : L ++ τ ++ (P ++ j :: S) = (L ++ τ ++ P) ++ j :: S := by simp
            have e2 : (L ++ τ ++ P) ++ S = L ++ τ ++ (P ++ S) := by simp
            have hsum : ((L ++ τ ++ P).map fun b => sp s b j).sum =
                ((L ++ T ++ P).map fun b => sp s b j).sum :=
              (((hτp.append_left L).append_right P).map _).sum_eq
            rw [e1, srecAux_cons_append s j t _ _ hj', e2, hsum, mul_assoc]
          refine Eq.trans (congrArg List.sum (List.map_congr_left hstep)) ?_
          rw [List.sum_map_mul_left, ih L (P ++ S), mul_zero]
        · -- the processed letter is absent from the column word: every term is zero
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
          have hτp : τ.Perm T := List.mem_permutations'.mp hτ
          have hjB : j ∉ L ++ τ ++ R := by
            simp only [List.mem_append, not_or]
            exact ⟨⟨hjL, fun h => hjT (hτp.subset h)⟩, hjR⟩
          rw [srecAux_cons_of_not_mem s j t _ hjB, zero_mul]


/-- **S1 (recursion kernel).** For an odd, null, on-shell block `T` with regular proper odd
sub-channels and a table `s` that is the Mandelstam table `2 B(k a, k b)` on pairs of distinct
block labels, the block sum of the literal 029 recursion `SrecAux s A` over the column words
`L ++ τ ++ R` (`τ` running over the permutations of `T`) vanishes, for **every** processed word
`A` and every `L`, `R`. -/
theorem srecAux_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b)) :
    ∀ A L R : List ℕ,
      (T.permutations'.map fun τ =>
        SrecAux s A (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have hT : T ≠ [] := by
    intro h
    rw [h] at h3
    simp at h3
  exact srecAux_block_sum_eq_zero_of_insertion s (fun τ => CayleyTrees.numer B (τ.map k)) T hnd hT
    (fun j hj τ hτ => insertion_sum_zero B k T hsymm hnd h3 ho hn hz hr hj hτ)
    (fun j hj τ hτ => insertion_weighted_zero s B k T hsymm hnd h3 ho hn hz hr hs hj hτ)

omit [CharZero K] in
/-- **S1 for the 029 `Smat`, abstract form** (column orientation). -/
theorem smat_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K) (T : List ℕ)
    (hnd : T.Nodup) (hT : T ≠ [])
    (hU : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => N (p.1 ++ j :: p.2)).sum = 0)
    (hW : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => (p.1.map fun b => sp s b j).sum * N (p.1 ++ j :: p.2)).sum = 0)
    (n : ℕ) (γ L R : List ℕ) :
    (T.permutations'.map fun τ => Smat n s γ (L ++ τ ++ R) * N τ).sum = 0 := by
  have h := srecAux_block_sum_eq_zero_of_insertion s N T hnd hT hU hW γ.reverse L R
  have e : ∀ τ ∈ T.permutations', Smat n s γ (L ++ τ ++ R) * N τ =
      (-1 : K) * (SrecAux s γ.reverse (L ++ τ ++ R) * N τ) := by
    intro τ _
    simp only [Smat, Srec]
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [List.sum_map_mul_left, h, mul_zero]

/-- **S1 (029 `Smat`, column orientation).** `Σ_τ Smat n s γ (L ++ τ ++ R) · numer(τ) = 0`
for every word `γ` and every `L`, `R`. -/
theorem smat_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (n : ℕ) (γ L R : List ℕ) :
    (T.permutations'.map fun τ =>
      Smat n s γ (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have h := srecAux_block_sum_eq_zero s B k T hsymm hnd h3 ho hn hz hr hs γ.reverse L R
  have e : ∀ τ ∈ T.permutations',
      Smat n s γ (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k) =
        (-1 : K) * (SrecAux s γ.reverse (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k)) := by
    intro τ _
    simp only [Smat, Srec]
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [List.sum_map_mul_left, h, mul_zero]

end

/-! ### E. Symmetry of the literal KLT recursion and the transposed orientation -/

section

variable {K : Type*} [Field K]

/-- **Right recursion.** For a word `A` without repetition that permutes `Bp ++ [y]`, the last
letter `y` of the second word can be peeled off: its factor is `sp s 1 y` plus the Mandelstam sum
over the letters preceding `y` in `A`. -/
theorem srec_right_step (s : ℕ → ℕ → K) : ∀ (A Bp : List ℕ) (y : ℕ),
    A.Perm (Bp ++ [y]) → A.Nodup →
      Srec s A (Bp ++ [y]) =
        (sp s 1 y + ((A.take (A.idxOf y)).map fun b => sp s b y).sum) * Srec s (A.erase y) Bp := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro Bp y hp _
    have := hp.length_eq
    simp at this
  | append_singleton A x ih =>
    intro Bp y hp hnd
    have hnd' : (x :: A).Nodup := List.nodup_append_comm.mp hnd
    have hxA : x ∉ A := (List.nodup_cons.mp hnd').1
    have hA : A.Nodup := (List.nodup_cons.mp hnd').2
    have hndB : (Bp ++ [y]).Nodup := hp.nodup_iff.mp hnd
    rw [srec_append_singleton]
    by_cases hxy : x = y
    · subst hxy
      have hxBp : x ∉ Bp := by
        have h := List.nodup_append_comm.mp hndB
        exact (List.nodup_cons.mp h).1
      have hABp : A.Perm Bp := (List.perm_append_right_iff [x]).mp hp
      rw [srecAux_cons_append s x A.reverse Bp [] hxBp,
        take_idxOf_append_cons [] hxA, erase_append_cons [] hxA, List.append_nil, List.append_nil]
      have hsum : (Bp.map fun b => sp s b x).sum = (A.map fun b => sp s b x).sum :=
        (hABp.map _).sum_eq.symm
      rw [hsum]
      rfl
    · -- `x ≠ y`: `x ∈ Bp`, `y ∈ A`
      have hxB : x ∈ Bp := by
        have hx : x ∈ Bp ++ [y] := hp.subset (by simp)
        rcases List.mem_append.mp hx with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hxy
      have hyA : y ∈ A := by
        have hy : y ∈ A ++ [x] := hp.symm.subset (by simp)
        rcases List.mem_append.mp hy with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm hxy
      obtain ⟨P, S, rfl, hxP⟩ := exists_first_split hxB
      -- left side: process `x` first
      have e1 : P ++ x :: S ++ [y] = P ++ x :: (S ++ [y]) := by simp
      rw [e1, srecAux_cons_append s x A.reverse P _ hxP]
      have hperm' : A.Perm (P ++ S ++ [y]) := by
        have h1 : (A ++ [x]).Perm ((P ++ S ++ [y]) ++ [x]) := by
          refine hp.trans ?_
          have h2 : P ++ x :: S ++ [y] = P ++ x :: (S ++ [y]) := by simp
          rw [h2]
          refine List.perm_middle.trans ?_
          have h3 : P ++ (S ++ [y]) = P ++ S ++ [y] := by simp
          rw [h3]
          exact (List.perm_append_singleton x (P ++ S ++ [y])).symm
        exact (List.perm_append_right_iff [x]).mp h1
      have hih := ih (P ++ S) y hperm' hA
      have e2 : P ++ (S ++ [y]) = P ++ S ++ [y] := by simp
      rw [e2]
      change (sp s 1 x + (P.map fun b => sp s b x).sum) * Srec s A (P ++ S ++ [y]) = _
      rw [hih]
      -- right side: `y ∈ A`, so the prefix and the erasure only see `A`
      have hidx : (A ++ [x]).idxOf y = A.idxOf y := by
        rw [List.idxOf_append]
        simp only [hyA, ↓reduceIte]
      have hle : A.idxOf y ≤ A.length := le_of_lt (List.idxOf_lt_length_of_mem hyA)
      have htake : (A ++ [x]).take (A.idxOf y) = A.take (A.idxOf y) :=
        List.take_append_of_le_length hle
      have herase : (A ++ [x]).erase y = A.erase y ++ [x] := List.erase_append_left _ hyA
      rw [hidx, htake, herase, srec_append_singleton]
      rw [srecAux_cons_append s x (A.erase y).reverse P S hxP]
      simp only [Srec]
      ring

/-- **Symmetry of the literal KLT recursion** on words without repetition that permute each
other: `Srec s A Bw = Srec s Bw A`. -/
theorem srec_symm (s : ℕ → ℕ → K) : ∀ (Bw A : List ℕ), A.Perm Bw → A.Nodup →
    Srec s A Bw = Srec s Bw A := by
  intro Bw
  induction Bw using List.reverseRecOn with
  | nil =>
    intro A hp _
    rw [List.perm_nil.mp hp]
  | append_singleton Bp y ih =>
    intro A hp hnd
    have hyA : y ∈ A := hp.symm.subset (by simp)
    obtain ⟨P, S, rfl, hyP⟩ := exists_first_split hyA
    rw [srec_right_step s _ Bp y hp hnd, take_idxOf_append_cons S hyP, erase_append_cons S hyP,
      srec_append_singleton, srecAux_cons_append s y Bp.reverse P S hyP]
    have hPS : (P ++ S).Perm Bp := by
      have h1 : (y :: (P ++ S)).Perm (y :: Bp) :=
        (List.perm_middle.symm.trans hp).trans (List.perm_append_singleton y Bp)
      exact (List.perm_cons y).mp h1
    have hndPS : (P ++ S).Nodup := by
      have h1 : (y :: (P ++ S)).Nodup := (List.perm_middle.nodup_iff).mp hnd
      exact (List.nodup_cons.mp h1).2
    rw [ih (P ++ S) hPS hndPS]
    rfl

variable [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **S1 (029 `Smat`, transposed orientation).** For a column word `γ` permuting
`L ++ T ++ R` (no repeated letter): `Σ_τ Smat n s (L ++ τ ++ R) γ · numer(τ) = 0`. -/
theorem smat_block_sum_eq_zero_transposed (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (n : ℕ) (γ L R : List ℕ) (hLTR : (L ++ T ++ R).Nodup) (hγ : γ.Perm (L ++ T ++ R)) :
    (T.permutations'.map fun τ =>
      Smat n s (L ++ τ ++ R) γ * CayleyTrees.numer B (τ.map k)).sum = 0 := by
  refine Eq.trans ?_ (smat_block_sum_eq_zero s B k T hsymm hnd h3 ho hn hz hr hs n γ L R)
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτp : τ.Perm T := List.mem_permutations'.mp hτ
  have hp : (L ++ τ ++ R).Perm (L ++ T ++ R) := (hτp.append_left L).append_right R
  have hsw : Srec s (L ++ τ ++ R) γ = Srec s γ (L ++ τ ++ R) :=
    srec_symm s γ (L ++ τ ++ R) (hp.trans hγ.symm) (hp.nodup_iff.mpr hLTR)
  simp only [Smat, hsw]

end

/-! ### E2. The anchored block: `1 ∈ T`, the block is the prefix of the root-last word

If the anchor `1` belongs to the block, a contiguous occurrence of the block in the root-last word
`1 :: r ++ [n - 1]` is its prefix: the block ordering is `1 :: τ` with `τ` a permutation of
`T.erase 1`, and the column word is `τ ++ R`. Only block orderings starting with `1` occur. The
recursion factor `sp s 1 j + Σ_{b before j} sp s b j` now reads the anchored prefix `1 :: p₁`, and
the first processed block letter `j ≠ 1` produces the fundamental BCJ sum of inserting `j` into
`1 :: σ` (the insertion in front of `1` has weight `0`). There is no U(1) term; instead the
processed word must contain a block letter other than `1` (for the empty processed word the sum is
`Σ_σ numer(1 :: σ)`, which does not vanish in general). -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Anchored BCJ zero.** Inserting `j` at every position after the anchor `1` of `1 :: σ`, with
the anchored prefix weight `sp s 1 j + Σ_{b ∈ p₁} sp s b j`, gives zero on the block cut. -/
theorem anchored_insertion_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    {j : ℕ} (hj : j ∈ T) {σ : List ℕ} (hσ : (1 :: σ).Perm (T.erase j)) :
    ((cuts σ).map fun p => (sp s 1 j + (p.1.map fun b => sp s b j).sum) *
      CayleyTrees.numer B ((1 :: (p.1 ++ j :: p.2)).map k)).sum = 0 := by
  have h := insertion_weighted_zero s B k T hsymm hnd h3 ho hn hz hr hs hj hσ
  rw [cuts_cons, List.map_cons, List.sum_cons, List.map_map] at h
  simp only [List.map_nil, List.sum_nil, zero_mul, zero_add] at h
  refine Eq.trans ?_ h
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, List.map_cons, List.sum_cons, List.cons_append]

omit [CharZero K] in
/-- **S1, anchored block, abstract form.** For `1 ∈ T` and a processed word `A` containing a block
letter other than `1`, the anchored block sum vanishes as soon as `N` satisfies the anchored
fundamental BCJ zero (insertion of `j` after the anchor, weight `sp s 1 j + Σ_{b ∈ p₁} sp s b j`). -/
theorem srecAux_anchored_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K)
    (T : List ℕ) (hnd : T.Nodup) (h1 : 1 ∈ T)
    (hW : ∀ j ∈ T, j ≠ 1 → ∀ σ : List ℕ, (1 :: σ).Perm (T.erase j) →
      ((cuts σ).map fun p => (sp s 1 j + (p.1.map fun b => sp s b j).sum) *
        N (1 :: (p.1 ++ j :: p.2))).sum = 0) :
    ∀ A R : List ℕ, (∃ j ∈ A, j ∈ T ∧ j ≠ 1) →
      ((T.erase 1).permutations'.map fun τ => SrecAux s A (τ ++ R) * N (1 :: τ)).sum = 0 := by
  have hndE : (T.erase 1).Nodup := hnd.erase 1
  intro A
  induction A with
  | nil =>
    intro R h
    obtain ⟨j, hj, _⟩ := h
    simp at hj
  | cons j t ih =>
    intro R hA
    by_cases hjT : j ∈ T ∧ j ≠ 1
    · -- the first block letter other than the anchor: anchored fundamental BCJ
      have hjE : j ∈ T.erase 1 := hnd.mem_erase_iff.mpr ⟨hjT.2, hjT.1⟩
      rw [sum_permutations_of_mem _ hjE]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      have hσp : σ.Perm ((T.erase 1).erase j) := List.mem_permutations'.mp hσ
      have hjσ : j ∉ σ := fun h => List.Nodup.not_mem_erase hndE (hσp.subset h)
      have hterm : ∀ p ∈ cuts σ,
          SrecAux s (j :: t) ((p.1 ++ j :: p.2) ++ R) *
              N (1 :: (p.1 ++ j :: p.2)) =
            SrecAux s t (σ ++ R) *
              ((sp s 1 j + (p.1.map fun b => sp s b j).sum) *
                N (1 :: (p.1 ++ j :: p.2))) := by
        intro p hp
        have hcut : p.1 ++ p.2 = σ := mem_cuts.mp hp
        have hjp : j ∉ p.1 := fun h => hjσ (hcut ▸ List.mem_append_left _ h)
        have e1 : (p.1 ++ j :: p.2) ++ R = p.1 ++ j :: (p.2 ++ R) := by simp
        have e2 : p.1 ++ (p.2 ++ R) = σ ++ R := by
          rw [← hcut]
          simp
        rw [e1, srecAux_cons_append s j t _ _ hjp, e2]
        ring
      refine Eq.trans (congrArg List.sum (List.map_congr_left hterm)) ?_
      rw [List.sum_map_mul_left]
      have h1j : (1 : ℕ) ≠ j := fun h => hjT.2 h.symm
      have h1E : 1 ∈ T.erase j := hnd.mem_erase_iff.mpr ⟨h1j, h1⟩
      have hσ' : (1 :: σ).Perm (T.erase j) := by
        have e : (T.erase 1).erase j = (T.erase j).erase 1 := List.erase_comm 1 j
        rw [e] at hσp
        exact (hσp.cons 1).trans (List.perm_cons_erase h1E).symm
      rw [hW j hjT.1 hjT.2 σ hσ', mul_zero]
    · -- `j` is not a block letter other than `1`
      have hwit : ∃ j' ∈ t, j' ∈ T ∧ j' ≠ 1 := by
        obtain ⟨j', hj', hj'T⟩ := hA
        rcases List.mem_cons.mp hj' with h | h
        · exact absurd (h ▸ hj'T) hjT
        · exact ⟨j', h, hj'T⟩
      have hjτ : ∀ τ ∈ (T.erase 1).permutations', j ∉ τ := by
        intro τ hτ hjτ
        have hjE := (List.mem_permutations'.mp hτ).subset hjτ
        exact hjT ⟨(hnd.mem_erase_iff.mp hjE).2, (hnd.mem_erase_iff.mp hjE).1⟩
      by_cases hjR : j ∈ R
      · -- the processed letter sits in the right part: the factor sees all of the block
        obtain ⟨P, S, rfl, hjP⟩ := exists_first_split hjR
        have hstep : ∀ τ ∈ (T.erase 1).permutations',
            SrecAux s (j :: t) (τ ++ (P ++ j :: S)) * N (1 :: τ) =
              (sp s 1 j + ((T.erase 1 ++ P).map fun b => sp s b j).sum) *
                (SrecAux s t (τ ++ (P ++ S)) * N (1 :: τ)) := by
          intro τ hτ
          have hτp : τ.Perm (T.erase 1) := List.mem_permutations'.mp hτ
          have hj' : j ∉ τ ++ P := by
            simp only [List.mem_append, not_or]
            exact ⟨hjτ τ hτ, hjP⟩
          have e1 : τ ++ (P ++ j :: S) = (τ ++ P) ++ j :: S := by simp
          have e2 : (τ ++ P) ++ S = τ ++ (P ++ S) := by simp
          have hsum : ((τ ++ P).map fun b => sp s b j).sum =
              ((T.erase 1 ++ P).map fun b => sp s b j).sum :=
            ((hτp.append_right P).map _).sum_eq
          rw [e1, srecAux_cons_append s j t _ _ hj', e2, hsum, mul_assoc]
        refine Eq.trans (congrArg List.sum (List.map_congr_left hstep)) ?_
        rw [List.sum_map_mul_left, ih (P ++ S) hwit, mul_zero]
      · -- the processed letter is absent from the column word: every term is zero
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
        have hjB : j ∉ τ ++ R := by
          simp only [List.mem_append, not_or]
          exact ⟨hjτ τ hτ, hjR⟩
        rw [srecAux_cons_of_not_mem s j t _ hjB, zero_mul]


/-- **S1, anchored block (recursion kernel).** For `1 ∈ T` and a processed word `A` containing a
block letter other than `1`, `Σ_{τ ∈ (T.erase 1).permutations'} SrecAux s A (τ ++ R) ·
numer(1 :: τ) = 0`, for every `R`. -/
theorem srecAux_anchored_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (h1 : 1 ∈ T) :
    ∀ A R : List ℕ, (∃ j ∈ A, j ∈ T ∧ j ≠ 1) →
      ((T.erase 1).permutations'.map fun τ =>
        SrecAux s A (τ ++ R) * CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 := by
  exact srecAux_anchored_block_sum_eq_zero_of_insertion s (fun w => CayleyTrees.numer B (w.map k))
    T hnd h1 (fun j hj _ σ hσ => anchored_insertion_zero s B k T hsymm hnd h3 ho hn hz hr hs hj hσ)

omit [CharZero K] in
/-- **S1, anchored block, abstract form for the 029 `Smat`** (column orientation). -/
theorem smat_anchored_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K)
    (T : List ℕ) (hnd : T.Nodup) (h1 : 1 ∈ T)
    (hW : ∀ j ∈ T, j ≠ 1 → ∀ σ : List ℕ, (1 :: σ).Perm (T.erase j) →
      ((cuts σ).map fun p => (sp s 1 j + (p.1.map fun b => sp s b j).sum) *
        N (1 :: (p.1 ++ j :: p.2))).sum = 0)
    (n : ℕ) (γ R : List ℕ) (hγ : ∃ j ∈ γ, j ∈ T ∧ j ≠ 1) :
    ((T.erase 1).permutations'.map fun τ => Smat n s γ (τ ++ R) * N (1 :: τ)).sum = 0 := by
  have hγ' : ∃ j ∈ γ.reverse, j ∈ T ∧ j ≠ 1 := by
    obtain ⟨j, hj, hjT⟩ := hγ
    exact ⟨j, List.mem_reverse.mpr hj, hjT⟩
  have h := srecAux_anchored_block_sum_eq_zero_of_insertion s N T hnd h1 hW γ.reverse R hγ'
  have e : ∀ τ ∈ (T.erase 1).permutations', Smat n s γ (τ ++ R) * N (1 :: τ) =
      (-1 : K) * (SrecAux s γ.reverse (τ ++ R) * N (1 :: τ)) := by
    intro τ _
    simp only [Smat, Srec]
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [List.sum_map_mul_left, h, mul_zero]

/-- **S1, anchored block (029 `Smat`, column orientation).** For `1 ∈ T` and a row word `γ`
containing a block letter other than `1` (every basis column does):
`Σ_{τ ∈ (T.erase 1).permutations'} Smat n s γ (τ ++ R) · numer(1 :: τ) = 0`. -/
theorem smat_anchored_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (h1 : 1 ∈ T) (n : ℕ) (γ R : List ℕ) (hγ : ∃ j ∈ γ, j ∈ T ∧ j ≠ 1) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n s γ (τ ++ R) * CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 := by
  exact smat_anchored_block_sum_eq_zero_of_insertion s (fun w => CayleyTrees.numer B (w.map k)) T
    hnd h1 (fun j hj _ σ hσ => anchored_insertion_zero s B k T hsymm hnd h3 ho hn hz hr hs hj hσ)
    n γ R hγ

/-- A block with at least three letters has a letter other than the anchor. -/
theorem exists_block_letter_ne_one {T : List ℕ} (hnd : T.Nodup) (h3 : 3 ≤ T.length)
    (h1 : 1 ∈ T) : ∃ j ∈ T.erase 1, j ∈ T ∧ j ≠ 1 := by
  have hlen : 2 ≤ (T.erase 1).length := by
    rw [List.length_erase_of_mem h1]
    omega
  have hne : T.erase 1 ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (T.erase 1) hne
  exact ⟨j, hj, (hnd.mem_erase_iff.mp hj).2, (hnd.mem_erase_iff.mp hj).1⟩

/-- **S1, anchored block (029 `Smat`, transposed orientation).** For a word `γ` permuting
`T.erase 1 ++ R` (no repeated letter): `Σ_τ Smat n s (τ ++ R) γ · numer(1 :: τ) = 0`. -/
theorem smat_anchored_block_sum_eq_zero_transposed (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (h1 : 1 ∈ T) (n : ℕ) (γ R : List ℕ) (hTR : (T.erase 1 ++ R).Nodup)
    (hγ : γ.Perm (T.erase 1 ++ R)) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n s (τ ++ R) γ * CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 := by
  have hex : ∃ j ∈ γ, j ∈ T ∧ j ≠ 1 := by
    obtain ⟨j, hj, hjT⟩ := exists_block_letter_ne_one hnd h3 h1
    exact ⟨j, hγ.symm.subset (List.mem_append_left _ hj), hjT⟩
  refine Eq.trans ?_ (smat_anchored_block_sum_eq_zero s B k T hsymm hnd h3 ho hn hz hr hs h1
    n γ R hex)
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτp : τ.Perm (T.erase 1) := List.mem_permutations'.mp hτ
  have hp : (τ ++ R).Perm (T.erase 1 ++ R) := hτp.append_right R
  have hsw : Srec s (τ ++ R) γ = Srec s γ (τ ++ R) :=
    srec_symm s γ (τ ++ R) (hp.trans hγ.symm) (hp.nodup_iff.mpr hTR)
  simp only [Smat, hsw]

end

/-! ### F. The literal 029 Mandelstam table (actual instantiation) -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- The literal 029 table `DiskSource.mandelstam B k P n` equals `2 B(k a, k b)` on pairs of hard
labels (152 `sp_mandelstam_hard`, reoriented with the symmetry of `B`). -/
theorem mandelstam_pair (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp (DiskSource.mandelstam B k P n) a b = 2 * B (k a) (k b) := by
  intro a ha b hb _
  rw [sp_mandelstam_hard B k P n a b hsymm (hTb a ha) (hTb b hb), hsymm (k b) (k a)]

/-- **S1 on the actual table, column orientation.** `s = DiskSource.mandelstam B k P n` (the 029
equal-split table; 229's `s0 G q Q n` is this table for `B = Matrix.toBilin' G`,
`k = fun i => atZero (q i)`, `P = atZero Q`). -/
theorem smat_block_sum_eq_zero_mandelstam (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (γ L R : List ℕ) :
    (T.permutations'.map fun τ =>
      Smat n (DiskSource.mandelstam B k P n) γ (L ++ τ ++ R) *
        CayleyTrees.numer B (τ.map k)).sum = 0 :=
  smat_block_sum_eq_zero _ B k T hsymm hnd h3 ho hn hz hr (mandelstam_pair B k P n T hsymm hTb)
    n γ L R

/-- **S1 on the actual table, transposed orientation.** -/
theorem smat_block_sum_eq_zero_transposed_mandelstam (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (P : V) (n : ℕ) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (γ L R : List ℕ) (hLTR : (L ++ T ++ R).Nodup) (hγ : γ.Perm (L ++ T ++ R)) :
    (T.permutations'.map fun τ =>
      Smat n (DiskSource.mandelstam B k P n) (L ++ τ ++ R) γ *
        CayleyTrees.numer B (τ.map k)).sum = 0 :=
  smat_block_sum_eq_zero_transposed _ B k T hsymm hnd h3 ho hn hz hr
    (mandelstam_pair B k P n T hsymm hTb) n γ L R hLTR hγ

/-- **S1 on the actual table, anchored block, column orientation.** -/
theorem smat_anchored_block_sum_eq_zero_mandelstam (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (n : ℕ) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (h1 : 1 ∈ T) (γ R : List ℕ) (hγ : ∃ j ∈ γ, j ∈ T ∧ j ≠ 1) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n (DiskSource.mandelstam B k P n) γ (τ ++ R) *
        CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 :=
  smat_anchored_block_sum_eq_zero _ B k T hsymm hnd h3 ho hn hz hr
    (mandelstam_pair B k P n T hsymm hTb) h1 n γ R hγ

/-- **S1 on the actual table, anchored block, transposed orientation.** -/
theorem smat_anchored_block_sum_eq_zero_transposed_mandelstam (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (P : V) (n : ℕ) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (h1 : 1 ∈ T) (γ R : List ℕ) (hTR : (T.erase 1 ++ R).Nodup)
    (hγ : γ.Perm (T.erase 1 ++ R)) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n (DiskSource.mandelstam B k P n) (τ ++ R) γ *
        CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 :=
  smat_anchored_block_sum_eq_zero_transposed _ B k T hsymm hnd h3 ho hn hz hr
    (mandelstam_pair B k P n T hsymm hTb) h1 n γ R hTR hγ

end

/-! ### G. Literal contractions with `P2BG = Z2 · Smat` and `ZS = Z0 · Smat` (S2, literal part)

These are statements about the literal 029 matrices **at the given table** `s`, for any block
function with the two insertion zeros (abstract forms) and for the Cayley numerators. At a table on
the cut the literal recursion totalizes the vanishing masses of the domain intervals (`1 / 0 = 0`),
so on such rows `P2BG n s β ·` need not be the actual period `per₀` (081/083 `actualPeriod`); the
statements for the actual period are in section I. -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- `P2BG` block contraction, abstract form: `Σ_τ P2BG n s β (L ++ τ ++ R) · N(τ) = 0` for every
row `β`, for any block function `N` with the two insertion zeros. -/
theorem p2bg_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K) (T : List ℕ)
    (hnd : T.Nodup) (hT : T ≠ [])
    (hU : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => N (p.1 ++ j :: p.2)).sum = 0)
    (hW : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => (p.1.map fun b => sp s b j).sum * N (p.1 ++ j :: p.2)).sum = 0)
    (n : ℕ) (β L R : List ℕ) :
    (T.permutations'.map fun τ => P2BG n s β (L ++ τ ++ R) * N τ).sum = 0 := by
  have e : ∀ τ ∈ T.permutations', P2BG n s β (L ++ τ ++ R) * N τ =
      ((DiskKernelRows.columns n).map fun γ =>
        Z2 n s β γ * (Smat n s γ (L ++ τ ++ R) * N τ)).sum := by
    intro τ _
    unfold P2BG
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro γ _
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [sum_comm_lists]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hx
  rw [List.sum_map_mul_left, smat_block_sum_eq_zero_of_insertion s N T hnd hT hU hW n γ L R,
    mul_zero]

omit [CharZero K] in
/-- Anchored `P2BG` block contraction, abstract form (`1 ∈ T`, block = prefix of the root-last
word): `Σ_τ P2BG n s β (τ ++ R) · N(1 :: τ) = 0`, provided every basis column contains a block
letter other than `1`. -/
theorem p2bg_anchored_block_sum_eq_zero_of_insertion (s : ℕ → ℕ → K) (N : List ℕ → K)
    (T : List ℕ) (hnd : T.Nodup) (h1 : 1 ∈ T)
    (hW : ∀ j ∈ T, j ≠ 1 → ∀ σ : List ℕ, (1 :: σ).Perm (T.erase j) →
      ((cuts σ).map fun p => (sp s 1 j + (p.1.map fun b => sp s b j).sum) *
        N (1 :: (p.1 ++ j :: p.2))).sum = 0)
    (n : ℕ) (β R : List ℕ)
    (hγ : ∀ γ ∈ DiskKernelRows.columns n, ∃ j ∈ γ, j ∈ T ∧ j ≠ 1) :
    ((T.erase 1).permutations'.map fun τ => P2BG n s β (τ ++ R) * N (1 :: τ)).sum = 0 := by
  have e : ∀ τ ∈ (T.erase 1).permutations', P2BG n s β (τ ++ R) * N (1 :: τ) =
      ((DiskKernelRows.columns n).map fun γ =>
        Z2 n s β γ * (Smat n s γ (τ ++ R) * N (1 :: τ))).sum := by
    intro τ _
    unfold P2BG
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro γ _
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [sum_comm_lists]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨γ, hγm, rfl⟩ := List.mem_map.mp hx
  rw [List.sum_map_mul_left,
    smat_anchored_block_sum_eq_zero_of_insertion s N T hnd h1 hW n γ R (hγ γ hγm), mul_zero]

/-- `P2BG` block contraction: `Σ_τ P2BG n s β (L ++ τ ++ R) · numer(τ) = 0` for every row `β`. -/
theorem p2bg_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (n : ℕ) (β L R : List ℕ) :
    (T.permutations'.map fun τ =>
      P2BG n s β (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have hT : T ≠ [] := by
    intro h
    rw [h] at h3
    simp at h3
  exact p2bg_block_sum_eq_zero_of_insertion s (fun τ => CayleyTrees.numer B (τ.map k)) T hnd hT
    (fun j hj τ hτ => insertion_sum_zero B k T hsymm hnd h3 ho hn hz hr hj hτ)
    (fun j hj τ hτ => insertion_weighted_zero s B k T hsymm hnd h3 ho hn hz hr hs hj hτ) n β L R

/-- `ZS` block contraction: `Σ_τ ZS n s β (L ++ τ ++ R) · numer(τ) = 0` for every row `β`. -/
theorem zs_block_sum_eq_zero (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s a b = 2 * B (k a) (k b))
    (n : ℕ) (β L R : List ℕ) :
    (T.permutations'.map fun τ =>
      ZS n s β (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have e : ∀ τ ∈ T.permutations', ZS n s β (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k) =
      ((DiskKernelRows.columns n).map fun γ =>
        Z0 n s β γ * (Smat n s γ (L ++ τ ++ R) * CayleyTrees.numer B (τ.map k))).sum := by
    intro τ _
    unfold ZS
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro γ _
    ring
  refine Eq.trans (congrArg List.sum (List.map_congr_left e)) ?_
  rw [sum_comm_lists]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hx
  rw [List.sum_map_mul_left, smat_block_sum_eq_zero s B k T hsymm hnd h3 ho hn hz hr hs n γ L R,
    mul_zero]

end

/-! ### H. The literal kernel along a power-series path; interval-only period identification

`SrecAux`/`Smat` are polynomials in the table and specialize along every power-series table. A
row `Z2 n s β ·` specializes as soon as the proper intervals of its domain word
`1 :: β ++ [n - 1]` are regular at the endpoint (172). Combined with the 138 identification on a
fully regular Laurent table and the 083 specialization of the actual period, this identifies the
actual period with the literal `P2BG` on every row whose **proper domain intervals** are regular:
non-contiguous sublists of `1 :: β` may vanish (they may not in 138). The regularizing path is
constructed (`s + X · 1`); no path is assumed. -/

section

open CayleySoftRegular BGRightCut140 BGIntervalLocality172

variable {K : Type*} [Field K]

/-- The literal recursion kernel specializes along every power-series table. -/
theorem srecAux_specializes (s : ℕ → ℕ → PowerSeries K) : ∀ A Bw : List ℕ,
    Specializes (SrecAux (laurentTable s) A Bw) (SrecAux (endpointTable s) A Bw)
  | [], Bw => by
    simp only [SrecAux]
    exact specializes_one
  | j :: t, Bw => by
    simp only [SrecAux]
    by_cases hj : j ∈ Bw
    · simp only [hj, ↓reduceIte]
      exact specializes_mul
        (specializes_add (sp_specializes s 1 j)
          (specializes_sum _ _ _ fun b _ => sp_specializes s b j))
        (srecAux_specializes s t (Bw.erase j))
    · simp only [hj, ↓reduceIte]
      exact specializes_zero

/-- The literal 029 KLT kernel specializes along every power-series table. -/
theorem smat_specializes (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (γ δ : List ℕ) :
    Specializes (Smat n (laurentTable s) γ δ) (Smat n (endpointTable s) γ δ) := by
  simp only [Smat, Srec]
  exact specializes_neg (srecAux_specializes s γ.reverse δ)

/-- A literal `Z2` row specializes when the proper intervals of its domain word are regular at the
endpoint (172 `numer_specializes_proper_interval`; the full word is never divided by). -/
theorem z2_specializes (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (β γ : List ℕ)
    (h : ProperIntervalRegular (endpointTable s) (1 :: β ++ [n - 1])) :
    Specializes (Z2 n (laurentTable s) β γ) (Z2 n (endpointTable s) β γ) :=
  (numer_specializes_proper_interval s (1 :: β ++ [n - 1]) ((n - 1) :: 1 :: γ) h).2

/-- A literal `P2BG` row specializes under the same interval regularity. -/
theorem p2bg_specializes (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (β δ : List ℕ)
    (h : ProperIntervalRegular (endpointTable s) (1 :: β ++ [n - 1])) :
    Specializes (P2BG n (laurentTable s) β δ) (P2BG n (endpointTable s) β δ) := by
  unfold P2BG
  exact specializes_sum _ _ _ fun γ _ =>
    specializes_mul (z2_specializes s n β γ h) (smat_specializes s n γ δ)

/-- The rational direction table: `0` on pairs of letters of `T`, `1` on every other pair. -/
def offTable (T : List ℕ) : ℕ → ℕ → ℚ := fun i j => if i ∈ T ∧ j ∈ T then 0 else 1

theorem sp_offTable (T : List ℕ) (a b : ℕ) :
    sp (offTable T) a b = if a ∈ T ∧ b ∈ T then 0 else 1 := by
  unfold sp offTable
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> split <;> simp [ha, hb]

theorem sA_offTable_nonneg (T : List ℕ) : ∀ U : List ℕ, 0 ≤ sA (offTable T) U
  | [] => by simp [sA]
  | a :: t => by
    simp only [sA]
    refine add_nonneg (List.sum_nonneg ?_) (sA_offTable_nonneg T t)
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    rw [sp_offTable]
    split <;> norm_num

/-- The direction table gives positive mass to every word of length `≥ 2` with a letter outside
`T`. -/
theorem sA_offTable_pos (T : List ℕ) : ∀ U : List ℕ, (∃ x ∈ U, x ∉ T) → 2 ≤ U.length →
    0 < sA (offTable T) U
  | [], ⟨_, hx, _⟩, _ => by simp at hx
  | a :: t, ⟨x, hx, hxT⟩, hlen => by
    have hnn : ∀ y ∈ t.map (fun b => sp (offTable T) a b), 0 ≤ y := by
      intro y hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      rw [sp_offTable]
      split <;> norm_num
    have hex : ∃ b ∈ t, sp (offTable T) a b = 1 := by
      by_cases haT : a ∈ T
      · have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd (h ▸ haT) hxT
          · exact h
        exact ⟨x, hxt, by rw [sp_offTable, ite_eq_right (fun h => hxT h.2)]⟩
      · have ht : t ≠ [] := by
          intro h
          subst h
          simp at hlen
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil t ht
        exact ⟨b, hb, by rw [sp_offTable, ite_eq_right (fun h => haT h.1)]⟩
    obtain ⟨b, hb, hsb⟩ := hex
    have hle : sp (offTable T) a b ≤ (t.map fun b => sp (offTable T) a b).sum :=
      List.single_le_sum hnn _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have h0 := sA_offTable_nonneg T t
    simp only [sA]
    linarith

omit [Field K] in
/-- The direction table in a characteristic-zero field: its mass is nonzero on every word of
length `≥ 2` with a letter outside `T`. -/
theorem offTable_mass_ne_zero {F : Type*} [Field F] [CharZero F] (T U : List ℕ)
    (hx : ∃ x ∈ U, x ∉ T) (h2 : 2 ≤ U.length) :
    sA (DiskPeriodFunctorial.mapTable (algebraMap ℚ F) (offTable T)) U ≠ 0 := by
  rw [DiskPeriodFunctorial.sA_map]
  exact (map_ne_zero (algebraMap ℚ F)).mpr (sA_offTable_pos T U hx h2).ne'

/-- Along the affine path `s + X · t`, a word whose endpoint mass is nonzero keeps a nonzero
Laurent mass. -/
theorem affine_mass_ne_zero_left (s t : ℕ → ℕ → K) (U : List ℕ) (h : sA s U ≠ 0) :
    sA (laurentTable (ActualPeriodCutPath146.affineTable s t)) U ≠ 0 := by
  rw [ActualPeriodCutPath146.mass_affine]
  intro hz
  have hp : PowerSeries.C (sA s U) + PowerSeries.X * PowerSeries.C (sA t U) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp hz
  have hh := congrArg PowerSeries.constantCoeff hp
  simp at hh
  exact h hh

variable [CharZero K]

/-- **Path form of the row identification.** On a power-series path whose Laurent table is
regular on the sublists of `1 :: β` (138) and whose endpoint is regular on the proper intervals of
`1 :: β ++ [n - 1]` (172), the actual period equals the literal `P2BG` at the endpoint. -/
theorem actual_period_eq_P2BG_of_path (p : ℕ → ℕ → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β δ : List ℕ) (hβ : β ∈ DiskKernelRows.columns n) (hδ : δ ∈ DiskKernelRows.columns n)
    (hreg : DiskLeadingInsertion.Regular (laurentTable p) (1 :: β))
    (h : ProperIntervalRegular (endpointTable p) (1 :: β ++ [n - 1])) :
    DiskActualPeriodSpecialization.actualPeriod K n (endpointTable p) β δ =
      P2BG n (endpointTable p) β δ := by
  have h138 := ActualPeriodRegular138.actual_period_eq_BG_on_regular n hn (laurentTable p) β δ
    hβ hδ hreg
  have h083 := DiskActualPeriodSpecialization.actual_period_specializes n (laurentTable p)
    (endpointTable p) (fun i j => ⟨p i j, rfl, rfl⟩) β δ
  rw [h138] at h083
  exact BGRightCut140.specializes_unique h083 (p2bg_specializes p n β δ h)

/-- **Interval-only identification.** For every table `s` whose proper domain intervals are
regular, `actualPeriod K n s β δ = P2BG n s β δ` on basis rows and columns. Non-contiguous
sublists of `1 :: β` may vanish. The regularizing path `s + X · 1` is constructed here. -/
theorem actual_period_eq_P2BG_of_interval_regular (n : ℕ) (hn : 4 ≤ n) (s : ℕ → ℕ → K)
    (β δ : List ℕ) (hβ : β ∈ DiskKernelRows.columns n) (hδ : δ ∈ DiskKernelRows.columns n)
    (h : ProperIntervalRegular s (1 :: β ++ [n - 1])) :
    DiskActualPeriodSpecialization.actualPeriod K n s β δ = P2BG n s β δ := by
  have hreg : DiskLeadingInsertion.Regular (laurentTable (ActualPeriodCutPath146.affineTable s
      (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable [])))) (1 :: β) := by
    intro U _ hU2
    have hx : ∃ x ∈ U, x ∉ ([] : List ℕ) := by
      have hne : U ≠ [] := by
        intro h0
        rw [h0] at hU2
        simp at hU2
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil U hne
      exact ⟨x, hx, by simp⟩
    exact ActualPeriodAnchorExtension151.affine_mass_ne_zero s _ U
      (offTable_mass_ne_zero [] U hx hU2)
  have hep := ActualPeriodCutPath146.endpoint_affine s
    (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable []))
  have hmain := actual_period_eq_P2BG_of_path _ n hn β δ hβ hδ hreg (by rw [hep]; exact h)
  rwa [hep] at hmain

end

/-! ### I. N2(a): the actual-period row contraction vanishes on the cut

For a row `β` on which no permutation of the block `T` is a contiguous block of the domain word
`1 :: β ++ [n - 1]` — stated as: every proper domain interval made of block letters is regular at
`s₀` — the contraction of the **actual** (081/083) period row with the cut vector vanishes:
`Σ_τ actualPeriod K n s₀ β (L ++ τ ++ R) · numer(τ) = 0`.

Route. Deform along the cut: `s₀ + X · d` with `d = 0` on pairs of block letters and `1` on every
other pair (`offTable T`). Along this path the block pairs, hence the cut `s_T = 0` and the Cayley
numerators, do not move, while every proper domain interval becomes regular as a Laurent series
(also the full hard word, whose endpoint mass is `P² = 0` in the physical configuration). Over
`LaurentSeries K` the interval-only identification (section H) turns the actual period into the
literal `P2BG`, whose contraction vanishes by the KLT cut annihilation (section G, applied to the
constant embedding of the numerators). The actual period specializes (083); no totalized value is
used at the singular endpoint. -/

section

open CayleySoftRegular BGRightCut140 BGIntervalLocality172

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- An endpoint value embedded as a constant Laurent series specializes to itself. -/
theorem specializes_const (x : K) :
    Specializes (((ChiralSoftRegular.inclusion (K := K)).comp PowerSeries.C) x) x :=
  ⟨PowerSeries.C x, rfl, PowerSeries.constantCoeff_C x⟩

omit [CharZero K] in
/-- The affine path table specializes entrywise to its endpoint. -/
theorem affine_path_specializes (s₀ t : ℕ → ℕ → K) (a b : ℕ) :
    Specializes (laurentTable (ActualPeriodCutPath146.affineTable s₀ t) a b) (s₀ a b) :=
  ⟨ActualPeriodCutPath146.affineTable s₀ t a b, rfl,
    congrFun (congrFun (ActualPeriodCutPath146.endpoint_affine s₀ t) a) b⟩

/-- Along the cut path `s₀ + X · offTable T`, pairs of block letters do not move. -/
theorem cut_path_sp_block (s₀ : ℕ → ℕ → K) (T : List ℕ) {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) :
    sp (laurentTable (ActualPeriodCutPath146.affineTable s₀
        (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable T)))) a b =
      ((ChiralSoftRegular.inclusion (K := K)).comp PowerSeries.C) (sp s₀ a b) := by
  unfold sp
  split <;> simp [laurentTable, ActualPeriodCutPath146.affineTable,
    DiskPeriodFunctorial.mapTable, offTable, ha, hb]

/-- Along the cut path every proper interval of `w` is regular, provided the proper intervals of
`w` made of block letters are regular at the endpoint. -/
theorem cut_path_interval_regular (s₀ : ℕ → ℕ → K) (T w : List ℕ)
    (hsub : ∀ U : List ℕ, U.IsInfix w → 2 ≤ U.length → U.length < w.length →
      (∀ i ∈ U, i ∈ T) → sA s₀ U ≠ 0) :
    ProperIntervalRegular (laurentTable (ActualPeriodCutPath146.affineTable s₀
      (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable T)))) w := by
  intro U hU hU2 hlt
  by_cases hall : ∀ i ∈ U, i ∈ T
  · exact affine_mass_ne_zero_left s₀ _ U (hsub U hU hU2 hlt hall)
  · push Not at hall
    exact ActualPeriodAnchorExtension151.affine_mass_ne_zero s₀ _ U
      (offTable_mass_ne_zero T U hall hU2)

/-- **N2(a) on the cut, actual period.** For a basis row `β` whose proper domain intervals made of
block letters are regular at `s₀` (so no permutation of `T` is a contiguous block of
`1 :: β ++ [n - 1]`), and block columns `L ++ τ ++ R`:
`Σ_τ actualPeriod K n s₀ β (L ++ τ ++ R) · numer(τ) = 0`. No other regularity is assumed; in
particular the full hard word may be on shell. -/
theorem actual_period_block_sum_eq_zero (s₀ : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s₀ a b = 2 * B (k a) (k b))
    (n : ℕ) (hn4 : 4 ≤ n) (β L R : List ℕ) (hβ : β ∈ DiskKernelRows.columns n)
    (hcol : L ++ T ++ R ∈ DiskKernelRows.columns n)
    (hsub : ∀ U : List ℕ, U.IsInfix (1 :: β ++ [n - 1]) → 2 ≤ U.length →
      U.length < (1 :: β ++ [n - 1]).length → (∀ i ∈ U, i ∈ T) → sA s₀ U ≠ 0) :
    (T.permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod K n s₀ β (L ++ τ ++ R) *
        CayleyTrees.numer B (τ.map k)).sum = 0 := by
  have hT : T ≠ [] := by
    intro h
    rw [h] at h3
    simp at h3
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* LaurentSeries K,
      ψ = (ChiralSoftRegular.inclusion (K := K)).comp PowerSeries.C := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℕ → ℕ → LaurentSeries K, s' = laurentTable
      (ActualPeriodCutPath146.affineTable s₀
        (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable T))) := ⟨_, rfl⟩
  have hblock : ∀ a ∈ T, ∀ b ∈ T, sp s' a b = ψ (sp s₀ a b) := by
    intro a ha b hb
    rw [hs', hψ]
    exact cut_path_sp_block s₀ T ha hb
  -- the two insertion zeros survive the constant embedding
  have hU : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => ψ (CayleyTrees.numer B ((p.1 ++ j :: p.2).map k))).sum = 0 := by
    intro j hj τ hτ
    have h0 := congrArg ψ (insertion_sum_zero B k T hsymm hnd h3 ho hn hz hr hj hτ)
    rw [map_list_sum, List.map_map, map_zero] at h0
    exact h0
  have hW : ∀ j ∈ T, ∀ τ : List ℕ, τ.Perm (T.erase j) →
      ((cuts τ).map fun p => (p.1.map fun b => sp s' b j).sum *
        ψ (CayleyTrees.numer B ((p.1 ++ j :: p.2).map k))).sum = 0 := by
    intro j hj τ hτ
    have h0 := congrArg ψ (insertion_weighted_zero s₀ B k T hsymm hnd h3 ho hn hz hr hs hj hτ)
    rw [map_list_sum, List.map_map, map_zero] at h0
    refine Eq.trans ?_ h0
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hcut : p.1 ++ p.2 = τ := mem_cuts.mp hp
    have hsubT : ∀ b ∈ p.1, b ∈ T := fun b hb =>
      List.mem_of_mem_erase (hτ.subset (hcut ▸ List.mem_append_left _ hb))
    have hw : (p.1.map fun b => sp s' b j).sum = ψ ((p.1.map fun b => sp s₀ b j).sum) := by
      rw [map_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      exact hblock b (hsubT b hb) j hj
    simp only [Function.comp_apply, map_mul]
    rw [hw]
  have hreg : ProperIntervalRegular s' (1 :: β ++ [n - 1]) := by
    rw [hs']
    exact cut_path_interval_regular s₀ T _ hsub
  have hcols : ∀ τ ∈ T.permutations', L ++ τ ++ R ∈ DiskKernelRows.columns n := by
    intro τ hτ
    have hp : (L ++ τ ++ R).Perm (L ++ T ++ R) :=
      ((List.mem_permutations'.mp hτ).append_left L).append_right R
    exact List.mem_permutations'.mpr (hp.trans (List.mem_permutations'.mp hcol))
  -- the identity along the cut path
  have hF : (T.permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod (LaurentSeries K) n s' β (L ++ τ ++ R) *
        ψ (CayleyTrees.numer B (τ.map k))).sum = 0 := by
    have hP := p2bg_block_sum_eq_zero_of_insertion s'
      (fun τ => ψ (CayleyTrees.numer B (τ.map k))) T hnd hT hU hW n β L R
    refine Eq.trans ?_ hP
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ hτ
    rw [actual_period_eq_P2BG_of_interval_regular n hn4 s' β (L ++ τ ++ R) hβ (hcols τ hτ) hreg]
  -- specialization to the endpoint
  have hspec : ∀ a b, Specializes (s' a b) (s₀ a b) := by
    intro a b
    rw [hs']
    exact affine_path_specializes s₀ _ a b
  have hsum := specializes_sum T.permutations'
    (fun τ => DiskActualPeriodSpecialization.actualPeriod (LaurentSeries K) n s' β (L ++ τ ++ R) *
      ψ (CayleyTrees.numer B (τ.map k)))
    (fun τ => DiskActualPeriodSpecialization.actualPeriod K n s₀ β (L ++ τ ++ R) *
      CayleyTrees.numer B (τ.map k))
    (fun τ _ => specializes_mul
      (DiskActualPeriodSpecialization.actual_period_specializes n s' s₀ hspec β _)
      (by rw [hψ]; exact specializes_const _))
  rw [hF] at hsum
  exact (BGRightCut140.specializes_unique specializes_zero hsum).symm

/-- **N2(a) on the cut, actual period, anchored block** (`1 ∈ T`; the block is the prefix
`1 :: τ` of the root-last word, the column word is `τ ++ R`). -/
theorem actual_period_anchored_block_sum_eq_zero (s₀ : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (T : List ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : T.Nodup) (h3 : 3 ≤ T.length) (ho : T.length % 2 = 1)
    (hn : ∀ i ∈ T, B (k i) (k i) = 0)
    (hz : CayleyTrees.prop B (T.map k) = 0)
    (hr : ∀ c : List V, c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → sp s₀ a b = 2 * B (k a) (k b))
    (h1 : 1 ∈ T) (n : ℕ) (hn4 : 4 ≤ n) (β R : List ℕ) (hβ : β ∈ DiskKernelRows.columns n)
    (hcol : T.erase 1 ++ R ∈ DiskKernelRows.columns n)
    (hγ : ∀ γ ∈ DiskKernelRows.columns n, ∃ j ∈ γ, j ∈ T ∧ j ≠ 1)
    (hsub : ∀ U : List ℕ, U.IsInfix (1 :: β ++ [n - 1]) → 2 ≤ U.length →
      U.length < (1 :: β ++ [n - 1]).length → (∀ i ∈ U, i ∈ T) → sA s₀ U ≠ 0) :
    ((T.erase 1).permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod K n s₀ β (τ ++ R) *
        CayleyTrees.numer B ((1 :: τ).map k)).sum = 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* LaurentSeries K,
      ψ = (ChiralSoftRegular.inclusion (K := K)).comp PowerSeries.C := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℕ → ℕ → LaurentSeries K, s' = laurentTable
      (ActualPeriodCutPath146.affineTable s₀
        (DiskPeriodFunctorial.mapTable (algebraMap ℚ K) (offTable T))) := ⟨_, rfl⟩
  have hblock : ∀ a ∈ T, ∀ b ∈ T, sp s' a b = ψ (sp s₀ a b) := by
    intro a ha b hb
    rw [hs', hψ]
    exact cut_path_sp_block s₀ T ha hb
  have hWa : ∀ j ∈ T, j ≠ 1 → ∀ σ : List ℕ, (1 :: σ).Perm (T.erase j) →
      ((cuts σ).map fun p => (sp s' 1 j + (p.1.map fun b => sp s' b j).sum) *
        ψ (CayleyTrees.numer B ((1 :: (p.1 ++ j :: p.2)).map k))).sum = 0 := by
    intro j hj _ σ hσ
    have h0 := congrArg ψ (anchored_insertion_zero s₀ B k T hsymm hnd h3 ho hn hz hr hs hj hσ)
    rw [map_list_sum, List.map_map, map_zero] at h0
    refine Eq.trans ?_ h0
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hcut : p.1 ++ p.2 = σ := mem_cuts.mp hp
    have hsubT : ∀ b ∈ p.1, b ∈ T := fun b hb =>
      List.mem_of_mem_erase
        (hσ.subset (List.mem_cons_of_mem 1 (hcut ▸ List.mem_append_left _ hb)))
    have hw : sp s' 1 j + (p.1.map fun b => sp s' b j).sum =
        ψ (sp s₀ 1 j + (p.1.map fun b => sp s₀ b j).sum) := by
      rw [map_add, map_list_sum, List.map_map, hblock 1 h1 j hj]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      exact hblock b (hsubT b hb) j hj
    simp only [Function.comp_apply, map_mul]
    rw [hw]
  have hreg : ProperIntervalRegular s' (1 :: β ++ [n - 1]) := by
    rw [hs']
    exact cut_path_interval_regular s₀ T _ hsub
  have hcols : ∀ τ ∈ (T.erase 1).permutations', τ ++ R ∈ DiskKernelRows.columns n := by
    intro τ hτ
    have hp : (τ ++ R).Perm (T.erase 1 ++ R) := (List.mem_permutations'.mp hτ).append_right R
    exact List.mem_permutations'.mpr (hp.trans (List.mem_permutations'.mp hcol))
  have hF : ((T.erase 1).permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod (LaurentSeries K) n s' β (τ ++ R) *
        ψ (CayleyTrees.numer B ((1 :: τ).map k))).sum = 0 := by
    have hP := p2bg_anchored_block_sum_eq_zero_of_insertion s'
      (fun w => ψ (CayleyTrees.numer B (w.map k))) T hnd h1 hWa n β R hγ
    refine Eq.trans ?_ hP
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ hτ
    rw [actual_period_eq_P2BG_of_interval_regular n hn4 s' β (τ ++ R) hβ (hcols τ hτ) hreg]
  have hspec : ∀ a b, Specializes (s' a b) (s₀ a b) := by
    intro a b
    rw [hs']
    exact affine_path_specializes s₀ _ a b
  have hsum := specializes_sum (T.erase 1).permutations'
    (fun τ => DiskActualPeriodSpecialization.actualPeriod (LaurentSeries K) n s' β (τ ++ R) *
      ψ (CayleyTrees.numer B ((1 :: τ).map k)))
    (fun τ => DiskActualPeriodSpecialization.actualPeriod K n s₀ β (τ ++ R) *
      CayleyTrees.numer B ((1 :: τ).map k))
    (fun τ _ => specializes_mul
      (DiskActualPeriodSpecialization.actual_period_specializes n s' s₀ hspec β _)
      (by rw [hψ]; exact specializes_const _))
  rw [hF] at hsum
  exact (BGRightCut140.specializes_unique specializes_zero hsum).symm

end

/-! ### J. N1 and N2(a) in the vocabulary of the 229 hard cut

Restates the KLT cut annihilation for the endpoint table `s0 G q Q n` and the endpoint legs
`k0 q Q n` of 229 (`HardCutResidueFormula229`), with the proper-odd-sub-channel regularity
discharged from 229's hypothesis `HardGenericExcept` (223). The only cut input is the endpoint
on-shell condition of the block, `B(Σ_{i∈T} k0 i, Σ_{i∈T} k0 i) = 0`, stated explicitly (it is the
constant coefficient of 229's power-series cut `hcut`, `endpoint_cut_of_series_cut`).
N2(a) is restated for the actual period `actualPeriod K n (s0 G q Q n)` on every row on which no
permutation of `T` is a contiguous block of the domain word; its interval regularity comes from
`HardGenericExcept` alone. Node D2 (`NonCyclicCutVanishing`) is not proved here. -/

section

open ChiralSoftRegular HardCutResidueFormula229
open HardChannelSimplePole223 (HardGenericExcept hard_except_list_ne_zero)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A hard block of distinct labels in `1..n−2` has at most `n − 2` letters. -/
theorem length_le_of_hard {n : ℕ} {T : List ℕ} (hnd : T.Nodup)
    (hb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) : T.length ≤ n - 2 := by
  have h := Finset.card_le_card (PositionalDenominatorDictionary220.toFinset_subset_Icc hb)
  rw [List.toFinset_card_of_nodup hnd, Nat.card_Icc] at h
  omega

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- 229's `HardGenericExcept` gives the vector-form regularity of the proper odd sub-channels of
the block (the 152/153 hypothesis). -/
theorem proper_odd_regular_of_hardExcept (B : LinearMap.BilinForm K (ι → K)) (k : ℕ → ι → K)
    (n : ℕ) (T : List ℕ) (hnd : T.Nodup) (hb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept B k n T.toFinset) :
    ∀ c : List (ι → K), c.Subperm (T.map k) → 3 ≤ c.length → c.length < T.length →
      c.length % 2 = 1 → CayleyTrees.prop B c ≠ 0 := by
  intro c hc hc3 hcl _
  obtain ⟨l, hlc, hlsub⟩ := hc
  obtain ⟨l', hl'T, rfl⟩ := List.sublist_map_iff.mp hlsub
  have hnd' : l'.Nodup := hnd.sublist hl'T
  have hb' : ∀ i ∈ l', 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hb i (hl'T.subset hi)
  have hlen : l'.length = c.length := by
    rw [← hlc.length_eq, List.length_map]
  have hTlen := length_le_of_hard hnd hb
  have hne : l'.toFinset ≠ T.toFinset := by
    intro h
    have h1 := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd] at h1
    omega
  have hsum : c.sum = (l'.map k).sum := hlc.sum_eq.symm
  unfold CayleyTrees.prop CayleyTrees.total
  rw [hsum]
  exact hard_except_list_ne_zero B k n T.toFinset hhard hnd' hb' (by omega) (by omega) hne

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The endpoint legs `k0` agree with `atZero ∘ q` on hard words (229 `map_k0_hard`). -/
theorem map_k0_eq (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) {L : List ℕ}
    (hb : ∀ i ∈ L, 1 ≤ i ∧ i ≤ n - 2) :
    L.map (k0 q Q n) = L.map fun i => atZero (q i) := by
  rw [map_k0_hard q Q n hb, List.map_map]
  rfl

omit [CharZero K] in
/-- The endpoint on-shell condition `hTcut` used below is the constant coefficient of 229's
power-series cut `hcut : seriesMetric G (Σ_T q) (Σ_T q) = X * U`. -/
theorem endpoint_cut_of_series_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (U : PowerSeries K)
    (hcut : seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0 := by
  have hsum : (T.map (k0 q Q n)).sum = atZero (T.map q).sum := by
    rw [map_k0_eq q Q n hTb, ← zero_sum, List.map_map]
    rfl
  have h := congrArg PowerSeries.constantCoeff hcut
  rw [metric_zero, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h
  rw [hsum]
  exact h

/-- **N1 at the 229 hard cut, column orientation.** -/
theorem smat_block_sum_eq_zero_s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (γ L R : List ℕ) :
    (T.permutations'.map fun τ =>
      Smat n (s0 G q Q n) γ (L ++ τ ++ R) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := smat_block_sum_eq_zero_mandelstam (Matrix.toBilin' G) (fun i => atZero (q i))
    (atZero Q) n T hsymm hTnd hT3 ho hTb hn hz hr γ L R
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ τ, 1 ≤ i ∧ i ≤ n - 2 :=
    fun i hi => hTb i ((List.mem_permutations'.mp hτ).subset hi)
  rw [map_k0_eq q Q n hτb]
  rfl

/-- **N1 at the 229 hard cut, transposed orientation.** -/
theorem smat_block_sum_eq_zero_transposed_s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (γ L R : List ℕ) (hLTR : (L ++ T ++ R).Nodup) (hγ : γ.Perm (L ++ T ++ R)) :
    (T.permutations'.map fun τ =>
      Smat n (s0 G q Q n) (L ++ τ ++ R) γ *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := smat_block_sum_eq_zero_transposed_mandelstam (Matrix.toBilin' G)
    (fun i => atZero (q i)) (atZero Q) n T hsymm hTnd hT3 ho hTb hn hz hr γ L R hLTR hγ
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ τ, 1 ≤ i ∧ i ≤ n - 2 :=
    fun i hi => hTb i ((List.mem_permutations'.mp hτ).subset hi)
  rw [map_k0_eq q Q n hτb]
  rfl

/-- **N1 at the 229 hard cut, anchored block (`1 ∈ T`), column orientation.** The block is the
prefix `1 :: τ` of the root-last word; `γ` contains a block letter other than `1`. -/
theorem smat_anchored_block_sum_eq_zero_s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (h1 : 1 ∈ T) (γ R : List ℕ) (hγ : ∃ j ∈ γ, j ∈ T ∧ j ≠ 1) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n (s0 G q Q n) γ (τ ++ R) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := smat_anchored_block_sum_eq_zero_mandelstam (Matrix.toBilin' G)
    (fun i => atZero (q i)) (atZero Q) n T hsymm hTnd hT3 ho hTb hn hz hr h1 γ R hγ
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ 1 :: τ, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · exact h ▸ hTb 1 h1
    · exact hTb i (List.mem_of_mem_erase ((List.mem_permutations'.mp hτ).subset h))
  rw [map_k0_eq q Q n hτb]
  rfl

/-- **N1 at the 229 hard cut, anchored block (`1 ∈ T`), transposed orientation.** -/
theorem smat_anchored_block_sum_eq_zero_transposed_s0 (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (h1 : 1 ∈ T) (γ R : List ℕ) (hTR : (T.erase 1 ++ R).Nodup)
    (hγ : γ.Perm (T.erase 1 ++ R)) :
    ((T.erase 1).permutations'.map fun τ =>
      Smat n (s0 G q Q n) (τ ++ R) γ *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := smat_anchored_block_sum_eq_zero_transposed_mandelstam (Matrix.toBilin' G)
    (fun i => atZero (q i)) (atZero Q) n T hsymm hTnd hT3 ho hTb hn hz hr h1 γ R hTR hγ
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ 1 :: τ, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · exact h ▸ hTb 1 h1
    · exact hTb i (List.mem_of_mem_erase ((List.mem_permutations'.mp hτ).subset h))
  rw [map_k0_eq q Q n hτb]
  rfl

/-- At the 229 endpoint, on a row on which no permutation of `T` is a contiguous block of the
domain word, every proper domain interval made of block letters is off shell (223
`HardGenericExcept`; such an interval is a proper subset of `T`). -/
theorem block_intervals_regular_s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (β : List ℕ) (hβ : β ∈ DiskKernelRows.columns n)
    (hoff : ¬ ∃ L₁ τ R₁ : List ℕ, 1 :: β ++ [n - 1] = L₁ ++ τ ++ R₁ ∧ τ.Perm T) :
    ∀ U : List ℕ, U.IsInfix (1 :: β ++ [n - 1]) → 2 ≤ U.length →
      U.length < (1 :: β ++ [n - 1]).length → (∀ i ∈ U, i ∈ T) → sA (s0 G q Q n) U ≠ 0 := by
  intro U hU hU2 _ hUT
  have hwnd := column_word_nodup_of_mem hn4 hβ
  have hUnd : U.Nodup := hwnd.sublist hU.sublist
  have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hUT i hi)
  have hUnull : ∀ i ∈ U, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hUb i hi).1 (hUb i hi).2
  have hsub : U.toFinset ⊆ T.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hUT i (List.mem_toFinset.mp hi))
  have hne : U.toFinset ≠ T.toFinset := by
    intro heq
    apply hoff
    obtain ⟨s₁, t₁, hst⟩ := hU
    exact ⟨s₁, U, t₁, hst.symm, List.perm_of_nodup_nodup_toFinset_eq hUnd hTnd heq⟩
  have hlt : U.length < n - 2 := by
    have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [List.toFinset_card_of_nodup hUnd, List.toFinset_card_of_nodup hTnd] at hc
    have := length_le_of_hard hTnd hTb
    omega
  change sA (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n) U ≠ 0
  rw [PhysicalMassDictionary160.mass_mandelstam_hard (Matrix.toBilin' G) (fun i => atZero (q i))
    (atZero Q) hsymm n U hUb hUnull]
  unfold CayleyTrees.prop CayleyTrees.total
  exact hard_except_list_ne_zero (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset hhard
    hUnd hUb hU2 hlt hne

/-- **N2(a) at the 229 hard cut (actual period).** On every basis row `β` on which no permutation
of `T` is a contiguous block of `1 :: β ++ [n - 1]`, and for block columns `L ++ τ ++ R`, the
contraction of the actual period `per₀ = actualPeriod K n (s0 G q Q n)` with the cut vector
vanishes. No support-row condition and no regularity beyond 223's `HardGenericExcept` is used;
the full hard word may be on shell (`P² = 0`). -/
theorem actual_period_block_sum_eq_zero_s0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (β L R : List ℕ) (hβ : β ∈ DiskKernelRows.columns n)
    (hcol : L ++ T ++ R ∈ DiskKernelRows.columns n)
    (hoff : ¬ ∃ L₁ τ R₁ : List ℕ, 1 :: β ++ [n - 1] = L₁ ++ τ ++ R₁ ∧ τ.Perm T) :
    (T.permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod K n (s0 G q Q n) β (L ++ τ ++ R) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := actual_period_block_sum_eq_zero (s0 G q Q n) (Matrix.toBilin' G)
    (fun i => atZero (q i)) T hsymm hTnd hT3 ho hn hz hr
    (mandelstam_pair (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n T hsymm hTb)
    n hn4 β L R hβ hcol
    (block_intervals_regular_s0 G q Q n hn4 T hTnd hTb hsymm hKnull hhard β hβ hoff)
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ τ, 1 ≤ i ∧ i ≤ n - 2 :=
    fun i hi => hTb i ((List.mem_permutations'.mp hτ).subset hi)
  rw [map_k0_eq q Q n hτb]

/-- Every basis column contains a block letter other than the anchor. -/
theorem columns_block_letter (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hT3 : 3 ≤ T.length) (h1 : 1 ∈ T) :
    ∀ γ ∈ DiskKernelRows.columns n, ∃ j ∈ γ, j ∈ T ∧ j ≠ 1 := by
  intro γ hγ
  obtain ⟨j, _, hjT, hj1⟩ := exists_block_letter_ne_one hTnd hT3 h1
  have hjb := hTb j hjT
  have hjh : j ∈ DiskKernelRows.hardLabels n := by
    unfold DiskKernelRows.hardLabels
    rw [List.mem_range'_1]
    omega
  exact ⟨j, (List.mem_permutations'.mp hγ).symm.subset hjh, hjT, hj1⟩

/-- **N2(a) at the 229 hard cut (actual period), anchored block** (`1 ∈ T`; the block is the prefix
`1 :: τ` of the root-last word and the column word is `τ ++ R`). -/
theorem actual_period_anchored_block_sum_eq_zero_s0 (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (h1 : 1 ∈ T) (β R : List ℕ) (hβ : β ∈ DiskKernelRows.columns n)
    (hcol : T.erase 1 ++ R ∈ DiskKernelRows.columns n)
    (hoff : ¬ ∃ L₁ τ R₁ : List ℕ, 1 :: β ++ [n - 1] = L₁ ++ τ ++ R₁ ∧ τ.Perm T) :
    ((T.erase 1).permutations'.map fun τ =>
      DiskActualPeriodSpecialization.actualPeriod K n (s0 G q Q n) β (τ ++ R) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n))).sum = 0 := by
  have ho : T.length % 2 = 1 := Nat.odd_iff.mp hTodd
  have hn : ∀ i ∈ T, Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0 :=
    fun i hi => hKnull i (hTb i hi).1 (hTb i hi).2
  have hz : CayleyTrees.prop (Matrix.toBilin' G) (T.map fun i => atZero (q i)) = 0 := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← map_k0_eq q Q n hTb]
    exact hTcut
  have hr := proper_odd_regular_of_hardExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T
    hTnd hTb hhard
  have hmain := actual_period_anchored_block_sum_eq_zero (s0 G q Q n) (Matrix.toBilin' G)
    (fun i => atZero (q i)) T hsymm hTnd hT3 ho hn hz hr
    (mandelstam_pair (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n T hsymm hTb)
    h1 n hn4 β R hβ hcol (columns_block_letter n hn4 T hTnd hTb hT3 h1)
    (block_intervals_regular_s0 G q Q n hn4 T hTnd hTb hsymm hKnull hhard β hβ hoff)
  refine Eq.trans ?_ hmain
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  have hτb : ∀ i ∈ 1 :: τ, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · exact h ▸ hTb 1 h1
    · exact hTb i (List.mem_of_mem_erase ((List.mem_permutations'.mp hτ).subset h))
  rw [map_k0_eq q Q n hτb]

end

end

end YMEYM.KLTCutAnnihilation233
