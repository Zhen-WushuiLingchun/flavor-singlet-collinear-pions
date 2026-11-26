import YMEYM.ActualCayleyPrimitive153
import YMEYM.CanonicalFoldedRow139
import YMEYM.SourceDenominator
import YMEYM.HardCutResidueFormula229
import YMEYM.ShiftRootClassification230
import YMEYM.CayleyRowBCJ152

/-!
# 232 — interior-block hard-row identities of the literal 029 kernel rows (N3, N4)

Author-side development (Opus 5.5, Claude wave 2026-09-29), not accepted. No paper statement is
proved here, and Theorem 1 remains open: this component proves finite identities of the literal
029 rows `DiskKernelRows.K1row`, `DiskKernelRows.K3row` contracted with Cayley block numerators
`CayleyTrees.numer B (σ.map k)` over all orderings `σ` of a hard block `T` placed at an arbitrary
position `L ++ σ ++ R` of a column.

* **R1 (N3, `hardLeadingRow_zero`).** For a block `T` that is not a cyclic interval of the standard
  hard word (`¬ CyclicBlock n T`), null on-shell legs and regular proper odd sub-blocks:
  `Σ_{σ ~ T} K1row n s (L ++ σ ++ R) · numer(σ) = 0` for all `L`, `R`.
* **R2 (N4, `hardCutRow_zero`).** For a non-cyclic three-element block `T = [a, b, c]` with null
  on-shell legs and the Mandelstam dictionary `s i j = 2 B(kᵢ, kⱼ)` on `T`:
  `Σ_{σ ~ T} (6 · K3row n s (L ++ σ ++ R) · numer(σ) + s_ab s_bc s_ca · K1row n s (L ++ σ ++ R)) = 0`.
* **Root blocks (`rows_zero_of_root_block`).** If `1 :: r` starts with an ordering of a non-cyclic
  `T` (the case `L₁ = []` of the packet), both rows vanish at `r`.
* **Word level (`hardLeadingRow_zero_word`, `hardCutRow_zero_word`).** The same identities in the
  229 bookkeeping: for every contracted word `(L₁, R₁)`, summing over the columns `r` with
  `1 :: r ++ [n − 1] = L₁ ++ τ ++ R₁` (block avoiding `n − 1`).
* **Arbitrary block size (`hardCutRow_zero_general`).** N4 for any non-cyclic block with the explicit
  constant `cutConstant = 3 M₂ / |Sh|` (second moment of the inverted-cross-pair shift), assuming only
  the named first-moment identity `firstMoment = 0`; that identity is proved when one part of the
  split is a singleton (`firstMoment_left_single`, `firstMoment_right_single`, from 152 fundamental
  BCJ and 153), giving `hardCutRow_zero_single_side` unconditionally. A supported non-cyclic block
  has a unique split (`supported_lt_iff`, `moments_eq_of_supported`), so `blockConstant` is one
  constant `b_T` per block (`hardCutRow_zero_block`, `hardCutRow_zero_block_word`, conditional on the
  first moment; `hardCutRow_zero_block_single_side` unconditional). `leadingBlockSum_eq` is the
  general K1 block-sum formula (any block, cyclic or not); `leadingBlockSum_one_sided` its one-chain
  case (the interior mechanism of R3).
* Dictionaries: table-form shell `prop B (T.map k) = sA s T`; the 230 bridge
  `SpuriousClass N T.toFinset → ¬ CyclicBlock (N + 2) T`; the 229 endpoint specialisations
  (`s0`, `k0`, `Matrix.toBilin' G`), including the cut-on-shell condition from 229's `hcut`.

Proof route: every supported column is a canonical shuffle word `ω ++ [ℓ]` (132); a contiguous block
of such a word is a shuffle of a lower and an upper sub-block (139 `listShuffle_split`); if one of
them is empty, or the block is a column suffix (139), or it contains the root, the block is a cyclic
interval. Otherwise the block sum collapses to `η_ℓ q_ℓ · Σ_{σ ∈ Sh(U₁,V₁)} numer(σ)` (R1: zero by 153
`numerator_shuffle_zero_nat`), and, for `|T| = 3`, the exponent `E` of 029 differs between the three
supported orderings only by their inverted-cross-pair sums, which gives an explicit cubic moment
identity (R2).
-/

set_option autoImplicit false

namespace YMEYM.HardRowIdentities232

open DiskKernelRows CayleyTrees
open BraidedShuffleCoefficient102 (IsListShuffle invertedCrossPairs)

/-! ### A. Cyclic blocks of the standard hard word -/

/-- A label list `T` is a **cyclic block** of the `n`-point standard hard word `(1, …, n−2)` if it is
a permutation of one of its cyclic segments (`SourceDenominator.cseg`). New predicate, built only
from the frozen objects `DiskSource.stdWord` and `SourceDenominator.cseg`. -/
def CyclicBlock (n : ℕ) (T : List ℕ) : Prop :=
  ∃ c : ℕ × ℕ, (SourceDenominator.cseg (DiskSource.stdWord n) c).Perm T

theorem stdWord_eq_rangeFrom (n : ℕ) : DiskSource.stdWord n = List.range' 1 (n - 2) := by
  rw [DiskSource.stdWord, List.range'_eq_map_range]
  apply List.map_congr_left
  intro x _
  show x + 1 = 1 + x
  omega

theorem cseg_std_linear (n j m : ℕ) (hjm : j + m ≤ n - 2) :
    SourceDenominator.cseg (DiskSource.stdWord n) (j, m) = List.range' (1 + j) m := by
  rw [SourceDenominator.cseg, stdWord_eq_rangeFrom]
  dsimp only
  rw [List.rotate_eq_drop_append_take (by rw [List.length_range']; omega), List.drop_range',
    List.take_append_of_le_length (by rw [List.length_range']; omega),
    List.take_range'_of_length_ge (by omega)]
  simp

theorem cseg_std_wrap (n j m : ℕ) (hj : j ≤ n - 2) (hjm : n - 2 - j ≤ m) (hm : m ≤ n - 2) :
    SourceDenominator.cseg (DiskSource.stdWord n) (j, m) =
      List.range' (1 + j) (n - 2 - j) ++ List.range' 1 (m - (n - 2 - j)) := by
  rw [SourceDenominator.cseg, stdWord_eq_rangeFrom]
  dsimp only
  rw [List.rotate_eq_drop_append_take (by rw [List.length_range']; omega), List.drop_range',
    List.take_append, List.length_range', List.take_of_length_le (by simp; omega),
    List.take_range'_of_length_ge (by omega), List.take_range'_of_length_ge (by omega)]
  simp

/-- A contiguous infix of an increasing interval is an interval. -/
theorem infix_of_rangeFrom {a M : ℕ} {X Y Z : List ℕ} (h : List.range' a M = X ++ Y ++ Z) :
    Y = List.range' (a + X.length) Y.length := by
  have h1 := CanonicalSuffixSupport139.range_suffix a M X (Y ++ Z)
    (by rw [h, List.append_assoc])
  have hl := congrArg List.length h
  simp only [List.length_range', List.length_append] at hl
  calc Y = List.take Y.length (Y ++ Z) := List.take_left.symm
    _ = List.take Y.length (List.range' (a + X.length) (M - X.length)) := by rw [h1]
    _ = List.range' (a + X.length) Y.length := List.take_range'_of_length_ge (by omega)

/-- A contiguous infix of a decreasing interval is a reversed interval. -/
theorem infix_of_reverse_rangeFrom {a M : ℕ} {X Y Z : List ℕ}
    (h : (List.range' a M).reverse = X ++ Y ++ Z) :
    Y.reverse = List.range' (a + Z.length) Y.length := by
  have h' : List.range' a M = Z.reverse ++ Y.reverse ++ X.reverse := by
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.append_assoc] using this
  have := infix_of_rangeFrom h'
  simpa using this

theorem cyclicBlock_of_perm_rangeFrom {n u m : ℕ} {T : List ℕ} (hu : 1 ≤ u)
    (hum : u + m ≤ n - 1) (hT : (List.range' u m).Perm T) : CyclicBlock n T :=
  ⟨(u - 1, m), by
    rw [cseg_std_linear n (u - 1) m (by omega), show 1 + (u - 1) = u by omega]
    exact hT⟩

theorem cyclicBlock_nil (n : ℕ) : CyclicBlock n [] :=
  ⟨(0, 0), by simp [SourceDenominator.cseg]⟩

/-- **Bridge to 230.** A spurious hard class (node D2: odd, not cyclic, not soft) of the `N + 2`-point
problem (`N` even) is not a cyclic block. -/
theorem not_cyclicBlock_of_spurious {N : ℕ} (hN : Even N) {T : List ℕ} (hT : T.Nodup)
    (hsp : ShiftRootClassification230.SpuriousClass N T.toFinset) : ¬ CyclicBlock (N + 2) T := by
  rintro ⟨c, hc⟩
  obtain ⟨⟨hsub, hodd, h3, hle⟩, hncyc, hnsoft⟩ := hsp
  have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hT
  have hlenW : (DiskSource.stdWord (N + 2)).length = N := by simp [DiskSource.stdWord]
  have hlen : min c.2 N = T.length := by
    rw [← hc.length_eq, SourceDenominator.cseg, List.length_take, List.length_rotate, hlenW]
  have hsoft : T.length ≠ N + 2 - 3 := fun h => hnsoft ⟨hsub, by rw [hcard]; exact h⟩
  rw [hcard] at hodd h3 hle
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨j, hj⟩ := hN
  have hc2 : c.2 = T.length := by omega
  apply hncyc
  refine ⟨(c.1 % N, c.2), SourceDenominator.mem_civs.mpr
    ⟨Nat.mod_lt _ (by omega), by omega, by omega, by omega⟩, ?_⟩
  have hrot := List.rotate_mod (DiskSource.stdWord (N + 2)) c.1
  rw [hlenW] at hrot
  have hseg : SourceDenominator.cseg (DiskSource.stdWord (N + 2)) (c.1 % N, c.2) =
      SourceDenominator.cseg (DiskSource.stdWord (N + 2)) c := by
    simp only [SourceDenominator.cseg]
    rw [hrot]
  rw [hseg]
  exact (List.toFinset_eq_of_perm _ _ hc).symm

/-! ### B. The rows at a word ending in `ℓ` -/

section

variable {K : Type*} [Field K]

theorem K1row_snoc (n : ℕ) (s : ℕ → ℕ → K) (ω : List ℕ) (l : ℕ) :
    K1row n s (ω ++ [l]) =
      if l ∈ hardLabels n ∧ ω ∈ shuffles (lowerBlock l) (upperBlock n l) then
        (eta n l : K) * q n s l else 0 := by
  split_ifs with h
  · exact CanonicalRowSupport132.K1row_support n l s ω h.1 h.2
  · apply CanonicalRowSupport132.K1row_off_support
    intro l' hl' σ hσ he
    obtain ⟨h1, h2⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact h ⟨hl', h1 ▸ hσ⟩

theorem K3row_snoc (n : ℕ) (s : ℕ → ℕ → K) (ω : List ℕ) (l : ℕ) :
    K3row n s (ω ++ [l]) =
      if l ∈ hardLabels n ∧ ω ∈ shuffles (lowerBlock l) (upperBlock n l) then
        (eta n l : K) * (-(q n s l) * E n s l (ω ++ [l]) ^ 2 / 2 - q n s l ^ 3 / 6)
      else 0 := by
  split_ifs with h
  · exact CanonicalRowSupport132.K3row_support_literal n l s ω h.1 h.2
  · apply CanonicalRowSupport132.K3row_off_support
    intro l' hl' σ hσ he
    obtain ⟨h1, h2⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact h ⟨hl', h1 ▸ hσ⟩

theorem termsOf_eq_nil_of (n : ℕ) (r : List ℕ) (h : ∀ l, (l, r) ∉ terms n) :
    termsOf n r = [] := by
  rw [termsOf, List.filter_eq_nil_iff]
  rintro ⟨l, r'⟩ ht hd
  simp only [decide_eq_true_eq] at hd
  subst hd
  exact h l ht

theorem rows_zero_of_no_terms (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ)
    (h : ∀ l, (l, r) ∉ terms n) : K1row n s r = 0 ∧ K3row n s r = 0 := by
  refine ⟨?_, ?_⟩
  · rw [K1row, termsOf_eq_nil_of n r h]; rfl
  · rw [K3row, termsOf_eq_nil_of n r h]; rfl

end

/-! ### C. Blocks inside a canonical shuffle word -/

theorem isListShuffle_perm {U V P : List ℕ} (h : IsListShuffle U V P) : P.Perm (U ++ V) :=
  perm_of_mem_shuffles U V P ((ActualBGFolded126.listShuffle_iff_mem U V P).mp h)

/-- Three-way split of a shuffle word (139 `listShuffle_split` twice). -/
theorem block_split {lo up L σ R : List ℕ} (h : L ++ σ ++ R ∈ shuffles lo up) :
    ∃ U₀ U₁ U₂ V₀ V₁ V₂ : List ℕ, lo = U₀ ++ U₁ ++ U₂ ∧ up = V₀ ++ V₁ ++ V₂ ∧
      IsListShuffle U₀ V₀ L ∧ IsListShuffle U₁ V₁ σ ∧ IsListShuffle U₂ V₂ R := by
  have h' := (ActualBGFolded126.listShuffle_iff_mem lo up _).mpr h
  rw [List.append_assoc] at h'
  obtain ⟨U₀, W, V₀, X, rfl, rfl, hL, hW⟩ :=
    CanonicalSuffixSupport139.listShuffle_split L (σ ++ R) h'
  obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, hσ, hR⟩ :=
    CanonicalSuffixSupport139.listShuffle_split σ R hW
  exact ⟨U₀, U₁, U₂, V₀, V₁, V₂, by simp only [List.append_assoc],
    by simp only [List.append_assoc], hL, hσ, hR⟩

/-- Letters of the context of a nodup word avoid the block alphabet. -/
theorem context_disjoint {L σ R T : List ℕ} (hnd : (L ++ σ ++ R).Nodup) (hσ : σ.Perm T) :
    (∀ x ∈ L, x ∉ T) ∧ (∀ x ∈ R, x ∉ T) := by
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, hLσ⟩, -, hLσR⟩ := hnd
  refine ⟨fun x hx hxT => ?_, fun x hx hxT => ?_⟩
  · exact hLσ x hx x (hσ.mem_iff.mpr hxT) rfl
  · exact hLσR x (List.mem_append_right L (hσ.mem_iff.mpr hxT)) x hx rfl

/-- **Block characterisation.** Inside a fixed context `L, R`, an ordering `σ` of the block alphabet
gives a canonical shuffle word iff `σ` is a shuffle of the two sub-blocks `U₁, V₁`. -/
theorem block_iff {lo up L σ₀ R T : List ℕ} (hnd : (lo ++ up).Nodup)
    (h₀ : L ++ σ₀ ++ R ∈ shuffles lo up) (hσ₀ : σ₀.Perm T)
    {U₀ U₁ U₂ V₀ V₁ V₂ : List ℕ} (hlo : lo = U₀ ++ U₁ ++ U₂) (hup : up = V₀ ++ V₁ ++ V₂)
    (hL : IsListShuffle U₀ V₀ L) (hσ : IsListShuffle U₁ V₁ σ₀) (hR : IsListShuffle U₂ V₂ R)
    (σ : List ℕ) (hσT : σ.Perm T) :
    L ++ σ ++ R ∈ shuffles lo up ↔ σ ∈ shuffles U₁ V₁ := by
  have hw : (L ++ σ₀ ++ R).Nodup :=
    (perm_of_mem_shuffles lo up _ h₀).nodup_iff.mpr hnd
  obtain ⟨hLT, hRT⟩ := context_disjoint hw hσ₀
  let p : ℕ → Bool := fun x => decide (x ∈ T)
  have hout : ∀ W : List ℕ, (∀ x ∈ W, x ∉ T) → W.filter p = [] := by
    intro W hW
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa [p] using hW x hx
  have hin : ∀ W : List ℕ, (∀ x ∈ W, x ∈ T) → W.filter p = W := by
    intro W hW
    apply List.filter_eq_self.mpr
    intro x hx
    simpa [p] using hW x hx
  have hU₀ : ∀ x ∈ U₀, x ∉ T := fun x hx =>
    hLT x ((isListShuffle_perm hL).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₀ : ∀ x ∈ V₀, x ∉ T := fun x hx =>
    hLT x ((isListShuffle_perm hL).mem_iff.mpr (List.mem_append_right _ hx))
  have hU₂ : ∀ x ∈ U₂, x ∉ T := fun x hx =>
    hRT x ((isListShuffle_perm hR).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₂ : ∀ x ∈ V₂, x ∉ T := fun x hx =>
    hRT x ((isListShuffle_perm hR).mem_iff.mpr (List.mem_append_right _ hx))
  have hU₁ : ∀ x ∈ U₁, x ∈ T := fun x hx =>
    hσ₀.mem_iff.mp ((isListShuffle_perm hσ).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₁ : ∀ x ∈ V₁, x ∈ T := fun x hx =>
    hσ₀.mem_iff.mp ((isListShuffle_perm hσ).mem_iff.mpr (List.mem_append_right _ hx))
  constructor
  · intro h
    have hf := CanonicalSuffixSupport139.mem_shuffles_filter p h
    have hw' : (L ++ σ ++ R).Nodup := (perm_of_mem_shuffles lo up _ h).nodup_iff.mpr hnd
    obtain ⟨hLT', hRT'⟩ := context_disjoint hw' hσT
    rw [hlo, hup] at hf
    simpa only [List.filter_append, hout L hLT', hout R hRT', hout U₀ hU₀, hout U₂ hU₂,
      hout V₀ hV₀, hout V₂ hV₂, hin U₁ hU₁, hin V₁ hV₁,
      hin σ (fun x hx => hσT.mem_iff.mp hx), List.nil_append, List.append_nil] using hf
  · intro h
    have hs := CanonicalIntervalPhase133.shuffle_append hL
      (CanonicalIntervalPhase133.shuffle_append
        ((ActualBGFolded126.listShuffle_iff_mem U₁ V₁ σ).mpr h) hR)
    rw [hlo, hup]
    apply (ActualBGFolded126.listShuffle_iff_mem _ _ _).mp
    simpa only [List.append_assoc] using hs

/-- The two sub-blocks of a block inside a shuffle word are the filters of the two chains. -/
theorem block_parts {lo up L σ₀ R T : List ℕ} (hnd : (lo ++ up).Nodup)
    (h₀ : L ++ σ₀ ++ R ∈ shuffles lo up) (hσ₀ : σ₀.Perm T)
    {U₀ U₁ U₂ V₀ V₁ V₂ : List ℕ} (hlo : lo = U₀ ++ U₁ ++ U₂) (hup : up = V₀ ++ V₁ ++ V₂)
    (hL : IsListShuffle U₀ V₀ L) (hσ : IsListShuffle U₁ V₁ σ₀) (hR : IsListShuffle U₂ V₂ R) :
    lo.filter (fun x => decide (x ∈ T)) = U₁ ∧ up.filter (fun x => decide (x ∈ T)) = V₁ := by
  have hw : (L ++ σ₀ ++ R).Nodup :=
    (perm_of_mem_shuffles lo up _ h₀).nodup_iff.mpr hnd
  obtain ⟨hLT, hRT⟩ := context_disjoint hw hσ₀
  have hout : ∀ W : List ℕ, (∀ x ∈ W, x ∉ T) → W.filter (fun x => decide (x ∈ T)) = [] := by
    intro W hW
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa using hW x hx
  have hin : ∀ W : List ℕ, (∀ x ∈ W, x ∈ T) → W.filter (fun x => decide (x ∈ T)) = W := by
    intro W hW
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hW x hx
  have hU₀ : ∀ x ∈ U₀, x ∉ T := fun x hx =>
    hLT x ((isListShuffle_perm hL).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₀ : ∀ x ∈ V₀, x ∉ T := fun x hx =>
    hLT x ((isListShuffle_perm hL).mem_iff.mpr (List.mem_append_right _ hx))
  have hU₂ : ∀ x ∈ U₂, x ∉ T := fun x hx =>
    hRT x ((isListShuffle_perm hR).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₂ : ∀ x ∈ V₂, x ∉ T := fun x hx =>
    hRT x ((isListShuffle_perm hR).mem_iff.mpr (List.mem_append_right _ hx))
  have hU₁ : ∀ x ∈ U₁, x ∈ T := fun x hx =>
    hσ₀.mem_iff.mp ((isListShuffle_perm hσ).mem_iff.mpr (List.mem_append_left _ hx))
  have hV₁ : ∀ x ∈ V₁, x ∈ T := fun x hx =>
    hσ₀.mem_iff.mp ((isListShuffle_perm hσ).mem_iff.mpr (List.mem_append_right _ hx))
  rw [hlo, hup]
  constructor
  · simp only [List.filter_append, hout U₀ hU₀, hout U₂ hU₂, hin U₁ hU₁, List.nil_append,
      List.append_nil]
  · simp only [List.filter_append, hout V₀ hV₀, hout V₂ hV₂, hin V₁ hV₁, List.nil_append,
      List.append_nil]

theorem sum_map_ite_filter {M γ : Type*} [AddCommMonoid M] (Ls : List γ) (P : γ → Prop)
    [DecidablePred P] (f : γ → M) :
    (Ls.map fun p => if P p then f p else 0).sum =
      ((Ls.filter fun p => decide (P p)).map f).sum := by
  induction Ls with
  | nil => simp
  | cons a Ls ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem perms_nodup {T : List ℕ} (hT : T.Nodup) : T.permutations'.Nodup :=
  (List.permutations_perm_permutations' T).nodup_iff.mp (List.nodup_permutations T hT)

/-- **Sum reduction.** The block sum of a support-indicator family is the sum over the shuffles of
the two sub-blocks. -/
theorem sum_block {M : Type*} [AddCommMonoid M] {lo up L σ₀ R T : List ℕ} (hT : T.Nodup)
    (hnd : (lo ++ up).Nodup)
    (h₀ : L ++ σ₀ ++ R ∈ shuffles lo up) (hσ₀ : σ₀.Perm T)
    {U₀ U₁ U₂ V₀ V₁ V₂ : List ℕ} (hlo : lo = U₀ ++ U₁ ++ U₂) (hup : up = V₀ ++ V₁ ++ V₂)
    (hL : IsListShuffle U₀ V₀ L) (hσ : IsListShuffle U₁ V₁ σ₀) (hR : IsListShuffle U₂ V₂ R)
    (f : List ℕ → M) :
    (T.permutations'.map fun σ => if L ++ σ ++ R ∈ shuffles lo up then f σ else 0).sum =
      ((shuffles U₁ V₁).map f).sum := by
  rw [sum_map_ite_filter]
  have hUV : σ₀.Perm (U₁ ++ V₁) := isListShuffle_perm hσ
  have hUVnd : (U₁ ++ V₁).Nodup := hUV.nodup_iff.mp (hσ₀.nodup_iff.mpr hT)
  have hdis : ∀ x ∈ U₁, x ∉ V₁ := by
    intro x hx hx'
    rw [List.nodup_append] at hUVnd
    exact hUVnd.2.2 x hx x hx' rfl
  have hperm : (T.permutations'.filter fun σ => decide (L ++ σ ++ R ∈ shuffles lo up)).Perm
      (shuffles U₁ V₁) := by
    rw [List.perm_ext_iff_of_nodup ((perms_nodup hT).filter _)
      (CanonicalRowSupport132.shuffles_nodup_of_disjoint U₁ V₁ hdis)]
    intro σ
    rw [List.mem_filter, List.mem_permutations', decide_eq_true_eq]
    constructor
    · rintro ⟨hσT, hmem⟩
      exact (block_iff hnd h₀ hσ₀ hlo hup hL hσ hR σ hσT).mp hmem
    · intro hmem
      have hσT : σ.Perm T := (perm_of_mem_shuffles U₁ V₁ σ hmem).trans (hUV.symm.trans hσ₀)
      exact ⟨hσT, (block_iff hnd h₀ hσ₀ hlo hup hL hσ hR σ hσT).mpr hmem⟩
  exact (hperm.map f).sum_eq

theorem blocks_nodup (n l : ℕ) : (lowerBlock l ++ upperBlock n l).Nodup := by
  rw [List.nodup_append]
  refine ⟨CanonicalRowSupport132.lowerBlock_nodup l, CanonicalRowSupport132.upperBlock_nodup n l, ?_⟩
  rintro a ha b hb rfl
  exact CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l a ha hb

/-- The part of the block in the increasing lower chain of `ℓ`. -/
def lowerPart (T : List ℕ) (l : ℕ) : List ℕ := (lowerBlock l).filter fun x => decide (x ∈ T)

/-- The part of the block in the decreasing upper chain of `ℓ`. -/
def upperPart (n : ℕ) (T : List ℕ) (l : ℕ) : List ℕ :=
  (upperBlock n l).filter fun x => decide (x ∈ T)

/-! ### D. Supported blocks that are cyclic -/

/-- If the block of a supported word lies entirely in the lower or entirely in the upper chain, it is
a cyclic block. -/
theorem cyclic_of_empty_side {n l : ℕ} (hl : l ∈ hardLabels n)
    {T σ₀ U₀ U₁ U₂ V₀ V₁ V₂ : List ℕ}
    (hlo : lowerBlock l = U₀ ++ U₁ ++ U₂) (hup : upperBlock n l = V₀ ++ V₁ ++ V₂)
    (hσ : IsListShuffle U₁ V₁ σ₀) (hσ₀ : σ₀.Perm T) (hemp : U₁ = [] ∨ V₁ = []) :
    CyclicBlock n T := by
  have hlb := (CanonicalRowSupport132.mem_hardLabels_iff n l).mp hl
  rcases hemp with rfl | rfl
  · have he : σ₀ = V₁ := ActualBGFolded126.listShuffle_nil_left V₁ σ₀ hσ
    subst he
    have hup' : (List.range' (l + 1) (n - 2 - l)).reverse = V₀ ++ σ₀ ++ V₂ := hup
    have hr := infix_of_reverse_rangeFrom hup'
    have hlen := congrArg List.length hup'
    simp only [List.length_reverse, List.length_range', List.length_append] at hlen
    exact cyclicBlock_of_perm_rangeFrom (u := l + 1 + V₂.length) (m := σ₀.length) (by omega)
      (by omega) (by rw [← hr]; exact (List.reverse_perm σ₀).trans hσ₀)
  · have he : σ₀ = U₁ := ActualBGFolded126.listShuffle_nil_right U₁ σ₀ hσ
    subst he
    have hlo' : List.range' 2 (l - 2) = U₀ ++ σ₀ ++ U₂ := hlo
    have hr := infix_of_rangeFrom hlo'
    have hlen := congrArg List.length hlo'
    simp only [List.length_range', List.length_append] at hlen
    exact cyclicBlock_of_perm_rangeFrom (u := 2 + U₀.length) (m := σ₀.length) (by omega)
      (by omega) (by rw [← hr]; exact hσ₀)

/-- A non-empty suffix block of a supported column is cyclic (139 `supported_suffix_interval`). -/
theorem cyclic_of_suffix_term {n l : ℕ} {L σ T : List ℕ} (hne : σ ≠ [])
    (ht : (l, L ++ σ) ∈ terms n) (hσ : σ.Perm T) : CyclicBlock n T := by
  obtain ⟨u, v, hu, hul, hlv, hv, hp⟩ :=
    CanonicalSuffixSupport139.supported_suffix_interval n l L σ hne ht
  exact cyclicBlock_of_perm_rangeFrom (u := u) (m := v + 1 - u) (by omega) (by omega)
    (hp.symm.trans hσ)

/-- A root block (`1 :: σ` a prefix of the root word `1 :: σ ++ R`) of a supported column is cyclic. -/
theorem cyclic_of_root_term {n l : ℕ} {σ R T : List ℕ} (ht : (l, σ ++ R) ∈ terms n)
    (hσ : (1 :: σ).Perm T) : CyclicBlock n T := by
  obtain ⟨hl, ω, hω, heq⟩ := (CanonicalRowSupport132.mem_terms_iff n l _).mp ht
  have hlb := (CanonicalRowSupport132.mem_hardLabels_iff n l).mp hl
  rcases List.eq_nil_or_concat R with rfl | ⟨R', x, rfl⟩
  · have hcol : (σ ++ []).Perm (hardLabels n) := List.mem_permutations'.mp
      (CanonicalRowSupport132.mem_columns_of_mem_terms n l _ ht)
    rw [List.append_nil] at hcol
    refine ⟨(0, n - 2), ?_⟩
    rw [cseg_std_linear n 0 (n - 2) (by omega)]
    have h1 : List.range' (1 + 0) (n - 2) = 1 :: hardLabels n := by
      rw [hardLabels, show n - 2 = (n - 3) + 1 by omega, List.range'_succ]
    rw [h1]
    exact (hcol.cons 1).symm.trans hσ
  · simp only [List.concat_eq_append] at heq
    rw [← List.append_assoc] at heq
    obtain ⟨hpre, -⟩ := List.append_inj' heq rfl
    rw [← hpre] at hω
    have hω' := (ActualBGFolded126.listShuffle_iff_mem _ _ _).mpr hω
    obtain ⟨U₀, U₁, V₀, V₁, hlo, hup, hs, -⟩ :=
      CanonicalSuffixSupport139.listShuffle_split σ R' hω'
    have hlo' : List.range' 2 (l - 2) = [] ++ U₀ ++ U₁ := hlo
    have hup' : (List.range' (l + 1) (n - 2 - l)).reverse = [] ++ V₀ ++ V₁ := hup
    have hU := infix_of_rangeFrom hlo'
    have hV := infix_of_reverse_rangeFrom hup'
    have hlenU := congrArg List.length hlo'
    have hlenV := congrArg List.length hup'
    simp only [List.length_reverse, List.length_range', List.length_append, List.length_nil]
      at hlenU hlenV hU
    refine ⟨(n - 2 - V₀.length, V₀.length + 1 + U₀.length), ?_⟩
    rw [cseg_std_wrap n _ _ (by omega) (by omega) (by omega)]
    have e1 : 1 + (n - 2 - V₀.length) = l + 1 + V₁.length := by omega
    have e2 : n - 2 - (n - 2 - V₀.length) = V₀.length := by omega
    have e3 : V₀.length + 1 + U₀.length - V₀.length = U₀.length + 1 := by omega
    rw [e1, e2, e3, ← hV]
    have hU' : List.range' 1 (U₀.length + 1) = 1 :: U₀ := by
      rw [List.range'_succ]
      congr 1
      simpa using hU.symm
    rw [hU']
    have hσp : σ.Perm (U₀ ++ V₀) := isListShuffle_perm hs
    have hA : (V₀.reverse ++ 1 :: U₀).Perm (1 :: (U₀ ++ V₀)) :=
      List.perm_append_comm.trans (List.Perm.append_left (1 :: U₀) (List.reverse_perm V₀))
    exact hA.trans ((hσp.cons 1).symm.trans hσ)

/-! ### E. Inverted-cross-pair sums and the exponent `E` on a block -/

section

variable {K : Type*} [Field K]

/-- Append formula for the 102 inverted-cross-pair sums. -/
theorem icp_append (g : ℕ → ℕ → K) (U : List ℕ) : ∀ A B : List ℕ,
    ((invertedCrossPairs (A ++ B) U).map fun p => g p.1 p.2).sum =
      ((invertedCrossPairs A U).map fun p => g p.1 p.2).sum +
        ((invertedCrossPairs B U).map fun p => g p.1 p.2).sum +
        ((A.filter fun x => decide (x ∉ U)).map fun x =>
          ((B.filter fun y => decide (y ∈ U)).map fun y => g x y).sum).sum
  | [], B => by simp [invertedCrossPairs]
  | x :: A, B => by
    rw [List.cons_append]
    have ih := icp_append g U A B
    by_cases hx : x ∈ U
    · simp only [invertedCrossPairs, hx, ite_true, List.nil_append, ih, List.filter_cons,
        not_true_eq_false, decide_false]
      simp
    · simp only [invertedCrossPairs, hx, ite_false, List.map_append, List.sum_append, ih,
        List.filter_append, List.filter_cons, not_false_eq_true, decide_true, List.map_map]
      simp only [↓reduceIte, List.map_cons, List.sum_cons, Function.comp_def]
      ring

theorem cross_perm_left (g : ℕ → ℕ → K) (U : List ℕ) {A A' : List ℕ} (h : A.Perm A')
    (B : List ℕ) :
    ((A.filter fun x => decide (x ∉ U)).map fun x =>
        ((B.filter fun y => decide (y ∈ U)).map fun y => g x y).sum).sum =
      ((A'.filter fun x => decide (x ∉ U)).map fun x =>
        ((B.filter fun y => decide (y ∈ U)).map fun y => g x y).sum).sum :=
  ((h.filter _).map _).sum_eq

theorem cross_perm_right (g : ℕ → ℕ → K) (U A : List ℕ) {B B' : List ℕ} (h : B.Perm B') :
    ((A.filter fun x => decide (x ∉ U)).map fun x =>
        ((B.filter fun y => decide (y ∈ U)).map fun y => g x y).sum).sum =
      ((A.filter fun x => decide (x ∉ U)).map fun x =>
        ((B'.filter fun y => decide (y ∈ U)).map fun y => g x y).sum).sum := by
  congr 1
  apply List.map_congr_left
  intro x _
  exact ((h.filter _).map _).sum_eq

/-- **`E` on a block.** On two supported words `L ++ σ ++ R ++ [ℓ]`, `L ++ σ' ++ R ++ [ℓ]` with
`σ ~ σ'`, the literal 029 exponent minus the inverted-cross-pair sum of the block is the same. -/
theorem E_shift (n l : ℕ) (s : ℕ → ℕ → K) (hl : l ∈ hardLabels n) {L σ σ' R : List ℕ}
    (h : L ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (h' : L ++ σ' ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) (hp : σ.Perm σ') :
    E n s l (L ++ σ ++ R ++ [l]) -
        ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
      E n s l (L ++ σ' ++ R ++ [l]) -
        ((invertedCrossPairs σ' (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  rw [CanonicalRowSupport132.E_on_support n l s _ hl h,
    CanonicalRowSupport132.E_on_support n l s _ hl h']
  unfold BraidedPhaseDictionary111.inversionExponent
  rw [List.append_assoc L σ R, List.append_assoc L σ' R,
    icp_append (DiskPeriodBG.sp s) _ L, icp_append (DiskPeriodBG.sp s) _ L,
    icp_append (DiskPeriodBG.sp s) _ σ, icp_append (DiskPeriodBG.sp s) _ σ',
    cross_perm_left (DiskPeriodBG.sp s) _ hp R,
    cross_perm_right (DiskPeriodBG.sp s) _ L (hp.append_right R)]
  ring

end

/-! ### F. Algebra of three-element null blocks -/

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem numer_three_null (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) {x y z : V}
    (hx : B x x = 0) (hz : B z z = 0) : numer B [x, y, z] = -(2 * B x z) := by
  rw [numer_three]
  simp only [map_add, LinearMap.add_apply, hx, hz, hsymm z x]
  ring

omit [CharZero K] in
theorem prop_three_null (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) {x y z : V}
    (hx : B x x = 0) (hy : B y y = 0) (hz : B z z = 0) :
    prop B [x, y, z] = 2 * (B x y + B x z + B y z) := by
  simp only [prop, total, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply,
    hx, hy, hz, hsymm y x, hsymm z x, hsymm z y]
  ring

theorem perm_three {a b c x y z : ℕ} (h : [x, y, z].Perm [a, b, c]) :
    (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
      (x = a ∧ y = c ∧ z = b) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
  have hm : [x, y, z] ∈ [a, b, c].permutations' := List.mem_permutations'.mpr h
  have he : [a, b, c].permutations' =
      [[a, b, c], [b, a, c], [b, c, a], [a, c, b], [c, a, b], [c, b, a]] := rfl
  rw [he] at hm
  simpa using hm

omit [CharZero K] in
theorem e3_perm (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) (k : ℕ → V)
    {a b c x y z : ℕ} (h : [x, y, z].Perm [a, b, c]) :
    B (k a) (k b) * B (k b) (k c) * B (k c) (k a) =
      B (k x) (k y) * B (k y) (k z) * B (k z) (k x) := by
  rcases perm_three h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [hsymm (k _) (k _)] <;> ring

/-- The cubic moment identity of a null on-shell three-block (`X + Y + W = 0`). -/
theorem cubic_moment (η q Z X Y W : K) (h : X + Y + W = 0) :
    (6 * (η * (-q * (Z + 0) ^ 2 / 2 - q ^ 3 / 6)) * -(2 * Y) + 8 * X * W * Y * (η * q)) +
      ((6 * (η * (-q * (Z + 2 * W) ^ 2 / 2 - q ^ 3 / 6)) * -(2 * X) + 8 * X * W * Y * (η * q)) +
      ((6 * (η * (-q * (Z + (2 * Y + 2 * W)) ^ 2 / 2 - q ^ 3 / 6)) * -(2 * W) +
        8 * X * W * Y * (η * q)) + 0)) = 0 := by
  have hX : X = -Y - W := by linear_combination h
  subst hX
  ring

omit [CharZero K] in
theorem sp_eq_of_mem {s : ℕ → ℕ → K} {B : V →ₗ[K] V →ₗ[K] K} {k : ℕ → V}
    (hsymm : ∀ x y, B x y = B y x) {T : List ℕ}
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j)) {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) :
    DiskPeriodBG.sp s x y = 2 * B (k x) (k y) := by
  unfold DiskPeriodBG.sp
  split_ifs
  · exact hsk x hx y hy
  · rw [hsk y hy x hx, hsymm]

omit [CharZero K] in
/-- **Table-form shell.** Under null legs and the dictionary `s i j = 2 B(kᵢ, kⱼ)` on `T`, the
Cayley propagator of the block is the 029 region invariant `sA s T`. -/
theorem prop_eq_sA (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) (k : ℕ → V)
    (s : ℕ → ℕ → K) : ∀ T : List ℕ, (∀ i ∈ T, B (k i) (k i) = 0) →
      (∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j)) → prop B (T.map k) = DiskPeriodBG.sA s T
  | [], _, _ => by simp [prop, total, DiskPeriodBG.sA]
  | a :: t, hnull, hsk => by
    have ih := prop_eq_sA B hsymm k s t (fun i hi => hnull i (List.mem_cons_of_mem a hi))
      (fun i hi j hj => hsk i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))
    have hsp : (t.map fun b => DiskPeriodBG.sp s a b) = t.map fun b => 2 * B (k a) (k b) :=
      List.map_congr_left fun b hb =>
        sp_eq_of_mem hsymm hsk (List.mem_cons_self ..) (List.mem_cons_of_mem a hb)
    have h1 : B (k a) (t.map k).sum = (t.map fun b => B (k a) (k b)).sum := by
      rw [map_list_sum, List.map_map]
      rfl
    rw [DiskPeriodBG.sA, ← ih, hsp, List.sum_map_mul_left]
    simp only [prop, total, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [hsymm (t.map k).sum (k a), h1, hnull a (List.mem_cons_self ..)]
    ring

/-- The three-shuffle sum after the block reduction (both shapes `(2,1)` and `(1,2)`). -/
theorem three_shuffle_sum (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) (k : ℕ → V)
    (s : ℕ → ℕ → K) (U U₁ V₁ : List ℕ) (Efun : List ℕ → K) (η qq Z e : K)
    (hU : U₁ ≠ []) (hV : V₁ ≠ []) (hlen : (U₁ ++ V₁).length = 3)
    (hUin : ∀ x ∈ U₁, x ∈ U) (hVout : ∀ x ∈ V₁, x ∉ U)
    (hnull : ∀ i ∈ U₁ ++ V₁, B (k i) (k i) = 0)
    (hshell : prop B ((U₁ ++ V₁).map k) = 0)
    (hsk : ∀ i ∈ U₁ ++ V₁, ∀ j ∈ U₁ ++ V₁, s i j = 2 * B (k i) (k j))
    (he : ∀ x y z : ℕ, [x, y, z].Perm (U₁ ++ V₁) →
      e = 8 * (B (k x) (k y) * B (k y) (k z) * B (k z) (k x)))
    (hE : ∀ σ ∈ shuffles U₁ V₁, Efun σ =
      Z + ((invertedCrossPairs σ U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum) :
    ((shuffles U₁ V₁).map fun σ =>
      6 * (η * (-qq * Efun σ ^ 2 / 2 - qq ^ 3 / 6)) * numer B (σ.map k) + e * (η * qq)).sum = 0 := by
  rw [List.length_append] at hlen
  rcases U₁ with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, U₁⟩⟩⟩
  · exact absurd rfl hU
  · -- `U₁ = [a₁]`, `V₁ = [d₁, d₂]`
    rcases V₁ with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, V₁⟩⟩⟩
    · exact absurd rfl hV
    · simp at hlen
    · have hsh : shuffles [a₁] [d₁, d₂] = [[a₁, d₁, d₂], [d₁, a₁, d₂], [d₁, d₂, a₁]] := rfl
      have e1 := hE [a₁, d₁, d₂] (by rw [hsh]; simp)
      have e2 := hE [d₁, a₁, d₂] (by rw [hsh]; simp)
      have e3 := hE [d₁, d₂, a₁] (by rw [hsh]; simp)
      have ha₁ : a₁ ∈ U := hUin a₁ (by simp)
      have hd₁ : d₁ ∉ U := hVout d₁ (by simp)
      have hd₂ : d₂ ∉ U := hVout d₂ (by simp)
      have i1 : ((invertedCrossPairs [a₁, d₁, d₂] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = 0 := by
        simp [invertedCrossPairs, ha₁, hd₁, hd₂]
      have i2 : ((invertedCrossPairs [d₁, a₁, d₂] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = DiskPeriodBG.sp s d₁ a₁ := by
        simp [invertedCrossPairs, ha₁, hd₁, hd₂]
      have i3 : ((invertedCrossPairs [d₁, d₂, a₁] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = DiskPeriodBG.sp s d₁ a₁ + DiskPeriodBG.sp s d₂ a₁ := by
        simp [invertedCrossPairs, ha₁, hd₁, hd₂]
      have ma : a₁ ∈ [a₁] ++ [d₁, d₂] := by simp
      have m1 : d₁ ∈ [a₁] ++ [d₁, d₂] := by simp
      have m2 : d₂ ∈ [a₁] ++ [d₁, d₂] := by simp
      have hsh3 := hshell
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hsh3
      rw [prop_three_null B hsymm (hnull a₁ ma) (hnull d₁ m1) (hnull d₂ m2)] at hsh3
      have he' := he a₁ d₁ d₂ (List.Perm.refl _)
      rw [hsh]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [e1, e2, e3, i1, i2, i3, sp_eq_of_mem hsymm hsk m1 ma, sp_eq_of_mem hsymm hsk m2 ma,
        numer_three_null B hsymm (hnull a₁ ma) (hnull d₂ m2),
        numer_three_null B hsymm (hnull d₁ m1) (hnull d₂ m2),
        numer_three_null B hsymm (hnull d₁ m1) (hnull a₁ ma)]
      rw [hsymm (k d₁) (k a₁), hsymm (k d₂) (k a₁)] at *
      subst he'
      linear_combination cubic_moment η qq Z (B (k d₁) (k d₂)) (B (k a₁) (k d₂))
        (B (k a₁) (k d₁)) (by linear_combination (1 / 2 : K) * hsh3)
    · simp at hlen; omega
  · -- `U₁ = [a₁, a₂]`, `V₁ = [d]`
    rcases V₁ with _ | ⟨d, _ | ⟨d₂, V₁⟩⟩
    · exact absurd rfl hV
    · have hsh : shuffles [a₁, a₂] [d] = [[a₁, a₂, d], [a₁, d, a₂], [d, a₁, a₂]] := rfl
      have e1 := hE [a₁, a₂, d] (by rw [hsh]; simp)
      have e2 := hE [a₁, d, a₂] (by rw [hsh]; simp)
      have e3 := hE [d, a₁, a₂] (by rw [hsh]; simp)
      have ha₁ : a₁ ∈ U := hUin a₁ (by simp)
      have ha₂ : a₂ ∈ U := hUin a₂ (by simp)
      have hd : d ∉ U := hVout d (by simp)
      have i1 : ((invertedCrossPairs [a₁, a₂, d] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = 0 := by
        simp [invertedCrossPairs, ha₁, ha₂, hd]
      have i2 : ((invertedCrossPairs [a₁, d, a₂] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = DiskPeriodBG.sp s d a₂ := by
        simp [invertedCrossPairs, ha₁, ha₂, hd]
      have i3 : ((invertedCrossPairs [d, a₁, a₂] U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum = DiskPeriodBG.sp s d a₁ + DiskPeriodBG.sp s d a₂ := by
        simp [invertedCrossPairs, ha₁, ha₂, hd]
      have m1 : a₁ ∈ [a₁, a₂] ++ [d] := by simp
      have m2 : a₂ ∈ [a₁, a₂] ++ [d] := by simp
      have md : d ∈ [a₁, a₂] ++ [d] := by simp
      have hsh3 := hshell
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hsh3
      rw [prop_three_null B hsymm (hnull a₁ m1) (hnull a₂ m2) (hnull d md)] at hsh3
      have he' := he a₁ a₂ d (List.Perm.refl _)
      rw [hsh]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [e1, e2, e3, i1, i2, i3, sp_eq_of_mem hsymm hsk md m1, sp_eq_of_mem hsymm hsk md m2,
        numer_three_null B hsymm (hnull a₁ m1) (hnull d md),
        numer_three_null B hsymm (hnull a₁ m1) (hnull a₂ m2),
        numer_three_null B hsymm (hnull d md) (hnull a₂ m2)]
      rw [hsymm (k d) (k a₁), hsymm (k d) (k a₂)] at *
      subst he'
      linear_combination cubic_moment η qq Z (B (k a₁) (k a₂)) (B (k a₁) (k d))
        (B (k a₂) (k d)) (by linear_combination (1 / 2 : K) * hsh3)
    · simp at hlen; omega
  · simp at hlen
    have := List.length_pos_of_ne_nil hV
    omega

end

/-! ### G. The row identities R1 (N3) and R2 (N4) -/

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- **Root blocks.** If the root word `1 :: σ ++ R` of the column `σ ++ R` starts with an ordering
`1 :: σ` of a non-cyclic `T`, both rows vanish there. -/
theorem rows_zero_of_root_block (n : ℕ) (s : ℕ → ℕ → K) (T : List ℕ)
    (hnc : ¬ CyclicBlock n T) (σ R : List ℕ) (hσ : (1 :: σ).Perm T) :
    K1row n s (σ ++ R) = 0 ∧ K3row n s (σ ++ R) = 0 :=
  rows_zero_of_no_terms n s _ fun _ ht => hnc (cyclic_of_root_term ht hσ)

/-- **R1 (N3): the hard leading row vanishes on a non-cyclic block.** -/
theorem hardLeadingRow_zero (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (L R : List ℕ) :
    (T.permutations'.map fun σ => K1row n s (L ++ σ ++ R) * numer B (σ.map k)).sum = 0 := by
  have hTne : T ≠ [] := by
    rintro rfl
    exact hnc (cyclicBlock_nil n)
  rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    have hσT := List.mem_permutations'.mp hσ
    have hσne : σ ≠ [] := by
      rintro rfl
      exact hTne hσT.nil_eq.symm
    rw [(rows_zero_of_no_terms n s _ fun _ ht =>
      hnc (cyclic_of_suffix_term hσne (by simpa using ht) hσT)).1, zero_mul]
  · simp only [List.concat_eq_append]
    have hw : ∀ σ : List ℕ, L ++ σ ++ (R' ++ [l]) = (L ++ σ ++ R') ++ [l] := fun σ => by
      simp only [List.append_assoc]
    simp only [hw, K1row_snoc, ite_mul, zero_mul]
    by_cases hl : l ∈ hardLabels n
    · simp only [hl, true_and]
      by_cases hex : ∃ σ₀, σ₀.Perm T ∧
          L ++ σ₀ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)
      · obtain ⟨σ₀, hσ₀, h₀⟩ := hex
        obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := block_split h₀
        rw [sum_block hT (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
          (fun σ => (eta n l : K) * q n s l * numer B (σ.map k)), List.sum_map_mul_left]
        have hUV : (U₁ ++ V₁).Perm T := (isListShuffle_perm hσ).symm.trans hσ₀
        have hU1 : U₁ ≠ [] := fun h =>
          hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inl h))
        have hV1 : V₁ ≠ [] := fun h =>
          hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inr h))
        have hzero : ((shuffles U₁ V₁).map fun σ => numer B (σ.map k)).sum = 0 := by
          by_cases hev : T.length % 2 = 0
          · apply List.sum_eq_zero
            intro x hx
            obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hx
            apply numer_of_even
            rw [List.length_map, ((perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV).length_eq]
            exact hev
          · have h2 : 2 ≤ T.length := by
              rw [← hUV.length_eq, List.length_append]
              have := List.length_pos_of_ne_nil hU1
              have := List.length_pos_of_ne_nil hV1
              omega
            exact ActualCayleyPrimitive153.numerator_shuffle_zero_nat B k hsymm T hT
              (by omega) (by omega) hnull hshell hreg U₁ V₁ hU1 hV1 hUV
        rw [hzero, mul_zero]
      · apply List.sum_eq_zero
        intro x hx
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right_iff]
        exact fun h => absurd ⟨σ, List.mem_permutations'.mp hσ, h⟩ hex
    · simp [hl]

/-- **R2 (N4): the hard cut row identity on a non-cyclic three-element block.** -/
theorem hardCutRow_zero (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (a b c : ℕ) (hT : [a, b, c].Nodup)
    (hnc : ¬ CyclicBlock n [a, b, c])
    (hnull : ∀ i ∈ [a, b, c], B (k i) (k i) = 0) (hshell : prop B ([a, b, c].map k) = 0)
    (hsk : ∀ i ∈ [a, b, c], ∀ j ∈ [a, b, c], s i j = 2 * B (k i) (k j))
    (L R : List ℕ) :
    ([a, b, c].permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * numer B (σ.map k) +
        s a b * s b c * s c a * K1row n s (L ++ σ ++ R)).sum = 0 := by
  have hTne : [a, b, c] ≠ [] := by simp
  rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    have hσT := List.mem_permutations'.mp hσ
    have hσne : σ ≠ [] := by
      rintro rfl
      exact hTne hσT.nil_eq.symm
    obtain ⟨h1, h3⟩ := rows_zero_of_no_terms n s (L ++ σ ++ []) fun _ ht =>
      hnc (cyclic_of_suffix_term hσne (by simpa using ht) hσT)
    rw [h1, h3]
    ring
  · simp only [List.concat_eq_append]
    have hw : ∀ σ : List ℕ, L ++ σ ++ (R' ++ [l]) = (L ++ σ ++ R') ++ [l] := fun σ => by
      simp only [List.append_assoc]
    rw [show ([a, b, c].permutations'.map fun σ =>
        6 * K3row n s (L ++ σ ++ (R' ++ [l])) * numer B (σ.map k) +
          s a b * s b c * s c a * K1row n s (L ++ σ ++ (R' ++ [l]))) =
        [a, b, c].permutations'.map fun σ =>
          if l ∈ hardLabels n ∧ L ++ σ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l) then
            6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
              q n s l ^ 3 / 6)) * numer B (σ.map k) + s a b * s b c * s c a * ((eta n l : K) * q n s l)
          else 0 from List.map_congr_left fun σ _ => by
        rw [hw, K1row_snoc, K3row_snoc]
        split_ifs <;> ring]
    by_cases hl : l ∈ hardLabels n
    · simp only [hl, true_and]
      by_cases hex : ∃ σ₀, σ₀.Perm [a, b, c] ∧
          L ++ σ₀ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)
      · obtain ⟨σ₀, hσ₀, h₀⟩ := hex
        obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := block_split h₀
        rw [sum_block hT (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
          (fun σ => 6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
              q n s l ^ 3 / 6)) * numer B (σ.map k) + s a b * s b c * s c a * ((eta n l : K) * q n s l))]
        have hUV : (U₁ ++ V₁).Perm [a, b, c] := (isListShuffle_perm hσ).symm.trans hσ₀
        have hU1 : U₁ ≠ [] := fun h =>
          hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inl h))
        have hV1 : V₁ ≠ [] := fun h =>
          hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inr h))
        have hE : ∀ σ ∈ shuffles U₁ V₁, E n s l (L ++ σ ++ R' ++ [l]) =
            (E n s l (L ++ σ₀ ++ R' ++ [l]) -
              ((invertedCrossPairs σ₀ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum) +
            ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
          intro σ hσm
          have hσT : σ.Perm [a, b, c] := (perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV
          have hmem := (block_iff (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR σ hσT).mpr hσm
          have := E_shift n l s hl hmem h₀ (hσT.trans hσ₀.symm)
          linear_combination this
        refine three_shuffle_sum B hsymm k s (lowerBlock l) U₁ V₁
          (fun σ => E n s l (L ++ σ ++ R' ++ [l])) (eta n l : K) (q n s l) _
          (s a b * s b c * s c a) hU1 hV1 (by rw [hUV.length_eq]; rfl)
          (fun x hx => by rw [hlo]; simp [hx])
          (fun x hx hxl => CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l x hxl
            (by rw [hup]; simp [hx]))
          (fun i hi => hnull i (hUV.subset hi))
          (by
            have hs := (hUV.map k).sum_eq
            simp only [prop, total] at hshell ⊢
            rw [hs]
            exact hshell)
          (fun i hi j hj => hsk i (hUV.subset hi) j (hUV.subset hj))
          (fun x y z hxyz => by
            have hp := e3_perm B hsymm k (hxyz.trans hUV)
            rw [hsk a (by simp) b (by simp), hsk b (by simp) c (by simp), hsk c (by simp) a (by simp),
              ← hp]
            ring)
          hE
      · apply List.sum_eq_zero
        intro x hx
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right_iff]
        exact fun h => absurd ⟨σ, List.mem_permutations'.mp hσ, h⟩ hex
    · simp [hl]

/-- R1 with the block on shell in the 029 table form `sA s T = 0` (dictionary `s = 2B` on `T`). -/
theorem hardLeadingRow_zero_table (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j)) (hshell : DiskPeriodBG.sA s T = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (L R : List ℕ) :
    (T.permutations'.map fun σ => K1row n s (L ++ σ ++ R) * numer B (σ.map k)).sum = 0 :=
  hardLeadingRow_zero n s B k hsymm T hT hnc hnull
    (by rw [prop_eq_sA B hsymm k s T hnull hsk]; exact hshell) hreg L R

/-- R1 for a three-element block (the sub-block regularity is vacuous). -/
theorem hardLeadingRow_zero_three (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (a b c : ℕ) (hT : [a, b, c].Nodup)
    (hnc : ¬ CyclicBlock n [a, b, c])
    (hnull : ∀ i ∈ [a, b, c], B (k i) (k i) = 0) (hshell : prop B ([a, b, c].map k) = 0)
    (L R : List ℕ) :
    ([a, b, c].permutations'.map fun σ => K1row n s (L ++ σ ++ R) * numer B (σ.map k)).sum = 0 :=
  hardLeadingRow_zero n s B k hsymm [a, b, c] hT hnc hnull hshell
    (fun U _ h3 hlt _ => by simp at hlt; omega) L R

/-- R2 with the block on shell in the 029 table form `sA s [a, b, c] = 0`. -/
theorem hardCutRow_zero_table (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (a b c : ℕ) (hT : [a, b, c].Nodup)
    (hnc : ¬ CyclicBlock n [a, b, c])
    (hnull : ∀ i ∈ [a, b, c], B (k i) (k i) = 0)
    (hsk : ∀ i ∈ [a, b, c], ∀ j ∈ [a, b, c], s i j = 2 * B (k i) (k j))
    (hshell : DiskPeriodBG.sA s [a, b, c] = 0)
    (L R : List ℕ) :
    ([a, b, c].permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * numer B (σ.map k) +
        s a b * s b c * s c a * K1row n s (L ++ σ ++ R)).sum = 0 :=
  hardCutRow_zero n s B k hsymm a b c hT hnc hnull
    (by rw [prop_eq_sA B hsymm k s _ hnull hsk]; exact hshell) hsk L R


open Classical in
omit [CharZero K] in
/-- **The hard leading block sum for an arbitrary block** (cyclic or not): at a column ending in `ℓ`,
the block sum is `η_ℓ q_ℓ` times the Cayley sum over the shuffles of the lower and upper parts
`T ∩ lowerBlock ℓ` (increasing) and `T ∩ upperBlock n ℓ` (decreasing), or `0` if no ordering of the
block is supported. -/
theorem leadingBlockSum_eq (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ) (hT : T.Nodup) (L R : List ℕ) (l : ℕ) :
    (T.permutations'.map fun σ => K1row n s (L ++ σ ++ R ++ [l]) * numer B (σ.map k)).sum =
      if l ∈ hardLabels n ∧
          ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        (eta n l : K) * q n s l *
          ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ => numer B (σ.map k)).sum
      else 0 := by
  simp only [K1row_snoc, ite_mul, zero_mul]
  by_cases h : l ∈ hardLabels n ∧
      ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨hl, σ₀, hσ₀, h₀⟩ := h
    simp only [hl, true_and]
    obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := block_split h₀
    obtain ⟨hf1, hf2⟩ := block_parts (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
    rw [sum_block hT (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
      (fun σ => (eta n l : K) * q n s l * numer B (σ.map k)), List.sum_map_mul_left, lowerPart,
      upperPart, hf1, hf2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right_iff]
    exact fun h' => absurd ⟨h'.1, σ, List.mem_permutations'.mp hσ, h'.2⟩ h

open Classical in
omit [CharZero K] in
/-- **One-sided blocks (the interior mechanism of R3).** If the block lies in one chain of `ℓ` (as
every cyclic interval of hard labels avoiding `ℓ` does), the leading block sum is `η_ℓ q_ℓ` times the
Cayley numerator of the chain-ordered block. -/
theorem leadingBlockSum_one_sided (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ) (hT : T.Nodup) (L R : List ℕ) (l : ℕ)
    (hside : lowerPart T l = [] ∨ upperPart n T l = []) :
    (T.permutations'.map fun σ => K1row n s (L ++ σ ++ R ++ [l]) * numer B (σ.map k)).sum =
      if l ∈ hardLabels n ∧
          ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        (eta n l : K) * q n s l * numer B ((lowerPart T l ++ upperPart n T l).map k)
      else 0 := by
  rw [leadingBlockSum_eq n s B k T hT L R l]
  congr 1
  rcases hside with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- Expansion of a block cut-row sum in the moments of the inverted-cross-pair shift `x`. -/
theorem moment_expand {α : Type*} (S : List α) (num x : α → K) (η q Z b : K) :
    (S.map fun σ => 6 * (η * (-q * (Z + x σ) ^ 2 / 2 - q ^ 3 / 6)) * num σ + b * (η * q)).sum =
      -3 * η * q * (Z ^ 2 * (S.map num).sum + 2 * Z * (S.map fun σ => x σ * num σ).sum +
        (S.map fun σ => x σ ^ 2 * num σ).sum) - η * q ^ 3 * (S.map num).sum +
        (S.length : K) * (b * (η * q)) := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-! ### H. Word-level form (the root-last words `1 :: r ++ [n − 1] = L₁ ++ τ ++ R₁` of 229)

For a contracted word `(L₁, R₁)` the sums below run, for each ordering `τ` of `T`, over the columns
`r` whose root-last word is `L₁ ++ τ ++ R₁` (at most one); this is the `col c τ` bookkeeping of
Task N and of 229 `cutColumn`. -/

/-- Splitting off the last letter of `P ++ R₁`. -/
theorem snoc_split {X P R₁ : List ℕ} {z : ℕ} (h : X ++ [z] = P ++ R₁) :
    (R₁ = [] ∧ X ++ [z] = P) ∨ ∃ R : List ℕ, R₁ = R ++ [z] ∧ X = P ++ R := by
  rcases List.eq_nil_or_concat R₁ with rfl | ⟨R, y, rfl⟩
  · left
    rw [List.append_nil] at h
    exact ⟨rfl, h⟩
  · right
    simp only [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨R, by rw [h2], h1⟩

/-- The last letter of a word ending in a non-empty block lies in the block. -/
theorem last_mem_block {X P τ : List ℕ} {z : ℕ} (hτne : τ ≠ []) (h : X ++ [z] = P ++ τ) :
    z ∈ τ := by
  rcases List.eq_nil_or_concat τ with rfl | ⟨τ', t, rfl⟩
  · exact absurd rfl hτne
  · simp only [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨-, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    rw [h2]
    simp

/-- Case split of a root-last word containing a block that avoids the last letter `n − 1`: either
the block contains the root (`L₁ = []`), or the contracted word is `(1 :: L, R ++ [n − 1])` and the
column is `L ++ τ ++ R`. -/
theorem word_cases {n : ℕ} {T τ r L₁ R₁ : List ℕ} (hT1 : n - 1 ∉ T) (hτ : τ.Perm T)
    (hτne : τ ≠ []) (h : 1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁) :
    (∃ σ R : List ℕ, (1 :: σ).Perm T ∧ r = σ ++ R) ∨
      (∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1] ∧ r = L ++ τ ++ R) := by
  rcases L₁ with _ | ⟨y, L⟩
  · left
    rcases τ with _ | ⟨x, σ⟩
    · exact absurd rfl hτne
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rcases snoc_split h2 with ⟨-, h3⟩ | ⟨R, -, hr⟩
      · exfalso
        have hm : n - 1 ∈ σ := by rw [← h3]; simp
        exact hT1 (hτ.subset (List.mem_cons_of_mem _ hm))
      · exact ⟨σ, R, hτ, hr⟩
  · right
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rcases snoc_split h2 with ⟨-, h3⟩ | ⟨R, hR, hr⟩
    · exact absurd (hτ.subset (last_mem_block hτne h3)) hT1
    · exact ⟨L, R, rfl, hR, hr⟩

/-- A filter of the columns by a predicate that singles out `v`. -/
theorem filter_single {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M)
    (hf : ∀ r, r ∉ columns n → f r = 0) (v : List ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (hP : ∀ r, P r ↔ r = v) :
    (((columns n).filter fun r => decide (P r)).map f).sum = f v := by
  by_cases hv : v ∈ columns n
  · have hperm : ((columns n).filter fun r => decide (P r)).Perm [v] := by
      rw [List.perm_ext_iff_of_nodup ((CanonicalRowSupport132.columns_nodup n).filter _)
        (List.nodup_singleton v)]
      intro r
      rw [List.mem_filter, decide_eq_true_eq, hP, List.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hv, rfl⟩
    rw [(hperm.map f).sum_eq]
    simp
  · rw [hf v hv]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter, decide_eq_true_eq, hP] at hr
    exact absurd (by rw [← hr.2]; exact hr.1) hv

/-- Word-level sum for an interior contracted word `(1 :: L, R ++ [n − 1])`. -/
theorem word_sum_interior {M : Type*} [AddCommMonoid M] (n : ℕ) (T L R : List ℕ)
    (g : List ℕ → List ℕ → M) (hcol : ∀ r τ, r ∉ columns n → g r τ = 0) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = (1 :: L) ++ τ ++ (R ++ [n - 1]))).map
        fun r => g r τ).sum).sum =
      (T.permutations'.map fun τ => g (L ++ τ ++ R) τ).sum := by
  congr 1
  apply List.map_congr_left
  intro τ _
  refine filter_single n (fun r => g r τ) (fun r hr => hcol r τ hr) (L ++ τ ++ R)
    (fun r => 1 :: r ++ [n - 1] = (1 :: L) ++ τ ++ (R ++ [n - 1])) (fun r => ?_)
  constructor
  · intro h
    simp only [List.cons_append, List.cons.injEq, true_and] at h
    rw [← List.append_assoc] at h
    exact List.append_cancel_right h
  · rintro rfl
    simp

/-- Word-level sums vanish for every other contracted word, when the summand vanishes on root blocks. -/
theorem word_sum_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (T L₁ R₁ : List ℕ) (hT1 : n - 1 ∉ T)
    (hTne : T ≠ []) (g : List ℕ → List ℕ → M)
    (hroot : ∀ σ R τ, (1 :: σ).Perm T → g (σ ++ R) τ = 0)
    (hno : ¬ ∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1]) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map
        fun r => g r τ).sum).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
  have hτT := List.mem_permutations'.mp hτ
  have hτne : τ ≠ [] := by
    rintro rfl
    exact hTne hτT.nil_eq.symm
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_filter, decide_eq_true_eq] at hr
  rcases word_cases hT1 hτT hτne hr.2 with ⟨σ, R, hσ, rfl⟩ | ⟨L, R, h1, h2, -⟩
  · exact hroot σ R τ hσ
  · exact absurd ⟨L, R, h1, h2⟩ hno

omit [CharZero K] in
theorem rows_zero_of_not_column (n : ℕ) (s : ℕ → ℕ → K) {r : List ℕ} (hr : r ∉ columns n) :
    K1row n s r = 0 ∧ K3row n s r = 0 :=
  rows_zero_of_no_terms n s r fun l ht =>
    hr (CanonicalRowSupport132.mem_columns_of_mem_terms n l r ht)

/-- **R1, word level.** For every contracted word `(L₁, R₁)` (block avoiding `n − 1`). -/
theorem hardLeadingRow_zero_word (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hT1 : n - 1 ∉ T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (L₁ R₁ : List ℕ) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map
        fun r => K1row n s r * numer B (τ.map k)).sum).sum = 0 := by
  have hTne : T ≠ [] := by
    rintro rfl
    exact hnc (cyclicBlock_nil n)
  by_cases hex : ∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1]
  · obtain ⟨L, R, rfl, rfl⟩ := hex
    rw [word_sum_interior n T L R (fun r τ => K1row n s r * numer B (τ.map k))
      (fun r τ hr => by rw [(rows_zero_of_not_column n s hr).1, zero_mul])]
    exact hardLeadingRow_zero n s B k hsymm T hT hnc hnull hshell hreg L R
  · exact word_sum_zero n T L₁ R₁ hT1 hTne (fun r τ => K1row n s r * numer B (τ.map k))
      (fun σ R τ hσ => by rw [(rows_zero_of_root_block n s T hnc σ R hσ).1, zero_mul]) hex

/-- **R2, word level.** For every contracted word `(L₁, R₁)` (block avoiding `n − 1`). -/
theorem hardCutRow_zero_word (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (a b c : ℕ) (hT : [a, b, c].Nodup)
    (hnc : ¬ CyclicBlock n [a, b, c]) (hT1 : n - 1 ∉ [a, b, c])
    (hnull : ∀ i ∈ [a, b, c], B (k i) (k i) = 0) (hshell : prop B ([a, b, c].map k) = 0)
    (hsk : ∀ i ∈ [a, b, c], ∀ j ∈ [a, b, c], s i j = 2 * B (k i) (k j))
    (L₁ R₁ : List ℕ) :
    ([a, b, c].permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map
        fun r => 6 * K3row n s r * numer B (τ.map k) + s a b * s b c * s c a * K1row n s r).sum).sum
      = 0 := by
  have hTne : [a, b, c] ≠ [] := by simp
  by_cases hex : ∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1]
  · obtain ⟨L, R, rfl, rfl⟩ := hex
    rw [word_sum_interior n [a, b, c] L R
      (fun r τ => 6 * K3row n s r * numer B (τ.map k) + s a b * s b c * s c a * K1row n s r)
      (fun r τ hr => by
        rw [(rows_zero_of_not_column n s hr).1, (rows_zero_of_not_column n s hr).2]
        ring)]
    exact hardCutRow_zero n s B k hsymm a b c hT hnc hnull hshell hsk L R
  · exact word_sum_zero n [a, b, c] L₁ R₁ hT1 hTne
      (fun r τ => 6 * K3row n s r * numer B (τ.map k) + s a b * s b c * s c a * K1row n s r)
      (fun σ R τ hσ => by
        rw [(rows_zero_of_root_block n s _ hnc σ R hσ).1,
          (rows_zero_of_root_block n s _ hnc σ R hσ).2]
        ring) hex

end

/-! ### I. Blocks of arbitrary size: moments and the explicit cut constant

For a non-cyclic block the whole K3 part is controlled by the inverted-cross-pair shift `x_σ`:
`6·A3 + b·K1Σ = η_ℓ q_ℓ (|Sh| b − 3 M₂)` once `M₀ = Σ numer = 0` (153) and `M₁ = Σ x·numer = 0`.
`M₁ = 0` is proved here when one part of the split is a singleton (152, fundamental BCJ); in general
it is the named hypothesis of `hardCutRow_zero_general` (not proved). -/

section

variable {α : Type*}

theorem shuffles_single_left (a : α) : ∀ V : List α,
    shuffles [a] V = (CayleyRowIdentity.cuts V).map fun p => p.1 ++ a :: p.2
  | [] => rfl
  | y :: ys => by
    rw [shuffles_cons_cons, shuffles_single_left a ys, CayleyRowIdentity.cuts_cons]
    simp [List.map_map, Function.comp_def]

theorem shuffles_single_right (d : α) : ∀ U : List α,
    shuffles U [d] = ((CayleyRowIdentity.cuts U).map fun p => p.1 ++ d :: p.2).reverse
  | [] => rfl
  | x :: xs => by
    rw [shuffles_cons_cons, shuffles_single_right d xs, CayleyRowIdentity.cuts_cons]
    simp [List.map_map, Function.comp_def, List.map_reverse]

end

section

variable {K : Type*} [Field K]

theorem sum_map_sub_aux {α : Type*} (l : List α) (f g : α → K) :
    (l.map fun p => f p - g p).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem icp_zero_of_mem (g : ℕ → ℕ → K) {U : List ℕ} : ∀ P : List ℕ, (∀ x ∈ P, x ∈ U) →
    ((invertedCrossPairs P U).map fun p => g p.1 p.2).sum = 0
  | [], _ => by simp [invertedCrossPairs]
  | x :: P, h => by
    have hx : x ∈ U := h x (by simp)
    simp only [invertedCrossPairs, hx, ite_true, List.nil_append]
    exact icp_zero_of_mem g P (fun y hy => h y (by simp [hy]))

theorem icp_zero_of_not_mem (g : ℕ → ℕ → K) {U : List ℕ} : ∀ P : List ℕ, (∀ x ∈ P, x ∉ U) →
    ((invertedCrossPairs P U).map fun p => g p.1 p.2).sum = 0
  | [], _ => by simp [invertedCrossPairs]
  | x :: P, h => by
    have hx : x ∉ U := h x (by simp)
    have hf : P.filter (fun y => decide (y ∈ U)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by simpa using h y (by simp [hy]))
    simp only [invertedCrossPairs, hx, ite_false, hf, List.map_nil, List.nil_append]
    exact icp_zero_of_not_mem g P (fun y hy => h y (by simp [hy]))

theorem icp_insert_lower (g : ℕ → ℕ → K) {U : List ℕ} (P₁ P₂ : List ℕ) (a : ℕ) (ha : a ∈ U)
    (h₁ : ∀ x ∈ P₁, x ∉ U) (h₂ : ∀ x ∈ P₂, x ∉ U) :
    ((invertedCrossPairs (P₁ ++ a :: P₂) U).map fun p => g p.1 p.2).sum =
      (P₁.map fun x => g x a).sum := by
  rw [icp_append, icp_zero_of_not_mem g P₁ h₁]
  have e1 : ((invertedCrossPairs (a :: P₂) U).map fun p => g p.1 p.2).sum = 0 := by
    simp only [invertedCrossPairs, ha, ite_true, List.nil_append]
    exact icp_zero_of_not_mem g P₂ h₂
  have f1 : P₁.filter (fun x => decide (x ∉ U)) = P₁ :=
    List.filter_eq_self.mpr (fun x hx => by simpa using h₁ x hx)
  have f2 : (a :: P₂).filter (fun y => decide (y ∈ U)) = [a] := by
    have hf : P₂.filter (fun y => decide (y ∈ U)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by simpa using h₂ y hy)
    simp [ha, hf]
  rw [e1, f1, f2]
  simp

theorem icp_insert_upper (g : ℕ → ℕ → K) {U : List ℕ} (P₁ P₂ : List ℕ) (d : ℕ) (hd : d ∉ U)
    (h₁ : ∀ x ∈ P₁, x ∈ U) (h₂ : ∀ x ∈ P₂, x ∈ U) :
    ((invertedCrossPairs (P₁ ++ d :: P₂) U).map fun p => g p.1 p.2).sum =
      (P₂.map fun y => g d y).sum := by
  rw [icp_append, icp_zero_of_mem g P₁ h₁]
  have hf : P₂.filter (fun y => decide (y ∈ U)) = P₂ :=
    List.filter_eq_self.mpr (fun y hy => by simpa using h₂ y hy)
  have e1 : ((invertedCrossPairs (d :: P₂) U).map fun p => g p.1 p.2).sum =
      (P₂.map fun y => g d y).sum := by
    simp only [invertedCrossPairs, hd, ite_false, hf, List.map_append, List.sum_append,
      List.map_map]
    rw [icp_zero_of_mem g P₂ h₂]
    simp [Function.comp_def]
  have f1 : P₁.filter (fun x => decide (x ∉ U)) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by simpa using h₁ x hx)
  rw [e1, f1]
  simp

end

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Label-form sub-block regularity implies the vector form used by 152. -/
theorem regV_of_reg (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0) :
    ∀ W : List V, W.Subperm (T.map k) → 3 ≤ W.length → W.length < T.length →
      W.length % 2 = 1 → prop B W ≠ 0 := by
  intro W hW h3 hlt ho
  obtain ⟨W', hp, hs⟩ := hW
  obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp hs
  have hl : u.length = W.length := by rw [← hp.length_eq, List.length_map]
  have hprop : prop B W = prop B (u.map k) := by
    simp only [prop, total]
    rw [hp.sum_eq]
  rw [hprop]
  exact hreg u hu.subperm (by omega) (by omega) (by omega)

/-- **First moment, singleton lower part** (152 fundamental BCJ). -/
theorem firstMoment_left_single (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x)
    (k : ℕ → V) (s : ℕ → ℕ → K) (T : List ℕ) (hT : T.Nodup)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (U : List ℕ) (a : ℕ) (V₁ : List ℕ) (hV : V₁ ≠ []) (hperm : (a :: V₁).Perm T)
    (ha : a ∈ U) (hV1 : ∀ x ∈ V₁, x ∉ U) :
    ((shuffles [a] V₁).map fun σ =>
      ((invertedCrossPairs σ U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
        numer B (σ.map k)).sum = 0 := by
  by_cases hev : T.length % 2 = 0
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [numer_of_even, mul_zero]
    rw [List.length_map, ((perm_of_mem_shuffles [a] V₁ σ hσ).trans hperm).length_eq]
    exact hev
  · have hlen : 3 ≤ T.length := by
      have h1 := hperm.length_eq
      rw [List.length_cons] at h1
      have := List.length_pos_of_ne_nil hV
      omega
    have haT : a ∈ T := hperm.subset (List.mem_cons_self ..)
    have hS : V₁.Perm (T.erase a) := (hperm.trans (List.perm_cons_erase haT)).cons_inv
    have hbcj := CayleyRowBCJ152.actual_cayley_weighted_BCJ B k T V₁ a hsymm hT hlen
      (by omega) haT hS hnull hshell (regV_of_reg B k T hreg)
    rw [CayleyRowBCJ152.weighted_cuts_generic] at hbcj
    rw [shuffles_single_left, List.map_map, ← hbcj]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hp' : p.1 ++ p.2 = V₁ := CayleyRowIdentity.mem_cuts.mp hp
    have hwperm : (p.1 ++ a :: p.2).Perm T :=
      List.perm_middle.trans (by rw [hp']; exact hperm)
    have hmem1 : ∀ x ∈ p.1, x ∈ V₁ := fun x hx => by rw [← hp']; exact List.mem_append_left _ hx
    have hmem2 : ∀ x ∈ p.2, x ∈ V₁ := fun x hx => by rw [← hp']; exact List.mem_append_right _ hx
    simp only [Function.comp_apply]
    rw [icp_insert_lower (DiskPeriodBG.sp s) p.1 p.2 a ha (fun x hx => hV1 x (hmem1 x hx))
      (fun x hx => hV1 x (hmem2 x hx)), ActualCayleyPrimitive153.maskedNumer,
      ite_eq_left_of_eq_true _ _ (eq_true hwperm)]
    congr 2
    apply List.map_congr_left
    intro x hx
    exact sp_eq_of_mem hsymm hsk (hperm.subset (List.mem_cons_of_mem a (hmem1 x hx))) haT

/-- **First moment, singleton upper part** (152 fundamental BCJ and 153 shuffle zero). -/
theorem firstMoment_right_single (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x)
    (k : ℕ → V) (s : ℕ → ℕ → K) (T : List ℕ) (hT : T.Nodup)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (U : List ℕ) (U₁ : List ℕ) (d : ℕ) (hU : U₁ ≠ []) (hperm : (U₁ ++ [d]).Perm T)
    (hU1 : ∀ x ∈ U₁, x ∈ U) (hd : d ∉ U) :
    ((shuffles U₁ [d]).map fun σ =>
      ((invertedCrossPairs σ U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
        numer B (σ.map k)).sum = 0 := by
  by_cases hev : T.length % 2 = 0
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [numer_of_even, mul_zero]
    rw [List.length_map, ((perm_of_mem_shuffles U₁ [d] σ hσ).trans hperm).length_eq]
    exact hev
  · have hlen : 3 ≤ T.length := by
      have h1 := hperm.length_eq
      rw [List.length_append, List.length_singleton] at h1
      have := List.length_pos_of_ne_nil hU
      omega
    have hdT : d ∈ T := hperm.subset (by simp)
    have hperm' : (d :: U₁).Perm T := (List.perm_append_comm (l₁ := [d]) (l₂ := U₁)).trans hperm
    have hS : U₁.Perm (T.erase d) := (hperm'.trans (List.perm_cons_erase hdT)).cons_inv
    have hbcj := CayleyRowBCJ152.actual_cayley_weighted_BCJ B k T U₁ d hsymm hT hlen
      (by omega) hdT hS hnull hshell (regV_of_reg B k T hreg)
    rw [CayleyRowBCJ152.weighted_cuts_generic] at hbcj
    have h0 := ActualCayleyPrimitive153.numerator_shuffle_zero_nat B k hsymm T hT hlen
      (by omega) hnull hshell hreg U₁ [d] hU (by simp) hperm
    rw [shuffles_single_right, List.map_reverse, List.sum_reverse, List.map_map] at h0
    rw [shuffles_single_right, List.map_reverse, List.sum_reverse, List.map_map]
    set C : K := (U₁.map fun y => 2 * B (k y) (k d)).sum with hC
    have hterm : ∀ p ∈ CayleyRowIdentity.cuts U₁,
        (((fun σ => ((invertedCrossPairs σ U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
            numer B (σ.map k)) ∘ fun p => p.1 ++ d :: p.2) p) =
          C * ((fun σ => numer B (σ.map k)) ∘ fun p => p.1 ++ d :: p.2) p -
            (p.1.map fun i => 2 * B (k i) (k d)).sum *
              ActualCayleyPrimitive153.maskedNumer B k T (p.1 ++ d :: p.2) := by
      intro p hp
      have hp' : p.1 ++ p.2 = U₁ := CayleyRowIdentity.mem_cuts.mp hp
      have hwperm : (p.1 ++ d :: p.2).Perm T :=
        List.perm_middle.trans (by rw [hp']; exact hperm')
      have hmem1 : ∀ x ∈ p.1, x ∈ U₁ := fun x hx => by
        rw [← hp']; exact List.mem_append_left _ hx
      have hmem2 : ∀ x ∈ p.2, x ∈ U₁ := fun x hx => by
        rw [← hp']; exact List.mem_append_right _ hx
      have hUT : ∀ x ∈ U₁, x ∈ T := fun x hx => hperm.subset (List.mem_append_left _ hx)
      simp only [Function.comp_apply]
      rw [icp_insert_upper (DiskPeriodBG.sp s) p.1 p.2 d hd (fun x hx => hU1 x (hmem1 x hx))
        (fun x hx => hU1 x (hmem2 x hx)), ActualCayleyPrimitive153.maskedNumer,
      ite_eq_left_of_eq_true _ _ (eq_true hwperm)]
      have hsum2 : (p.2.map fun y => DiskPeriodBG.sp s d y) =
          p.2.map fun y => 2 * B (k y) (k d) :=
        List.map_congr_left fun y hy => by
          rw [sp_eq_of_mem hsymm hsk hdT (hUT y (hmem2 y hy)), hsymm]
      have hCsplit : C = (p.1.map fun y => 2 * B (k y) (k d)).sum +
          (p.2.map fun y => 2 * B (k y) (k d)).sum := by
        rw [hC, ← hp', List.map_append, List.sum_append]
      rw [hsum2, hCsplit]
      ring
    rw [List.map_congr_left hterm, sum_map_sub_aux, List.sum_map_mul_left]
    simp only [Function.comp_def] at h0 ⊢
    rw [h0, hbcj]
    ring

end

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- First moment of the inverted-cross-pair shift against the Cayley numerators. -/
def firstMoment (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (l : ℕ) : K :=
  ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
    ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
      numer B (σ.map k)).sum

/-- Second moment of the inverted-cross-pair shift against the Cayley numerators. -/
def secondMoment (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (l : ℕ) : K :=
  ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
    ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum ^ 2 *
      numer B (σ.map k)).sum

/-- The explicit cut-row constant `b = 3 M₂ / |Sh|` (for `|T| = 3` it is `e3_T`). -/
def cutConstant (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (l : ℕ) : K :=
  3 * secondMoment n s B k T l / ((shuffles (lowerPart T l) (upperPart n T l)).length : K)

theorem hardCutRow_zero_general (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (L R' : List ℕ) (l : ℕ)
    (hM1 : lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T → firstMoment n s B k T l = 0) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ (R' ++ [l])) * numer B (σ.map k) +
        cutConstant n s B k T l * K1row n s (L ++ σ ++ (R' ++ [l]))).sum = 0 := by
  have hw : ∀ σ : List ℕ, L ++ σ ++ (R' ++ [l]) = (L ++ σ ++ R') ++ [l] := fun σ => by
    simp only [List.append_assoc]
  rw [show (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ (R' ++ [l])) * numer B (σ.map k) +
        cutConstant n s B k T l * K1row n s (L ++ σ ++ (R' ++ [l]))) =
      T.permutations'.map fun σ =>
        if l ∈ hardLabels n ∧ L ++ σ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l) then
          6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
            q n s l ^ 3 / 6)) * numer B (σ.map k) +
            cutConstant n s B k T l * ((eta n l : K) * q n s l)
        else 0 from List.map_congr_left fun σ _ => by
      rw [hw, K1row_snoc, K3row_snoc]
      split_ifs <;> ring]
  by_cases hl : l ∈ hardLabels n
  · simp only [hl, true_and]
    by_cases hex : ∃ σ₀, σ₀.Perm T ∧
        L ++ σ₀ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)
    · obtain ⟨σ₀, hσ₀, h₀⟩ := hex
      obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := block_split h₀
      obtain ⟨hf1, hf2⟩ := block_parts (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
      rw [sum_block hT (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
        (fun σ => 6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
            q n s l ^ 3 / 6)) * numer B (σ.map k) +
            cutConstant n s B k T l * ((eta n l : K) * q n s l))]
      have hUV : (U₁ ++ V₁).Perm T := (isListShuffle_perm hσ).symm.trans hσ₀
      have hU1 : U₁ ≠ [] := fun h =>
        hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inl h))
      have hV1 : V₁ ≠ [] := fun h =>
        hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inr h))
      have hE : ∀ σ ∈ shuffles U₁ V₁, E n s l (L ++ σ ++ R' ++ [l]) =
          (E n s l (L ++ σ₀ ++ R' ++ [l]) -
            ((invertedCrossPairs σ₀ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum) +
          ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
        intro σ hσm
        have hσT : σ.Perm T := (perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV
        have hmem := (block_iff (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR σ hσT).mpr hσm
        have := E_shift n l s hl hmem h₀ (hσT.trans hσ₀.symm)
        linear_combination this
      rw [List.map_congr_left fun σ hσm => by rw [hE σ hσm], moment_expand]
      have hzero : ((shuffles U₁ V₁).map fun σ => numer B (σ.map k)).sum = 0 := by
        by_cases hev : T.length % 2 = 0
        · apply List.sum_eq_zero
          intro x hx
          obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hx
          apply numer_of_even
          rw [List.length_map, ((perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV).length_eq]
          exact hev
        · have h2 : 2 ≤ T.length := by
            rw [← hUV.length_eq, List.length_append]
            have := List.length_pos_of_ne_nil hU1
            have := List.length_pos_of_ne_nil hV1
            omega
          exact ActualCayleyPrimitive153.numerator_shuffle_zero_nat B k hsymm T hT
            (by omega) (by omega) hnull hshell hreg U₁ V₁ hU1 hV1 hUV
      have hm1 := hM1 (by rw [lowerPart, hf1]; exact hU1) (by rw [upperPart, hf2]; exact hV1)
        (by rw [lowerPart, upperPart, hf1, hf2]; exact hUV)
      simp only [firstMoment, lowerPart, upperPart, hf1, hf2] at hm1
      have hS0 : ((shuffles U₁ V₁).length : K) ≠ 0 := by
        rw [Nat.cast_ne_zero, length_shuffles]
        exact (Nat.choose_pos (by omega)).ne'
      simp only [cutConstant, secondMoment, lowerPart, upperPart, hf1, hf2]
      rw [hzero, hm1]
      field_simp
      ring
    · apply List.sum_eq_zero
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      rw [ite_eq_right_iff]
      exact fun h => absurd ⟨σ, List.mem_permutations'.mp hσ, h⟩ hex
  · simp [hl]

/-- **N4 for a non-cyclic block of any size whose split has a singleton side**, with the explicit
constant `cutConstant` (the first moment vanishes by 152). -/
theorem hardCutRow_zero_single_side (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup)
    (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (L R' : List ℕ) (l : ℕ)
    (hside : (lowerPart T l).length = 1 ∨ (upperPart n T l).length = 1) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ (R' ++ [l])) * numer B (σ.map k) +
        cutConstant n s B k T l * K1row n s (L ++ σ ++ (R' ++ [l]))).sum = 0 := by
  refine hardCutRow_zero_general n s B k hsymm T hT hnc hnull hshell hreg L R' l ?_
  intro hU hV hperm
  have hlow : ∀ x ∈ lowerPart T l, x ∈ lowerBlock l := fun x hx => (List.mem_filter.mp hx).1
  have hupp : ∀ x ∈ upperPart n T l, x ∉ lowerBlock l := fun x hx hxl =>
    CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l x hxl (List.mem_filter.mp hx).1
  unfold firstMoment
  rcases hside with h1 | h1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    rw [ha] at hperm ⊢
    exact firstMoment_left_single B hsymm k s T hT hnull hshell hreg hsk (lowerBlock l) a
      (upperPart n T l) hV hperm (hlow a (by rw [ha]; simp)) hupp
  · obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h1
    rw [hd] at hperm ⊢
    exact firstMoment_right_single B hsymm k s T hT hnull hshell hreg hsk (lowerBlock l)
      (lowerPart T l) d hU hperm hlow (hupp d (by rw [hd]; simp))

omit [CharZero K] in
/-- The remaining column position `R = []` (block immediately before `n − 1`): for a non-cyclic
block both rows vanish termwise (139 suffix support), so the cut-row sum is zero for every
constant `b`. Together with `hardCutRow_zero_general` this covers every column position. -/
theorem cutRow_zero_suffix (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ) (hnc : ¬ CyclicBlock n T) (b : K) (L : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ []) * numer B (σ.map k) + b * K1row n s (L ++ σ ++ [])).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
  have hσT := List.mem_permutations'.mp hσ
  have hσne : σ ≠ [] := by
    rintro rfl
    have hT0 := hσT.nil_eq
    subst hT0
    exact hnc (cyclicBlock_nil n)
  obtain ⟨h1, h3⟩ := rows_zero_of_no_terms n s (L ++ σ ++ []) fun _ ht =>
    hnc (cyclic_of_suffix_term hσne (by simpa using ht) hσT)
  rw [h1, h3]
  ring

/-- Lower-side facts for a supported non-cyclic block: the column label `ℓ` is not in the block, the
lower part is non-empty, all labels lie in `[2, n − 2]`, and the lower part is an interval. -/
theorem supported_lower_facts {n l : ℕ} (hl : l ∈ hardLabels n) {L σ₀ R T : List ℕ}
    (hnc : ¬ CyclicBlock n T) (h₀ : L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hσ₀ : σ₀.Perm T) :
    l ∉ T ∧ (∃ y ∈ T, y < l) ∧ (∀ x ∈ T, 2 ≤ x ∧ x ≤ n - 2) ∧
      ∀ x ∈ T, ∀ z ∈ T, ∀ w, x ≤ w → w ≤ z → z < l → w ∈ T := by
  have hlb := (CanonicalRowSupport132.mem_hardLabels_iff n l).mp hl
  obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := block_split h₀
  obtain ⟨hf1, -⟩ := block_parts (blocks_nodup n l) h₀ hσ₀ hlo hup hL hσ hR
  have hU1 : U₁ ≠ [] := fun h => hnc (cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inl h))
  have hside : ∀ x ∈ T, x ∈ lowerBlock l ∨ x ∈ upperBlock n l := by
    intro x hx
    have hw := perm_of_mem_shuffles (lowerBlock l) (upperBlock n l) _ h₀
    have hx' : x ∈ L ++ σ₀ ++ R :=
      List.mem_append_left _ (List.mem_append_right _ (hσ₀.mem_iff.mpr hx))
    exact List.mem_append.mp (hw.mem_iff.mp hx')
  have hU1T : ∀ x, x ∈ U₁ ↔ x ∈ lowerBlock l ∧ x ∈ T := by
    intro x
    rw [← hf1, List.mem_filter, decide_eq_true_iff]
  have hlo' : List.range' 2 (l - 2) = U₀ ++ U₁ ++ U₂ := hlo
  have hr := infix_of_rangeFrom hlo'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlT
    rcases hside l hlT with h | h
    · rw [CanonicalRowSupport132.mem_lowerBlock_iff] at h
      omega
    · rw [CanonicalRowSupport132.mem_upperBlock_iff] at h
      omega
  · obtain ⟨y, hy⟩ : ∃ y, y ∈ U₁ := by
      rcases U₁ with _ | ⟨y, _⟩
      · exact absurd rfl hU1
      · exact ⟨y, by simp⟩
    obtain ⟨hyl, hyT⟩ := (hU1T y).mp hy
    rw [CanonicalRowSupport132.mem_lowerBlock_iff] at hyl
    exact ⟨y, hyT, by omega⟩
  · intro x hx
    rcases hside x hx with h | h
    · rw [CanonicalRowSupport132.mem_lowerBlock_iff] at h
      omega
    · rw [CanonicalRowSupport132.mem_upperBlock_iff] at h
      omega
  · intro x hx z hz w hxw hwz hzl
    have hlow : ∀ y ∈ T, y < l → y ∈ U₁ := by
      intro y hy hyl
      rcases hside y hy with h | h
      · exact (hU1T y).mpr ⟨h, hy⟩
      · rw [CanonicalRowSupport132.mem_upperBlock_iff] at h
        omega
    have hxU := hlow x hx (by omega)
    have hzU := hlow z hz hzl
    rw [hr, List.mem_range'_1] at hxU hzU
    have hwU : w ∈ U₁ := by
      rw [hr, List.mem_range'_1]
      omega
    exact ((hU1T w).mp hwU).2

/-- **Uniqueness of the split.** Two supported column labels `ℓ`, `ℓ'` of the same non-cyclic block
cut it at the same place. -/
theorem supported_lt_iff {n l l' : ℕ} (hl : l ∈ hardLabels n) (hl' : l' ∈ hardLabels n)
    {L σ₀ R L' σ₁ R' T : List ℕ} (hnc : ¬ CyclicBlock n T)
    (h₀ : L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) (hσ₀ : σ₀.Perm T)
    (h₁ : L' ++ σ₁ ++ R' ∈ shuffles (lowerBlock l') (upperBlock n l')) (hσ₁ : σ₁.Perm T) :
    ∀ x ∈ T, x < l ↔ x < l' := by
  obtain ⟨hlT, ⟨y, hyT, hyl⟩, -, hint⟩ := supported_lower_facts hl hnc h₀ hσ₀
  obtain ⟨hlT', ⟨y', hyT', hyl'⟩, -, hint'⟩ := supported_lower_facts hl' hnc h₁ hσ₁
  intro x hx
  constructor
  · intro hxl
    by_contra hxl'
    exact hlT' (hint y' hyT' x hx l' (by omega) (by omega) hxl)
  · intro hxl'
    by_contra hxl
    exact hlT (hint' y hyT x hx l (by omega) (by omega) hxl')

/-- The two parts of a block agree at two split points with no block label between them. -/
theorem parts_eq_of_gap {n l l' : ℕ} {T : List ℕ} (h2 : 2 ≤ l) (hll : l ≤ l') (hl' : l' ≤ n - 2)
    (hgap : ∀ x ∈ T, ¬ (l ≤ x ∧ x ≤ l')) :
    lowerPart T l = lowerPart T l' ∧ upperPart n T l = upperPart n T l' := by
  have hnil : ∀ a m : ℕ, (∀ x, a ≤ x → x < a + m → x ∉ T) →
      (List.range' a m).filter (fun x => decide (x ∈ T)) = [] := by
    intro a m h
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.mem_range'_1] at hx
    simpa using h x hx.1 hx.2
  constructor
  · unfold lowerPart lowerBlock
    have hsplit : List.range' 2 (l' - 2) = List.range' 2 (l - 2) ++ List.range' l (l' - l) := by
      have h := List.range'_append_1 (s := 2) (m := l - 2) (n := l' - l)
      rw [show 2 + (l - 2) = l by omega, show l - 2 + (l' - l) = l' - 2 by omega] at h
      exact h.symm
    rw [hsplit, List.filter_append, hnil l (l' - l) (fun x h1 h2 hx => hgap x hx ⟨h1, by omega⟩),
      List.append_nil]
  · unfold upperPart upperBlock
    have hsplit : List.range' (l + 1) (n - 2 - l) =
        List.range' (l + 1) (l' - l) ++ List.range' (l' + 1) (n - 2 - l') := by
      have h := List.range'_append_1 (s := l + 1) (m := l' - l) (n := n - 2 - l')
      rw [show l + 1 + (l' - l) = l' + 1 by omega,
        show l' - l + (n - 2 - l') = n - 2 - l by omega] at h
      exact h.symm
    have hX : (List.range' (l + 1) (l' - l)).reverse.filter (fun x => decide (x ∈ T)) = [] := by
      rw [List.filter_reverse,
        hnil (l + 1) (l' - l) (fun x h1 h2 hx => hgap x hx ⟨by omega, by omega⟩), List.reverse_nil]
    rw [hsplit, List.reverse_append, List.filter_append, hX, List.append_nil]

/-- `invertedCrossPairs` only sees the membership of the letters of the word. -/
theorem icp_congr {U U' : List ℕ} : ∀ σ : List ℕ, (∀ x ∈ σ, x ∈ U ↔ x ∈ U') →
    invertedCrossPairs σ U = invertedCrossPairs σ U'
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ U ↔ y ∈ U' := fun y hy => h y (by simp [hy])
    simp only [invertedCrossPairs]
    rw [icp_congr xs hxs]
    congr 1
    by_cases hxU : x ∈ U
    · have hxU' : x ∈ U' := hx.mp hxU
      simp [hxU, hxU']
    · have hxU' : x ∉ U' := fun h' => hxU (hx.mpr h')
      simp only [hxU, hxU', ↓reduceIte]
      congr 1
      exact List.filter_congr fun y hy => by simp [hxs y hy]

omit [CharZero K] in
/-- **The moments, hence `cutConstant`, do not depend on the supported split point** of a
non-cyclic block. -/
theorem moments_eq_of_supported {n l l' : ℕ} (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (hl : l ∈ hardLabels n) (hl' : l' ∈ hardLabels n)
    {L σ₀ R L' σ₁ R' T : List ℕ} (hnc : ¬ CyclicBlock n T)
    (h₀ : L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)) (hσ₀ : σ₀.Perm T)
    (h₁ : L' ++ σ₁ ++ R' ∈ shuffles (lowerBlock l') (upperBlock n l')) (hσ₁ : σ₁.Perm T) :
    firstMoment n s B k T l = firstMoment n s B k T l' ∧
      cutConstant n s B k T l = cutConstant n s B k T l' := by
  have hlb := (CanonicalRowSupport132.mem_hardLabels_iff n l).mp hl
  have hlb' := (CanonicalRowSupport132.mem_hardLabels_iff n l').mp hl'
  have hiff := supported_lt_iff hl hl' hnc h₀ hσ₀ h₁ hσ₁
  obtain ⟨hlT, -, hT2, -⟩ := supported_lower_facts hl hnc h₀ hσ₀
  obtain ⟨hlT', -, -, -⟩ := supported_lower_facts hl' hnc h₁ hσ₁
  have hparts : lowerPart T l = lowerPart T l' ∧ upperPart n T l = upperPart n T l' := by
    rcases le_total l l' with hle | hle
    · refine parts_eq_of_gap (by omega) hle (by omega) fun x hx ⟨h1, h2⟩ => ?_
      rcases Nat.lt_or_ge x l' with h3 | h3
      · have := (hiff x hx).mpr h3
        omega
      · exact hlT' (by rwa [show l' = x by omega])
    · have := parts_eq_of_gap (n := n) (T := T) (by omega) hle (by omega) fun x hx ⟨h1, h2⟩ => by
        rcases Nat.lt_or_ge x l with h3 | h3
        · have := (hiff x hx).mp h3
          omega
        · exact hlT (by rwa [show l = x by omega])
      exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨hpl, hpu⟩ := hparts
  have hmem : ∀ σ ∈ shuffles (lowerPart T l) (upperPart n T l), ∀ x ∈ σ,
      x ∈ lowerBlock l ↔ x ∈ lowerBlock l' := by
    intro σ hσ x hx
    have hxT : x ∈ T := by
      rcases List.mem_append.mp ((perm_of_mem_shuffles _ _ σ hσ).mem_iff.mp hx) with h | h
      · exact of_decide_eq_true (List.mem_filter.mp h).2
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    rw [CanonicalRowSupport132.mem_lowerBlock_iff, CanonicalRowSupport132.mem_lowerBlock_iff]
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by have := (hiff x hxT).mp (by omega); omega⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by have := (hiff x hxT).mpr (by omega); omega⟩
  have hicp : ∀ σ ∈ shuffles (lowerPart T l) (upperPart n T l),
      invertedCrossPairs σ (lowerBlock l) = invertedCrossPairs σ (lowerBlock l') :=
    fun σ hσ => icp_congr σ (hmem σ hσ)
  have h1 : ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
      ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
        numer B (σ.map k)) =
      (shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
        ((invertedCrossPairs σ (lowerBlock l')).map fun p => DiskPeriodBG.sp s p.1 p.2).sum *
          numer B (σ.map k) :=
    List.map_congr_left fun σ hσ => by rw [hicp σ hσ]
  have h2 : ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
      ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum ^ 2 *
        numer B (σ.map k)) =
      (shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
        ((invertedCrossPairs σ (lowerBlock l')).map fun p => DiskPeriodBG.sp s p.1 p.2).sum ^ 2 *
          numer B (σ.map k) :=
    List.map_congr_left fun σ hσ => by rw [hicp σ hσ]
  constructor
  · unfold firstMoment
    rw [← hpl, ← hpu, h1]
  · unfold cutConstant secondMoment
    rw [← hpl, ← hpu, h2]

open Classical in
/-- **The block constant `b_T`**: `cutConstant` at a supported split point of `T` (all supported
split points of a non-cyclic block give the same value, `moments_eq_of_supported`), and `0` if `T`
has no supported split point. -/
noncomputable def blockConstant (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (T : List ℕ) : K :=
  if h : ∃ l, l ∈ hardLabels n ∧ ∃ L σ₀ R : List ℕ, σ₀.Perm T ∧
      L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
    cutConstant n s B k T h.choose
  else 0

/-- **N4 for a non-cyclic block of any size with the single block constant `b_T = blockConstant`**,
at every column position, assuming only the named first-moment identity at the hard labels. -/
theorem hardCutRow_zero_block (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hM1 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T → firstMoment n s B k T l = 0)
    (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * numer B (σ.map k) +
        blockConstant n s B k T * K1row n s (L ++ σ ++ R)).sum = 0 := by
  rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
  · exact cutRow_zero_suffix n s B k T hnc _ L
  · simp only [List.concat_eq_append]
    by_cases hsup : l ∈ hardLabels n ∧
        ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)
    · obtain ⟨hl, σ₀, hσ₀, h₀⟩ := hsup
      have hex : ∃ l, l ∈ hardLabels n ∧ ∃ L σ₀ R : List ℕ, σ₀.Perm T ∧
          L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) :=
        ⟨l, hl, L, σ₀, R', hσ₀, h₀⟩
      obtain ⟨hl₁, L₁, σ₁, R₁, hσ₁, h₁⟩ := hex.choose_spec
      have hb : blockConstant n s B k T = cutConstant n s B k T l := by
        rw [blockConstant, dite_eq_left hex]
        exact (moments_eq_of_supported s B k hl₁ hl hnc h₁ hσ₁ h₀ hσ₀).2
      rw [hb]
      exact hardCutRow_zero_general n s B k hsymm T hT hnc hnull hshell hreg L R' l (hM1 l hl)
    · apply List.sum_eq_zero
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      have hw : L ++ σ ++ (R' ++ [l]) = (L ++ σ ++ R') ++ [l] := by
        simp only [List.append_assoc]
      have hns : ¬ (l ∈ hardLabels n ∧ L ++ σ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)) :=
        fun h => hsup ⟨h.1, σ, List.mem_permutations'.mp hσ, h.2⟩
      rw [hw, K1row_snoc, K3row_snoc, ite_eq_right_of_eq_false _ _ (eq_false hns),
        ite_eq_right_of_eq_false _ _ (eq_false hns)]
      ring

/-- **N4 with the block constant, unconditionally, when the supported split has a singleton side.**
-/
theorem hardCutRow_zero_block_single_side (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup)
    (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (hside : ∀ l ∈ hardLabels n, (lowerPart T l ++ upperPart n T l).Perm T →
      (lowerPart T l).length = 1 ∨ (upperPart n T l).length = 1)
    (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * numer B (σ.map k) +
        blockConstant n s B k T * K1row n s (L ++ σ ++ R)).sum = 0 := by
  refine hardCutRow_zero_block n s B k hsymm T hT hnc hnull hshell hreg ?_ L R
  intro l hl hU hV hperm
  have hlow : ∀ x ∈ lowerPart T l, x ∈ lowerBlock l := fun x hx => (List.mem_filter.mp hx).1
  have hupp : ∀ x ∈ upperPart n T l, x ∉ lowerBlock l := fun x hx hxl =>
    CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l x hxl (List.mem_filter.mp hx).1
  unfold firstMoment
  rcases hside l hl hperm with h1 | h1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    rw [ha] at hperm ⊢
    exact firstMoment_left_single B hsymm k s T hT hnull hshell hreg hsk (lowerBlock l) a
      (upperPart n T l) hV hperm (hlow a (by rw [ha]; simp)) hupp
  · obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h1
    rw [hd] at hperm ⊢
    exact firstMoment_right_single B hsymm k s T hT hnull hshell hreg hsk (lowerBlock l)
      (lowerPart T l) d hU hperm hlow (hupp d (by rw [hd]; simp))

/-- **Word-level N4 with the block constant** (the 229 bookkeeping `1 :: r ++ [n − 1] = L₁ ++ τ ++ R₁`),
assuming only the named first-moment identity at the hard labels. -/
theorem hardCutRow_zero_block_word (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hT1 : n - 1 ∉ T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → prop B (U.map k) ≠ 0)
    (hM1 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T → firstMoment n s B k T l = 0)
    (L₁ R₁ : List ℕ) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map
        fun r => 6 * K3row n s r * numer B (τ.map k) +
          blockConstant n s B k T * K1row n s r).sum).sum = 0 := by
  have hTne : T ≠ [] := by
    rintro rfl
    exact hnc (cyclicBlock_nil n)
  by_cases hex : ∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1]
  · obtain ⟨L, R, rfl, rfl⟩ := hex
    rw [word_sum_interior n T L R
      (fun r τ => 6 * K3row n s r * numer B (τ.map k) + blockConstant n s B k T * K1row n s r)
      (fun r τ hr => by
        rw [(rows_zero_of_not_column n s hr).1, (rows_zero_of_not_column n s hr).2]
        ring)]
    exact hardCutRow_zero_block n s B k hsymm T hT hnc hnull hshell hreg hM1 L R
  · exact word_sum_zero n T L₁ R₁ hT1 hTne
      (fun r τ => 6 * K3row n s r * numer B (τ.map k) + blockConstant n s B k T * K1row n s r)
      (fun σ R τ hσ => by
        rw [(rows_zero_of_root_block n s _ hnc σ R hσ).1,
          (rows_zero_of_root_block n s _ hnc σ R hσ).2]
        ring) hex

end

/-! ### J. The 229 endpoint specialisation -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem k0_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ n - 2) :
    HardCutResidueFormula229.k0 q Q n i = ChiralSoftRegular.atZero (q i) := by
  simp [HardCutResidueFormula229.k0, DiskShiftFamily.legS, h1, h2]

omit [CharZero K] in
/-- The endpoint table of 229 is the dictionary `s₀ i j = 2 B(k₀ i, k₀ j)` for all labels. -/
theorem s0_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n i j : ℕ) :
    HardCutResidueFormula229.s0 G q Q n i j =
      2 * Matrix.toBilin' G (HardCutResidueFormula229.k0 q Q n i)
        (HardCutResidueFormula229.k0 q Q n j) := by
  simp only [HardCutResidueFormula229.s0, DiskSource.mandelstam,
    DiskShiftFamily.endpointLegN_atZero, HardCutResidueFormula229.k0]

omit [CharZero K] in
/-- The 229 cut condition `hcut` puts the endpoint block on shell. -/
theorem shell_of_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    prop (Matrix.toBilin' G) (T.map (HardCutResidueFormula229.k0 q Q n)) = 0 := by
  have h := congrArg PowerSeries.constantCoeff hcut
  rw [ChiralSoftRegular.metric_zero] at h
  simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul] at h
  have hmap : T.map (HardCutResidueFormula229.k0 q Q n) =
      (T.map q).map ChiralSoftRegular.atZero := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => k0_hard q Q (hTb i hi).1 (hTb i hi).2
  simp only [prop, total]
  rw [hmap, ChiralSoftRegular.zero_sum]
  exact h

/-- **R1 at the 229 endpoint** (`s₀`, `k₀`, `B = Matrix.toBilin' G`), sub-block regularity from 223
`HardGenericExcept`. -/
theorem hardLeadingRow_zero_endpoint (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hshell : prop (Matrix.toBilin' G) (T.map (HardCutResidueFormula229.k0 q Q n)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hnc : ¬ CyclicBlock n T) (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      K1row n (HardCutResidueFormula229.s0 G q Q n) (L ++ σ ++ R) *
        numer (Matrix.toBilin' G) (σ.map (HardCutResidueFormula229.k0 q Q n))).sum = 0 := by
  have hmapT : ∀ U : List ℕ, (∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2) →
      U.map (HardCutResidueFormula229.k0 q Q n) = U.map fun i => ChiralSoftRegular.atZero (q i) :=
    fun U hU => List.map_congr_left fun i hi => k0_hard q Q (hU i hi).1 (hU i hi).2
  have hTle : T.length ≤ n - 2 := by
    rw [← List.toFinset_card_of_nodup hTnd]
    calc T.toFinset.card ≤ (Finset.Icc 1 (n - 2)).card :=
          Finset.card_le_card fun i hi => by
            rw [List.mem_toFinset] at hi
            exact Finset.mem_Icc.mpr (hTb i hi)
      _ = n - 2 := by simp
  refine hardLeadingRow_zero n _ (Matrix.toBilin' G) (HardCutResidueFormula229.k0 q Q n) hsymm
    T hTnd hnc ?_ hshell ?_ L R
  · intro i hi
    rw [k0_hard q Q (hTb i hi).1 (hTb i hi).2]
    exact hKnull i (hTb i hi).1 (hTb i hi).2
  · intro U hU h3 hlt _
    obtain ⟨U', hp, hs⟩ := hU
    have hUnd : U.Nodup := hp.nodup_iff.mp (hTnd.sublist hs)
    have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hs.subset (hp.symm.subset hi))
    have hne : U.toFinset ≠ T.toFinset := by
      intro h
      have := congrArg Finset.card h
      rw [List.toFinset_card_of_nodup hUnd, List.toFinset_card_of_nodup hTnd] at this
      omega
    have hB := HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hUnd hUb
      (by omega) (by omega) hne
    simp only [prop, total]
    rw [hmapT U hUb]
    exact hB

/-- **R2 at the 229 endpoint** (no genericity needed for `|T| = 3`). -/
theorem hardCutRow_zero_endpoint (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (a b c : ℕ) (hT : [a, b, c].Nodup) (hTb : ∀ i ∈ [a, b, c], 1 ≤ i ∧ i ≤ n - 2)
    (hshell : prop (Matrix.toBilin' G) ([a, b, c].map (HardCutResidueFormula229.k0 q Q n)) = 0)
    (hnc : ¬ CyclicBlock n [a, b, c]) (L R : List ℕ) :
    ([a, b, c].permutations'.map fun σ =>
      6 * K3row n (HardCutResidueFormula229.s0 G q Q n) (L ++ σ ++ R) *
          numer (Matrix.toBilin' G) (σ.map (HardCutResidueFormula229.k0 q Q n)) +
        HardCutResidueFormula229.s0 G q Q n a b * HardCutResidueFormula229.s0 G q Q n b c *
          HardCutResidueFormula229.s0 G q Q n c a *
          K1row n (HardCutResidueFormula229.s0 G q Q n) (L ++ σ ++ R)).sum = 0 :=
  hardCutRow_zero n _ (Matrix.toBilin' G) (HardCutResidueFormula229.k0 q Q n) hsymm a b c hT hnc
    (fun i hi => by
      rw [k0_hard q Q (hTb i hi).1 (hTb i hi).2]
      exact hKnull i (hTb i hi).1 (hTb i hi).2)
    hshell (fun i _ j _ => s0_eq G q Q n i j) L R

/-- **R1 at the 229 endpoint, word level** (the `col c τ` form used by the D2 rearrangement). -/
theorem hardLeadingRow_zero_endpoint_word (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hshell : prop (Matrix.toBilin' G) (T.map (HardCutResidueFormula229.k0 q Q n)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hnc : ¬ CyclicBlock n T) (L₁ R₁ : List ℕ) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map fun r =>
        K1row n (HardCutResidueFormula229.s0 G q Q n) r *
          numer (Matrix.toBilin' G) (τ.map (HardCutResidueFormula229.k0 q Q n))).sum).sum = 0 := by
  have hT1 : n - 1 ∉ T := fun h => by
    have := hTb _ h
    omega
  by_cases hex : ∃ L R : List ℕ, L₁ = 1 :: L ∧ R₁ = R ++ [n - 1]
  · obtain ⟨L, R, rfl, rfl⟩ := hex
    rw [word_sum_interior n T L R
      (fun r τ => K1row n (HardCutResidueFormula229.s0 G q Q n) r *
        numer (Matrix.toBilin' G) (τ.map (HardCutResidueFormula229.k0 q Q n)))
      (fun r τ hr => by rw [(rows_zero_of_not_column n _ hr).1, zero_mul])]
    exact hardLeadingRow_zero_endpoint G q Q n hsymm hKnull T hTnd hTb hshell hhard hnc L R
  · have hTne : T ≠ [] := by
      rintro rfl
      exact hnc (cyclicBlock_nil n)
    exact word_sum_zero n T L₁ R₁ hT1 hTne _
      (fun σ R τ hσ => by rw [(rows_zero_of_root_block n _ T hnc σ R hσ).1, zero_mul]) hex

/-- **R2 at the 229 endpoint, word level.** -/
theorem hardCutRow_zero_endpoint_word (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (a b c : ℕ) (hT : [a, b, c].Nodup) (hTb : ∀ i ∈ [a, b, c], 1 ≤ i ∧ i ≤ n - 2)
    (hshell : prop (Matrix.toBilin' G) ([a, b, c].map (HardCutResidueFormula229.k0 q Q n)) = 0)
    (hnc : ¬ CyclicBlock n [a, b, c]) (L₁ R₁ : List ℕ) :
    ([a, b, c].permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map fun r =>
        6 * K3row n (HardCutResidueFormula229.s0 G q Q n) r *
            numer (Matrix.toBilin' G) (τ.map (HardCutResidueFormula229.k0 q Q n)) +
          HardCutResidueFormula229.s0 G q Q n a b * HardCutResidueFormula229.s0 G q Q n b c *
            HardCutResidueFormula229.s0 G q Q n c a *
            K1row n (HardCutResidueFormula229.s0 G q Q n) r).sum).sum = 0 :=
  hardCutRow_zero_word n _ (Matrix.toBilin' G) (HardCutResidueFormula229.k0 q Q n) hsymm a b c
    hT hnc (fun h => by have := hTb _ h; omega)
    (fun i hi => by
      rw [k0_hard q Q (hTb i hi).1 (hTb i hi).2]
      exact hKnull i (hTb i hi).1 (hTb i hi).2)
    hshell (fun i _ j _ => s0_eq G q Q n i j) L₁ R₁

end

end YMEYM.HardRowIdentities232
