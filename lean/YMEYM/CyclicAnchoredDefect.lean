import YMEYM.FunctionalRowDefs246
import YMEYM.ActualGKKFirstMoment246
import YMEYM.ShuffleBridge126
import YMEYM.BlockDiagonalDictionary252

/-!
Private successor of the unaccepted author249 checkpoint, explicitly source-reused.
Checkpoint SHA-256: 6a708af1475c563b0212e71be4c9298818c80cbbfd7b14d2cc6e2a5f27cc81de.
This source is freshly elaborated in the authenticated audit252 cohort.
The additional literal defect theorem keeps conservation and cut mass explicit.
Theorem 1 and the upper period contraction remain open. No six-checker claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace YMEYM.CyclicAnchoredDefect

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234 CyclicRowFactorisation243
open BraidedShuffleCoefficient102 (IsListShuffle)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

/-! ### A. Definitions and generic list lemmas -/

section

variable {K : Type*} [Field K]

/-- The wrap constant `Σ_{x ∈ U} Σ_{t ∈ T} s(x, t)` (auxiliary function). -/
def wrapConst (s : ℕ → ℕ → K) (U T : List ℕ) : K :=
  (U.map fun x => (T.map fun t => s x t).sum).sum

/-- The internal phase of a filling `σ` of an anchored block: `d_σ = invSum s σ − wrapConst s U T`. -/
def wrapPhase (s : ℕ → ℕ → K) (U T σ : List ℕ) : K :=
  invSum s σ - wrapConst s U T

theorem isListShuffle_reverse {α : Type*} {U V P : List α} (h : IsListShuffle U V P) :
    IsListShuffle U.reverse V.reverse P.reverse := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x _ ih =>
    have h2 := CanonicalIntervalPhase133.shuffle_append ih
      (IsListShuffle.takeLeft x IsListShuffle.nil)
    simpa [List.reverse_cons] using h2
  | takeRight x _ ih =>
    have h2 := CanonicalIntervalPhase133.shuffle_append ih
      (IsListShuffle.takeRight x IsListShuffle.nil)
    simpa [List.reverse_cons] using h2

theorem map_pair_sum (s : ℕ → ℕ → K) (a : ℕ) (L : List ℕ) :
    ((L.map fun y => (a, y)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
      (L.map fun y => DiskPeriodBG.sp s a y).sum := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

/-- The internal pairs of a word sum to its region invariant `sA`. -/
theorem internalPairs_sum (s : ℕ → ℕ → K) (L : List ℕ) :
    ((BraidedShuffleCoefficient102.internalPairs L).map fun p =>
        DiskPeriodBG.sp s p.1 p.2).sum = DiskPeriodBG.sA s L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : BraidedShuffleCoefficient102.internalPairs (x :: L) =
        L.map (fun y => (x, y)) ++ BraidedShuffleCoefficient102.internalPairs L := rfl
    have e2 : DiskPeriodBG.sA s (x :: L) =
        (L.map fun b => DiskPeriodBG.sp s x b).sum + DiskPeriodBG.sA s L := rfl
    rw [e, e2, List.map_append, List.sum_append, ih, map_pair_sum]

theorem sum_ite_lt_filter (s : ℕ → ℕ → K) (c : ℕ) (U P : List ℕ)
    (h : ∀ x ∈ P, (c < x ↔ x ∈ U)) :
    (P.map fun x => if c < x then s c x else 0).sum =
      ((P.filter (· ∈ U)).map fun y => DiskPeriodBG.sp s c y).sum := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    by_cases hxU : x ∈ U
    · have hcx : c < x := hx.mpr hxU
      rw [List.filter_cons_of_pos (p := fun y => decide (y ∈ U)) (by simpa using hxU),
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih', ite_eq_left hcx,
        DiskPeriodBG.sp, ite_eq_left (le_of_lt hcx)]
    · have hcx : ¬ c < x := fun h' => hxU (hx.mp h')
      rw [List.filter_cons_of_neg (p := fun y => decide (y ∈ U)) (by simpa using hxU),
        List.map_cons, List.sum_cons, ih', ite_eq_right hcx, zero_add]

/-- **Inversions of a reversed shuffle.** If `P` shuffles an increasing word `A` of letters of
`U` with a decreasing word `C` of letters outside `U`, all letters of `C` below those of `A`,
then the inversion sum of `P.reverse` is the internal pair sum of `A` plus the inverted cross
pairs of `P` (102/111). -/
theorem invSum_reverse_shuffle (s : ℕ → ℕ → K) (U : List ℕ) {A C P : List ℕ}
    (h : IsListShuffle A C P)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, c < a) (hA : A.Pairwise (· < ·)) (hC : C.Pairwise (· > ·))
    (hAU : ∀ a ∈ A, a ∈ U) (hCU : ∀ c ∈ C, c ∉ U) :
    invSum s P.reverse =
      ((BraidedShuffleCoefficient102.internalPairs A).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum +
        ((BraidedShuffleCoefficient102.invertedCrossPairs P U).map fun p =>
          DiskPeriodBG.sp s p.1 p.2).sum := by
  induction h with
  | nil =>
    simp [invSum, BraidedShuffleCoefficient102.internalPairs,
      BraidedShuffleCoefficient102.invertedCrossPairs]
  | @takeLeft A' C' P' a h ih =>
    rw [List.pairwise_cons] at hA
    have ih' := ih (fun x hx y hy => hAC x (List.mem_cons_of_mem _ hx) y hy) hA.2 hC
      (fun x hx => hAU x (List.mem_cons_of_mem _ hx)) hCU
    have hperm := HardRowIdentities232.isListShuffle_perm h
    have hcross : (P'.map fun x => if a < x then s a x else 0).sum =
        (A'.map fun x => DiskPeriodBG.sp s a x).sum := by
      rw [(hperm.map _).sum_eq, List.map_append, List.sum_append]
      have hC0 : (C'.map fun x => if a < x then s a x else 0).sum = 0 :=
        List.sum_eq_zero fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          exact ite_eq_right (by have := hAC a List.mem_cons_self x hx; omega)
      rw [hC0, add_zero]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      rw [ite_eq_left (hA.1 x hx), DiskPeriodBG.sp, ite_eq_left (le_of_lt (hA.1 x hx))]
    have hinv : invSum s (a :: P').reverse =
        invSum s P'.reverse + (P'.map fun x => if a < x then s a x else 0).sum := by
      rw [List.reverse_cons, invSum_append]
      have h1 : invSum s [a] = 0 := by simp [invSum]
      have h2 : crossInv s P'.reverse [a] = (P'.map fun x => if a < x then s a x else 0).sum := by
        simp only [crossInv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.map_reverse, List.sum_reverse]
      rw [h1, h2, add_zero]
    have hip : BraidedShuffleCoefficient102.internalPairs (a :: A') =
        A'.map (fun y => (a, y)) ++ BraidedShuffleCoefficient102.internalPairs A' := rfl
    have hicp : BraidedShuffleCoefficient102.invertedCrossPairs (a :: P') U =
        BraidedShuffleCoefficient102.invertedCrossPairs P' U := by
      show (if a ∈ U then [] else (P'.filter (· ∈ U)).map fun y => (a, y)) ++ _ = _
      rw [ite_eq_left (hAU a List.mem_cons_self), List.nil_append]
    rw [hinv, hcross, ih', hip, hicp, List.map_append, List.sum_append, map_pair_sum]
    ring
  | @takeRight A' C' P' c h ih =>
    rw [List.pairwise_cons] at hC
    have ih' := ih (fun x hx y hy => hAC x hx y (List.mem_cons_of_mem _ hy)) hA hC.2 hAU
      (fun x hx => hCU x (List.mem_cons_of_mem _ hx))
    have hperm := HardRowIdentities232.isListShuffle_perm h
    have hcU : c ∉ U := hCU c List.mem_cons_self
    have hiff : ∀ x ∈ P', (c < x ↔ x ∈ U) := by
      intro x hx
      rcases List.mem_append.mp (hperm.subset hx) with hxA | hxC
      · exact ⟨fun _ => hAU x hxA, fun _ => hAC x hxA c List.mem_cons_self⟩
      · have hlt : x < c := hC.1 x hxC
        exact ⟨fun h' => absurd h' (by omega),
          fun h' => absurd h' (hCU x (List.mem_cons_of_mem _ hxC))⟩
    have hinv : invSum s (c :: P').reverse =
        invSum s P'.reverse + (P'.map fun x => if c < x then s c x else 0).sum := by
      rw [List.reverse_cons, invSum_append]
      have h1 : invSum s [c] = 0 := by simp [invSum]
      have h2 : crossInv s P'.reverse [c] = (P'.map fun x => if c < x then s c x else 0).sum := by
        simp only [crossInv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.map_reverse, List.sum_reverse]
      rw [h1, h2, add_zero]
    have hicp : BraidedShuffleCoefficient102.invertedCrossPairs (c :: P') U =
        ((P'.filter (· ∈ U)).map fun y => (c, y)) ++
          BraidedShuffleCoefficient102.invertedCrossPairs P' U := by
      show (if c ∈ U then [] else (P'.filter (· ∈ U)).map fun y => (c, y)) ++ _ = _
      rw [ite_eq_right hcU]
    rw [hinv, sum_ite_lt_filter s c U P' hiff, ih', hicp, List.map_append, List.sum_append,
      map_pair_sum]
    ring

open Classical in
/-- **The cut-row block sum with a word-dependent `K₁` weight** (243 `cutBlockSum_eq` with the
constant `c` replaced by a function `g σ`; the same proof). -/
theorem cutBlockSumF_eq (n : ℕ) (s : ℕ → ℕ → K) (F g : List ℕ → K)
    (T : List ℕ) (hT : T.Nodup) (L R : List ℕ) (l : ℕ) :
    (T.permutations'.map fun σ => 2 * K3row n s (L ++ σ ++ R ++ [l]) * F σ +
        g σ * K1row n s (L ++ σ ++ R ++ [l])).sum =
      if l ∈ hardLabels n ∧
          ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        ((shuffles (HardRowIdentities232.lowerPart T l)
          (HardRowIdentities232.upperPart n T l)).map fun σ =>
            2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
              q n s l ^ 3 / 6)) * F σ + g σ * ((eta n l : K) * q n s l)).sum
      else 0 := by
  have hpt : ∀ σ : List ℕ, 2 * K3row n s (L ++ σ ++ R ++ [l]) * F σ +
      g σ * K1row n s (L ++ σ ++ R ++ [l]) =
      if l ∈ hardLabels n ∧ L ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) then
        2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
          q n s l ^ 3 / 6)) * F σ + g σ * ((eta n l : K) * q n s l)
      else 0 := by
    intro σ
    rw [HardRowIdentities232.K3row_snoc, HardRowIdentities232.K1row_snoc]
    split_ifs <;> ring
  rw [List.map_congr_left fun σ _ => hpt σ]
  by_cases h : l ∈ hardLabels n ∧
      ∃ σ₀, σ₀.Perm T ∧ L ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left h]
    obtain ⟨hl, σ₀, hσ₀, h₀⟩ := h
    simp only [hl, true_and]
    obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := HardRowIdentities232.block_split h₀
    obtain ⟨hf1, hf2⟩ := HardRowIdentities232.block_parts (HardRowIdentities232.blocks_nodup n l)
      h₀ hσ₀ hlo hup hL hσ hR
    rw [HardRowIdentities232.sum_block hT (HardRowIdentities232.blocks_nodup n l) h₀ hσ₀ hlo hup
      hL hσ hR (fun σ => 2 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R ++ [l]) ^ 2 / 2 -
        q n s l ^ 3 / 6)) * F σ + g σ * ((eta n l : K) * q n s l)),
      HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1, hf2]
  · rw [ite_eq_right h]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right_iff]
    exact fun h' => absurd ⟨h'.1, σ, List.mem_permutations'.mp hσ, h'.2⟩ h

/-- **Moment closure of a supported block sum** (literal 029 `K₁/K₃` normalisation). If
`E σ = E_low + d σ` on the support `S`, `Σ f = ε F` (leading moment) and `Σ d f = 0` (first
moment), the block sum equals the lower row with the scalar `ε Σ (g − 3 d² f)`. -/
theorem support_sum [CharZero K] (S : List (List ℕ)) (f g d E' : List ℕ → K) (eta qq Elow eps F : K)
    (hE : ∀ σ ∈ S, E' σ = Elow + d σ) (heps : eps * eps = 1)
    (h0 : (S.map f).sum = eps * F) (h1 : (S.map fun σ => d σ * f σ).sum = 0) :
    (S.map fun σ => 2 * (eta * (-qq * E' σ ^ 2 / 2 - qq ^ 3 / 6)) * f σ +
        g σ / 3 * (eta * qq)).sum =
      2 * F * ((eta * eps) * (-qq * Elow ^ 2 / 2 - qq ^ 3 / 6)) +
        (eps * (S.map fun σ => g σ - 3 * d σ ^ 2 * f σ).sum) / 3 * ((eta * eps) * qq) := by
  have hmap : (S.map fun σ => 2 * (eta * (-qq * E' σ ^ 2 / 2 - qq ^ 3 / 6)) * f σ +
      g σ / 3 * (eta * qq)) = (S.map fun σ => (-(eta * qq) * (Elow ^ 2 + qq ^ 2 / 3)) * f σ +
        (-(2 * eta * qq * Elow)) * (d σ * f σ) + (eta * qq / 3) * (g σ - 3 * d σ ^ 2 * f σ)) :=
    List.map_congr_left fun σ hσ => by rw [hE σ hσ]; ring
  rw [hmap, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left, h0, h1]
  linear_combination (-(eta * qq * (S.map fun σ => g σ - 3 * d σ ^ 2 * f σ).sum / 3)) * heps

end

/-! ### B. The endpoint dictionary under conservation -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- 029's Mandelstam table built from the endpoint legs `k₀` is 229's `s₀`. -/
theorem mandelstam_k0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) :
    DiskSource.mandelstam (Matrix.toBilin' G) (k0 q Q n) (atZero Q) n = s0 G q Q n := by
  have hleg : ∀ i, DiskSource.endpointLegN K (k0 q Q n) (atZero Q) n i =
      DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n i := by
    intro i
    by_cases h : 1 ≤ i ∧ i ≤ n - 2
    · simp only [DiskSource.endpointLegN, ite_eq_left h]
      exact HardRowIdentities232.k0_hard q Q h.1 h.2
    · simp only [DiskSource.endpointLegN, ite_eq_right h]
  funext i j
  simp only [s0, DiskSource.mandelstam, hleg]

/-- `q_x = B(k₀ x, P)` at a hard label (both endpoint legs are `P/2`). -/
theorem q_s0_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n - 2) :
    DiskKernelRows.q n (s0 G q Q n) x = Matrix.toBilin' G (k0 q Q n x) (atZero Q) := by
  rw [q_s0_hard G q Q h1 h2, map_smul, smul_eq_mul]
  ring

/-- **Conservation at one hard label.** If `L` is a rearrangement of the standard word, then
`2 q_x + Σ_{y ∈ L} s₀(x, y) = 2 B(k₀ x, P + Σ k₀) = 0`. -/
theorem cons_cross (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ n - 2) {L : List ℕ} (hL : L.Perm (DiskSource.stdWord n)) :
    2 * DiskKernelRows.q n (s0 G q Q n) x + (L.map fun y => s0 G q Q n x y).sum = 0 := by
  have hL' : (L.map (k0 q Q n)).sum = ((DiskSource.stdWord n).map (k0 q Q n)).sum :=
    (hL.map _).sum_eq
  have e1 : (L.map fun y => s0 G q Q n x y).sum =
      2 * Matrix.toBilin' G (k0 q Q n x) (L.map (k0 q Q n)).sum := by
    rw [bilin_list_sum_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun y _ => HardRowIdentities232.s0_eq G q Q n x y)
  rw [e1, q_s0_eq G q Q hx1 hx2, hL']
  have h : Matrix.toBilin' G (k0 q Q n x) (atZero Q) +
      Matrix.toBilin' G (k0 q Q n x) ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0 := by
    rw [← map_add, hcons, map_zero]
  linear_combination 2 * h

/-- **The wrap constant under conservation.** For hard `U` and `M ++ T ~ stdWord n`:
`2 Σ_{x∈U} q_x + Σ_{x∈U} Σ_{y∈M} s₀(y, x) = − wrapConst s₀ U T`. -/
theorem wrap_cons (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    {U M T : List ℕ} (hU : ∀ x ∈ U, 1 ≤ x ∧ x ≤ n - 2)
    (hMT : (M ++ T).Perm (DiskSource.stdWord n)) :
    2 * (U.map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
      (U.map fun x => (M.map fun y => s0 G q Q n y x).sum).sum = -wrapConst (s0 G q Q n) U T := by
  have hx : ∀ x ∈ U, 2 * DiskKernelRows.q n (s0 G q Q n) x +
      (M.map fun y => s0 G q Q n y x).sum + (T.map fun t => s0 G q Q n x t).sum = 0 := by
    intro x hxU
    have h := cons_cross G q Q hcons (hU x hxU).1 (hU x hxU).2 hMT
    rw [List.map_append, List.sum_append] at h
    have hM : (M.map fun y => s0 G q Q n y x) = (M.map fun y => s0 G q Q n x y) :=
      List.map_congr_left fun y _ => TDomainFactorisation240.s0_symm G q Q n hsymm y x
    rw [hM]
    linear_combination h
  have hsum : (U.map fun x => 2 * DiskKernelRows.q n (s0 G q Q n) x +
      (M.map fun y => s0 G q Q n y x).sum + (T.map fun t => s0 G q Q n x t).sum).sum = 0 :=
    List.sum_eq_zero fun z hz => by
      obtain ⟨x, hxU, rfl⟩ := List.mem_map.mp hz
      exact hx x hxU
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left] at hsum
  unfold wrapConst
  linear_combination hsum

omit [CharZero K] in
/-- **`E` on an anchored word, general upper arc `u`** (243 `E_anchored_start` for `u = 0`; no
conservation used): `E_up = E_low + 2 Σ_{U} q + invSum σ + Σ_{x ∈ U} Σ_{y ∈ R ℓ} s₀(y, x)`. -/
theorem E_anchored_wrap (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) {R : List ℕ} {l : ℕ} {σ : List ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n)
    (hσ : σ ∈ shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse)
    (hup : l ∈ hardLabels n ∧
      [] ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hlow : relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))) :
    E n (s0 G q Q n) l ([] ++ σ ++ R ++ [l]) =
      E (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
        (sLow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
        (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l)
        (R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ++
          [relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l]) +
        2 * ((List.range' (n - 1 - u) u).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
        invSum (s0 G q Q n) σ +
        ((List.range' (n - 1 - u) u).map fun x =>
          ((R ++ [l]).map fun y => s0 G q Q n y x).sum).sum := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  obtain ⟨hr0, hrx⟩ := relab_anchored (n := n) (u := u) (v := v) hn4 (by omega)
  have hN := lowerN_anchored (n := n) (u := u) (v := v) (by omega)
  have herase := anchored_erase (n := n) (u := u) (v := v) (by omega)
  have hLW := lowerWord_anchored (n := n) (u := u) (v := v) hn4 (by omega)
  obtain ⟨hl1, hl2, -, -, -⟩ := anchored_data hn4 (by omega) hR
  have hR' : [] ++ (List.range' (n - 1 - u) u ++ List.range' 2 v) ++ (R ++ [l]) ∈ columns n := by
    rw [List.nil_append, ← herase]
    exact hR
  obtain ⟨hcolb, -, hRT⟩ := column_letters hR'
  have hRrange : ∀ x ∈ R ++ [l], v + 2 ≤ x ∧ x ≤ n - 2 - u := by
    intro x hx
    have hb := hcolb x (List.mem_append_right _ hx)
    have hnT := hRT x hx
    simp only [List.mem_append, List.mem_range'_1, not_or] at hnT
    omega
  have hc : ([], (R ++ [l]) ++ [n - 1]) ∈
      cwords n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) :=
    mem_cwords.mpr ⟨1 :: (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1,
      List.mem_permutations'.mpr (List.perm_cons_erase h1T).symm, _, hR, by simp⟩
  have hcolL := low_mem_columns hn4 hne hnd hTb hc
  rw [low_anchored] at hcolL
  have hσp : σ.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) :=
    (perm_of_mem_shuffles _ _ _ hσ).trans
      (List.perm_append_comm.trans ((List.reverse_perm _).append_right _))
  have hcolU : (σ ++ (R ++ [l])).Perm (hardLabels n) := by
    have h := List.mem_permutations'.mp hR'
    rw [List.nil_append] at h
    exact (hσp.append_right _).trans h
  set T := List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v with hTdef
  have hlw : ∀ x, v + 2 ≤ x → x ≤ n - 2 - u → x ∈ lowerWord n T := by
    intro x h1 h2
    rw [hLW, List.mem_cons, List.mem_range'_1]
    omega
  have hw : ∀ x ∈ R ++ [l], x ∈ lowerWord n T ∧ x ≠ 0 := fun x hx =>
    ⟨hlw x (hRrange x hx).1 (hRrange x hx).2, by have := (hRrange x hx).1; omega⟩
  have hn' : Even (lowerN n T) := by
    rw [hN]
    obtain ⟨k, hk⟩ := hn
    obtain ⟨j, hj⟩ := heven
    exact ⟨k - j, by omega⟩
  have hn4' : 4 ≤ lowerN n T := by rw [hN]; omega
  -- `fullIntervalL`
  have hFI : CanonicalIntervalPhase133.fullIntervalL (lowerN n T) (sLow G q Q n T) =
      CanonicalIntervalPhase133.fullIntervalL n (s0 G q Q n) -
        2 * ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum -
        2 * ((List.range' (n - 1 - u) u).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have e1 : sLow G q Q n T 1 (lowerN n T) =
        s0 G q Q n 1 n +
          ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
          ((List.range' (n - 1 - u) u).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
      rw [sLow_last _ _ _ _ _ _ (by omega), s0_last _ _ _ _ _ (by omega)]
      have h := q_low_zero G q Q hn4 hne hnd hTb
      rw [hr0] at h
      change DiskKernelRows.q (lowerN n T) (sLow G q Q n T) 1 =
        DiskKernelRows.q n (s0 G q Q n) 1 + _ + _
      rw [h, hTdef]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      ring
    have e2 : (List.range' (v + 2) (n - 3 - u - v)).map (relab n T) =
        List.range' 2 (n - 3 - u - v) :=
      map_rangeFrom_shift (fun x h1 h2 => by rw [hrx x h1 (by omega)]; omega)
    have hHL' : hardLabels (lowerN n T) =
        (List.range' (v + 2) (n - 3 - u - v)).map (relab n T) := by
      rw [e2, hardLabels, hN, show n - u - v - 3 = n - 3 - u - v by omega]
    have hHL : hardLabels n = List.range' 2 v ++ List.range' (v + 2) (n - 3 - u - v) ++
        List.range' (n - 1 - u) u := by
      rw [hardLabels, rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := n - 3 - u - v)
          (z := n - 3 - u) (by omega) (by omega),
        rangeFrom_append_eq (s := 2) (x := n - 3 - u) (t := n - 1 - u) (y := u) (z := n - 3)
          (by omega) (by omega)]
    unfold CanonicalIntervalPhase133.fullIntervalL
    rw [e1, hHL', hHL, sum_q_low G q Q hn4 hne hnd hTb (A := List.range' (v + 2) (n - 3 - u - v))
        (fun x hx => by
          rw [List.mem_range'_1] at hx
          exact ⟨hlw x (by omega) (by omega), by omega⟩),
      List.map_append, List.map_append, List.sum_append, List.sum_append]
    ring
  -- the lower block of `ℓ`
  have hlbs : ((lowerBlock (relab n T l)).map fun i =>
      DiskKernelRows.q (lowerN n T) (sLow G q Q n T) i).sum =
      ((lowerBlock l).map fun i => DiskKernelRows.q n (s0 G q Q n) i).sum -
        ((List.range' 2 v).map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum := by
    have hlb' : lowerBlock (l - v) = (List.range' (v + 2) (l - 2 - v)).map (relab n T) := by
      rw [map_rangeFrom_shift (s := 2) fun x h1 h2 => by
        rw [hrx x h1 (by omega)]
        omega]
      show List.range' 2 (l - v - 2) = _
      rw [show l - v - 2 = l - 2 - v by omega]
    have hlo : lowerBlock l = List.range' 2 v ++ List.range' (v + 2) (l - 2 - v) := by
      show List.range' 2 (l - 2) = _
      rw [rangeFrom_append_eq (s := 2) (x := v) (t := v + 2) (y := l - 2 - v) (z := l - 2)
        (by omega) (by omega)]
    rw [hrx l hl1 hl2, hlb', hlo, sum_q_low G q Q hn4 hne hnd hTb
        (A := List.range' (v + 2) (l - 2 - v)) (fun x hx => by
        rw [List.mem_range'_1] at hx
        exact ⟨hlw x (by omega) (by omega), by omega⟩),
      List.map_append, List.sum_append]
    ring
  have hql : DiskKernelRows.q (lowerN n T) (sLow G q Q n T) (relab n T l) =
      DiskKernelRows.q n (s0 G q Q n) l :=
    q_low_eq G q Q hn4 hne hnd hTb (hw l (by simp)).1 (hw l (by simp)).2
  -- the Θ sums
  have hθU : CanonicalIntervalPhase133.thetaSum n (s0 G q Q n) ([] ++ σ ++ R ++ [l]) =
      invSum (s0 G q Q n) σ + invSum (s0 G q Q n) (R ++ [l]) +
        ((List.range' (n - 1 - u) u).map fun x =>
          ((R ++ [l]).map fun y => s0 G q Q n y x).sum).sum := by
    rw [show [] ++ σ ++ R ++ [l] = σ ++ (R ++ [l]) by simp,
      thetaSum_eq_invSum _ _ _ hcolU, invSum_append]
    congr 1
    unfold crossInv
    rw [(hσp.map _).sum_eq, List.map_append, List.sum_append]
    have hW0 : ((List.range' 2 v).map fun x =>
        ((R ++ [l]).map fun y => if y < x then s0 G q Q n y x else 0).sum).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      refine List.sum_eq_zero fun z' hz' => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
      rw [List.mem_range'_1] at hx
      have := (hRrange y hy).1
      exact ite_eq_right (show ¬ y < x by omega)
    rw [hW0, add_zero]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [List.mem_range'_1] at hx
    have := (hRrange y hy).2
    exact ite_eq_left (by omega)
  have hθL : CanonicalIntervalPhase133.thetaSum (lowerN n T) (sLow G q Q n T)
      (R.map (relab n T) ++ [relab n T l]) = invSum (s0 G q Q n) (R ++ [l]) := by
    rw [show R.map (relab n T) ++ [relab n T l] = (R ++ [l]).map (relab n T) by simp,
      thetaSum_eq_invSum _ _ _ (List.mem_permutations'.mp hcolL)]
    refine invSum_map (fun x hx y hy => ?_) (fun x hx y hy =>
      sLow_hard G q Q hn4 hne hnd hTb (hw y hy).1 (hw x hx).1 (hw y hy).2 (hw x hx).2)
    rw [hrx x (hRrange x hx).1 (hRrange x hx).2, hrx y (hRrange y hy).1 (hRrange y hy).2]
    have := (hRrange x hx).1
    have := (hRrange y hy).1
    omega
  rw [CanonicalIntervalPhase133.E_on_support_theta_full n l hn hn4 hup.1 (s0 G q Q n) _ hup.2,
    CanonicalIntervalPhase133.E_on_support_theta_full _ _ hn' hn4' hlow.1 (sLow G q Q n T) _
      hlow.2, hFI, hlbs, hql, hθU, hθL]
  ring

/-- **`E` on an anchored word under conservation: the phase dictionary.**
`E_up(σ R ℓ) = E_low(R ℓ) + wrapPhase s₀ U T σ`, independent of the contracted word. -/
theorem E_anchored_cons (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    {R : List ℕ} {l : ℕ} {σ : List ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n)
    (hσ : σ ∈ shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse)
    (hup : l ∈ hardLabels n ∧
      [] ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l))
    (hlow : relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))) :
    E n (s0 G q Q n) l ([] ++ σ ++ R ++ [l]) =
      E (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
        (sLow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
        (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l)
        (R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ++
          [relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l]) +
        wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
          (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) σ := by
  obtain ⟨-, -, -, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have hMT : ((R ++ [l]) ++ (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)).Perm
      (DiskSource.stdWord n) := by
    rw [HardCutRowReduction234.stdWord_eq_cons (by omega)]
    refine List.perm_append_comm.trans ?_
    refine ((List.perm_cons_erase h1T).append_right _).trans ?_
    exact (List.mem_permutations'.mp hR).cons 1
  have hUb : ∀ x ∈ List.range' (n - 1 - u) u, 1 ≤ x ∧ x ≤ n - 2 := by
    intro x hx
    rw [List.mem_range'_1] at hx
    omega
  have hw := wrap_cons G q Q hsymm hcons hUb hMT
  rw [E_anchored_wrap G q Q hn hn4 huv heven hR hσ hup hlow, wrapPhase]
  linear_combination hw

end

/-! ### C. The first moment (246) on an anchored block -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- `HardGenericExcept` off the block gives 137's `ProperRegular` of the block at `s₀`. -/
theorem properRegular_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ}
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset) :
    DiskAmputatedSine085.ProperRegular (s0 G q Q n) T := by
  exact BlockDiagonalDictionary252.properRegular_of_hard G q Q n hTnd hTb hsymm hKnull hhard

omit [CharZero K] in
/-- **The block-constant part of the wrap phase.** For `T = U ++ 1 :: W` (hard, null legs,
symmetric form): `sA T = Σ_{x∈W} sp s₀ 1 x + wrapConst s₀ U T − sA U + sA W`. -/
theorem wrap_const_dict (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    {U W : List ℕ} (hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2) (hWb : ∀ i ∈ W, 1 ≤ i ∧ i ≤ n - 2)
    (h1 : 1 ≤ n - 2) :
    DiskPeriodBG.sA (s0 G q Q n) (U ++ 1 :: W) =
      (W.map (DiskPeriodBG.sp (s0 G q Q n) 1)).sum + wrapConst (s0 G q Q n) U (U ++ 1 :: W) -
        DiskPeriodBG.sA (s0 G q Q n) U + DiskPeriodBG.sA (s0 G q Q n) W := by
  have hTb : ∀ i ∈ U ++ 1 :: W, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hUb i h
    · rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨le_refl 1, h1⟩
      · exact hWb i h
  have hwc : wrapConst (s0 G q Q n) U (U ++ 1 :: W) =
      2 * Matrix.toBilin' G (U.map (k0 q Q n)).sum ((U ++ 1 :: W).map (k0 q Q n)).sum := by
    unfold wrapConst
    rw [bilin_list_sum_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [bilin_list_sum_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t _ => HardRowIdentities232.s0_eq G q Q n x t)
  have hw : (W.map (DiskPeriodBG.sp (s0 G q Q n) 1)).sum =
      2 * Matrix.toBilin' G (k0 q Q n 1) (W.map (k0 q Q n)).sum := by
    rw [TDomainFactorisation240.sp_of_symm (s0 G q Q n) (TDomainFactorisation240.s0_symm G q Q n
      hsymm), bilin_list_sum_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t _ => HardRowIdentities232.s0_eq G q Q n 1 t)
  have hnull1 : Matrix.toBilin' G (k0 q Q n 1) (k0 q Q n 1) = 0 := by
    rw [HardRowIdentities232.k0_hard q Q (le_refl 1) h1]
    exact hKnull 1 (le_refl 1) h1
  have hsT : ((U ++ 1 :: W).map (k0 q Q n)).sum =
      (U.map (k0 q Q n)).sum + k0 q Q n 1 + (W.map (k0 q Q n)).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    abel
  rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb,
    TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hUb,
    TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hWb, hwc, hw, hsT]
  have e1 := hsymm (k0 q Q n 1) (U.map (k0 q Q n)).sum
  have e2 := hsymm (W.map (k0 q Q n)).sum (U.map (k0 q Q n)).sum
  have e3' := hsymm (W.map (k0 q Q n)).sum (k0 q Q n 1)
  simp only [map_add, LinearMap.add_apply]
  linear_combination e1 + e2 + e3' + hnull1

omit [CharZero K] in
/-- **The phase dictionary to 246 with its cut defect.** For `P ∈ Sh(U, W^T)`:
`wrapPhase s₀ U T P^T = exponent s₀ 1 P U W - sA s₀ T`.
There is no on-shell block hypothesis. -/
theorem wrapPhase_rev_defect (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (huv : u + v + 4 ≤ n)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    {P : List ℕ} (hP : P ∈ shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse) :
    wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) P.reverse =
      ((List.range' 2 v).map (DiskPeriodBG.sp (s0 G q Q n) 1)).sum +
        BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) P (List.range' (n - 1 - u) u)
          (List.range' 2 v) - DiskPeriodBG.sA (s0 G q Q n)
            (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) := by
  have hG := invSum_reverse_shuffle (s0 G q Q n) (List.range' (n - 1 - u) u)
    ((mem_shuffles_iff _ _ _).mp hP)
    (fun a ha c hc => by
      rw [List.mem_range'_1] at ha
      rw [List.mem_reverse, List.mem_range'_1] at hc
      omega)
    List.pairwise_lt_range'
    (List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => h)
      (List.pairwise_lt_range' (s := 2) (n := v))))
    (fun a ha => ha)
    (fun c hc hcU => by
      rw [List.mem_reverse, List.mem_range'_1] at hc
      rw [List.mem_range'_1] at hcU
      omega)
  rw [internalPairs_sum] at hG
  have hD := wrap_const_dict G q Q hsymm hKnull (U := List.range' (n - 1 - u) u)
    (W := List.range' 2 v)
    (fun i hi => by rw [List.mem_range'_1] at hi; omega)
    (fun i hi => by rw [List.mem_range'_1] at hi; omega) (by omega)
  unfold wrapPhase BraidedPhaseDictionary111.inversionExponent
  rw [hG, internalPairs_sum]
  linear_combination hD

omit [CharZero K] in
/-- The cut specialization of the independently retained mass-defect dictionary. -/
theorem wrapPhase_rev (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (huv : u + v + 4 ≤ n)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hsA : DiskPeriodBG.sA (s0 G q Q n)
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) = 0)
    {P : List ℕ} (hP : P ∈ shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse) :
    wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) P.reverse =
      ((List.range' 2 v).map (DiskPeriodBG.sp (s0 G q Q n) 1)).sum +
        BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) P (List.range' (n - 1 - u) u)
          (List.range' 2 v) := by
  rw [wrapPhase_rev_defect G q Q huv hsymm hKnull hP, hsA, sub_zero]

/-- **M1: the first moment of an anchored block vanishes** (246
`actual_cayley_GKK_first_moment` through the phase dictionary `wrapPhase_rev`, 126's filtered
permutations, 137's shuffle reversal and 039's `numer_reverse`). -/
theorem first_moment_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (huv : u + v + 4 ≤ n) (heven : Even (u + v))
    (h2 : 2 ≤ u + v)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0) :
    ((shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse).map fun σ =>
        wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
            (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) σ *
          CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum = 0 := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have herase := anchored_erase (n := n) (u := u) (v := v) (by omega)
  have hlenT : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length = u + v + 1 := by
    simp only [List.length_append, List.length_cons, List.length_range']
    omega
  have hsA : DiskPeriodBG.sA (s0 G q Q n) (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) =
      0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  -- a second letter `b ≠ 1` of the block
  have hEne : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ≠ [] := by
    rw [herase]
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_range', List.length_nil] at this
    omega
  obtain ⟨b, hbE⟩ := List.exists_mem_of_ne_nil _ hEne
  have hbT := (hnd.mem_erase_iff.mp hbE)
  -- 246 at `H = T`, `a = 1`
  have h246 := ActualGKKFirstMoment246.actual_cayley_GKK_first_moment (Matrix.toBilin' G)
    (k0 q Q n) (atZero Q) n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)
    (List.range' (n - 1 - u) u) (List.range' 2 v) 1 b hsymm hnd (by omega)
    (by obtain ⟨j, hj⟩ := heven; omega) h1T hbT.2 (Ne.symm hbT.1) hTb
    (fun i hi => by
      rw [HardRowIdentities232.k0_hard q Q (hTb i hi).1 (hTb i hi).2]
      exact hKnull i (hTb i hi).1 (hTb i hi).2)
    (by rw [prop_map_k0]; exact hTcut)
    (fun T' hT' h3 hlt ho => by
      rw [KLTCutAnnihilation233.map_k0_eq q Q n hTb] at hT'
      exact KLTCutAnnihilation233.proper_odd_regular_of_hardExcept (Matrix.toBilin' G)
        (fun i => atZero (q i)) n _ hnd hTb hhard T' hT' h3 hlt ho)
    (by
      rw [mandelstam_k0]
      exact properRegular_of_hard G q Q hsymm hKnull hnd hTb hhard)
    (by rw [mandelstam_k0]; exact hsA)
    (by simp)
  rw [mandelstam_k0] at h246
  have hperm := ActualBGFolded126.filtered_permutations_perm_shuffles
    ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1) (List.range' (n - 1 - u) u)
    (List.range' 2 v).reverse (hnd.erase 1)
    (by rw [herase]; exact ((List.reverse_perm _).append_left _))
  have hsh : ((shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse).map fun P =>
      (((List.range' 2 v).map (DiskPeriodBG.sp (s0 G q Q n) 1)).sum +
        BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) P (List.range' (n - 1 - u) u)
          (List.range' 2 v)) *
        CayleyTrees.numer (Matrix.toBilin' G) ((P ++ [1]).map (k0 q Q n))).sum = 0 :=
    ((hperm.map _).sum_eq).symm.trans h246
  rw [ActualPeriodReconstruction137.sum_shuffles_comm]
  have hrev := ActualPeriodReconstruction137.sum_shuffles_reverse (List.range' (n - 1 - u) u)
    (List.range' 2 v).reverse (fun σ => wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) σ *
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n)))
  beta_reduce at hrev
  rw [List.reverse_reverse] at hrev
  rw [← hrev]
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun P hP => ?_)) hsh
  rw [wrapPhase_rev G q Q huv hsymm hKnull hsA hP]
  congr 1
  rw [show (1 :: P.reverse) = (P ++ [1]).reverse by simp, List.map_reverse,
    CayleyShuffleReverse.numer_reverse]

end

/-! ### D. AI2: the cut row on every anchored word with the explicit scalar `wrapBbar` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **The explicit scalar of an anchored block** (a definition, not a hypothesis):
`(−1)^{|U|} Σ_{σ ∈ Sh(W, U^T)} (bf(1 σ) − 3 d_σ² numer(1 σ))`, `d_σ = wrapPhase s₀ U (U 1 W) σ`.
Its identification with the paper's higher-derivative factor is **not** claimed. -/
def wrapBbar (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (U W : List ℕ) (bf : List ℕ → K) : K :=
  (-1 : K) ^ U.length * ((shuffles W U.reverse).map fun σ =>
    bf (1 :: σ) - 3 * wrapPhase (s0 G q Q n) U (U ++ 1 :: W) σ ^ 2 *
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum

/-- **AI2 at one anchored contracted word.** -/
theorem cutRowFun_anchored_word (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    (bf : List ℕ → K) {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈
      columns n) :
    FunctionalRowDefs246.CyclicCutRowFun G q Q n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) bf
      (wrapBbar G q Q n (List.range' (n - 1 - u) u) (List.range' 2 v) bf)
      ([], (R ++ [l]) ++ [n - 1]) := by
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  obtain ⟨-, hrx⟩ := relab_anchored (n := n) (u := u) (v := v) hn4 (by omega)
  have hN := lowerN_anchored (n := n) (u := u) (v := v) (by omega)
  have herase := anchored_erase (n := n) (u := u) (v := v) (by omega)
  obtain ⟨hl1, hl2, hlp, hupp, hcond⟩ := anchored_data hn4 (by omega) hR
  have hndUV : (List.range' (n - 1 - u) u ++ List.range' 2 v).Nodup := by
    rw [← herase]
    exact hnd.erase 1
  have hlw : l ∈ lowerWord n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) := by
    rw [lowerWord_anchored hn4 (by omega), List.mem_cons, List.mem_range'_1]
    omega
  have hlenT : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length = u + v + 1 := by
    simp only [List.length_append, List.length_cons, List.length_range']
    omega
  -- leading moment (243 `kk_anchor`)
  have hprim := endpoint_primitive G q Q n _ hnd hTb
    (by rw [hlenT]; obtain ⟨j, hj⟩ := heven; exact ⟨j, by omega⟩) (by rw [hlenT]; omega)
    hsymm hKnull hhard hTcut
  have hTeq : List.range' (n - 1 - u) u ++ [1] ++ List.range' 2 v =
      List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v := by simp
  have hkk := kk_anchor (Matrix.toBilin' G) (k0 q Q n) _ hprim (List.range' (n - 1 - u) u)
    (List.range' 2 v) 1 (by rw [hTeq])
  rw [hTeq, List.length_range'] at hkk
  -- first moment (246)
  have hM1 := first_moment_anchored G q Q huv heven h2 hsymm hKnull hhard hTcut
  unfold FunctionalRowDefs246.CyclicCutRowFun
  have hsum := KLTRowDictionary241.sum_blockPerms_anchored (n := n) (R := R ++ [l]) hnd h1T hR
    (fun t τ => 2 * K3row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
        bf τ / 3 * K1row n (s0 G q Q n) t)
  beta_reduce at hsum
  rw [herase] at hsum
  have e1 : ((List.range' (n - 1 - u) u ++ List.range' 2 v).permutations'.map fun τ =>
      2 * K3row n (s0 G q Q n) (τ ++ (R ++ [l])) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n)) +
        bf (1 :: τ) / 3 * K1row n (s0 G q Q n) (τ ++ (R ++ [l]))) =
      ((List.range' (n - 1 - u) u ++ List.range' 2 v).permutations'.map fun τ =>
        2 * K3row n (s0 G q Q n) ([] ++ τ ++ R ++ [l]) *
          (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))) τ +
          (fun σ => bf (1 :: σ) / 3) τ * K1row n (s0 G q Q n) ([] ++ τ ++ R ++ [l])) :=
    List.map_congr_left fun τ _ => by simp
  rw [hsum, e1, cutBlockSumF_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n)))
      (fun σ => bf (1 :: σ) / 3) _ hndUV [] R l,
    low_anchored,
    show List.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) (R ++ [l]) =
      List.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) R ++
        [relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l] by simp,
    HardRowIdentities232.K3row_snoc, HardRowIdentities232.K1row_snoc,
    q_low_eq G q Q hn4 hne hnd hTb hlw (by omega)]
  have heta : (eta n l : K) * (-1 : K) ^ u =
      (eta (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
        (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l) : K) :=
    eta_mul_sign (by
      rw [hrx l hl1 hl2, hN]
      omega)
  by_cases hC : l ∈ hardLabels n ∧ ∃ σ₀ : List ℕ,
      σ₀.Perm (List.range' (n - 1 - u) u ++ List.range' 2 v) ∧
        [] ++ σ₀ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l)
  · rw [ite_eq_left hC, ite_eq_left (hcond.mp hC), ite_eq_left (hcond.mp hC), hlp, hupp]
    have hE : ∀ σ ∈ shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse,
        E n (s0 G q Q n) l ([] ++ σ ++ R ++ [l]) =
          E (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (sLow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l)
            (R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ++
              [relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l]) +
            wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
              (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) σ :=
      fun σ hσ => E_anchored_cons G q Q hn hn4 huv heven hsymm hcons hR hσ
        ⟨hC.1, support_of_mem_parts hC.2 (by rw [hlp, hupp]; exact hσ)⟩ (hcond.mp hC)
    have heps : (-1 : K) ^ u * (-1 : K) ^ u = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [support_sum _ (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n)))
      (fun σ => bf (1 :: σ))
      (fun σ => wrapPhase (s0 G q Q n) (List.range' (n - 1 - u) u)
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) σ)
      (fun σ => E n (s0 G q Q n) l ([] ++ σ ++ R ++ [l])) _ _ _ _ _ hE heps hkk hM1,
      ← heta, wrapBbar, List.length_range']
  · rw [ite_eq_right hC, ite_eq_right (mt hcond.mpr hC), ite_eq_right (mt hcond.mpr hC)]
    ring

/-- **AI2 (anchored form): `CyclicCutRowFun` on every contracted word of an anchored block**
`T = [n − 1 − u, n − 1) ++ 1 :: [2, 2 + v)` (`u ≥ 1` exactly for the wrapping cyclic blocks;
`u = 0` are the anchored-start blocks), under momentum conservation `hcons` and 243's endpoint
hypotheses, for an **arbitrary** word function `bf`, with the explicit scalar `wrapBbar`. -/
theorem cyclicCutRowFun_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    (bf : List ℕ → K) :
    ∀ c ∈ cwords n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v),
      FunctionalRowDefs246.CyclicCutRowFun G q Q n
        (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) bf
        (wrapBbar G q Q n (List.range' (n - 1 - u) u) (List.range' 2 v) bf) c := by
  intro c hc
  obtain ⟨hne, -, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨h1, -⟩ | ⟨-, R, rfl, hR⟩
  · exact absurd h1T h1
  · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
    · exfalso
      have hl := (List.mem_permutations'.mp hR).length_eq
      rw [anchored_erase (n := n) (u := u) (v := v) (by omega), List.append_nil,
        List.length_append, List.length_range', List.length_range', hardLabels,
        List.length_range'] at hl
      omega
    · rw [List.concat_eq_append] at hR ⊢
      exact cutRowFun_anchored_word G q Q hn hn4 huv heven h2 hsymm hKnull hhard hTcut hcons bf hR

end

end

/-! ### E. Literal phase theorem with both physical defects retained -/

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234 CyclicRowFactorisation243
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conservation is not assumed. The actual endpoint contribution has this exact
defect, including the full hard momentum sum. -/
theorem wrap_transport_defect (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ}
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    {U M T : List ℕ} (hU : ∀ x ∈ U, 1 ≤ x ∧ x ≤ n - 2)
    (hMT : (M ++ T).Perm (DiskSource.stdWord n)) :
    2 * (U.map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum +
      (U.map fun x => (M.map fun y => s0 G q Q n y x).sum).sum =
      -wrapConst (s0 G q Q n) U T +
        2 * Matrix.toBilin' G (U.map (k0 q Q n)).sum
          (atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum) := by
  have hQ : (U.map fun x => DiskKernelRows.q n (s0 G q Q n) x).sum =
      Matrix.toBilin' G (U.map (k0 q Q n)).sum (atZero Q) := by
    rw [bilin_list_sum_left]
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      q_s0_eq G q Q (hU x hx).1 (hU x hx).2)
  have hcross (L : List ℕ) :
      (U.map fun x => (L.map fun y => s0 G q Q n x y).sum).sum =
        2 * Matrix.toBilin' G (U.map (k0 q Q n)).sum (L.map (k0 q Q n)).sum := by
    rw [bilin_list_sum_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [bilin_list_sum_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun y _ =>
      HardRowIdentities232.s0_eq G q Q n x y)
  have hM : (U.map fun x => (M.map fun y => s0 G q Q n y x).sum).sum =
      (U.map fun x => (M.map fun y => s0 G q Q n x y).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    exact congrArg List.sum (List.map_congr_left fun y _ =>
      TDomainFactorisation240.s0_symm G q Q n hsymm y x)
  have hsum : ((DiskSource.stdWord n).map (k0 q Q n)).sum =
      (M.map (k0 q Q n)).sum + (T.map (k0 q Q n)).sum := by
    rw [← (hMT.map (k0 q Q n)).sum_eq, List.map_append, List.sum_append]
  rw [hQ, hM, hcross M, wrapConst, hcross T, hsum]
  simp only [map_add]
  ring

/-- Actual upper-minus-lower 029 exponent at a legal anchored wrapping column.
The cut mass and conservation defect are retained. Neither is a hypothesis.
The lower support transports through 243 `anchored_data`; it supplies the
upper support of every word in the same internal shuffle set. -/
theorem E_anchored_wrapping_defect (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v))
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    {R : List ℕ} {l : ℕ} {σ : List ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈ columns n)
    (hσ : σ ∈ shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse)
    (hlow : relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    let T := U ++ 1 :: W
    let c : List ℕ × List ℕ := ([], (R ++ [l]) ++ [n - 1])
    E n (s0 G q Q n) l (col c (1 :: σ)) -
        E (lowerN n T) (sLow G q Q n T) (relab n T l) (low n T c) =
      BraidedPhaseDictionary111.exponent (s0 G q Q n) 1 σ.reverse U W -
        Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum +
        2 * Matrix.toBilin' G (U.map (k0 q Q n)).sum
          (atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum) := by
  dsimp only
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  obtain ⟨-, -, hlp, hupp, hcond⟩ := anchored_data hn4 (by omega) hR
  have hC := hcond.mpr hlow
  have hup : l ∈ hardLabels n ∧ [] ++ σ ++ R ∈ shuffles (lowerBlock l) (upperBlock n l) :=
    ⟨hC.1, support_of_mem_parts hC.2 (by rw [hlp, hupp]; exact hσ)⟩
  have hMT : ((R ++ [l]) ++ (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)).Perm
      (DiskSource.stdWord n) := by
    rw [HardCutRowReduction234.stdWord_eq_cons (by omega)]
    refine List.perm_append_comm.trans ?_
    refine ((List.perm_cons_erase h1T).append_right _).trans ?_
    exact (List.mem_permutations'.mp hR).cons 1
  have hUb : ∀ x ∈ List.range' (n - 1 - u) u, 1 ≤ x ∧ x ≤ n - 2 := by
    intro x hx
    rw [List.mem_range'_1] at hx
    omega
  have hP : σ.reverse ∈ shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse := by
    apply (mem_shuffles_iff _ _ _).mpr
    have h := isListShuffle_symm (isListShuffle_reverse ((mem_shuffles_iff _ _ _).mp hσ))
    simpa only [List.reverse_reverse] using h
  have hdict := wrapPhase_rev_defect G q Q huv hsymm hKnull hP
  rw [List.reverse_reverse] at hdict
  rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb] at hdict
  have hraw := E_anchored_wrap G q Q hn hn4 huv heven hR hσ hup hlow
  have htransport := wrap_transport_defect G q Q hsymm hUb hMT
  have hcol : col ([], (R ++ [l]) ++ [n - 1]) (1 :: σ) = [] ++ σ ++ R ++ [l] := by
    simp [col, List.append_assoc]
  rw [hcol, low_anchored]
  rw [List.map_append, List.map_cons, List.map_nil]
  unfold wrapPhase at hdict
  rw [BraidedPhaseDictionary111.exponent_split]
  linear_combination hraw + htransport + hdict

/-- Conservation and the cut specialize the literal defect theorem to the
actual GKK exponent of the reversed internal tail. -/
theorem E_anchored_wrapping_on_cut (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v))
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    {R : List ℕ} {l : ℕ} {σ : List ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈ columns n)
    (hσ : σ ∈ shuffles (List.range' 2 v) (List.range' (n - 1 - u) u).reverse)
    (hlow : relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    let T := U ++ 1 :: W
    let c : List ℕ × List ℕ := ([], (R ++ [l]) ++ [n - 1])
    E n (s0 G q Q n) l (col c (1 :: σ)) -
        E (lowerN n T) (sLow G q Q n T) (relab n T l) (low n T c) =
      BraidedPhaseDictionary111.exponent (s0 G q Q n) 1 σ.reverse U W := by
  have h := E_anchored_wrapping_defect G q Q hn hn4 huv heven hsymm hKnull hR hσ hlow
  dsimp only at h ⊢
  simpa only [hTcut, hcons, map_zero, mul_zero, sub_zero, add_zero] using h

/-- The actual Cayley GKK first moment, reindexed on the single common internal
support `Sh(W,reverse U)`. The weight is the literal 111 exponent. -/
theorem actual_GKK_first_moment_anchored (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (huv : u + v + 4 ≤ n) (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    ((shuffles W U.reverse).map fun σ =>
      BraidedPhaseDictionary111.exponent (s0 G q Q n) 1 σ.reverse U W *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum = 0 := by
  dsimp only
  obtain ⟨-, -, hTb, -⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have hsA : DiskPeriodBG.sA (s0 G q Q n)
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) = 0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  have h0 := first_moment_anchored G q Q huv heven h2 hsymm hKnull hhard hTcut
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun σ hσ => ?_)) h0
  have hP : σ.reverse ∈ shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse := by
    apply (mem_shuffles_iff _ _ _).mpr
    have h := isListShuffle_symm (isListShuffle_reverse ((mem_shuffles_iff _ _ _).mp hσ))
    simpa only [List.reverse_reverse] using h
  have h := wrapPhase_rev G q Q huv hsymm hKnull hsA hP
  rw [List.reverse_reverse] at h
  rw [h, BraidedPhaseDictionary111.exponent_split]

/-- First moment of the actual upper-minus-lower `E`, with no moment premise.
All contributing fillings use the same internal support. -/
theorem actual_E_first_moment_anchored (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    {R : List ℕ} {l : ℕ}
    (hR : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).erase 1 ++ (R ++ [l]) ∈ columns n)
    (hlow : relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l ∈
        hardLabels (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∧
      R.map (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)) ∈
        shuffles (lowerBlock (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))
          (upperBlock (lowerN n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v))
            (relab n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) l))) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    let T := U ++ 1 :: W
    let c : List ℕ × List ℕ := ([], (R ++ [l]) ++ [n - 1])
    ((shuffles W U.reverse).map fun σ =>
      (E n (s0 G q Q n) l (col c (1 :: σ)) -
        E (lowerN n T) (sLow G q Q n T) (relab n T l) (low n T c)) *
        CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum = 0 := by
  dsimp only
  have h0 := actual_GKK_first_moment_anchored G q Q huv heven h2 hsymm hKnull hhard hTcut
  dsimp only at h0
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun σ hσ => ?_)) h0
  rw [E_anchored_wrapping_on_cut G q Q hn hn4 huv heven hsymm hKnull hTcut hcons hR hσ hlow]

/-- One explicit internal scalar, formed from one fixed word function. There is
no contracted-class argument. Identification with physical `D_L` is open. -/
def gkkBbar (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (U W : List ℕ) (bf : List ℕ → K) : K :=
  (-1 : K) ^ U.length * ((shuffles W U.reverse).map fun σ =>
    bf (1 :: σ) - 3 * (BraidedPhaseDictionary111.exponent (s0 G q Q n) 1 σ.reverse U W) ^ 2 *
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: σ).map (k0 q Q n))).sum

/-- The common scalar in the proved cut row uses the actual GKK phase. -/
theorem wrapBbar_eq_gkkBbar (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n u v : ℕ} (huv : u + v + 4 ≤ n)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (bf : List ℕ → K) :
    wrapBbar G q Q n (List.range' (n - 1 - u) u) (List.range' 2 v) bf =
      gkkBbar G q Q n (List.range' (n - 1 - u) u) (List.range' 2 v) bf := by
  obtain ⟨-, -, hTb, -⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have hsA : DiskPeriodBG.sA (s0 G q Q n)
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) = 0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  unfold wrapBbar gkkBbar
  congr 1
  refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
  have hP : σ.reverse ∈ shuffles (List.range' (n - 1 - u) u) (List.range' 2 v).reverse := by
    apply (mem_shuffles_iff _ _ _).mpr
    have h := isListShuffle_symm (isListShuffle_reverse ((mem_shuffles_iff _ _ _).mp hσ))
    simpa only [List.reverse_reverse] using h
  have h := wrapPhase_rev G q Q huv hsymm hKnull hsA hP
  rw [List.reverse_reverse] at h
  rw [h, BraidedPhaseDictionary111.exponent_split]

/-- 243's existing anchored leading row for every contracted class, under the
same actual endpoint hypotheses used by the cut row. -/
theorem cyclicLeadingRows_anchored (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v),
      CyclicLeadingRow G q Q n (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v) c := by
  intro c hc
  obtain ⟨hne, hnd, hTb, h1T⟩ := anchored_block_facts (n := n) (u := u) (v := v) (by omega)
  have hlenT : (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).length = u + v + 1 := by
    simp only [List.length_append, List.length_cons, List.length_range']
    omega
  have hprim := endpoint_primitive G q Q n _ hnd hTb
    (by rw [hlenT]; obtain ⟨j, hj⟩ := heven; exact ⟨j, by omega⟩)
    (by rw [hlenT]; omega) hsymm hKnull hhard hTcut
  rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨h1, -⟩ | ⟨-, R, rfl, hR⟩
  · exact absurd h1T h1
  · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
    · exfalso
      have hl := (List.mem_permutations'.mp hR).length_eq
      rw [anchored_erase (n := n) (u := u) (v := v) (by omega), List.append_nil,
        List.length_append, List.length_range', List.length_range', hardLabels,
        List.length_range'] at hl
      omega
    · rw [List.concat_eq_append] at hR ⊢
      exact leadingRow_anchored G q Q hn4 (by omega) hprim hR

/-- For a single fixed diagonal function there is one explicit common scalar
outside `forall c`, and both literal leading and functional cut rows hold.
No first moment, row-contraction, or target-row premise is assumed. -/
theorem cyclicRowsFun_anchored_common (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0)
    (bf : List ℕ → K) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    let T := U ++ 1 :: W
    ∃ bbar : K, bbar = gkkBbar G q Q n U W bf ∧
      ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c ∧
        FunctionalRowDefs246.CyclicCutRowFun G q Q n T bf bbar c := by
  dsimp only
  refine ⟨gkkBbar G q Q n (List.range' (n - 1 - u) u) (List.range' 2 v) bf, rfl, ?_⟩
  intro c hc
  constructor
  · exact cyclicLeadingRows_anchored G q Q hn4 huv heven h2 hsymm hKnull hhard hTcut c hc
  · rw [← wrapBbar_eq_gkkBbar G q Q huv hsymm hKnull hTcut bf]
    exact cyclicCutRowFun_anchored G q Q hn hn4 huv heven h2 hsymm hKnull hhard hTcut hcons bf c hc

/-- Specialization to the actual frozen 246 block diagonal. The same `blockBf`
is bound outside all contracted classes; its upper period contraction is open. -/
theorem actual_cyclic_rows_anchored (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n u v : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (huv : u + v + 4 ≤ n)
    (heven : Even (u + v)) (h2 : 2 ≤ u + v)
    (hsymm : ∀ x y, Matrix.toBilin' G x y = Matrix.toBilin' G y x)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).toFinset)
    (hTcut : Matrix.toBilin' G
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum
      ((List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0) :
    let U := List.range' (n - 1 - u) u
    let W := List.range' 2 v
    let T := U ++ 1 :: W
    let bf := FunctionalRowDefs246.blockBf G q Q n T
    ∃ bbar : K, bbar = gkkBbar G q Q n U W bf ∧
      ∀ c ∈ cwords n T, CyclicLeadingRow G q Q n T c ∧
        FunctionalRowDefs246.CyclicCutRowFun G q Q n T bf bbar c := by
  dsimp only
  exact cyclicRowsFun_anchored_common G q Q hn hn4 huv heven h2 hsymm hKnull hhard hTcut hcons _

end

end YMEYM.CyclicAnchoredDefect
