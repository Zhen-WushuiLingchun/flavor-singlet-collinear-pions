import YMEYM.CyclicAnchoredDefect
import YMEYM.BlockMomentIdentities247
import YMEYM.RootFunctionalOrdinaryClosure
import YMEYM.ThreeLetterClosure245

/-!
# 260 — cyclic cut rows of the non-anchored (interior) cyclic blocks with the frozen `blockBf`

Task AY (243's open obligation O1). For an odd interior cyclic hard block `T₀ = [a, a + m)`
(`2 ≤ a`, `1 ∉ T₀`) on its cut, the 246 functional cyclic cut row
`CyclicCutRowFun G q Q n T₀ (blockBf G q Q n T₀) bbar c` holds on **every** contracted word `c`
with the single explicit scalar `bbar = blockBf G q Q n T₀ T₀` (the frozen diagonal at the block in its
standard increasing order), fixed before the quantifier over `c`.

* Words whose column continues after the block (243's off-last words): one supported filling
  (`T₀` or `T₀ʳ`); 243's constant row with `b = bbar` plus `blockBf T₀ T₀ʳ = blockBf T₀ T₀`.
* Block-last words `c = (1 :: L, [n − 1])`: grouped by the last letter `ℓ ∈ T₀`; per letter the
  three generalized-KK coefficients of the actual pair `(numer, blockBf)` (247 `actual_cayley_GKK_R3`,
  252 `hdict_interior`) close the class sum, and the two interval identities
  `Σ_ℓ q_ℓ Δ_ℓ = 0`, `Σ_ℓ q_ℓ (3 Δ_ℓ² + q_ℓ²) = (Σ_ℓ q_ℓ)³` assemble the lower row.

Combined with `CyclicAnchoredDefect.actual_cyclic_rows_anchored` this gives the cyclic-row conjuncts of
the 246 `hcyc` field at every cyclic channel (endpoint level and at a root of the 031 shift). What
remains of that field is 246 `RowContractionFun` with the same `blockBf` (open, owned elsewhere).

Exact numerics (AY0, leads only): with a random diagonal function no common scalar exists
(the second generalized-KK coefficient is genuinely needed). The identification of `bbar` with the
paper's lower source factor `D_L` is not claimed.

Theorem 1 of the paper remains OPEN. Author-side development, not accepted. No paper statement is
proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace YMEYM.InteriorCyclicRows260

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234 CyclicRowFactorisation243
open BraidedShuffleCoefficient102 (IsListShuffle internalPairs invertedCrossPairs)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

/-! ### A. Pure algebra: interval phases and the moment closure of one class -/

section

variable {K : Type*} [Field K]

/-- The interval phase `Δ_ℓ = Σ_{t ∈ (ℓ, a + m)} q_t − Σ_{t ∈ [a, ℓ)} q_t` (auxiliary function). -/
def deltaL (q : ℕ → K) (a m l : ℕ) : K :=
  ((List.range' (l + 1) (a + m - 1 - l)).map q).sum - ((List.range' a (l - a)).map q).sum

theorem deltaL_first (q : ℕ → K) (a m : ℕ) :
    deltaL q a (m + 1) a = ((List.range' (a + 1) m).map q).sum := by
  unfold deltaL
  rw [show a + (m + 1) - 1 - a = m by omega, Nat.sub_self, List.range'_zero]
  simp

theorem deltaL_succ (q : ℕ → K) {a m l : ℕ} (h1 : a + 1 ≤ l) :
    deltaL q a (m + 1) l = deltaL q (a + 1) m l - q a := by
  unfold deltaL
  rw [show a + (m + 1) - 1 - l = a + 1 + m - 1 - l by omega,
    show l - a = (l - (a + 1)) + 1 by omega, List.range'_succ]
  simp only [List.map_cons, List.sum_cons]
  ring

/-- **The two interval identities.** For every interval `[a, a + m)` and all values `q`:
`Σ_ℓ q_ℓ Δ_ℓ = 0` and `Σ_ℓ q_ℓ (3 Δ_ℓ² + q_ℓ²) = (Σ_ℓ q_ℓ)³`. -/
theorem interval_moments (q : ℕ → K) (m : ℕ) : ∀ a : ℕ,
    ((List.range' a m).map fun l => q l * deltaL q a m l).sum = 0 ∧
      ((List.range' a m).map fun l => q l * (3 * deltaL q a m l ^ 2 + q l ^ 2)).sum =
        ((List.range' a m).map q).sum ^ 3 := by
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    obtain ⟨h1, h3⟩ := ih (a + 1)
    have hc1 : ((List.range' (a + 1) m).map fun l => q l * deltaL q a (m + 1) l) =
        (List.range' (a + 1) m).map fun l => q l * deltaL q (a + 1) m l + (-(q a)) * q l := by
      refine List.map_congr_left fun l hl => ?_
      rw [List.mem_range'_1] at hl
      rw [deltaL_succ q (by omega)]
      ring
    have hc3 : ((List.range' (a + 1) m).map fun l =>
        q l * (3 * deltaL q a (m + 1) l ^ 2 + q l ^ 2)) =
        (List.range' (a + 1) m).map fun l =>
          (q l * (3 * deltaL q (a + 1) m l ^ 2 + q l ^ 2) +
            (-6 * q a) * (q l * deltaL q (a + 1) m l)) + (3 * q a ^ 2) * q l := by
      refine List.map_congr_left fun l hl => ?_
      rw [List.mem_range'_1] at hl
      rw [deltaL_succ q (by omega)]
      ring
    rw [List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    rw [hc1, hc3, deltaL_first, List.sum_map_add, List.sum_map_mul_left, h1, List.sum_map_add,
      List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, h1, h3]
    constructor <;> ring

variable [CharZero K]

/-- **Moment closure of one support class** (literal 029 `K₁/K₃` normalisation). If on the class
`S` the exponent is `E₀ + D₀ + d σ`, the zeroth moment is `ε F`, the first moment vanishes and the
corrected second moment of `g` is `ε G₀`, the class sum is `η ε q (−(E₀ + D₀)² F − q² F/3 + G₀/3)`. -/
theorem class_sum {α : Type*} (S : List α) (f g d : α → K) (et qq E0 D0 eps F G0 : K)
    (h0 : (S.map f).sum = eps * F) (h1 : (S.map fun σ => d σ * f σ).sum = 0)
    (h2 : (S.map fun σ => g σ - 3 * d σ ^ 2 * f σ).sum = eps * G0) :
    (S.map fun σ => 2 * (et * (-qq * (E0 + D0 + d σ) ^ 2 / 2 - qq ^ 3 / 6)) * f σ +
        g σ / 3 * (et * qq)).sum =
      et * eps * qq * (-(E0 + D0) ^ 2 * F - qq ^ 2 * F / 3 + G0 / 3) := by
  have hmap : (S.map fun σ => 2 * (et * (-qq * (E0 + D0 + d σ) ^ 2 / 2 - qq ^ 3 / 6)) * f σ +
      g σ / 3 * (et * qq)) = (S.map fun σ => (-(et * qq) * ((E0 + D0) ^ 2 + qq ^ 2 / 3)) * f σ +
        (-(2 * et * qq * (E0 + D0))) * (d σ * f σ) +
        (et * qq / 3) * (g σ - 3 * d σ ^ 2 * f σ)) :=
    List.map_congr_left fun σ _ => by ring
  rw [hmap, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left, h0, h1, h2]
  ring

end

/-! ### B. Inversion sums on the support of a block-last word -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- The inversion sum of a shuffle of an increasing low chain `A` and a decreasing high chain `V`
is the inversion sum of `V` plus the inverted cross pairs (247 `crossExp`). -/
theorem invSum_shuffle (s : ℕ → ℕ → K) : ∀ (σ A V : List ℕ), IsListShuffle A V σ →
    A.Pairwise (· < ·) → V.Pairwise (· > ·) → (∀ x ∈ A, ∀ y ∈ V, x < y) →
    invSum s σ = invSum s V + BlockMomentIdentities247.crossExp s A σ := by
  intro σ
  induction σ with
  | nil =>
    intro A V h _ _ _
    obtain ⟨rfl, rfl⟩ := BlockMomentIdentities247.isLS_nil_iff.mp h
    simp [invSum, BlockMomentIdentities247.crossExp, invertedCrossPairs]
  | cons x r ih =>
    intro A V h hA hV hAV
    rcases BlockMomentIdentities247.isLS_cons_iff.mp h with ⟨A', rfl, h'⟩ | ⟨V', rfl, h'⟩
    · rw [List.pairwise_cons] at hA
      have hr := BlockMomentIdentities247.perm_of_isLS h'
      have hxr : ∀ y ∈ r, x < y := by
        intro y hy
        rcases List.mem_append.mp (hr.subset hy) with hy' | hy'
        · exact hA.1 y hy'
        · exact hAV x List.mem_cons_self y hy'
      rw [invSum_cons, ih A' V h' hA.2 hV (fun x' hx' y hy => hAV x' (List.mem_cons_of_mem _ hx') y hy),
        BlockMomentIdentities247.crossExp_cons_mem s List.mem_cons_self,
        BlockMomentIdentities247.crossExp_congr s (A := x :: A') (A' := A') (v := r) (fun y hy => by
          have := hxr y hy
          constructor
          · intro h1
            rcases List.mem_cons.mp h1 with h2 | h2
            · omega
            · exact h2
          · exact List.mem_cons_of_mem _)]
      have h0 : (r.map fun y => if y < x then s y x else 0).sum = 0 :=
        List.sum_eq_zero fun z hz => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact ite_eq_right (show ¬ y < x by have := hxr y hy; omega)
      rw [h0, zero_add]
    · rw [List.pairwise_cons] at hV
      have hr := BlockMomentIdentities247.perm_of_isLS h'
      have hxA : ∀ y ∈ A, y < x := fun y hy => hAV y hy x List.mem_cons_self
      have hyr : ∀ y ∈ r, y < x := by
        intro y hy
        rcases List.mem_append.mp (hr.subset hy) with hy' | hy'
        · exact hxA y hy'
        · exact hV.1 y hy'
      have hxnA : x ∉ A := fun h => by have := hxA x h; omega
      have hV'A : ∀ y ∈ V', y ∉ A := fun y hy hyA => by
        have := hAV y hyA y (List.mem_cons_of_mem _ hy); omega
      rw [invSum_cons, ih A V' h' hA hV.2 (fun x' hx' y hy => hAV x' hx' y (List.mem_cons_of_mem _ hy)),
        invSum_cons, BlockMomentIdentities247.crossExp_cons_not_mem s hxnA hr hV'A]
      have e1 : (r.map fun y => if y < x then s y x else 0).sum =
          (A.map fun y => s y x).sum + (V'.map fun y => s y x).sum := by
        rw [List.map_congr_left fun y hy => ite_eq_left (hyr y hy), (hr.map _).sum_eq,
          List.map_append, List.sum_append]
      have e2 : (V'.map fun y => if y < x then s y x else 0).sum = (V'.map fun y => s y x).sum :=
        congrArg List.sum (List.map_congr_left fun y hy => ite_eq_left (hV.1 y hy))
      have e3 : (A.map fun u => DiskPeriodBG.sp s x u).sum = (A.map fun y => s y x).sum :=
        congrArg List.sum (List.map_congr_left fun y hy => by
          unfold DiskPeriodBG.sp
          rw [ite_eq_right (by have := hxA y hy; omega)])
      rw [e1, e2, e3]
      ring

/-- The inversion sum of a decreasing word `Cʳ` (`C` increasing) is the sum over the internal pairs
of `C`. -/
theorem invSum_reverse_increasing (s : ℕ → ℕ → K) : ∀ C : List ℕ, C.Pairwise (· < ·) →
    invSum s C.reverse = ((internalPairs C).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  intro C
  induction C with
  | nil => intro _; simp [invSum, internalPairs]
  | cons c C ih =>
    intro hC
    rw [List.pairwise_cons] at hC
    rw [List.reverse_cons, invSum_append, ih hC.2, internalPairs, List.map_append, List.sum_append,
      CyclicAnchoredDefect.map_pair_sum]
    have h1 : invSum s [c] = 0 := by simp [invSum]
    have h2 : crossInv s C.reverse [c] = (C.map fun y => DiskPeriodBG.sp s c y).sum := by
      unfold crossInv
      rw [List.map_reverse, List.sum_reverse]
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      have := hC.1 y hy
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold DiskPeriodBG.sp
      rw [ite_eq_left this, ite_eq_left (by omega)]
    rw [h1, h2]
    ring

/-- **The phase on the support of a block-last word.** For `σ ∈ Sh(A, Cʳ)` with `A < ℓ < C` both
increasing, `invSum(σ ℓ) = Σ_{x ∈ C} sp s ℓ x + inversionExponent s σ A C` (the 122/247 phase). -/
theorem invSum_last (s : ℕ → ℕ → K) {A C σ : List ℕ} {l : ℕ}
    (hσ : σ ∈ shuffles A C.reverse) (hA : A.Pairwise (· < ·)) (hC : C.Pairwise (· < ·))
    (hAl : ∀ x ∈ A, x < l) (hlC : ∀ y ∈ C, l < y) :
    invSum s (σ ++ [l]) = (C.map (DiskPeriodBG.sp s l)).sum +
      BraidedPhaseDictionary111.inversionExponent s σ A C := by
  have hLS := BlockMomentIdentities247.mem_sh_iff.mp hσ
  have hp := BlockMomentIdentities247.perm_of_isLS hLS
  have hCr : C.reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact hC
  have hsh := invSum_shuffle s σ A C.reverse hLS hA hCr (fun x hx y hy => by
    have := hAl x hx
    have := hlC y (List.mem_reverse.mp hy)
    omega)
  rw [invSum_append, hsh, invSum_reverse_increasing s C hC]
  have h1 : invSum s [l] = 0 := by simp [invSum]
  have h2 : crossInv s σ [l] = (C.map (DiskPeriodBG.sp s l)).sum := by
    unfold crossInv
    rw [(hp.map _).sum_eq, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    have hA0 : (A.map fun x => ([l].map fun y => if y < x then s y x else 0).sum).sum = 0 :=
      List.sum_eq_zero fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have := hAl x hx
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact ite_eq_right (by omega)
    rw [hA0, zero_add]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have := hlC y hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold DiskPeriodBG.sp
    rw [ite_eq_left this, ite_eq_left (by omega)]
  rw [h1, h2]
  unfold BraidedPhaseDictionary111.inversionExponent BlockMomentIdentities247.crossExp
  ring

end

/-! ### C. The three generalized-KK moments of the actual pair `(numer, blockBf)` at a last letter -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem interval_chain_facts {a m l : ℕ} (hl : l ∈ List.range' a m) :
    (List.range' a (l - a)).Pairwise (· < ·) ∧
      (List.range' (l + 1) (a + m - 1 - l)).Pairwise (· < ·) ∧
      (∀ x ∈ List.range' a (l - a), x < l) ∧
      (∀ y ∈ List.range' (l + 1) (a + m - 1 - l), l < y) := by
  rw [List.mem_range'_1] at hl
  refine ⟨List.pairwise_lt_range', List.pairwise_lt_range', fun x hx => ?_, fun y hy => ?_⟩
  · rw [List.mem_range'_1] at hx
    omega
  · rw [List.mem_range'_1] at hy
    omega

/-- Every support filling `σ ++ [ℓ]` (`σ ∈ Sh([a, ℓ), (ℓ, a + m)ʳ)`) is an ordering of the block. -/
theorem perm_of_mem_last {a m l : ℕ} (hl : l ∈ List.range' a m) {σ : List ℕ}
    (hσ : σ ∈ shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse) :
    (σ ++ [l]).Perm (List.range' a m) := by
  have hl' := List.mem_range'_1.mp hl
  have h1 := perm_of_mem_shuffles _ _ _ hσ
  rw [← interval_split hl'.1 hl'.2]
  refine (h1.append_right [l]).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm.trans ((List.reverse_perm _).append_left [l]))

open Classical in
/-- **The three actual moments at a last letter `ℓ` of an interior block** (on the cut, under the
raw endpoint genericity `HardGenericExcept`). With `A = [a, ℓ)`, `C = (ℓ, a + m)`,
`S = Sh(A, Cʳ)` and the phase `invSum s₀ (σ ++ [ℓ])`:
`Σ_S numer(σℓ) = (−1)^|C| numer(T)`, `Σ_S invSum · numer(σℓ) = 0`,
`Σ_S (blockBf(σℓ) − 3 invSum² numer(σℓ)) = (−1)^|C| blockBf(T)`.
From 247 `actual_cayley_GKK_R3` (coefficients `z⁰` of 247, `z¹` of 246, `z²` of 122), 126's filtered
permutations, the phase identity `invSum_last` and 252 `hdict_interior`; the two auxiliary BG anchors
`a, a + 1` are chosen internally. -/
theorem interior_last_moments (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1) (hmodd : Odd m)
    (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0)
    {l : ℕ} (hl : l ∈ List.range' a m) :
    ((shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
        CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))).sum =
      (-1 : K) ^ (a + m - 1 - l) *
        CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) ∧
    ((shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
        invSum (s0 G q Q n) (σ ++ [l]) *
          CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))).sum = 0 ∧
    ((shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
        FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) -
          3 * invSum (s0 G q Q n) (σ ++ [l]) ^ 2 *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))).sum =
      (-1 : K) ^ (a + m - 1 - l) *
        FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨-, hnd, hTb⟩ := interior_block_facts ha ham hm
  have hl' := List.mem_range'_1.mp hl
  obtain ⟨hAinc, hCinc, hAl, hlC⟩ := interval_chain_facts hl
  have hsplit := interval_split hl'.1 hl'.2
  have hword : (List.range' a (l - a) ++ [l] ++ List.range' (l + 1) (a + m - 1 - l)).Perm
      (List.range' a m) := by rw [hsplit]
  have hlen : (List.range' a m).length = m := List.length_range'
  have hb0 : a ∈ List.range' a m := List.mem_range'_1.mpr ⟨le_refl a, by omega⟩
  have ha0 : a + 1 ∈ List.range' a m := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hab : a + 1 ≠ a := by omega
  have hsA : DiskPeriodBG.sA (s0 G q Q n) (List.range' a m) = 0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  have hR3 := BlockMomentIdentities247.actual_cayley_GKK_R3 (Matrix.toBilin' G) (k0 q Q n)
    (atZero Q) n (List.range' a m) a (a + 1) hsymm hnd (by omega)
    (by rw [hlen]; exact Nat.odd_iff.mp hmodd) hb0 ha0 hab hTb
    (fun i hi => by
      rw [HardRowIdentities232.k0_hard q Q (hTb i hi).1 (hTb i hi).2]
      exact hKnull i (hTb i hi).1 (hTb i hi).2)
    (by rw [prop_map_k0]; exact hTcut)
    (fun T' hT' h3 hlt ho => by
      rw [KLTCutAnnihilation233.map_k0_eq q Q n hTb] at hT'
      exact KLTCutAnnihilation233.proper_odd_regular_of_hardExcept (Matrix.toBilin' G)
        (fun i => atZero (q i)) n _ hnd hTb hhard T' hT' h3 hlt ho)
    (by
      rw [CyclicAnchoredDefect.mandelstam_k0]
      exact CyclicAnchoredDefect.properRegular_of_hard G q Q hsymm hKnull hnd hTb hhard)
    (by rw [CyclicAnchoredDefect.mandelstam_k0]; exact hsA)
    l hl (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)) hword
  rw [CyclicAnchoredDefect.mandelstam_k0] at hR3
  have h0 := BlockMomentIdentities247.finite_gkk_zeroth_coefficient _ _ _ _ _ _ _ hR3
  have h1 := ActualGKKFirstMoment246.finite_gkk_first_coefficient _ _ _ _ _ _ _ hR3
  have h2 := ActualBGGKK122.finite_gkk_second_coefficient _ _ _ _ _ _ _ hR3
  beta_reduce at h0 h1 h2
  simp only [List.length_range'] at h0 h2
  rw [hsplit] at h0 h2
  have hperm := ActualBGFolded126.filtered_permutations_perm_shuffles
    ((List.range' a m).erase l) (List.range' a (l - a))
    (List.range' (l + 1) (a + m - 1 - l)).reverse (hnd.erase l)
    (by rw [interval_erase hl'.1 hl'.2]; exact (List.reverse_perm _).append_left _)
  have hS : ∀ F : List ℕ → K,
      ((((List.range' a m).erase l).permutations'.filter fun R =>
          IsListShuffle (List.range' a (l - a))
            (List.range' (l + 1) (a + m - 1 - l)).reverse R).map F).sum =
        ((shuffles (List.range' a (l - a))
          (List.range' (l + 1) (a + m - 1 - l)).reverse).map F).sum :=
    fun F => (hperm.map F).sum_eq
  have hphase : ∀ σ ∈ shuffles (List.range' a (l - a))
      (List.range' (l + 1) (a + m - 1 - l)).reverse,
      invSum (s0 G q Q n) (σ ++ [l]) =
        ((List.range' (l + 1) (a + m - 1 - l)).map (DiskPeriodBG.sp (s0 G q Q n) l)).sum +
          BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) σ (List.range' a (l - a))
            (List.range' (l + 1) (a + m - 1 - l)) :=
    fun σ hσ => invSum_last (s0 G q Q n) hσ hAinc hCinc hAl hlC
  have hdict := BlockDiagonalDictionary252.hdict_interior G q Q n (List.range' a m) a (a + 1) hnd
    hTb (by rw [hlen]; exact Nat.odd_iff.mp hmodd) (by omega) hsymm hKnull hhard hTcut hb0 ha0
    hab (by rw [List.mem_range'_1]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS, h0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · have e : ((shuffles (List.range' a (l - a))
        (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
          invSum (s0 G q Q n) (σ ++ [l]) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) =
        ((shuffles (List.range' a (l - a))
          (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
          (((List.range' (l + 1) (a + m - 1 - l)).map (DiskPeriodBG.sp (s0 G q Q n) l)).sum +
            BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) σ (List.range' a (l - a))
              (List.range' (l + 1) (a + m - 1 - l))) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) :=
      List.map_congr_left fun σ hσ => by rw [hphase σ hσ]
    rw [e, ← hS]
    exact h1
  · have e : ((shuffles (List.range' a (l - a))
        (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
          FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) -
            3 * invSum (s0 G q Q n) (σ ++ [l]) ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) =
        ((shuffles (List.range' a (l - a))
          (List.range' (l + 1) (a + m - 1 - l)).reverse).map fun σ =>
          FunctionalRowDefs246.cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n)
              (List.range' a m) a (a + 1) (σ ++ [l]) -
            3 * (((List.range' (l + 1) (a + m - 1 - l)).map
                (DiskPeriodBG.sp (s0 G q Q n) l)).sum +
              BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) σ (List.range' a (l - a))
                (List.range' (l + 1) (a + m - 1 - l))) ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) :=
      List.map_congr_left fun σ hσ => by
        rw [hphase σ hσ, hdict _ (perm_of_mem_last hl hσ)]
    rw [e, ← hS, hdict _ (List.Perm.refl _), h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-- **The reversed block has the same diagonal value** on the cut: `blockBf T (Tʳ) = blockBf T T`
(the `z²` moment at the first letter `ℓ = a`, where the phase is `invSum(Tʳ) = K_T² = 0`). -/
theorem blockBf_reverse_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (ha : 2 ≤ a) (ham : a + m ≤ n - 1) (hmodd : Odd m)
    (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0) :
    FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m).reverse =
      FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨-, -, hTb⟩ := interior_block_facts ha ham hm
  have hl : a ∈ List.range' a m := List.mem_range'_1.mpr ⟨le_refl a, by omega⟩
  have h := (interior_last_moments G q Q ha ham hmodd hm3 hsymm hKnull hhard hTcut hl).2.2
  have hrev : (List.range' (a + 1) (a + m - 1 - a)).reverse ++ [a] = (List.range' a m).reverse := by
    rw [show a + m - 1 - a = m - 1 by omega, ← List.reverse_cons, ← List.range'_succ,
      show m - 1 + 1 = m by omega]
  have hdec : (List.range' a m).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range'
  have hinv : invSum (s0 G q Q n) (List.range' a m).reverse = 0 := by
    rw [invSum_of_decreasing (Matrix.toBilin' G) hsymm (k0 q Q n) (s0 G q Q n) hdec
      (fun x _ y _ => HardRowIdentities232.s0_eq G q Q n y x)
      (fun x hx => by
        have hx' := hTb x (List.mem_reverse.mp hx)
        rw [HardRowIdentities232.k0_hard q Q hx'.1 hx'.2]
        exact hKnull x hx'.1 hx'.2),
      List.map_reverse, List.sum_reverse, hTcut]
  rw [Nat.sub_self, List.range'_zero, shuffles_nil_left, List.map_singleton,
    List.sum_singleton] at h
  rw [hrev, hinv, show a + m - 1 - a = 2 * ((m - 1) / 2) by
      obtain ⟨k, hk⟩ := hmodd
      omega, pow_mul] at h
  norm_num at h
  exact h

end

/-! ### D. The functional cyclic cut row on the contracted words of an interior block -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 234's constant cyclic cut row with the constant `b`, plus a vanishing defect
`Σ_σ K₁(col c σ) (bf σ − b) = 0`, give 246's functional row with the upper function `bf` and the
lower scalar `b` (pure algebra). -/
theorem cutRowFun_of_cutRow (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (bf : List ℕ → K) (b : K)
    (c : List ℕ × List ℕ) (hrow : CyclicCutRow G q Q n T b c)
    (hdef : ∑ σ ∈ blockPerms n T c, K1row n (s0 G q Q n) (col c σ) * (bf σ - b) = 0) :
    FunctionalRowDefs246.CyclicCutRowFun G q Q n T bf b c := by
  unfold CyclicCutRow at hrow
  unfold FunctionalRowDefs246.CyclicCutRowFun
  rw [← hrow]
  have hpt : ∀ σ ∈ blockPerms n T c,
      2 * K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        bf σ / 3 * K1row n (s0 G q Q n) (col c σ) =
      (2 * K3row n (s0 G q Q n) (col c σ) *
          CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) +
        b / 3 * K1row n (s0 G q Q n) (col c σ)) +
      K1row n (s0 G q Q n) (col c σ) * (bf σ - b) / 3 := fun σ _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div, hdef]
  ring

/-- **AY1 (functional off-last word).** At an interior contracted word whose column continues after
the block (`c = (1 :: L, R ++ [ℓ] ++ [n − 1])`, `ℓ ∉ T`), the functional cyclic cut row holds for every
function `bf` and scalar `bbar` with `bf T = bbar` and `bf Tʳ = bbar`: the only supported filling is
the chain order `T` (block below `ℓ`) or `Tʳ` (block above `ℓ`). These two conditions are what the
row reads; for an arbitrary `bf` the statement fails (AY0). -/
theorem cutRowFun_interior_notlast (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0)
    (bf : List ℕ → K) (bbar : K) (hbT : bf (List.range' a m) = bbar)
    (hbR : bf (List.range' a m).reverse = bbar)
    {L R : List ℕ} {l : ℕ} (hL : L ++ List.range' a m ++ (R ++ [l]) ∈ columns n) :
    FunctionalRowDefs246.CyclicCutRowFun G q Q n (List.range' a m) bf bbar
      (1 :: L, (R ++ [l]) ++ [n - 1]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨-, hnd, -⟩ := interior_block_facts ha ham hm
  refine cutRowFun_of_cutRow G q Q n _ bf bbar _
    (cutRow_interior_notlast G q Q hn hn4 ha ham hmodd hsymm hKnull hTcut bbar hL) ?_
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := R ++ [l]) hnd hL
    (fun t τ => K1row n (s0 G q Q n) t * (bf τ - bbar))
  beta_reduce at hsum
  rw [hsum]
  have e1 : ((List.range' a m).permutations'.map fun τ =>
      K1row n (s0 G q Q n) (L ++ τ ++ (R ++ [l])) * (bf τ - bbar)) =
      ((List.range' a m).permutations'.map fun τ =>
        K1row n (s0 G q Q n) (L ++ τ ++ R ++ [l]) * (fun σ => bf σ - bbar) τ) :=
    List.map_congr_left fun τ _ => by simp
  rw [e1, leadingBlockSumF_eq n (s0 G q Q n) (fun σ => bf σ - bbar) (List.range' a m) hnd L R l]
  obtain ⟨-, hparts⟩ := interior_notlast_parts ha ham hL
  rcases hparts with ⟨-, hlp, hupp⟩ | ⟨-, hlp, hupp⟩
  · rw [hlp, hupp, shuffles_nil_left]
    simp [hbR]
  · rw [hlp, hupp, shuffles_nil_right]
    simp [hbT]

/-- **AY2 at one block-last word.** For an odd interior block `T = [a, a + m)` on its cut and a
contracted word `c = (1 :: L, [n − 1])` (the block ends the column), the functional cyclic cut row
holds with the frozen diagonal `bf = blockBf G q Q n T` and the scalar `bbar = blockBf G q Q n T T`.
Per last letter `ℓ` the class sum closes by the three actual moments (`interior_last_moments`) to
`η' q_ℓ (−(E₀ + Δ_ℓ)² numer(T) − q_ℓ² numer(T)/3 + bbar/3)`; the interval identities assemble the
lower row (`Σ q_ℓ = Q`, the lower frequency of `K_T`). -/
theorem cutRowFun_interior_last (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m) (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0)
    {L : List ℕ} (hL : L ++ List.range' a m ++ [] ∈ columns n) :
    FunctionalRowDefs246.CyclicCutRowFun G q Q n (List.range' a m)
      (FunctionalRowDefs246.blockBf G q Q n (List.range' a m))
      (FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m))
      (1 :: L, [] ++ [n - 1]) := by
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  obtain ⟨-, hr0, -⟩ := relab_interior hn4 ha ham hm
  have hN := lowerN_rangeFrom n a m
  have hcL := interior_last_condL hn4 ha ham hm hL
  have key : ∀ l ∈ List.range' a m,
      (((List.range' a m).erase l).permutations'.map fun σ =>
        2 * K3row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)) +
          FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) / 3 *
            K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ [])).sum =
      if L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse then
        (eta (lowerN n (List.range' a m)) a : K) * DiskKernelRows.q n (s0 G q Q n) l *
          (-(E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
                (L.map (relab n (List.range' a m)) ++ [a]) +
              deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l) ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) -
            DiskKernelRows.q n (s0 G q Q n) l ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) / 3 +
            FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) / 3)
      else 0 := by
    intro l hl
    obtain ⟨hlp, hupp, hcond⟩ := interior_last_data ha ham hL hl
    obtain ⟨h0, h1, h2⟩ :=
      interior_last_moments G q Q ha ham hmodd hm3 hsymm hKnull hhard hTcut hl
    have e1 : (((List.range' a m).erase l).permutations'.map fun σ =>
        2 * K3row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ []) *
            CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)) +
          FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) / 3 *
            K1row n (s0 G q Q n) (L ++ (σ ++ [l]) ++ [])) =
        (((List.range' a m).erase l).permutations'.map fun σ =>
          2 * K3row n (s0 G q Q n) (L ++ σ ++ [] ++ [l]) *
              (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n))) σ +
            (fun σ => FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) / 3) σ *
              K1row n (s0 G q Q n) (L ++ σ ++ [] ++ [l])) :=
      List.map_congr_left fun σ _ => by simp
    rw [e1, CyclicAnchoredDefect.cutBlockSumF_eq n (s0 G q Q n)
      (fun σ => CayleyTrees.numer (Matrix.toBilin' G) ((σ ++ [l]).map (k0 q Q n)))
      (fun σ => FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (σ ++ [l]) / 3)
      _ (hnd.erase l) L [] l]
    by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse
    · rw [ite_eq_left hC, ite_eq_left (hcond.mpr hC), hlp, hupp]
      have hE : ∀ σ ∈ shuffles (List.range' a (l - a)) (List.range' (l + 1) (a + m - 1 - l)).reverse,
          E n (s0 G q Q n) l (L ++ σ ++ [] ++ [l]) =
            E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
                (L.map (relab n (List.range' a m)) ++ [a]) +
              deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l + invSum (s0 G q Q n) (σ ++ [l]) := by
        intro σ hσ
        rw [E_interior_last_of_mem G q Q hn hn4 ha ham hmodd hL hC hl hσ]
        unfold deltaL
        ring
      have hs := eta_mul_sign (K := K) (n := n) (l := l) (j := a + m - 1 - l)
        (n' := lowerN n (List.range' a m)) (l' := a) (by
          rw [hN]
          obtain ⟨k, hk⟩ := hmodd
          have := List.mem_range'_1.mp hl
          omega)
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun σ hσ => ?_))
        ((class_sum _ _ _ _ (eta n l : K) (DiskKernelRows.q n (s0 G q Q n) l)
          (E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
            (L.map (relab n (List.range' a m)) ++ [a]))
          (deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l) _ _ _ h0 h1 h2).trans ?_)
      · rw [hE σ hσ]
      · rw [← hs]
    · rw [ite_eq_right hC, ite_eq_right (mt hcond.mp hC)]
  unfold FunctionalRowDefs246.CyclicCutRowFun
  have hsum := KLTRowDictionary241.sum_blockPerms_interior (n := n) (R := []) hnd hL
    (fun t τ => 2 * K3row n (s0 G q Q n) t *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
      FunctionalRowDefs246.blockBf G q Q n (List.range' a m) τ / 3 * K1row n (s0 G q Q n) t)
  beta_reduce at hsum
  rw [hsum, sum_perms_last _ hnd hne, List.map_congr_left key, low_interior, List.map_append,
    List.map_cons, List.map_nil, hr0, HardRowIdentities232.K3row_snoc,
    HardRowIdentities232.K1row_snoc]
  have hq := q_low_zero G q Q hn4 hne hnd hTb
  rw [hr0] at hq
  rw [hq]
  obtain ⟨hmom1, hmom3⟩ := interval_moments (DiskKernelRows.q n (s0 G q Q n)) m a
  by_cases hC : L ∈ shuffles (List.range' 2 (a - 2)) (List.range' (a + m) (n - 1 - a - m)).reverse
  · rw [ite_eq_left (hcL.mpr hC), ite_eq_left (hcL.mpr hC)]
    simp only [hC, ↓reduceIte]
    have hmap : ((List.range' a m).map fun l =>
        (eta (lowerN n (List.range' a m)) a : K) * DiskKernelRows.q n (s0 G q Q n) l *
          (-(E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
                (L.map (relab n (List.range' a m)) ++ [a]) +
              deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l) ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) -
            DiskKernelRows.q n (s0 G q Q n) l ^ 2 *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) / 3 +
            FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) / 3)) =
        (List.range' a m).map fun l =>
          ((eta (lowerN n (List.range' a m)) a : K) *
              (-(CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n))) *
                E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
                  (L.map (relab n (List.range' a m)) ++ [a]) ^ 2 +
                FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) / 3)) *
              DiskKernelRows.q n (s0 G q Q n) l +
            (-(2 * (eta (lowerN n (List.range' a m)) a : K) *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) *
              E (lowerN n (List.range' a m)) (sLow G q Q n (List.range' a m)) a
                (L.map (relab n (List.range' a m)) ++ [a]))) *
              (DiskKernelRows.q n (s0 G q Q n) l *
                deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l) +
            (-((eta (lowerN n (List.range' a m)) a : K) *
              CayleyTrees.numer (Matrix.toBilin' G) ((List.range' a m).map (k0 q Q n)) / 3)) *
              (DiskKernelRows.q n (s0 G q Q n) l *
                (3 * deltaL (DiskKernelRows.q n (s0 G q Q n)) a m l ^ 2 +
                  DiskKernelRows.q n (s0 G q Q n) l ^ 2)) :=
      List.map_congr_left fun l _ => by ring
    rw [hmap, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.sum_map_mul_left, hmom1, hmom3]
    ring
  · rw [ite_eq_right (mt hcL.mp hC), ite_eq_right (mt hcL.mp hC)]
    simp only [hC, ↓reduceIte, mul_zero, add_zero]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
      rfl

/-- **AY2 (headline, interior blocks).** For every odd interior hard block `T = [a, a + m)`
(`2 ≤ a`, `a + m ≤ n − 1`, `m ≥ 3`) on its cut, under the raw endpoint hypotheses, the 246
functional cyclic cut row holds on **every** contracted word with the frozen diagonal
`blockBf G q Q n T` and the single explicit scalar `blockBf G q Q n T T` (fixed before `∀ c`). No
conservation hypothesis is needed for interior blocks. -/
theorem interior_cyclic_cutRowFun (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m) (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n (List.range' a m),
      FunctionalRowDefs246.CyclicCutRowFun G q Q n (List.range' a m)
        (FunctionalRowDefs246.blockBf G q Q n (List.range' a m))
        (FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m)) c := by
  intro c hc
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, -, hTb⟩ := interior_block_facts ha ham hm
  rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, -⟩
  · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
    · exact cutRowFun_interior_last G q Q hn hn4 ha ham hmodd hm3 hsymm hKnull hhard hTcut hL
    · rw [List.concat_eq_append] at hL ⊢
      exact cutRowFun_interior_notlast G q Q hn hn4 ha ham hmodd hsymm hKnull hTcut _ _ rfl
        (blockBf_reverse_interior G q Q ha ham hmodd hm3 hsymm hKnull hhard hTcut) hL
  · rw [List.mem_range'_1] at h1
    omega

end


/-! ### E. Leading and functional cut rows of every cyclic channel (AY3) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 243's leading rows of an interior block from its endpoint primitive (the interior branch of 243
`cyclicLeadingRow_of_cut`, stated for `T = [a, a + m)` directly). -/
theorem interior_leadingRows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m) (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n (List.range' a m), CyclicLeadingRow G q Q n (List.range' a m) c := by
  intro c hc
  have hm : 1 ≤ m := hmodd.pos
  obtain ⟨hne, hnd, hTb⟩ := interior_block_facts ha ham hm
  have hprim := endpoint_primitive G q Q n (List.range' a m) hnd hTb
    (by rw [List.length_range']; exact hmodd) (by rw [List.length_range']; exact hm3)
    hsymm hKnull hhard hTcut
  rcases KLTRowDictionary241.cwords_cases hn4 hne hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, -⟩
  · rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
    · exact leadingRow_interior_last G q Q hn4 ha ham hmodd hprim hL
    · rw [List.concat_eq_append] at hL ⊢
      exact leadingRow_interior_notlast G q Q hn4 ha ham hmodd hL
  · rw [List.mem_range'_1] at h1
    omega

/-- **AY2 with the leading rows (interior blocks).** One explicit scalar
`bbar = blockBf G q Q n T T`, fixed before the quantifier over contracted words; on every
contracted word 234's leading row and 246's functional cut row with the frozen diagonal
`blockBf G q Q n T`. -/
theorem interior_cyclic_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a m : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha : 2 ≤ a)
    (ham : a + m ≤ n - 1) (hmodd : Odd m) (hm3 : 3 ≤ m)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (List.range' a m).toFinset)
    (hTcut : Matrix.toBilin' G ((List.range' a m).map (k0 q Q n)).sum
      ((List.range' a m).map (k0 q Q n)).sum = 0) :
    ∃ bbar : K,
      bbar = FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m) ∧
        ∀ c ∈ cwords n (List.range' a m),
          CyclicLeadingRow G q Q n (List.range' a m) c ∧
            FunctionalRowDefs246.CyclicCutRowFun G q Q n (List.range' a m)
              (FunctionalRowDefs246.blockBf G q Q n (List.range' a m)) bbar c :=
  ⟨FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m), rfl, fun c hc =>
    ⟨interior_leadingRows G q Q hn4 ha ham hmodd hm3 hsymm hKnull hhard hTcut c hc,
      interior_cyclic_cutRowFun G q Q hn hn4 ha ham hmodd hm3 hsymm hKnull hhard hTcut c hc⟩⟩

/-- **AY3 (endpoint level, every cyclic channel).** For every cyclic block
`T₀ = cseg (stdWord n) c₀` of odd length `≥ 3` on its cut, one scalar `bbar` chosen before the
quantifier over contracted words gives 234's leading row and 246's functional cut row with the frozen
diagonal `blockBf G q Q n T₀` on every contracted word. The scalar is explicit: `blockBf T₀ T₀` for an
interior block (`interior_cyclic_rows`), the anchored `gkkBbar` for a block containing the anchor
(`CyclicAnchoredDefect.actual_cyclic_rows_anchored`). Conservation `hcons` (literal form of
`CyclicAnchoredDefect`) is used on the anchored branch only. -/
theorem cyclic_rows_all (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (c₀ : ℕ × ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hTodd : Odd (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hT3 : 3 ≤ (SourceDenominator.cseg (DiskSource.stdWord n) c₀).length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n
      (SourceDenominator.cseg (DiskSource.stdWord n) c₀).toFinset)
    (hTcut : Matrix.toBilin' G
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum
      ((SourceDenominator.cseg (DiskSource.stdWord n) c₀).map (k0 q Q n)).sum = 0)
    (hcons : atZero Q + ((DiskSource.stdWord n).map (k0 q Q n)).sum = 0) :
    ∃ bbar : K,
      ((∃ a m : ℕ, SourceDenominator.cseg (DiskSource.stdWord n) c₀ = List.range' a m ∧
          bbar = FunctionalRowDefs246.blockBf G q Q n (List.range' a m) (List.range' a m)) ∨
        (∃ u v : ℕ, SourceDenominator.cseg (DiskSource.stdWord n) c₀ =
            List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v ∧
          bbar = CyclicAnchoredDefect.gkkBbar G q Q n (List.range' (n - 1 - u) u)
            (List.range' 2 v)
            (FunctionalRowDefs246.blockBf G q Q n
              (List.range' (n - 1 - u) u ++ 1 :: List.range' 2 v)))) ∧
      ∀ c ∈ cwords n (SourceDenominator.cseg (DiskSource.stdWord n) c₀),
        CyclicLeadingRow G q Q n (SourceDenominator.cseg (DiskSource.stdWord n) c₀) c ∧
          FunctionalRowDefs246.CyclicCutRowFun G q Q n
            (SourceDenominator.cseg (DiskSource.stdWord n) c₀)
            (FunctionalRowDefs246.blockBf G q Q n
              (SourceDenominator.cseg (DiskSource.stdWord n) c₀)) bbar c := by
  rcases cseg_shape c₀ hn hn4 hTodd with ⟨a, m, ha, ham, hT⟩ | ⟨u, v, huv, hT⟩
  · rw [hT] at hTodd hT3 hhard hTcut ⊢
    rw [List.length_range'] at hTodd hT3
    obtain ⟨bbar, hb, hrows⟩ :=
      interior_cyclic_rows G q Q hn hn4 ha ham hTodd hT3 hsymm hKnull hhard hTcut
    exact ⟨bbar, Or.inl ⟨a, m, rfl, hb⟩, hrows⟩
  · rw [hT] at hTodd hT3 hhard hTcut ⊢
    simp only [List.length_append, List.length_cons, List.length_range'] at hTodd hT3
    have heven : Even (u + v) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hTodd
      omega
    obtain ⟨bbar, hb, hrows⟩ := CyclicAnchoredDefect.actual_cyclic_rows_anchored G q Q hn hn4
      huv heven (by omega) hsymm hKnull hhard hTcut hcons
    exact ⟨bbar, Or.inr ⟨u, v, rfl, hb⟩, hrows⟩

end

section

open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Endpoint conservation of the 031 shift in the literal `CyclicAnchoredDefect` form (228
`shift_hConserve`, 229 `map_k0_hard`, 234 `stdWord_eq_cons`). -/
theorem hcons_at_shift {N : ℕ} (hN : 1 ≤ N) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0) (b : K) :
    atZero (SourceShiftSoft.shiftSeries p a b none) +
      ((DiskSource.stdWord (N + 2)).map
        (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2))).sum = 0 := by
  have h := ShiftRootRegularity228.shift_hConserve p a hshift b
  have hb' : ∀ i ∈ DiskSource.stdWord (N + 2), 1 ≤ i ∧ i ≤ N + 2 - 2 := fun i hi => by
    have := ShiftRootClassification230.mem_stdWord.mp hi
    omega
  rw [HardCutResidueFormula229.map_k0_hard _ _ (N + 2) hb',
    HardCutRowReduction234.stdWord_eq_cons (n := N + 2) (by omega), add_comm]
  exact h

/-- **AY3 at a root of the shift.** The cyclic-row conjuncts of 246 `RowInputsFun.hcyc` /
`RootFunctionalOrdinaryClosure.RowInputsFunOrd.hcyc`, in their literal shape with `bf` fixed to the
frozen `blockBf`, at every physical channel root `b ∈ s.chan` of a 031 witness and every on-shell
cyclic channel `q ∈ civs N`: 234's `CyclicLeadingRow` and 246's `CyclicCutRowFun` with one scalar
`bbar` fixed before `∀ c`. Hypotheses: `4 ≤ N`, `Even N`, symmetric `G`, null momenta, and the node-I
fields `Dp`, `hDp`, `hD0`, `hsep` (exactly as 250 `lowerOrdinaryZero_at_root`). The conjunct
`RowContractionFun … (blockBf …) c` of `hcyc` is not proved here (open). -/
theorem cyclic_rows_at_root (G : Matrix ι ι K) {N : ℕ} (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (Dp : K[X])
    (hDp : algebraMap K[X] (RatFunc K) Dp =
      DiskPresentationDenominator143.shiftPresentationDen G p s.a)
    (hD0 : Dp ≠ 0)
    (hsep : ∀ b ∈ Dp.roots, (∀ T : Finset ℕ, ShiftRootClassification230.SoftClass N T →
        ShiftRootClassification230.hardMass G p s.a b T ≠ 0) →
      ShiftRootClassification230.RootSeparated G p s.a b) :
    ∀ b ∈ s.chan, ∀ q ∈ SourceDenominator.civs N,
      ShiftRootClassification230.hardMass G p s.a b
          (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset = 0 →
      ∃ bbar : K,
        ∀ c ∈ HardCutRowReduction234.cwords (N + 2)
            (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q),
          HardCutRowReduction234.CyclicLeadingRow G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q) c ∧
            FunctionalRowDefs246.CyclicCutRowFun G
              (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
              (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
              (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)
              (FunctionalRowDefs246.blockBf G
                (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
                (SourceShiftSoft.shiftSeries p s.a b none) (N + 2)
                (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q)) bbar c := by
  intro b hb q hq hm
  have hsepb : ShiftRootClassification230.RootSeparated G p s.a b :=
    ConditionalAssembly231.rootSeparated_of_chan G p s.a Dp s.cpoly s.c s.chan hN hNe hG hnull
      s.hshift hDp hD0 s.hcp s.hc0 s.hsplit hsep b hb
      (ConditionalAssembly231.notsoft_of_witness G p s b hb)
  obtain ⟨-, hq2, hq3, hq4⟩ := SourceDenominator.mem_civs.mp hq
  have hcyc : ShiftRootClassification230.CyclicClass N
      (SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q).toFinset := ⟨q, hq, rfl⟩
  have hgen := (ShiftRootClassification230.hardGenericExcept_of_separated G p s.a b hsepb _
    (ShiftRootClassification230.hardRange_of_class
      (ShiftRootClassification230.cyclicClass_props hcyc).1) hm).1
  have hlen := ShiftRootClassification230.cseg_std_length N q (by omega)
  have hTb : ∀ i ∈ SourceDenominator.cseg (DiskSource.stdWord (N + 2)) q,
      1 ≤ i ∧ i ≤ N + 2 - 2 := fun i hi => by
    have := ShiftRootClassification230.mem_stdWord.mp (SourceDenominator.mem_of_mem_cseg hi)
    omega
  obtain ⟨bbar, -, hrows⟩ := cyclic_rows_all G
    (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a b))
    (SourceShiftSoft.shiftSeries p s.a b none) (N + 2) q (hNe.add even_two) (by omega)
    (by rw [hlen]; exact Nat.odd_iff.mpr hq2) (by rw [hlen]; exact hq3) hG
    (ShiftRootRegularity228.shift_hKnull G p s.a hnull b) hgen
    (ThreeLetterClosure245.hTcut_of_hardMass G p s.a b
      (ShiftRootClassification230.cseg_std_nodup N q) hTb hm)
    (hcons_at_shift (by omega) p s.a s.hshift b)
  exact ⟨bbar, hrows⟩

end


/-! ### F. Three letters: the scalar is 243's `e3` -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At three letters the explicit scalar of `interior_cyclic_rows` is 243's constant
`e3 s₀ a (a+1) (a+2)` (252 `blockBf_three`), so AY2 at `m = 3` reproduces 243
`cutRow_interior_last_three` / `cyclicCutRow_of_cut_three`. -/
theorem interior_three_bbar (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n a : ℕ} (ha : 2 ≤ a) (ham : a + 3 ≤ n - 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0) :
    FunctionalRowDefs246.blockBf G q Q n (List.range' a 3) (List.range' a 3) =
      e3 (s0 G q Q n) a (a + 1) (a + 2) := by
  have e : List.range' a 3 = [a, a + 1, a + 2] := rfl
  have hnd : [a, a + 1, a + 2].Nodup := by
    rw [← e]
    exact List.nodup_range'
  rw [e]
  exact BlockDiagonalDictionary252.blockBf_three G q Q n hnd
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega)
    hsymm hKnull (List.Perm.refl _) (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega)

end

end

end YMEYM.InteriorCyclicRows260
