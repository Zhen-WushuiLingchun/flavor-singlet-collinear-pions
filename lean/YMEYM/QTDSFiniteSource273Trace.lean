import YMEYM.QTDSSourceCoefficient272
import YMEYM.QTDSMixedDensity271

/-!
# Component 273, helper module (target A): the rotation-sum functional is a cyclic trace

Paper `manuscript/paper-v1.15.tex` (SHA-256 `de5b92d3...1c9a`): the trace `Tr` of `eq:qtds-action`,
`eq:qtds-operator`, `eq:qtds-three-terms`, and the step "the two diagonal contributions to its square
have equal cyclic trace" of `app:qtds-proof`.

For a word `w` of positions the coefficient functional
`rotSum w f = Σ_{j < |w|} wc f (w.rotate j)` (frozen 131 `wc`: coefficient at the central degree equal to
the word length) is proved to be **cyclic on the whole word-series ring** (`rotSum_mul_comm_all`, no
gradedness hypothesis): the two-piece cut at position `m` of the reading `w.rotate j` is the cut at
position `|w| - m` of the reading `w.rotate ((j + m) % |w|)` with the two pieces exchanged, and this map is
an involution of `range |w| × range (|w| + 1)` (`sum_rot_cut_involution`). Hence `rotTrace w` is a frozen
119 `CyclicTrace`, and every abstract-trace theorem of 119/271/272 holds with `τ = rotSum w`.

The relation to component 272: the 272 root entry of the word-matrix image on the reading `j` is the word
coefficient at the reading (272 `wordMatrix_root`), so the 272 rotation sums of root entries ARE `rotSum`
over the readings of the position word `List.finRange |w|` (`rootSum_eq_rotSum`,
`cayley_root_sum_eq_rotSum`). The paper's `Tr` at a cyclic word coefficient is identified with `rotSum`
(modelling choice, not a theorem); what is proved here is that this functional is additive and cyclic.

The parity-resolved sum `rotSumPar w s` (readings starting at a position of parity `s`) is not cyclic by
itself, but for `|w|` even and an odd factor `f` it satisfies
`rotSumPar w s (f * g) = rotSumPar w (1 - s) (g * f)` (`rotSumPar_mul_comm_odd`): the alternating form
of "the two diagonal contributions have equal cyclic trace".

Documented fact (not hidden): on the open position matrices of 272 every block of the Cayley block
current is strictly upper triangular, so its `Matrix.trace` is `0`; the position-matrix `Matrix.trace`
cannot represent the paper's `Tr`.
-/

set_option autoImplicit false

namespace YMEYM.QTDSFiniteSource273

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSWordDerivation121
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131 YMEYM.QTDSCurrentMap129
  YMEYM.QTDSFourierMatrix YMEYM.QTDSWordPathBridge YMEYM.QTDSPolarizedRoot
  YMEYM.QTDSQuarticTreeSum237 YMEYM.QTDSSourceCoefficient272

/-! ## 1. The cut-exchange involution of the readings of a cyclic word -/

section
variable {α : Type*}

/-- The start of the exchanged reading, read back: `((j + m) % n + (n - m)) % n = j`. -/
theorem mod_add_sub_mod {n j m : ℕ} (hj : j < n) (hm : m ≤ n) :
    ((j + m) % n + (n - m)) % n = j := by
  rcases Nat.lt_or_ge (j + m) n with h | h
  · rw [Nat.mod_eq_of_lt h, show j + m + (n - m) = j + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · have h1 : (j + m) % n = j + m - n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j + m - n + (n - m) = j by omega, Nat.mod_eq_of_lt hj]

/-- The reading starting `m` letters later is the cut of the reading `j` with its pieces exchanged. -/
theorem rotate_mod_eq (L : List α) (j : ℕ) {m : ℕ} (hm : m ≤ L.length) :
    L.rotate ((j + m) % L.length) = (L.rotate j).drop m ++ (L.rotate j).take m := by
  rw [List.rotate_mod, ← List.rotate_rotate,
    List.rotate_eq_drop_append_take (by rw [List.length_rotate]; exact hm)]

theorem rotate_mod_drop (L : List α) (j : ℕ) {m : ℕ} (hm : m ≤ L.length) :
    (L.rotate ((j + m) % L.length)).drop (L.length - m) = (L.rotate j).take m := by
  rw [rotate_mod_eq L j hm]
  exact List.drop_left' (by rw [List.length_drop, List.length_rotate])

theorem rotate_mod_take (L : List α) (j : ℕ) {m : ℕ} (hm : m ≤ L.length) :
    (L.rotate ((j + m) % L.length)).take (L.length - m) = (L.rotate j).drop m := by
  rw [rotate_mod_eq L j hm]
  exact List.take_left' (by rw [List.length_drop, List.length_rotate])

variable {M : Type*} [AddCommMonoid M]

/-- A list sum over `List.range n` is the corresponding `Finset.range` sum. -/
theorem list_range_sum (n : ℕ) (F : ℕ → M) :
    ((List.range n).map F).sum = ∑ j ∈ Finset.range n, F j := by
  rw [← List.sum_toFinset F List.nodup_range, List.toFinset_range]

/-- **The cut-exchange involution.** Over all readings `j < n` and all cut positions `m ≤ n`
(`n = |L|`; the trivial cuts `m = 0` and `m = n` are exchanged with each other), a weight of the start, the
cut position and the two pieces may be replaced by its value at the exchanged reading
`((j + m) % n, n - m)` with the pieces swapped. -/
theorem sum_rot_cut_involution (L : List α) (Φ : ℕ → ℕ → List α → List α → M) :
    ∑ j ∈ Finset.range L.length, ∑ m ∈ Finset.range (L.length + 1),
        Φ j m ((L.rotate j).take m) ((L.rotate j).drop m) =
      ∑ j ∈ Finset.range L.length, ∑ m ∈ Finset.range (L.length + 1),
        Φ ((j + m) % L.length) (L.length - m) ((L.rotate j).drop m) ((L.rotate j).take m) := by
  rw [← Finset.sum_product' (Finset.range L.length) (Finset.range (L.length + 1))
      (fun j m => Φ j m ((L.rotate j).take m) ((L.rotate j).drop m)),
    ← Finset.sum_product' (Finset.range L.length) (Finset.range (L.length + 1))
      (fun j m => Φ ((j + m) % L.length) (L.length - m) ((L.rotate j).drop m)
        ((L.rotate j).take m))]
  have hmem : ∀ x ∈ Finset.range L.length ×ˢ Finset.range (L.length + 1),
      ((x.1 + x.2) % L.length, L.length - x.2) ∈
        Finset.range L.length ×ˢ Finset.range (L.length + 1) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  have hinv : ∀ x ∈ Finset.range L.length ×ˢ Finset.range (L.length + 1),
      (((x.1 + x.2) % L.length + (L.length - x.2)) % L.length, L.length - (L.length - x.2)) = x := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    refine Prod.ext ?_ ?_
    · exact mod_add_sub_mod hx.1 (by omega)
    · show L.length - (L.length - x.2) = x.2
      omega
  refine Finset.sum_nbij' (fun x => ((x.1 + x.2) % L.length, L.length - x.2))
    (fun x => ((x.1 + x.2) % L.length, L.length - x.2)) hmem hmem hinv hinv ?_
  intro x hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
  show Φ x.1 x.2 ((L.rotate x.1).take x.2) ((L.rotate x.1).drop x.2) =
    Φ (((x.1 + x.2) % L.length + (L.length - x.2)) % L.length) (L.length - (L.length - x.2))
      ((L.rotate ((x.1 + x.2) % L.length)).drop (L.length - x.2))
      ((L.rotate ((x.1 + x.2) % L.length)).take (L.length - x.2))
  rw [mod_add_sub_mod hx.1 (by omega), Nat.sub_sub_self (by omega),
    rotate_mod_drop L x.1 (m := x.2) (by omega), rotate_mod_take L x.1 (m := x.2) (by omega)]

/-- **Cut swap over the readings.** Summed over all readings of a cyclic word and all two-piece cuts,
a two-argument weight may be evaluated with its arguments exchanged. -/
theorem sum_rot_cuts2_swap (L : List α) (H : List α → List α → M) :
    ((List.range L.length).map fun j => ((cuts2 (L.rotate j)).map fun t => H t.1 t.2).sum).sum =
      ((List.range L.length).map fun j =>
        ((cuts2 (L.rotate j)).map fun t => H t.2 t.1).sum).sum := by
  have e1 : ∀ j, ((cuts2 (L.rotate j)).map fun t => H t.1 t.2).sum =
      ∑ m ∈ Finset.range (L.length + 1), H ((L.rotate j).take m) ((L.rotate j).drop m) := by
    intro j
    rw [sum_cuts2_eq_sum_range, List.length_rotate]
  have e2 : ∀ j, ((cuts2 (L.rotate j)).map fun t => H t.2 t.1).sum =
      ∑ m ∈ Finset.range (L.length + 1), H ((L.rotate j).drop m) ((L.rotate j).take m) := by
    intro j
    rw [sum_cuts2_eq_sum_range, List.length_rotate]
  simp only [e1, e2]
  rw [list_range_sum, list_range_sum]
  exact sum_rot_cut_involution L (fun _ _ u v => H u v)

end

/-! ## 2. The rotation-sum functional and its cyclicity -/

section
variable {K ι : Type*} [Field K]

/-- **The rotation-sum coefficient functional** (packet definition): the sum over the readings
`w.rotate j`, `j < |w|`, of the frozen 131 word coefficient `wc`. -/
noncomputable def rotSum (w : List ι) (f : WordSeries K ι) : K :=
  ((List.range w.length).map fun j => wc f (w.rotate j)).sum

/-- The word coefficient of a product as a sum over the two-piece cuts of an antidiagonal kernel
(no gradedness: all central degrees `a + b = |u|` are kept). -/
theorem wc_mul_eq_cuts (f g : WordSeries K ι) (u : List ι) :
    wc (f * g) u = ((cuts2 u).map fun t => ∑ p ∈ Finset.antidiagonal u.length,
      (PowerSeries.coeff p.1 f).coeff (FreeMonoid.ofList t.1) *
        (PowerSeries.coeff p.2 g).coeff (FreeMonoid.ofList t.2)).sum := by
  unfold wc
  rw [coeff_mul_ofList, finset_sum_list_sum]

/-- **A1: the rotation sum is cyclic on the whole word-series ring** (no gradedness hypothesis). -/
theorem rotSum_mul_comm_all (w : List ι) (f g : WordSeries K ι) :
    rotSum w (f * g) = rotSum w (g * f) := by
  have h1 : ∀ j, wc (f * g) (w.rotate j) = ((cuts2 (w.rotate j)).map fun t =>
      ∑ p ∈ Finset.antidiagonal w.length,
        (PowerSeries.coeff p.1 f).coeff (FreeMonoid.ofList t.1) *
          (PowerSeries.coeff p.2 g).coeff (FreeMonoid.ofList t.2)).sum := by
    intro j
    rw [wc_mul_eq_cuts, List.length_rotate]
  have h2 : ∀ j, wc (g * f) (w.rotate j) = ((cuts2 (w.rotate j)).map fun t =>
      ∑ p ∈ Finset.antidiagonal w.length,
        (PowerSeries.coeff p.1 f).coeff (FreeMonoid.ofList t.2) *
          (PowerSeries.coeff p.2 g).coeff (FreeMonoid.ofList t.1)).sum := by
    intro j
    rw [wc_mul_eq_cuts, List.length_rotate]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  unfold rotSum
  simp only [h1, h2]
  exact sum_rot_cuts2_swap w (fun u v => ∑ p ∈ Finset.antidiagonal w.length,
    (PowerSeries.coeff p.1 f).coeff (FreeMonoid.ofList u) *
      (PowerSeries.coeff p.2 g).coeff (FreeMonoid.ofList v))

/-- **A1, packet form** (graded arguments). The gradedness hypotheses are not needed
(`rotSum_mul_comm_all`). -/
theorem rotSum_mul_comm (w : List ι) (f g : WordSeries K ι) (_hf : Graded f) (_hg : Graded g) :
    rotSum w (f * g) = rotSum w (g * f) :=
  rotSum_mul_comm_all w f g

theorem rotSum_add (w : List ι) (f g : WordSeries K ι) :
    rotSum w (f + g) = rotSum w f + rotSum w g := by
  unfold rotSum
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun j _ => wc_add f g _)

theorem rotSum_zero (w : List ι) : rotSum w (0 : WordSeries K ι) = 0 := by
  unfold rotSum
  exact sum_map_eq_zero_of _ fun j _ => wc_zero _

/-- **The rotation sum as a frozen 119 `CyclicTrace`** on the word-series ring. -/
noncomputable def rotTrace (w : List ι) : QTDSBlockTrace119.CyclicTrace (WordSeries K ι) K where
  toAdd :=
    { toFun := rotSum w
      map_zero' := rotSum_zero w
      map_add' := rotSum_add w }
  cyclic := fun a b => rotSum_mul_comm_all w a b

theorem rotTrace_apply (w : List ι) (f : WordSeries K ι) : (rotTrace w).apply f = rotSum w f :=
  rfl

theorem blockTrace_rotTrace (w : List ι) (M : Matrix (Fin 2) (Fin 2) (WordSeries K ι)) :
    QTDSBlockTrace119.blockTrace (rotTrace w) M = rotSum w (M 0 0) + rotSum w (M 1 1) :=
  rfl

end

/-! ## 3. Consequences: the abstract-trace theorems of 119, 271, 272 at `τ = rotSum w` -/

section
variable {K ι : Type*} [Field K]

/-- **A2: 272 `trace_blocks_eq` with `τ = rotSum w`**, for every 119 local map on word series and every
derivation: the two diagonal blocks of `((D Π) R)^4` have equal rotation sum, and
`(1/48)(block 00 + block 11) = (1/24) (sourceOperator)`. -/
theorem rot_trace_blocks_eq [CharZero K] (w : List ι) (m : LocalMap (WordSeries K ι))
    (D : NCDerivation (WordSeries K ι)) :
    rotSum w (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1) =
        rotSum w (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0) ∧
      (1 / 48 : K) * (rotSum w (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0) +
          rotSum w (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1)) =
        (1 / 24 : K) * rotSum w (sourceOperator D m.X m.B) :=
  trace_blocks_eq (rotTrace w).toAdd (rotTrace w).cyclic m D

/-- A2, the packet's explicit instance: the 129 current map and the 121 word derivation. -/
theorem rot_trace_blocks_currentMap [CharZero K] [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module K V] (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (t : ι → K) (w : List ι) :
    rotSum w (((QTDSBlockTrace119.blockCurrent (currentMap G k) (seriesDeriv t)) ^ 4) 1 1) =
        rotSum w (((QTDSBlockTrace119.blockCurrent (currentMap G k) (seriesDeriv t)) ^ 4) 0 0) ∧
      (1 / 48 : K) *
          (rotSum w (((QTDSBlockTrace119.blockCurrent (currentMap G k) (seriesDeriv t)) ^ 4) 0 0) +
            rotSum w (((QTDSBlockTrace119.blockCurrent (currentMap G k) (seriesDeriv t)) ^ 4) 1 1)) =
        (1 / 24 : K) *
          rotSum w (sourceOperator (seriesDeriv t) (currentMap G k).X (currentMap G k).B) :=
  rot_trace_blocks_eq w (currentMap G k) (seriesDeriv t)

/-- A2: `eq:qtds-three-terms` with `Tr = rotSum w` (119 `quartic_source_three_terms`). -/
theorem rot_quartic_three_terms [CharZero K] (w : List ι) (m : LocalMap (WordSeries K ι))
    (D : NCDerivation (WordSeries K ι)) :
    (1 / 48 : K) *
        QTDSBlockTrace119.blockTrace (rotTrace w) ((QTDSBlockTrace119.blockCurrent m D) ^ 4) =
      (1 / 24 : K) * (rotSum w ((QTDSBlockTrace119.U m D) ^ 2) +
        2 * rotSum w (QTDSBlockTrace119.U m D * QTDSBlockTrace119.V m D) +
          rotSum w ((QTDSBlockTrace119.V m D) ^ 2)) :=
  QTDSBlockTrace119.quartic_source_three_terms m D (rotTrace w)

/-- A2: the one-derivation kinetic identity with `Tr = rotSum w` (119 `kinetic_two_terms`). -/
theorem rot_kinetic_two_terms [CharZero K] (w : List ι) (m : LocalMap (WordSeries K ι))
    (D : NCDerivation (WordSeries K ι)) :
    (1 / 2 : K) *
        QTDSBlockTrace119.blockTrace (rotTrace w) ((QTDSBlockTrace119.blockCurrent m D) ^ 2) =
      rotSum w (QTDSBlockTrace119.U m D) + rotSum w (QTDSBlockTrace119.V m D) :=
  QTDSBlockTrace119.kinetic_two_terms m D (rotTrace w)

/-- A2: `eq:qtds-action` (two derivations contracted with a symmetric `g`) with `Tr = rotSum w`
(271 `mixed_block_density`). -/
theorem rot_mixed_density {q : Type*} [Fintype q] (h2 : (2 : K) ≠ 0) (w : List ι)
    (m : LocalMap (WordSeries K ι)) (D : q → NCDerivation (WordSeries K ι)) (g : q → q → K)
    (hg : ∀ μ ν, g μ ν = g ν μ) :
    (1 / 2 : K) * ∑ μ, ∑ ν, g μ ν * QTDSBlockTrace119.blockTrace (rotTrace w)
        (QTDSBlockTrace119.blockCurrent m (D μ) * QTDSBlockTrace119.blockCurrent m (D ν)) =
      ∑ μ, ∑ ν, g μ ν * (rotSum w ((D μ).apply m.X * (D ν).apply m.B) +
        rotSum w ((D μ).apply m.X * m.B * (D ν).apply m.X * m.B)) :=
  QTDSMixedDensity271.mixed_block_density h2 m D (rotTrace w) g hg

end

/-! ## 4. The 272 root-entry sums are rotation sums over the position readings -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

omit [Fintype q] [DecidableEq q] in
/-- **A3.** For every word series over the positions `Fin |w|`, the sum over the readings of the root
entry of its 272 word-matrix image is `rotSum` over the readings of the position word. -/
theorem rootSum_eq_rotSum (w : List (q → K)) (f : WordSeries K (Fin w.length)) :
    ((List.range w.length).map fun j =>
      wordMatrix (w.rotate j) ((List.finRange w.length).rotate j) f
        (firstPosition (w.rotate j)) (lastPosition (w.rotate j))).sum =
      rotSum (List.finRange w.length) f := by
  unfold rotSum
  rw [List.length_finRange]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have hv : ((List.finRange w.length).rotate j).length = (w.rotate j).length := by
    rw [List.length_rotate, List.length_rotate, List.length_finRange]
  exact wordMatrix_root hv f

/-- **A3, Cayley blocks.** The 272 sum over the readings of upper + lower Cayley block root entries is the
rotation sum of the block `0 0` of `((D̂ Π) R)^4` of the UNpolarised 129 current map on word series. -/
theorem cayley_root_sum_eq_rotSum (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (w : List (q → K)) :
    ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      rotSum (List.finRange w.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) 0 0) := by
  rw [block_upper, sourceOperator_localMap, QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]
  unfold rotSum
  rw [List.length_finRange]
  exact congrArg List.sum (List.map_congr_left fun j _ => cayley_block_root_sum g him P s w j)

/-- **A3, double counting of the unpolarised block trace.** On the unpolarised current map (`X = Y = J`)
both diagonal blocks carry every reading, so `blockTrace (rotTrace)` is twice the 272 alternating sum
(`|_alt` assigns each reading to exactly one block, 272 `cayley_block_root_sum`). -/
theorem cayley_blockTrace_eq_two_root_sum [CharZero K] (g : Matrix q q K) {im : K}
    (him : im ^ 2 = -1) (P : q → K) (s : ℕ) (w : List (q → K)) :
    QTDSBlockTrace119.blockTrace (rotTrace (List.finRange w.length))
        ((QTDSBlockTrace119.blockCurrent (currentMap (Matrix.toBilin' g) w.get)
          (seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P))) ^ 4) =
      2 * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum := by
  rw [blockTrace_rotTrace, (rot_trace_blocks_eq _ _ _).1, cayley_root_sum_eq_rotSum g him P s w]
  ring

end

section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **A3, chiral side** (236 `chiral_operator_eq_treeSum_word` read through `rotSum`): `eq:alln-action` is
`(1/48)` times the rotation sum of `((D̂ π)(1 + π²)⁻¹)^4` on the actual current series. Any bilinear form,
any `P`, any word. -/
theorem rotSum_sourceK_eq_treeSum (G : V →ₗ[K] V →ₗ[K] K) (P : V) (ws : List V) :
    (1 / 48 : K) * rotSum (List.finRange ws.length)
        (((seriesDeriv (fun i => 2 * G (ws.get i) P)).apply (currentSeries G ws.get) *
          (currentMap G ws.get).RX) ^ 4) =
      ChiralAction.treeSum G P ws := by
  unfold rotSum
  rw [List.length_finRange]
  exact QTDSChiralDictionary236.chiral_operator_eq_treeSum_word G P ws

/-- The same with the block `0 0` of the unpolarised block current. -/
theorem rotSum_block_eq_treeSum (G : V →ₗ[K] V →ₗ[K] K) (P : V) (ws : List V) :
    (1 / 48 : K) * rotSum (List.finRange ws.length)
        (((QTDSBlockTrace119.blockCurrent (currentMap G ws.get)
          (seriesDeriv (fun i => 2 * G (ws.get i) P))) ^ 4) 0 0) =
      ChiralAction.treeSum G P ws := by
  rw [block_upper, sourceOperator_localMap, QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]
  exact rotSum_sourceK_eq_treeSum G P ws

end

/-! ## 5. Parity-resolved rotation sums: the alternating form of the cyclic law -/

section
variable {K ι : Type*} [Field K]

/-- The rotation sum restricted to the readings that start at a position of parity `s`
(the upper (`s`) or lower (`1 - s`) diagonal block of the alternating sector). -/
noncomputable def rotSumPar (w : List ι) (s : ℕ) (f : WordSeries K ι) : K :=
  ((List.range w.length).map fun j => if j % 2 = s then wc f (w.rotate j) else 0).sum

theorem rotSum_eq_rotSumPar_add (w : List ι) (f : WordSeries K ι) :
    rotSum w f = rotSumPar w 0 f + rotSumPar w 1 f := by
  unfold rotSum rotSumPar
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [iteT h, iteF (by omega), add_zero]
  · rw [iteF (by omega), iteT h, zero_add]

/-- **Parity-resolved cyclicity.** For an even word, a graded factor `f` without even-length
coefficients and any graded `g`: the readings of parity `s` of `f * g` equal the readings of parity
`1 - s` of `g * f`. (A single parity class is not cyclic by itself; controls N2, N3.) -/
theorem rotSumPar_mul_comm_odd (w : List ι) (hw : w.length % 2 = 0) (s : ℕ) (hs : s < 2)
    {f g : WordSeries K ι} (hf : Graded f) (hg : Graded g)
    (hodd : ∀ u : List ι, u.length % 2 = 0 → wc f u = 0) :
    rotSumPar w s (f * g) = rotSumPar w (1 - s) (g * f) := by
  have h1 : ∀ j, (if j % 2 = s then wc (f * g) (w.rotate j) else 0) =
      ∑ m ∈ Finset.range (w.length + 1),
        (if j % 2 = s then wc f ((w.rotate j).take m) * wc g ((w.rotate j).drop m) else 0) := by
    intro j
    by_cases hj : j % 2 = s
    · rw [iteT hj, wc_mul hf hg, sum_cuts2_eq_sum_range, List.length_rotate]
      exact Finset.sum_congr rfl fun m _ => (iteT hj).symm
    · rw [iteF hj]
      exact (Finset.sum_eq_zero fun m _ => iteF hj).symm
  have h2 : ∀ j, (if j % 2 = 1 - s then wc (g * f) (w.rotate j) else 0) =
      ∑ m ∈ Finset.range (w.length + 1),
        (if j % 2 = 1 - s then wc g ((w.rotate j).take m) * wc f ((w.rotate j).drop m)
          else 0) := by
    intro j
    by_cases hj : j % 2 = 1 - s
    · rw [iteT hj, wc_mul hg hf, sum_cuts2_eq_sum_range, List.length_rotate]
      exact Finset.sum_congr rfl fun m _ => (iteT hj).symm
    · rw [iteF hj]
      exact (Finset.sum_eq_zero fun m _ => iteF hj).symm
  unfold rotSumPar
  simp only [h1, h2]
  rw [list_range_sum, list_range_sum,
    sum_rot_cut_involution w (fun j _ u v => if j % 2 = s then wc f u * wc g v else 0)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hlen : ((w.rotate j).drop m).length = w.length - m := by
    rw [List.length_drop, List.length_rotate]
  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
  · have h0 : wc f ((w.rotate j).drop m) = 0 := hodd _ (by rw [hlen]; omega)
    rw [h0, zero_mul, mul_zero, ite_self, ite_self]
  · have hpar : (j + m) % w.length % 2 = (j + m) % 2 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hw)
    have hiff : (j + m) % w.length % 2 = s ↔ j % 2 = 1 - s := by
      rw [hpar]
      omega
    by_cases hc : j % 2 = 1 - s
    · rw [iteT (hiff.mpr hc), iteT hc, mul_comm]
    · rw [iteF (fun h => hc (hiff.mp h)), iteF hc]

/-- For an odd graded series `k` and an even word, the two parity classes of `k ^ 4` agree: the
alternating form of "the two diagonal contributions have equal cyclic trace". -/
theorem rotSumPar_pow_four (w : List ι) (hw : w.length % 2 = 0) (s : ℕ) (hs : s < 2)
    {k : WordSeries K ι} (hk : Graded k) (hodd : ∀ u : List ι, u.length % 2 = 0 → wc k u = 0) :
    rotSumPar w s (k ^ 4) = rotSumPar w (1 - s) (k ^ 4) := by
  have h := rotSumPar_mul_comm_odd w hw s hs hk (QTDSChiralDictionary236.graded_pow hk 3) hodd
  rw [show k * k ^ 3 = k ^ 4 from (pow_succ' k 3).symm,
    show k ^ 3 * k = k ^ 4 from (pow_succ k 3).symm] at h
  exact h

end

section
variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]

/-- The source current `K = (D̂ J) R_X` of the actual current map has no even-length coefficient
(236 `wc_sourceK`, 237 `Kcoeff_map_of_even`). -/
theorem wc_sourceK_of_even (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (P : V) (u : List ι)
    (hu : u.length % 2 = 0) :
    wc ((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) * (currentMap G k).RX) u
      = 0 := by
  rw [QTDSChiralDictionary236.wc_sourceK, Kcoeff_map_of_even G k P u hu]

/-- The two parity classes of the chiral quartic coefficient agree on an even word, derived from the
parity-resolved cyclic law (an independent route to 237 `rotation_sum_eq_two_parity`). -/
theorem rotSumPar_sourceK (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (P : V) (w : List ι)
    (hw : w.length % 2 = 0) (s : ℕ) (hs : s < 2) :
    rotSumPar w s (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) =
      rotSumPar w (1 - s) (((seriesDeriv (fun i => 2 * G (k i) P)).apply (currentSeries G k) *
        (currentMap G k).RX) ^ 4) :=
  rotSumPar_pow_four w hw s hs (QTDSChiralDictionary236.graded_sourceK G k P)
    (wc_sourceK_of_even G k P)

end

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- The 272 upper Cayley block root sum is the parity-`s` rotation sum of the unpolarised quartic
coefficient, the lower one the parity-`(1 - s)` sum. -/
theorem cayley_upper_lower_eq_rotSumPar (g : Matrix q q K) {im : K} (him : im ^ 2 = -1)
    (P : q → K) (s : ℕ) (hs : s < 2) (w : List (q → K)) :
    ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
        rotSumPar (List.finRange w.length)  s
          (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
            (currentSeries (Matrix.toBilin' g) w.get) *
              (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4) ∧
      ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum =
        rotSumPar (List.finRange w.length) (1 - s)
          (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
            (currentSeries (Matrix.toBilin' g) w.get) *
              (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4) := by
  unfold rotSumPar
  rw [List.length_finRange]
  refine ⟨congrArg List.sum (List.map_congr_left fun j _ => cayleyUpperRoot_eq g him P s w j),
    congrArg List.sum (List.map_congr_left fun j _ => ?_)⟩
  rw [cayleyLowerRoot_eq g him P s w j]
  by_cases hj : j % 2 = s
  · rw [iteT hj, iteF (by omega)]
  · rw [iteF hj, iteT (by omega)]

/-- **"The two diagonal contributions have equal cyclic trace"** in the alternating sector: for an even
word the upper and lower Cayley block root sums agree, derived from the parity-resolved cyclic law. -/
theorem cayley_upper_eq_lower (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (hs : s < 2) (w : List (q → K)) (hw : w.length % 2 = 0) :
    ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum := by
  obtain ⟨hu, hl⟩ := cayley_upper_lower_eq_rotSumPar g him P s hs w
  rw [hu, hl]
  exact rotSumPar_sourceK (Matrix.toBilin' g) w.get P (List.finRange w.length)
    (by rw [List.length_finRange]; exact hw) s hs

end

end YMEYM.QTDSFiniteSource273
