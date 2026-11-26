import YMEYM.ConstrainedGramExtraction

/-!
# The column recurrence (R1) of the actual coefficient-extraction operator

For the operator `extract C` of `ConstrainedGramExtraction` (defined by finite coefficients:
`extract C h = Σ_{r : C → UpperPair ι} coeff (pattern C r) h • word C r`), we prove for **every**
component polynomial `h`, every `i j : ι` and every column `μ : σ`:

`extract C (X (i,μ) * X (j,μ) * h) = if μ ∈ C then entry i j * extract (C.erase μ) h else 0`.

Proof: `pattern C r` has column-`μ` part `single ((r μ).1,μ) 1 + single ((r μ).2,μ) 1` (degree exactly
two) and no other support in column `μ`. The shifted coefficient
`coeff (pattern C r) (monomial e 1 * h)` (with `e = single (i,μ) 1 + single (j,μ) 1`) vanishes unless
`e ≤ pattern C r`, which forces `r μ = entryPair i j = (min i j, max i j)` (`notLe_of_ne`), and then
`pattern C r − e = pattern (C.erase μ) (res r)`, `word C r = X (entryPair i j) * word (C.erase μ) (res r)`.
The assignments with `r μ = entryPair i j` are in bijection with `C.erase μ → UpperPair ι`
(`ext`/`res`), which gives the sum over `extract (C.erase μ) h`. Nothing is assumed about `h`.
-/

set_option autoImplicit false

namespace YMEYM.GramColumn

open MvPolynomial YMEYM.ConstrainedGramExtraction

variable {K ι σ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ]

/-! ### Splitting a sum over the subtype `↥C` at an element -/

section Split

variable {M : Type*}

/-- Embedding of `↥(C.erase μ)` into `↥C`. -/
def embed (C : Finset σ) (μ : σ) (c : C.erase μ) : C :=
  ⟨c.1, Finset.mem_of_mem_erase c.2⟩

omit [Fintype σ] in
theorem sum_subtype_split [AddCommMonoid M] (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (f : C → M) :
    ∑ c : C, f c = f ⟨μ, hμ⟩ + ∑ c : C.erase μ, f (embed C μ c) := by
  classical
  let f' : σ → M := fun x => if h : x ∈ C then f ⟨x, h⟩ else 0
  have h1 : ∑ c : C, f c = ∑ x ∈ C, f' x := by
    rw [← Finset.sum_coe_sort C f']
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [f', c.2]
  have h2 : ∑ c : C.erase μ, f (embed C μ c) = ∑ x ∈ C.erase μ, f' x := by
    rw [← Finset.sum_coe_sort (C.erase μ) f']
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [f', embed, Finset.mem_of_mem_erase c.2]
  rw [h1, h2, ← Finset.add_sum_erase C f' hμ]
  simp [f', hμ]

omit [Fintype σ] in
theorem prod_subtype_split [CommMonoid M] (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (f : C → M) :
    ∏ c : C, f c = f ⟨μ, hμ⟩ * ∏ c : C.erase μ, f (embed C μ c) := by
  classical
  let f' : σ → M := fun x => if h : x ∈ C then f ⟨x, h⟩ else 1
  have h1 : ∏ c : C, f c = ∏ x ∈ C, f' x := by
    rw [← Finset.prod_coe_sort C f']
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [f', c.2]
  have h2 : ∏ c : C.erase μ, f (embed C μ c) = ∏ x ∈ C.erase μ, f' x := by
    rw [← Finset.prod_coe_sort (C.erase μ) f']
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [f', embed, Finset.mem_of_mem_erase c.2]
  rw [h1, h2, ← Finset.mul_prod_erase C f' hμ]
  simp [f', hμ]

end Split

/-! ### Column structure of `pattern` -/

/-- Restriction of an assignment to `C.erase μ`. -/
def res (C : Finset σ) (μ : σ) (r : C → UpperPair ι) : C.erase μ → UpperPair ι :=
  fun c => r (embed C μ c)

/-- The column-`μ` exponent of a pair `p`. -/
noncomputable def colExp (p : UpperPair ι) (μ : σ) : (ι × σ) →₀ ℕ :=
  Finsupp.single (p.1.1, μ) 1 + Finsupp.single (p.1.2, μ) 1

omit [Fintype ι] [Fintype σ] in
theorem pattern_apply_of_notMem (C : Finset σ) (r : C → UpperPair ι) {μ : σ} (hμ : μ ∉ C)
    (i : ι) : pattern C r (i, μ) = 0 := by
  simp only [pattern, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro c _
  have hc : (c : σ) ≠ μ := fun h => hμ (h ▸ c.2)
  simp [hc]

omit [Fintype ι] [Fintype σ] in
theorem pattern_split (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (r : C → UpperPair ι) :
    pattern C r = colExp (r ⟨μ, hμ⟩) μ + pattern (C.erase μ) (res C μ r) := by
  unfold pattern
  rw [sum_subtype_split C hμ]
  rfl

omit [CharZero K] [Fintype ι] [Fintype σ] in
theorem word_split (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (r : C → UpperPair ι) :
    word (K := K) C r = X (r ⟨μ, hμ⟩) * word (C.erase μ) (res C μ r) := by
  unfold word
  rw [prod_subtype_split C hμ]
  rfl

/-- The ordered pair `(min i j, max i j)` as an `UpperPair`. -/
def entryPair (i j : ι) : UpperPair ι :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_lt (lt_of_not_ge h)⟩

omit [CharZero K] [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem entry_eq_X (i j : ι) : entry (K := K) i j = X (entryPair i j) := by
  unfold entry entryPair
  split_ifs <;> rfl

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem colExp_entryPair (i j : ι) (μ : σ) :
    colExp (entryPair i j) μ = Finsupp.single (i, μ) 1 + Finsupp.single (j, μ) 1 := by
  unfold colExp entryPair
  split_ifs with h
  · rfl
  · simp only
    rw [add_comm]

omit [Fintype ι] [Fintype σ] in
/-- If the column-`μ` part of `pattern C r` dominates `x_{iμ} x_{jμ}`, it equals it. -/
theorem eq_entryPair_of_le (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (r : C → UpperPair ι) (i j : ι)
    (hle : Finsupp.single (i, μ) 1 + Finsupp.single (j, μ) 1 ≤ pattern C r) :
    r ⟨μ, hμ⟩ = entryPair i j := by
  rw [pattern_split C hμ, Finsupp.le_def] at hle
  have hi := hle (i, μ)
  have hj := hle (j, μ)
  have h0 : ∀ k, pattern (C.erase μ) (res C μ r) (k, μ) = 0 :=
    fun k => pattern_apply_of_notMem _ _ (Finset.notMem_erase μ C) k
  rcases hp : r ⟨μ, hμ⟩ with ⟨⟨a, b⟩, hab⟩
  rw [hp] at hi hj
  simp only [Finsupp.add_apply, Finsupp.single_apply, colExp, h0, add_zero, Prod.mk.injEq,
    and_true] at hi hj
  simp only at hab
  simp only [if_true] at hi hj
  unfold entryPair
  by_cases heq : i = j
  · subst heq
    simp only [if_true] at hi
    rw [dif_pos le_rfl]
    apply Subtype.ext
    simp only
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] at hi ⊢
  · have hji : j ≠ i := fun h => heq h.symm
    simp only [hji, heq, if_false, add_zero, zero_add] at hi hj
    have h1 : a = i ∨ b = i := by
      by_contra hcon
      obtain ⟨ha, hb⟩ := not_or.mp hcon
      simp [ha, hb] at hi
    have h2 : a = j ∨ b = j := by
      by_contra hcon
      obtain ⟨ha, hb⟩ := not_or.mp hcon
      simp [ha, hb] at hj
    by_cases hij : i ≤ j
    · rw [dif_pos hij]
      apply Subtype.ext
      simp only
      rcases h1 with rfl | rfl
      · rcases h2 with h2 | rfl
        · exact absurd h2 heq
        · rfl
      · rcases h2 with rfl | h2
        · exact absurd (le_antisymm hij hab) heq
        · exact absurd h2.symm hji
    · rw [dif_neg hij]
      apply Subtype.ext
      simp only
      rcases h1 with rfl | rfl
      · rcases h2 with h2 | rfl
        · exact absurd h2 heq
        · exact absurd hab hij
      · rcases h2 with rfl | h2
        · rfl
        · exact absurd h2.symm hji

/-! ### The bijection between assignments fixed at `μ` and assignments on `C.erase μ` -/

/-- Extension of an assignment on `C.erase μ` by the value `p` at `μ`. -/
def ext (C : Finset σ) (μ : σ) (p : UpperPair ι) (r' : C.erase μ → UpperPair ι) :
    C → UpperPair ι :=
  fun c => if h : (c : σ) = μ then p else r' ⟨c.1, Finset.mem_erase.mpr ⟨h, c.2⟩⟩

omit [Fintype ι] [Fintype σ] in
theorem res_ext (C : Finset σ) (μ : σ) (p : UpperPair ι) (r' : C.erase μ → UpperPair ι) :
    res C μ (ext C μ p r') = r' := by
  funext c
  simp [res, ext, embed, (Finset.mem_erase.mp c.2).1]

omit [Fintype ι] [Fintype σ] in
theorem ext_res (C : Finset σ) {μ : σ} (hμ : μ ∈ C) {p : UpperPair ι} (r : C → UpperPair ι)
    (hr : r ⟨μ, hμ⟩ = p) : ext C μ p (res C μ r) = r := by
  funext c
  by_cases h : (c : σ) = μ
  · have hc : c = ⟨μ, hμ⟩ := Subtype.ext h
    rw [hc, ← hr]
    simp [ext]
  · simp [ext, res, embed, h]

omit [Fintype ι] [Fintype σ] in
theorem ext_apply_self (C : Finset σ) {μ : σ} (hμ : μ ∈ C) (p : UpperPair ι)
    (r' : C.erase μ → UpperPair ι) : ext C μ p r' ⟨μ, hμ⟩ = p := by
  simp [ext]

/-! ### R1 -/

omit [Fintype ι] [Fintype σ] in
theorem not_le_of_notMem (C : Finset σ) (r : C → UpperPair ι) {μ : σ} (hμ : μ ∉ C) (i j : ι) :
    ¬ (Finsupp.single (i, μ) 1 + Finsupp.single (j, μ) 1 ≤ pattern C r) := by
  intro hle
  have := (Finsupp.le_def.mp hle) (i, μ)
  simp [pattern_apply_of_notMem C r hμ i, Finsupp.single_apply] at this

/-- **R1 — the column recurrence of the actual extraction operator.** For every component
polynomial `h` (no invariance, homogeneity or column condition), every `i j` and every column `μ`:
`E_C(x_{iμ} x_{jμ} h) = t_{ij} · E_{C∖{μ}}(h)` if `μ ∈ C`, and `0` otherwise. -/
theorem extract_X_mul_X_mul (C : Finset σ) (i j : ι) (μ : σ)
    (h : Components (K := K) (ι := ι) (σ := σ)) :
    extract C (X (i, μ) * X (j, μ) * h) =
      if μ ∈ C then entry i j * extract (C.erase μ) h else 0 := by
  classical
  have hmono : (X (i, μ) * X (j, μ) : Components (K := K) (ι := ι) (σ := σ)) =
      monomial (Finsupp.single (i, μ) 1 + Finsupp.single (j, μ) 1) 1 := by
    rw [X, X, monomial_mul, one_mul]
  rw [extract_apply, hmono]
  simp only [coeff_monomial_mul', one_mul]
  split_ifs with hμ
  · set e : (ι × σ) →₀ ℕ := Finsupp.single (i, μ) 1 + Finsupp.single (j, μ) 1 with he
    set p₀ := entryPair i j with hp₀
    -- Step A: only assignments with `r μ = p₀` contribute
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun r : C → UpperPair ι => r ⟨μ, hμ⟩ = p₀)
      (fun r _ hne => by
        by_contra hr
        apply hne
        rw [if_neg, zero_smul]
        intro hle
        exact hr (eq_entryPair_of_le C hμ r i j hle))]
    -- Step B: re-index by `C.erase μ → UpperPair ι`
    rw [Finset.sum_nbij' (res C μ) (ext C μ p₀) (fun r _ => Finset.mem_univ _)
      (fun r' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ext_apply_self C hμ p₀ r'⟩)
      (fun r hr => ext_res C hμ r (Finset.mem_filter.mp hr).2) (fun r' _ => res_ext C μ p₀ r')
      (g := fun r' => h.coeff (pattern (C.erase μ) r') • (X p₀ * word (C.erase μ) r'))
      (fun r hr => by
        have hr' := (Finset.mem_filter.mp hr).2
        have hsplit : pattern C r = e + pattern (C.erase μ) (res C μ r) := by
          rw [pattern_split C hμ, hr', hp₀, colExp_entryPair]
        rw [word_split C hμ r, hr', hsplit, if_pos (le_add_right le_rfl), add_tsub_cancel_left])]
    -- Step C
    rw [entry_eq_X, extract_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [mul_smul_comm]
  · apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (not_le_of_notMem C r hμ i j), zero_smul]

end YMEYM.GramColumn
