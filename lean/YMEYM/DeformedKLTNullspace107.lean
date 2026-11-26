import YMEYM.DeformedKLT107

/-! Nullspace zero of the literal `S3`-deformed recursive KLT kernel `SrecSAt` on the
permutation basis `T := δ.permutations'` of a fixed duplicate-free word `δ` with anchor `a`.

Everything is derived from the accepted 106 Berends-Giele left inverse
`KLTArbitraryAnchor106.inverse` together with the truncation `z3 ^ 3 = 0`, entering through
`SrecSAt_decomp`. No invertibility, determinant or uniqueness hypothesis is used.

Matrix orientation.  Put
* `N β γ := (phi s (a :: β) (a :: γ)).1`       (BG current, row `β`, column `γ`),
* `M0 γ σ := SrecAt s a γ σ`                   (undeformed kernel),
* `M γ σ := SrecSAt s a γ σ`                   (deformed kernel, values in `R3 K`).
The FIRST argument `γ` of `SrecAt`/`SrecSAt` is the row index and the SECOND argument `σ` the
column index. The 106 identity says `Σ_{γ ∈ T} N β γ * M0 γ σ = [β = σ]`, i.e. `N` is a LEFT
inverse of `M0`. The nullspace theorems concern column vectors: `Σ_{σ ∈ T} M γ σ * v σ = 0` for
every row `γ ∈ T` (the SECOND argument is contracted with `v`) implies `v = 0` on `T`. -/
set_option autoImplicit false
namespace YMEYM.DeformedKLT107
open DiskPeriodBG DiskLeadingInsertion KLTArbitraryAnchor106 TruncatedPhase095

section ListAlgebra
variable {α R : Type*} [CommRing R]

/-- A list sum of a function vanishing on the list is zero. -/
theorem list_sum_map_eq_zero (T : List α) (f : α → R) (h : ∀ x ∈ T, f x = 0) :
    (T.map f).sum = 0 := by
  induction T with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), add_zero]

/-- Exchange of two finite list sums. -/
theorem list_sum_comm (L T : List α) (F : α → α → R) :
    (L.map fun γ => (T.map fun σ => F γ σ).sum).sum =
      (T.map fun σ => (L.map fun γ => F γ σ).sum).sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

/-- Kronecker collapse on a duplicate-free index list. -/
theorem list_sum_kronecker [DecidableEq α] (T : List α) (hT : T.Nodup) (β : α)
    (hβ : β ∈ T) (f : α → R) :
    (T.map fun σ => (if β = σ then (1 : R) else 0) * f σ).sum = f β := by
  induction T with
  | nil => simp at hβ
  | cons x t ih =>
    rw [List.nodup_cons] at hT
    simp only [List.map_cons, List.sum_cons]
    by_cases h : β = x
    · rw [if_pos h, one_mul]
      have hz : (t.map fun σ => (if β = σ then (1 : R) else 0) * f σ).sum = 0 := by
        apply list_sum_map_eq_zero
        intro σ hσ
        rw [if_neg (fun e => hT.1 (by rw [← h, e]; exact hσ)), zero_mul]
      rw [hz, add_zero, h]
    · rw [if_neg h, zero_mul, zero_add]
      exact ih hT.2 ((List.mem_cons.mp hβ).resolve_left h)

/-- A left inverse `N` of `M` (on the duplicate-free index list `T`, row `β`) applied to the
matrix-vector product `M f` returns `f β`. -/
theorem left_inverse_apply [DecidableEq α] (T : List α) (hT : T.Nodup) (N M : α → α → R)
    (β : α) (hβ : β ∈ T)
    (hinv : ∀ σ ∈ T, (T.map fun γ => N β γ * M γ σ).sum = if β = σ then 1 else 0)
    (f : α → R) :
    (T.map fun γ => N β γ * (T.map fun σ => M γ σ * f σ).sum).sum = f β := by
  calc (T.map fun γ => N β γ * (T.map fun σ => M γ σ * f σ).sum).sum
      = (T.map fun γ => (T.map fun σ => N β γ * M γ σ * f σ).sum).sum := by
        congr 1
        apply List.map_congr_left
        intro γ _
        rw [← List.sum_map_mul_left]
        simp only [mul_assoc]
    _ = (T.map fun σ => (T.map fun γ => N β γ * M γ σ * f σ).sum).sum :=
        list_sum_comm T T (fun γ σ => N β γ * M γ σ * f σ)
    _ = (T.map fun σ => (T.map fun γ => N β γ * M γ σ).sum * f σ).sum := by
        congr 1
        apply List.map_congr_left
        intro σ _
        rw [List.sum_map_mul_right]
    _ = (T.map fun σ => (if β = σ then (1 : R) else 0) * f σ).sum := by
        congr 1
        apply List.map_congr_left
        intro σ hσ
        rw [hinv σ hσ]
    _ = f β := list_sum_kronecker T hT β hβ f

/-- Abstract square-zero perturbation: if `N` is a left inverse of `M` on `T` (every row
`β ∈ T`) and `e * e = 0`, then `M + e C` has zero nullspace on `T`. -/
theorem square_zero_nullspace [DecidableEq α] (T : List α) (hT : T.Nodup)
    (N M C : α → α → R) (e : R) (he : e * e = 0)
    (hinv : ∀ β ∈ T, ∀ σ ∈ T,
      (T.map fun γ => N β γ * M γ σ).sum = if β = σ then 1 else 0)
    (v : α → R)
    (hv : ∀ γ ∈ T, (T.map fun σ => (M γ σ + e * C γ σ) * v σ).sum = 0) :
    ∀ σ ∈ T, v σ = 0 := by
  have h1 : ∀ γ ∈ T, (T.map fun σ => M γ σ * v σ).sum =
      -(e * (T.map fun σ => C γ σ * v σ).sum) := by
    intro γ hγ
    have h := hv γ hγ
    have hsplit : (T.map fun σ => (M γ σ + e * C γ σ) * v σ).sum =
        (T.map fun σ => M γ σ * v σ).sum + e * (T.map fun σ => C γ σ * v σ).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro σ _
      ring
    rw [hsplit] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 : ∀ β ∈ T, v β =
      -(e * (T.map fun γ => N β γ * (T.map fun σ => C γ σ * v σ).sum).sum) := by
    intro β hβ
    have hl := left_inverse_apply T hT N M β hβ (hinv β hβ) v
    have hc : (T.map fun γ => N β γ * (T.map fun σ => M γ σ * v σ).sum).sum =
        (T.map fun γ => -e * (N β γ * (T.map fun σ => C γ σ * v σ).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro γ hγ
      rw [h1 γ hγ]
      ring
    rw [← hl, hc, List.sum_map_mul_left]
    ring
  have h3 : ∀ β ∈ T, e * v β = 0 := by
    intro β hβ
    rw [h2 β hβ, show ∀ x : R, e * -(e * x) = -((e * e) * x) from fun x => by ring, he,
      zero_mul, neg_zero]
  have h4 : ∀ γ ∈ T, e * (T.map fun σ => C γ σ * v σ).sum = 0 := by
    intro γ _
    rw [← List.sum_map_mul_left]
    apply list_sum_map_eq_zero
    intro σ hσ
    rw [show e * (C γ σ * v σ) = C γ σ * (e * v σ) by ring, h3 σ hσ, mul_zero]
  intro β hβ
  have h5 : e * (T.map fun γ => N β γ * (T.map fun σ => C γ σ * v σ).sum).sum = 0 := by
    rw [← List.sum_map_mul_left]
    apply list_sum_map_eq_zero
    intro γ hγ
    rw [show e * (N β γ * (T.map fun σ => C γ σ * v σ).sum) =
      N β γ * (e * (T.map fun σ => C γ σ * v σ).sum) by ring, h4 γ hγ, mul_zero]
  rw [h2 β hβ, h5, neg_zero]

end ListAlgebra

section RightInverse

/-- Symmetry of a Kronecker symbol. -/
theorem ite_eq_symm {α R : Type*} [DecidableEq α] [Zero R] [One R] (x y : α) :
    (if x = y then (1 : R) else 0) = if y = x then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Over a field, a left inverse on a finite duplicate-free index list `T` (all rows) is also a
right inverse: package `T` as the finite type `{x // x ∈ T.toFinset}` and use
`mul_eq_one_comm` for square matrices over the stably finite ring `F`. -/
theorem right_inverse_of_left_inverse {α F : Type*} [DecidableEq α] [Field F]
    (T : List α) (hT : T.Nodup) (N M : α → α → F)
    (hinv : ∀ β ∈ T, ∀ σ ∈ T,
      (T.map fun γ => N β γ * M γ σ).sum = if β = σ then 1 else 0) :
    ∀ β ∈ T, ∀ σ ∈ T, (T.map fun γ => M β γ * N γ σ).sum = if β = σ then 1 else 0 := by
  have key : ∀ (A B : α → α → F) (i k : {x // x ∈ T.toFinset}),
      (Matrix.of (fun i j : {x // x ∈ T.toFinset} => A i.1 j.1) *
        Matrix.of (fun i j : {x // x ∈ T.toFinset} => B i.1 j.1)) i k =
      (T.map fun γ => A i.1 γ * B γ k.1).sum := by
    intro A B i k
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    exact (Finset.sum_coe_sort T.toFinset (fun γ => A i.1 γ * B γ k.1)).trans
      (List.sum_toFinset _ hT)
  have hNM : Matrix.of (fun i j : {x // x ∈ T.toFinset} => N i.1 j.1) *
      Matrix.of (fun i j : {x // x ∈ T.toFinset} => M i.1 j.1) = 1 := by
    refine Matrix.ext fun i k => ?_
    rw [key N M i k, hinv i.1 (List.mem_toFinset.mp i.2) k.1 (List.mem_toFinset.mp k.2),
      Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  have hMN := mul_eq_one_comm.mp hNM
  intro β hβ σ hσ
  have h := congrFun (congrFun hMN ⟨β, List.mem_toFinset.mpr hβ⟩) ⟨σ, List.mem_toFinset.mpr hσ⟩
  rw [key M N, Matrix.one_apply] at h
  rw [h]
  exact if_congr Subtype.ext_iff rfl rfl

end RightInverse

section Kernel
variable {K : Type*} [Field K]

/-- The permutation enumeration of a duplicate-free word is duplicate-free. -/
theorem permutations'_nodup (δ : List ℕ) (hd : δ.Nodup) : δ.permutations'.Nodup :=
  (List.permutations_perm_permutations' δ).nodup_iff.mp (List.nodup_permutations δ hd)

/-- `const3` commutes with list sums (no characteristic assumption). -/
theorem const3_sum_map {β : Type*} (l : List β) (f : β → K) :
    const3 K (l.map f).sum = (l.map fun x => const3 K (f x)).sum := by
  induction l with
  | nil => simp [const3]
  | cons x t ih => rw [List.map_cons, List.sum_cons, const3_add, ih, List.map_cons, List.sum_cons]

/-- `const3` of a Kronecker symbol. -/
theorem const3_kronecker (p : Prop) [Decidable p] :
    const3 K (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp [const3]

/-- `(z3 ^ 2) * (z3 ^ 2) = 0` in `R3 K`. -/
theorem z3_sq_mul_self : z3 K ^ 2 * z3 K ^ 2 = 0 := by
  rw [← pow_add]
  exact z3_pow_four

/-- B1. The 106 left inverse transported to the common enumeration `δ.permutations'`. -/
theorem inverse_on_enumeration (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup)
    (ha : a ∉ δ) (β δ' : List ℕ) (hβ : β ∈ δ.permutations') (hδ' : δ' ∈ δ.permutations')
    (hr : Regular s (a :: β)) :
    (δ.permutations'.map fun γ => (phi s (a :: β) (a :: γ)).1 * SrecAt s a γ δ').sum =
      if β = δ' then 1 else 0 := by
  have hpβ : β.Perm δ := List.mem_permutations'.mp hβ
  have hpδ' : δ'.Perm δ := List.mem_permutations'.mp hδ'
  have hd' : δ'.Nodup := hpδ'.nodup_iff.mpr hd
  have ha' : a ∉ δ' := fun h => ha (hpδ'.subset h)
  have hβδ' : β.Perm δ' := hpβ.trans hpδ'.symm
  have h := KLTArbitraryAnchor106.inverse s a β δ' hd' ha' hβδ' hr
  rw [(hpδ'.permutations'.map
    fun γ => (phi s (a :: β) (a :: γ)).1 * SrecAt s a γ δ').sum_eq] at h
  exact h

/-- B2, row form: a single regular row `σ` already forces `u σ = 0`. -/
theorem SrecAt_nullspace_zero_row (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup)
    (ha : a ∉ δ) (u : List ℕ → K)
    (hu : ∀ γ ∈ δ.permutations', (δ.permutations'.map fun σ => SrecAt s a γ σ * u σ).sum = 0)
    (σ : List ℕ) (hσ : σ ∈ δ.permutations') (hr : Regular s (a :: σ)) :
    u σ = 0 := by
  have hl := left_inverse_apply δ.permutations' (permutations'_nodup δ hd)
    (fun β γ => (phi s (a :: β) (a :: γ)).1) (fun γ τ => SrecAt s a γ τ) σ hσ
    (fun τ hτ => inverse_on_enumeration s a δ hd ha σ τ hσ hτ hr) u
  have hz : (δ.permutations'.map fun γ => (phi s (a :: σ) (a :: γ)).1 *
      (δ.permutations'.map fun τ => SrecAt s a γ τ * u τ).sum).sum = 0 := by
    apply list_sum_map_eq_zero
    intro γ hγ
    rw [hu γ hγ, mul_zero]
  exact hl.symm.trans hz

/-- B2. Undeformed nullspace zero on the permutation basis. -/
theorem SrecAt_nullspace_zero (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup) (ha : a ∉ δ)
    (hr : ∀ β ∈ δ.permutations', Regular s (a :: β)) (u : List ℕ → K)
    (hu : ∀ γ ∈ δ.permutations', (δ.permutations'.map fun σ => SrecAt s a γ σ * u σ).sum = 0) :
    ∀ σ ∈ δ.permutations', u σ = 0 :=
  fun σ hσ => SrecAt_nullspace_zero_row s a δ hd ha u hu σ hσ (hr σ hσ)

/-- The 106 left inverse mapped into `R3 K` by the constant embedding `const3`. -/
theorem inverse_const3 (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup) (ha : a ∉ δ)
    (β σ : List ℕ) (hβ : β ∈ δ.permutations') (hσ : σ ∈ δ.permutations')
    (hr : Regular s (a :: β)) :
    (δ.permutations'.map fun γ =>
      const3 K (phi s (a :: β) (a :: γ)).1 * const3 K (SrecAt s a γ σ)).sum =
      if β = σ then 1 else 0 := by
  have h := congrArg (const3 K) (inverse_on_enumeration s a δ hd ha β σ hβ hσ hr)
  rw [const3_sum_map, const3_kronecker] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro γ _
  rw [const3_mul]

/-- B3. Nullspace zero of the actual `S3`-deformed kernel `SrecSAt` in `R3 K`. -/
theorem SrecSAt_nullspace_zero (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup) (ha : a ∉ δ)
    (hr : ∀ β ∈ δ.permutations', Regular s (a :: β)) (v : List ℕ → R3 K)
    (hv : ∀ γ ∈ δ.permutations', (δ.permutations'.map fun σ => SrecSAt s a γ σ * v σ).sum = 0) :
    ∀ σ ∈ δ.permutations', v σ = 0 := by
  have hv' : ∀ γ ∈ δ.permutations', (δ.permutations'.map fun σ =>
      (const3 K (SrecAt s a γ σ) + z3 K ^ 2 * const3 K (Corr s a γ σ)) * v σ).sum = 0 := by
    intro γ hγ
    have h := hv γ hγ
    simp only [SrecSAt_decomp] at h
    exact h
  exact square_zero_nullspace δ.permutations' (permutations'_nodup δ hd)
    (fun β γ => const3 K (phi s (a :: β) (a :: γ)).1)
    (fun γ σ => const3 K (SrecAt s a γ σ))
    (fun γ σ => const3 K (Corr s a γ σ)) (z3 K ^ 2) z3_sq_mul_self
    (fun β hβ σ hσ => inverse_const3 s a δ hd ha β σ hβ hσ (hr β hβ)) v hv'

/-! ### Transposed orientation (row vectors), from the right inverse over `K`. -/

/-- The BG matrix is also a RIGHT inverse of the kernel on the common enumeration
(all rows regular; square-matrix argument over the field `K`). -/
theorem right_inverse_on_enumeration (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup)
    (ha : a ∉ δ) (hr : ∀ β ∈ δ.permutations', Regular s (a :: β))
    (β σ : List ℕ) (hβ : β ∈ δ.permutations') (hσ : σ ∈ δ.permutations') :
    (δ.permutations'.map fun γ => SrecAt s a β γ * (phi s (a :: γ) (a :: σ)).1).sum =
      if β = σ then 1 else 0 :=
  right_inverse_of_left_inverse δ.permutations' (permutations'_nodup δ hd)
    (fun β γ => (phi s (a :: β) (a :: γ)).1) (fun γ σ => SrecAt s a γ σ)
    (fun β hβ σ hσ => inverse_on_enumeration s a δ hd ha β σ hβ hσ (hr β hβ)) β hβ σ hσ

/-- Transposed undeformed nullspace zero: `Σ_γ SrecAt s a γ σ * u γ = 0` for every column `σ`
forces `u = 0` on the permutation basis. -/
theorem SrecAt_nullspace_zero_transpose (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup)
    (ha : a ∉ δ) (hr : ∀ β ∈ δ.permutations', Regular s (a :: β)) (u : List ℕ → K)
    (hu : ∀ σ ∈ δ.permutations', (δ.permutations'.map fun γ => SrecAt s a γ σ * u γ).sum = 0) :
    ∀ γ ∈ δ.permutations', u γ = 0 := by
  intro β hβ
  have hl := left_inverse_apply δ.permutations' (permutations'_nodup δ hd)
    (fun β γ => (phi s (a :: γ) (a :: β)).1) (fun γ σ => SrecAt s a σ γ) β hβ
    (fun σ hσ => by
      rw [ite_eq_symm β σ, ← right_inverse_on_enumeration s a δ hd ha hr σ β hσ hβ]
      congr 1
      apply List.map_congr_left
      intro γ _
      exact mul_comm _ _) u
  have hz : (δ.permutations'.map fun γ => (phi s (a :: γ) (a :: β)).1 *
      (δ.permutations'.map fun σ => SrecAt s a σ γ * u σ).sum).sum = 0 := by
    apply list_sum_map_eq_zero
    intro γ hγ
    rw [hu γ hγ, mul_zero]
  exact hl.symm.trans hz

/-- The right-inverse identity mapped into `R3 K`, written as a left inverse of the transpose. -/
theorem right_inverse_const3 (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup) (ha : a ∉ δ)
    (hr : ∀ β ∈ δ.permutations', Regular s (a :: β))
    (β σ : List ℕ) (hβ : β ∈ δ.permutations') (hσ : σ ∈ δ.permutations') :
    (δ.permutations'.map fun γ =>
      const3 K (phi s (a :: γ) (a :: β)).1 * const3 K (SrecAt s a σ γ)).sum =
      if β = σ then 1 else 0 := by
  have h := congrArg (const3 K) (right_inverse_on_enumeration s a δ hd ha hr σ β hσ hβ)
  rw [const3_sum_map, const3_kronecker] at h
  rw [ite_eq_symm β σ, ← h]
  congr 1
  apply List.map_congr_left
  intro γ _
  rw [const3_mul, mul_comm]

/-- Transposed deformed nullspace zero in `R3 K`: `Σ_γ SrecSAt s a γ σ * v γ = 0` for every
column `σ` forces `v = 0` on the permutation basis. -/
theorem SrecSAt_nullspace_zero_transpose (s : ℕ → ℕ → K) (a : ℕ) (δ : List ℕ) (hd : δ.Nodup)
    (ha : a ∉ δ) (hr : ∀ β ∈ δ.permutations', Regular s (a :: β)) (v : List ℕ → R3 K)
    (hv : ∀ σ ∈ δ.permutations', (δ.permutations'.map fun γ => SrecSAt s a γ σ * v γ).sum = 0) :
    ∀ γ ∈ δ.permutations', v γ = 0 := by
  have hv' : ∀ γ ∈ δ.permutations', (δ.permutations'.map fun σ =>
      (const3 K (SrecAt s a σ γ) + z3 K ^ 2 * const3 K (Corr s a σ γ)) * v σ).sum = 0 := by
    intro γ hγ
    have h := hv γ hγ
    simp only [SrecSAt_decomp] at h
    exact h
  exact square_zero_nullspace δ.permutations' (permutations'_nodup δ hd)
    (fun β γ => const3 K (phi s (a :: γ) (a :: β)).1)
    (fun γ σ => const3 K (SrecAt s a σ γ))
    (fun γ σ => const3 K (Corr s a σ γ)) (z3 K ^ 2) z3_sq_mul_self
    (fun β hβ σ hσ => right_inverse_const3 s a δ hd ha hr β σ hβ hσ) v hv'

/-! ### Short cases `δ = []` and `δ = [j]` (no extra hypotheses). -/

theorem permutations'_nil_eq : ([] : List ℕ).permutations' = [[]] := rfl

theorem permutations'_single_eq (j : ℕ) : [j].permutations' = [[j]] := rfl

theorem SrecSAt_nil (s : ℕ → ℕ → K) (a : ℕ) : SrecSAt s a [] [] = 1 := rfl

theorem SrecSAt_single (s : ℕ → ℕ → K) (a j : ℕ) : SrecSAt s a [j] [j] = S3 K (sp s a j) := by
  simp [SrecSAt, SrecSAtAux]

/-- The one-letter anchored word is always regular (no sublist of length `≥ 2`). -/
theorem regular_single (s : ℕ → ℕ → K) (a : ℕ) : Regular s [a] := by
  intro U hU hlen
  have hle := hU.length_le
  simp only [List.length_singleton] at hle
  exfalso
  omega

/-- For `δ = [j]` the per-row regularity is exactly `s_{aj} ≠ 0` (non-vacuous premise). -/
theorem regular_pair_iff (s : ℕ → ℕ → K) (a j : ℕ) : Regular s [a, j] ↔ sp s a j ≠ 0 := by
  constructor
  · intro h
    have h2 := h [a, j] (List.Sublist.refl _) (by simp)
    simpa [sA] using h2
  · intro h U hU hlen
    have hl : U.length = [a, j].length := le_antisymm hU.length_le (by simpa using hlen)
    rw [hU.eq_of_length hl]
    simpa [sA] using h

/-- Regularity cannot be dropped: for `δ = [j]` with `s_{aj} = 0` the single kernel entry
vanishes, so every `v` lies in the nullspace. -/
theorem SrecSAt_single_degenerate (s : ℕ → ℕ → K) (a j : ℕ) (h0 : sp s a j = 0) :
    SrecSAt s a [j] [j] = 0 := by
  rw [SrecSAt_single, h0]
  simp [S3, sPoly]

/-- B3 at `δ = []`: all hypotheses of `SrecSAt_nullspace_zero` are discharged. -/
theorem SrecSAt_nullspace_zero_nil (s : ℕ → ℕ → K) (a : ℕ) (v : List ℕ → R3 K)
    (hv : SrecSAt s a [] [] * v [] = 0) : v [] = 0 := by
  refine SrecSAt_nullspace_zero s a [] List.nodup_nil (by simp) ?_ v ?_ [] ?_
  · intro β hβ
    rw [permutations'_nil_eq, List.mem_singleton] at hβ
    subst hβ
    exact regular_single s a
  · intro γ hγ
    rw [permutations'_nil_eq, List.mem_singleton] at hγ
    subst hγ
    rw [permutations'_nil_eq]
    simpa using hv
  · rw [permutations'_nil_eq]
    exact List.mem_singleton_self _

/-- B3 at `δ = [j]`: the hypotheses reduce to `a ≠ j` and `s_{aj} ≠ 0`. -/
theorem SrecSAt_nullspace_zero_single (s : ℕ → ℕ → K) (a j : ℕ) (haj : a ≠ j)
    (hw : sp s a j ≠ 0) (v : List ℕ → R3 K) (hv : SrecSAt s a [j] [j] * v [j] = 0) :
    v [j] = 0 := by
  refine SrecSAt_nullspace_zero s a [j] (List.nodup_singleton j) (by simpa using haj) ?_ v ?_
    [j] ?_
  · intro β hβ
    rw [permutations'_single_eq, List.mem_singleton] at hβ
    subst hβ
    exact (regular_pair_iff s a j).mpr hw
  · intro γ hγ
    rw [permutations'_single_eq, List.mem_singleton] at hγ
    subst hγ
    rw [permutations'_single_eq]
    simpa using hv
  · rw [permutations'_single_eq]
    exact List.mem_singleton_self _

end Kernel

end YMEYM.DeformedKLT107
