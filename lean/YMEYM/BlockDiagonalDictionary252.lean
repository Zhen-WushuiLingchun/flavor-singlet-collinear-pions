import YMEYM.FunctionalRowDefs246
import YMEYM.ActualPeriodReconstruction137
import YMEYM.BGLabelTransport144

/-!
# 252 — dictionary between the recursion-side diagonal `blockBf` and the BG-side `cayleyN2`

Author-side development, not accepted. Theorem 1 of the paper remains OPEN. No paper statement is
proved here.

* Part A (namespace-level, commutative-ring algebra of 240's `BlockAlgebra`): the first-letter
  deletion `Cv_first` for tables that vanish on the anchor slot, and the relabelling of the explicit
  081 recursion (`L_relabel`, `Bv_relabel`, `Cv_relabel`, `Pv_relabel`).
* Part B: the label injection `lab σ` and a reindexing lemma for finite list sums.
* Part C: `blockBf_eq_local` — the frozen 246 `blockBf` at a valid filling `σ` is the local period
  contraction `localContraction` (the actual 081/083 period of the `(|T| + 1)`-point disk problem
  pulled back along `lab σ`, contracted with the Cayley numerators).
* Part D: `cayleyN2_eq_local` — on the cut `sA s₀ T = 0` with `ProperRegular s₀ T`, the frozen 246
  `cayleyN2` equals the same local contraction at every filling and every anchor pair (144 naturality
  of `numer`, 137 on the pulled-back table, 156).
* Part E: the dictionary `blockBf_eq_cayleyN2`, anchor independence, the 223 → 085 regularity
  conversion `properRegular_of_hard`, the `hdict` shapes, and the three-letter value `blockBf_three`.
* Part F: every filling of a contracted word of an anchored block starts with `1`; hence the
  dictionary on `blockPerms n T c` and `HardCutRowZeroFun (blockBf …) ↔ HardCutRowZeroFun (cayleyN2 …)`.

For an anchored block and a filling not starting with `1` the frozen `blockBf` vanishes while
`cayleyN2` need not (AN0 witness `n = 8`, `T = [1, 3, 5]`, `σ = [3, 1, 5]`); the dictionary is stated
on valid fillings only.
-/

set_option autoImplicit false

namespace YMEYM.BlockDiagonalDictionary252

noncomputable section

open DiskTwoCurrentLinear
open TDomainFactorisation240.BlockAlgebra

/-! ## A. First-letter deletion and relabelling of the explicit recursion -/

section

variable {K : Type*} [CommRing K]

/-- The table with the anchor slot `1` redirected to the label `a`. -/
def anchorTable (t : ℕ → ℕ → K) (a : ℕ) : ℕ → ℕ → K :=
  fun x y => if y = 1 then t x a else t x y

theorem anchorTable_one (t : ℕ → ℕ → K) : anchorTable t 1 = t := by
  funext x y
  unfold anchorTable
  split_ifs with h
  · rw [h]
  · rfl

theorem wt_anchor (t : ℕ → ℕ → K) (h1 : ∀ x, t x 1 = 0) (a x : ℕ) {U : List ℕ} (hU : 1 ∉ U) :
    wt t x (a :: U) = wt (anchorTable t a) x U := by
  have hmap : U.map (anchorTable t a x) = U.map (t x) :=
    List.map_congr_left fun u hu => by
      simp only [anchorTable, if_neg (show u ≠ 1 from fun e => hU (e ▸ hu))]
  simp only [wt, List.map_cons, List.sum_cons, hmap, h1, zero_add]
  simp [anchorTable]

theorem kd_anchor (t : ℕ → ℕ → K) (a y : ℕ) (hy : y ≠ 1) (V : List ℕ) :
    kd (anchorTable t a) y V = kd t y V := by
  unfold kd anchorTable
  simp [hy]

/-- **First-letter deletion.** For a table vanishing on the anchor slot, a `linearRec` whose column
word starts with `a` vanishes unless the first current word starts with `a`, and then the letter
`a` becomes the anchor. -/
theorem L_first (t : ℕ → ℕ → K) (h1 : ∀ x, t x 1 = 0) (a : ℕ) (D : List ℕ) :
    ∀ U V : List ℕ, 1 ∉ D →
      linearRec t U V (a :: D) =
        if U.head? = some a then linearRec (anchorTable t a) U.tail V D else 0 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro U V _
    show linearRec t U V ([] ++ [a]) = _
    rw [L_snoc]
    simp only [linearRec_nil, ite_self, add_zero, sub_zero, zero_add]
    by_cases hU : U = []
    · subst hU
      simp [wt, h1]
    · simp [hU]
  | append_singleton D x ih =>
    intro U V hD
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    rw [show a :: (D ++ [x]) = (a :: D) ++ [x] from rfl, L_snoc,
      ih U.dropLast V hD', ih U V.dropLast hD', ih U V.tail hD']
    rcases U with _ | ⟨u, U⟩
    · simp
    · by_cases hu : u = a
      · subst hu
        have e1 : (if (u :: U).getLast? = some x then
            (if (u :: U).dropLast.head? = some u then
              linearRec (anchorTable t u) (u :: U).dropLast.tail V D else 0) else 0) =
            (if U.getLast? = some x then linearRec (anchorTable t u) U.dropLast V D else 0) := by
          cases U using List.reverseRecOn with
          | nil => simp
          | append_singleton U w =>
            rw [show u :: (U ++ [w]) = (u :: U) ++ [w] from rfl, List.getLast?_concat,
              List.dropLast_concat, List.getLast?_concat, List.dropLast_concat]
            simp
        have e4 : (if V = [x] ∧ u :: U = u :: D then wt t x (u :: U) else 0) =
            (if V = [x] ∧ U = D then wt (anchorTable t u) x U else 0) := by
          by_cases hc : V = [x] ∧ U = D
          · rw [if_pos (by simpa using hc), if_pos hc, wt_anchor t h1 u x (hc.2 ▸ hD')]
          · rw [if_neg (by simpa using hc), if_neg hc]
        rw [e1, e4]
        simp only [List.head?_cons, List.tail_cons, if_true]
        rw [L_snoc]
      · have hne : ¬ (u :: U).head? = some a := by simpa using hu
        have e1 : (if (u :: U).getLast? = some x then
            (if (u :: U).dropLast.head? = some a then
              linearRec (anchorTable t a) (u :: U).dropLast.tail V D else 0) else 0) = 0 := by
          rcases U with _ | ⟨w, U⟩
          · simp
          · simp [List.dropLast_cons_cons, hu]
        have e4 : (if V = [x] ∧ u :: U = a :: D then wt t x (u :: U) else 0) = 0 := by
          rw [if_neg]
          rintro ⟨-, h⟩
          exact hu (List.cons.inj h).1
        rw [e1, e4, if_neg hne, if_neg hne, if_neg hne]
        simp

theorem Bv_nil_col (t : ℕ → ℕ → K) (y : ℕ) (β : List ℕ) : Bv t y β [] = 0 := by
  unfold Bv
  rw [← splitSum_zero β]
  apply splitSum_congr
  intro U V _ _
  rw [linearRec_nil, mul_zero]

theorem Bv_nil_row (t : ℕ → ℕ → K) (y : ℕ) (δ : List ℕ) : Bv t y [] δ = 0 := rfl

theorem Bv_first (t : ℕ → ℕ → K) (h1 : ∀ x, t x 1 = 0) (a a' y : ℕ) (hy : y ≠ 1)
    (β δ : List ℕ) (hδ : 1 ∉ δ) :
    Bv t y (a :: β) (a' :: δ) = if a = a' then Bv (anchorTable t a) y β δ else 0 := by
  have hfun : (fun U V => kd t y V * linearRec t (a :: U) V (a' :: δ)) =
      fun U V => if a = a' then kd (anchorTable t a) y V * linearRec (anchorTable t a) U V δ
        else 0 := by
    funext U V
    rw [L_first t h1 a' δ (a :: U) V hδ, kd_anchor t a y hy]
    simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
    by_cases ha : a = a' <;> simp [ha]
  unfold Bv
  rw [splitSum_cons, L_first t h1 a' δ [] (a :: β) hδ]
  simp only [List.head?_nil, reduceCtorEq, if_false, mul_zero, zero_add]
  rw [hfun]
  by_cases ha : a = a'
  · simp only [ha, if_true]
  · simp only [ha, if_false]
    exact splitSum_zero β

/-- **First-letter deletion for the correction `Cv`.** -/
theorem Cv_first (t : ℕ → ℕ → K) (h1 : ∀ x, t x 1 = 0) (a a' : ℕ) (δ : List ℕ) :
    ∀ β : List ℕ, 1 ∉ β → 1 ∉ δ →
      Cv t (a :: β) (a' :: δ) = if a = a' then Cv (anchorTable t a) β δ else 0 := by
  induction δ using List.reverseRecOn with
  | nil =>
    intro β _ _
    cases β using List.reverseRecOn with
    | nil => rw [Cv_one, Cv_nil_row]; simp
    | append_singleton β b _ =>
      rw [show a :: (β ++ [b]) = (a :: β) ++ [b] from rfl,
        show [a'] = ([] : List ℕ) ++ [a'] from rfl, Cv_snoc, Cv_nil_col, Bv_nil_col, Cv_nil_col]
      simp
  | append_singleton δ d ih =>
    intro β hβ hδ
    have hd : d ≠ 1 := fun e => hδ (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hδ' : 1 ∉ δ := fun h => hδ (List.mem_append_left _ h)
    cases β using List.reverseRecOn with
    | nil =>
      rw [show [a] = ([] : List ℕ) ++ [a] from rfl,
        show a' :: (δ ++ [d]) = (a' :: δ) ++ [d] from rfl, Cv_snoc, Cv_nil_row, Cv_nil_row,
        Bv_nil_row]
      simp
    | append_singleton β b _ =>
      have hβ' : 1 ∉ β := fun h => hβ (List.mem_append_left _ h)
      rw [show a :: (β ++ [b]) = (a :: β) ++ [b] from rfl,
        show a' :: (δ ++ [d]) = (a' :: δ) ++ [d] from rfl, Cv_snoc, Cv_snoc,
        ih β hβ' hδ', Bv_first t h1 a a' d hd β δ hδ']
      by_cases ha : a = a' <;> by_cases hb : b = d <;> simp [ha, hb]

/-- **Both ends.** For a table vanishing on the anchor slot, the correction between words with
first letters `a, a'` and last letters `b, b'` is the period of the anchor-redirected table with
endpoint `b` when both ends agree, and zero otherwise. -/
theorem Cv_ends_interior (t : ℕ → ℕ → K) (h1 : ∀ x, t x 1 = 0) (a b a' b' : ℕ) (hb : b ≠ 1)
    (β δ : List ℕ) (hβ : 1 ∉ β) (hδ : 1 ∉ δ) :
    Cv t (a :: β ++ [b]) (a' :: δ ++ [b']) =
      if a = a' ∧ b = b' then Pv (anchorTable t a) b β δ else 0 := by
  rw [Cv_snoc]
  by_cases hbb : b = b'
  · subst hbb
    rw [if_pos rfl, Cv_first t h1 a a' δ β hβ hδ, Bv_first t h1 a a' b hb β δ hδ]
    unfold Pv
    by_cases ha : a = a' <;> simp [ha]
  · rw [if_neg hbb, if_neg (fun h => hbb h.2)]

/-- The anchored end (the anchor `1` is already a letter of the table). -/
theorem Cv_ends_anchored (t : ℕ → ℕ → K) (b b' : ℕ) (β δ : List ℕ) :
    Cv t (β ++ [b]) (δ ++ [b']) = if b = b' then Pv t b β δ else 0 := by
  rw [Cv_snoc]
  by_cases hbb : b = b'
  · subst hbb
    simp [Pv]
  · simp [hbb]

theorem omap_some_iff {e : ℕ → ℕ} (he : Function.Injective e) (o : Option ℕ) (x : ℕ) :
    o.map e = some (e x) ↔ o = some x := by
  cases o with
  | none => simp
  | some y => simp [he.eq_iff]

theorem map_single_iff {e : ℕ → ℕ} (he : Function.Injective e) (V : List ℕ) (x : ℕ) :
    V.map e = [e x] ↔ V = [x] := by
  rw [show [e x] = [x].map e from rfl]
  exact (List.map_injective_iff.mpr he).eq_iff

theorem map_eq_iff {e : ℕ → ℕ} (he : Function.Injective e) (U D : List ℕ) :
    U.map e = D.map e ↔ U = D :=
  (List.map_injective_iff.mpr he).eq_iff

section

variable (t c : ℕ → ℕ → K) {e : ℕ → ℕ} (P : ℕ → Prop)

theorem wt_relabel (hc : ∀ i j, P i → P j → c i j = t (e i) (e j))
    (hc1 : ∀ i, P i → c i 1 = t (e i) 1) {x : ℕ} (hx : P x) {U : List ℕ} (hU : ∀ u ∈ U, P u) :
    wt t (e x) (U.map e) = wt c x U := by
  unfold wt
  simp only [List.map_cons, List.sum_cons, List.map_map]
  rw [hc1 x hx]
  congr 1
  congr 1
  exact List.map_congr_left fun u hu => (hc x u hx (hU u hu)).symm

theorem kd_relabel (hc : ∀ i j, P i → P j → c i j = t (e i) (e j)) {y : ℕ} (hy : P y)
    {V : List ℕ} (hV : ∀ v ∈ V, P v) : kd t (e y) (V.map e) = kd c y V := by
  unfold kd
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun v hv => (hc v y (hV v hv) hy).symm

/-- **Relabelling of `linearRec`** along an injection `e`, on letters satisfying `P`. -/
theorem L_relabel (he : Function.Injective e) (hc : ∀ i j, P i → P j → c i j = t (e i) (e j))
    (hc1 : ∀ i, P i → c i 1 = t (e i) 1) (D : List ℕ) :
    ∀ U V : List ℕ, (∀ u ∈ U, P u) → (∀ v ∈ V, P v) → (∀ d ∈ D, P d) →
      linearRec c U V D = linearRec t (U.map e) (V.map e) (D.map e) := by
  induction D using List.reverseRecOn with
  | nil => intro U V _ _ _; rfl
  | append_singleton D x ih =>
    intro U V hU hV hD
    have hx : P x := hD x (List.mem_append_right _ List.mem_cons_self)
    have hD' : ∀ d ∈ D, P d := fun d hd => hD d (List.mem_append_left _ hd)
    rw [List.map_append, List.map_singleton, L_snoc, L_snoc,
      ih U.dropLast V (fun u hu => hU u (List.dropLast_subset _ hu)) hV hD',
      ih U V.dropLast hU (fun v hv => hV v (List.dropLast_subset _ hv)) hD',
      ih U V.tail hU (fun v hv => hV v (List.mem_of_mem_tail hv)) hD',
      wt_relabel t c P hc hc1 hx hU]
    simp only [← List.map_dropLast, ← List.map_tail, List.getLast?_map, List.head?_map,
      omap_some_iff he, map_single_iff he, map_eq_iff he]

theorem Bv_relabel (he : Function.Injective e) (hc : ∀ i j, P i → P j → c i j = t (e i) (e j))
    (hc1 : ∀ i, P i → c i 1 = t (e i) 1) {y : ℕ} (hy : P y) (β δ : List ℕ)
    (hβ : ∀ b ∈ β, P b) (hδ : ∀ d ∈ δ, P d) :
    Bv c y β δ = Bv t (e y) (β.map e) (δ.map e) := by
  unfold Bv
  rw [splitSum_map]
  apply splitSum_congr
  intro U V hUV _
  have hU : ∀ u ∈ U, P u := fun u hu => hβ u (hUV ▸ List.mem_append_left _ hu)
  have hV : ∀ v ∈ V, P v := fun v hv => hβ v (hUV ▸ List.mem_append_right _ hv)
  show kd c y V * linearRec c U V δ = kd t (e y) (V.map e) * linearRec t (U.map e) (V.map e) (δ.map e)
  rw [kd_relabel t c P hc hy hV, L_relabel t c P he hc hc1 δ U V hU hV hδ]

theorem Cv_relabel (he : Function.Injective e) (hc : ∀ i j, P i → P j → c i j = t (e i) (e j))
    (hc1 : ∀ i, P i → c i 1 = t (e i) 1) (δ : List ℕ) :
    ∀ β : List ℕ, (∀ b ∈ β, P b) → (∀ d ∈ δ, P d) →
      Cv c β δ = Cv t (β.map e) (δ.map e) := by
  induction δ using List.reverseRecOn with
  | nil => intro β _ _; rw [List.map_nil, Cv_nil_col, Cv_nil_col]
  | append_singleton δ d ih =>
    intro β hβ hδ
    cases β using List.reverseRecOn with
    | nil => rw [List.map_nil, Cv_nil_row, Cv_nil_row]
    | append_singleton β b _ =>
      have hd : P d := hδ d (List.mem_append_right _ List.mem_cons_self)
      have hβ' : ∀ x ∈ β, P x := fun x hx => hβ x (List.mem_append_left _ hx)
      have hδ' : ∀ x ∈ δ, P x := fun x hx => hδ x (List.mem_append_left _ hx)
      rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, Cv_snoc,
        Cv_snoc, ih β hβ' hδ', Bv_relabel t c P he hc hc1 hd β δ hβ' hδ']
      simp only [he.eq_iff]

/-- **Relabelling of the explicit 081 period `Pv`.** -/
theorem Pv_relabel (he : Function.Injective e) (hc : ∀ i j, P i → P j → c i j = t (e i) (e j))
    (hc1 : ∀ i, P i → c i 1 = t (e i) 1) {y : ℕ} (hy : P y) (β δ : List ℕ)
    (hβ : ∀ b ∈ β, P b) (hδ : ∀ d ∈ δ, P d) :
    Pv c y β δ = Pv t (e y) (β.map e) (δ.map e) := by
  unfold Pv
  rw [Cv_relabel t c P he hc hc1 δ β hβ hδ, Bv_relabel t c P he hc hc1 hy β δ hβ hδ]

end

end

/-! ## B. The label injection of a filling and reindexing of finite sums -/

section

/-- The label injection of a filling `σ`: `i ↦ σ[i - 1]` on `1..|σ|`, and `i ↦ i + σ.sum + 1`
elsewhere (so that it is injective on all of `ℕ` when `σ` is duplicate-free). -/
def lab (σ : List ℕ) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ σ.length then σ.getD (i - 1) 0 else i + (σ.sum + 1)

theorem lab_of_le {σ : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ σ.length) :
    lab σ i = σ[i - 1]'(by omega) := by
  unfold lab
  rw [if_pos ⟨h1, h2⟩, List.getD_eq_getElem]

theorem lab_mem {σ : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ σ.length) : lab σ i ∈ σ := by
  rw [lab_of_le h1 h2]
  exact List.getElem_mem _

theorem lab_injective {σ : List ℕ} (hσ : σ.Nodup) : Function.Injective (lab σ) := by
  intro i j h
  have hle : ∀ k (hk : k < σ.length), σ[k] ≤ σ.sum := fun k hk =>
    List.le_sum_of_mem (List.getElem_mem hk)
  by_cases hi : 1 ≤ i ∧ i ≤ σ.length <;> by_cases hj : 1 ≤ j ∧ j ≤ σ.length
  · rw [lab_of_le hi.1 hi.2, lab_of_le hj.1 hj.2] at h
    have := (List.Nodup.getElem_inj_iff hσ).mp h
    omega
  · rw [lab_of_le hi.1 hi.2] at h
    unfold lab at h
    rw [if_neg hj] at h
    have := hle (i - 1) (by omega)
    omega
  · rw [lab_of_le hj.1 hj.2] at h
    unfold lab at h
    rw [if_neg hi] at h
    have := hle (j - 1) (by omega)
    omega
  · unfold lab at h
    rw [if_neg hi, if_neg hj] at h
    omega

theorem map_lab (σ : List ℕ) : (List.range' 1 σ.length).map (lab σ) = σ := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range']
    rw [lab_of_le (by omega) (by simp at h1; omega)]
    congr 1
    omega

/-- The standard word of the local `(m + 1)`-point problem: anchor `1`, hard labels, endpoint `m`. -/
theorem word_eq {m : ℕ} (hm : 2 ≤ m) :
    1 :: DiskKernelRows.hardLabels (m + 1) ++ [m] = List.range' 1 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  unfold DiskKernelRows.hardLabels
  rw [show k + 2 + 1 - 3 = k by omega, List.range'_succ, List.range'_concat]
  simp only [List.cons_append, List.cons.injEq, true_and]
  congr 1
  simp
  omega

theorem mem_hardLabels_succ {m b : ℕ} (hb : b ∈ DiskKernelRows.hardLabels (m + 1)) :
    2 ≤ b ∧ b ≤ m - 1 := by
  unfold DiskKernelRows.hardLabels at hb
  have := List.mem_range'_1.mp hb
  omega

/-- A filling is the image of the standard local word under its label injection. -/
theorem lab_word (σ : List ℕ) (h2 : 2 ≤ σ.length) :
    (1 :: DiskKernelRows.hardLabels (σ.length + 1) ++ [σ.length]).map (lab σ) = σ := by
  rw [word_eq h2, map_lab]

theorem lab_ends (σ : List ℕ) (h2 : 2 ≤ σ.length) :
    σ = lab σ 1 :: (DiskKernelRows.hardLabels (σ.length + 1)).map (lab σ) ++
      [lab σ σ.length] := by
  conv_lhs => rw [← lab_word σ h2]
  simp

/-- Reindexing a finite list sum along an injection whose image carries the support. -/
theorem list_sum_reindex {α β M : Type*} [DecidableEq α] [DecidableEq β] [AddCommMonoid M]
    (L : List α) (L' : List β) (hL : L.Nodup) (hL' : L'.Nodup) (φ : β → α) (F : α → M)
    (hφ : ∀ x ∈ L', φ x ∈ L) (hinj : ∀ x ∈ L', ∀ y ∈ L', φ x = φ y → x = y)
    (hzero : ∀ y ∈ L, (∀ x ∈ L', φ x ≠ y) → F y = 0) :
    (L.map F).sum = (L'.map fun x => F (φ x)).sum := by
  rw [← List.sum_toFinset F hL, ← List.sum_toFinset (fun x => F (φ x)) hL',
    ← Finset.sum_image (f := F) (g := φ) (s := L'.toFinset)
      (fun x hx y hy hxy => hinj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy)]
  symm
  apply Finset.sum_subset
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact List.mem_toFinset.mpr (hφ x (List.mem_toFinset.mp hx))
  · intro y hy hny
    apply hzero y (List.mem_toFinset.mp hy)
    intro x hx hxy
    exact hny (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, hxy⟩)

theorem exists_ends {τ : List ℕ} (h : 2 ≤ τ.length) : ∃ x δ y, τ = x :: δ ++ [y] := by
  have hne0 : τ ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨x, τ', rfl⟩ := List.exists_cons_of_ne_nil hne0
  have hne : τ' ≠ [] := by
    rintro rfl
    simp at h
  exact ⟨x, τ'.dropLast, τ'.getLast hne, by simp [List.dropLast_append_getLast hne]⟩

theorem exists_last {τ : List ℕ} (h : 1 ≤ τ.length) : ∃ δ y, τ = δ ++ [y] := by
  have hne : τ ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact ⟨τ.dropLast, τ.getLast hne, (List.dropLast_append_getLast hne).symm⟩

theorem perm_map_preimage {e : ℕ → ℕ} (he : Function.Injective e) {δ β : List ℕ}
    (h : δ.Perm (β.map e)) : ∃ δ' : List ℕ, δ'.Perm β ∧ δ'.map e = δ := by
  refine ⟨δ.map (Function.invFun e), ?_, ?_⟩
  · have hm := h.map (Function.invFun e)
    rwa [List.map_map, Function.invFun_comp he, List.map_id] at hm
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id δ]
    apply List.map_congr_left
    intro z hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (h.subset hz)
    simp [Function.leftInverse_invFun he w]

theorem perms_nodup (L : List ℕ) (hL : L.Nodup) : L.permutations'.Nodup :=
  (List.permutations_perm_permutations' L).nodup_iff.mp (List.nodup_permutations L hL)

end

/-! ## C. `blockBf` is the local period contraction (no cut, no regularity) -/

section

open DiskKernelRows HardCutResidueFormula229 FunctionalRowDefs246
open DiskActualPeriodSpecialization (actualPeriod)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The local period contraction of a filling `σ`** (auxiliary object of this component): the
actual 081/083 period of the `(|σ| + 1)`-point disk problem whose table is 144's pull-back of the
229 endpoint table `s₀` along the label injection `lab σ` (anchor `1 ↦ σ₀`, endpoint
`|σ| ↦ σ_last`), in the row of the standard word, contracted with the actual Cayley numerators of
the fillings `σ₀ :: δ ++ [σ_last]`. -/
def localContraction (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (σ : List ℕ) : K :=
  ((columns (σ.length + 1)).map fun δ =>
    actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
        (hardLabels (σ.length + 1)) δ *
      CayleyTrees.numer (Matrix.toBilin' G)
        (((1 :: δ ++ [σ.length]).map (lab σ)).map (k0 q Q n))).sum

omit [Fintype ι] [DecidableEq ι] in
/-- The column of the local problem is a period of the relabelled explicit recursion. -/
theorem local_period_eq_Pv (s : ℕ → ℕ → K) (σ : List ℕ) {δ : List ℕ}
    (hδ : δ ∈ columns (σ.length + 1)) :
    actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) s)
        (hardLabels (σ.length + 1)) δ =
      Pv (DiskPeriodBG.sp (BGLabelTransport144.pullback (lab σ) s)) σ.length
        (hardLabels (σ.length + 1)) δ := by
  rw [TDomainFactorisation240.actualPeriod_eq_Pv (σ.length + 1) _ _ δ
    (List.mem_permutations'.mpr (List.Perm.refl _)) hδ, Nat.add_sub_cancel]

/-- **Headline 1 (interior blocks).** For `1 ∉ T`, the frozen 246 `blockBf` at every filling is
the local period contraction. No cut and no regularity hypothesis is used. -/
theorem blockBf_eq_local_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (hTnd : T.Nodup) (h1 : 1 ∉ T)
    (hσ : σ.Perm T) (h3 : 3 ≤ T.length) :
    blockBf G q Q n T σ = localContraction G q Q n σ := by
  have hm3 : 3 ≤ σ.length := hσ.length_eq ▸ h3
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr hTnd
  have he := lab_injective hσnd
  have hends := lab_ends σ (by omega)
  have hw := lab_word σ (by omega)
  have hTmem : ∀ i, 1 ≤ i → i ≤ σ.length → lab σ i ∈ T := fun i hi1 hi2 =>
    hσ.subset (lab_mem hi1 hi2)
  have hne1 : ∀ z ∈ T, z ≠ 1 := fun z hz hz1 => h1 (hz1 ▸ hz)
  have htT1 : ∀ x, blockTable (s0 G q Q n) T x 1 = 0 := fun x =>
    blockTable_of_not_mem _ (fun h => h1 h.2)
  have hP : ∀ b ∈ hardLabels (σ.length + 1), 2 ≤ b ∧ b ≤ σ.length := fun b hb => by
    have := mem_hardLabels_succ hb
    omega
  have hcol : ∀ δ ∈ columns (σ.length + 1), ∀ b ∈ δ, 2 ≤ b ∧ b ≤ σ.length := fun δ hδ b hb =>
    hP b ((List.mem_permutations'.mp hδ).subset hb)
  have hnot1 : ∀ δ ∈ columns (σ.length + 1), 1 ∉ δ.map (lab σ) := fun δ hδ h => by
    obtain ⟨b, hb, hb1⟩ := List.mem_map.mp h
    have := hcol δ hδ b hb
    exact hne1 _ (hTmem b (by omega) this.2) hb1
  have hlast1 : lab σ σ.length ≠ 1 := hne1 _ (hTmem _ (by omega) le_rfl)
  have hβ1 : 1 ∉ (hardLabels (σ.length + 1)).map (lab σ) :=
    hnot1 _ (List.mem_permutations'.mpr (List.Perm.refl _))
  have hrow : ∀ C, Cv (blockTable (s0 G q Q n) T) σ C =
      Cv (blockTable (s0 G q Q n) T)
        (lab σ 1 :: (hardLabels (σ.length + 1)).map (lab σ) ++ [lab σ σ.length]) C :=
    fun C => by rw [← hends]
  -- the correction on a column with the same two ends is the relabelled local period
  have hcv : ∀ δ ∈ columns (σ.length + 1),
      Cv (blockTable (s0 G q Q n) T) σ ((1 :: δ ++ [σ.length]).map (lab σ)) =
        actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
          (hardLabels (σ.length + 1)) δ := by
    intro δ hδ
    have hmap : (1 :: δ ++ [σ.length]).map (lab σ) =
        lab σ 1 :: δ.map (lab σ) ++ [lab σ σ.length] := by simp
    rw [local_period_eq_Pv _ σ hδ, hmap, hrow]
    rw [Cv_ends_interior _ htT1 _ _ _ _ hlast1 _ _ hβ1 (hnot1 δ hδ), if_pos ⟨rfl, rfl⟩]
    symm
    apply Pv_relabel (anchorTable (blockTable (s0 G q Q n) T) (lab σ 1))
      (DiskPeriodBG.sp (BGLabelTransport144.pullback (lab σ) (s0 G q Q n)))
      (fun i => 2 ≤ i ∧ i ≤ σ.length) he
    · intro i j hi hj
      have hei := hTmem i (by omega) hi.2
      have hej := hTmem j (by omega) hj.2
      rw [BGLabelTransport144.sp_pullback]
      simp only [anchorTable]
      rw [if_neg (hne1 _ hej), blockTable_of_mem _ hei hej]
    · intro i hi
      have hei := hTmem i (by omega) hi.2
      have he1 := hTmem 1 le_rfl (by omega)
      rw [BGLabelTransport144.sp_pullback]
      simp only [anchorTable, ↓reduceIte]
      rw [blockTable_of_mem _ hei he1]
    · exact ⟨by omega, le_rfl⟩
    · exact hP
    · exact hcol δ hδ
  rw [blockBf_of_not_mem G q Q n h1 σ]
  unfold localContraction
  rw [list_sum_reindex T.permutations' (columns (σ.length + 1)) (perms_nodup T hTnd)
    (perms_nodup _ List.nodup_range') (fun δ => (1 :: δ ++ [σ.length]).map (lab σ))
    (fun τ => TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ τ *
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro δ hδ
    beta_reduce
    rw [hcv δ hδ]
  · intro δ hδ
    apply List.mem_permutations'.mpr
    have hp : (1 :: δ ++ [σ.length]).Perm (1 :: hardLabels (σ.length + 1) ++ [σ.length]) :=
      ((List.mem_permutations'.mp hδ).cons 1).append_right [σ.length]
    have := hp.map (lab σ)
    rw [hw] at this
    exact this.trans hσ
  · intro x _ y _ hxy
    have h' := (map_eq_iff he _ _).mp hxy
    simp only [List.cons_append, List.cons.injEq, true_and] at h'
    exact List.append_cancel_right h'
  · intro τ hτ hnot
    have hτp := List.mem_permutations'.mp hτ
    obtain ⟨x, δ, y, rfl⟩ := exists_ends (τ := τ) (by rw [hτp.length_eq]; omega)
    have hδ1 : 1 ∉ δ := fun h => hne1 1 (hτp.subset (by simp [h])) rfl
    beta_reduce
    rw [hrow, Cv_ends_interior _ htT1 _ _ _ _ hlast1 _ _ hβ1 hδ1]
    by_cases hxy : lab σ 1 = x ∧ lab σ σ.length = y
    · exfalso
      obtain ⟨rfl, rfl⟩ := hxy
      have hp := (hτp.trans hσ.symm).trans (List.Perm.of_eq hends)
      have hp' : δ.Perm ((hardLabels (σ.length + 1)).map (lab σ)) := by
        simpa only [List.cons_append, List.perm_cons, List.perm_append_right_iff] using hp
      obtain ⟨δ', hδ'p, hδ'e⟩ := perm_map_preimage he hp'
      apply hnot δ' (List.mem_permutations'.mpr hδ'p)
      simp [hδ'e]
    · rw [if_neg hxy, zero_mul]

/-- **Headline 1 (anchored blocks).** For `1 ∈ T` and a filling starting with `1` (the only
fillings of an anchored contracted word), `blockBf` is the local period contraction. -/
theorem blockBf_eq_local_anchored (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (hTnd : T.Nodup) (h1 : 1 ∈ T)
    (hσ : σ.Perm T) (hσ1 : σ.head? = some 1) (h3 : 3 ≤ T.length) :
    blockBf G q Q n T σ = localContraction G q Q n σ := by
  have hm3 : 3 ≤ σ.length := hσ.length_eq ▸ h3
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr hTnd
  have he := lab_injective hσnd
  have hends := lab_ends σ (by omega)
  have hw := lab_word σ (by omega)
  have hTmem : ∀ i, 1 ≤ i → i ≤ σ.length → lab σ i ∈ T := fun i hi1 hi2 =>
    hσ.subset (lab_mem hi1 hi2)
  have hlab1 : lab σ 1 = 1 := by
    have h := congrArg List.head? hends
    rw [hσ1] at h
    simpa using h.symm
  have htail : σ.tail = (hardLabels (σ.length + 1)).map (lab σ) ++ [lab σ σ.length] := by
    conv_lhs => rw [hends]
    rfl
  have hσt : σ.tail.Perm (T.erase 1) := by
    have hc : σ = 1 :: σ.tail := by
      conv_lhs => rw [hends]
      rw [hlab1, htail]
      simp only [List.cons_append]
    have hp : (1 :: σ.tail).Perm (1 :: T.erase 1) := by
      rw [← hc]
      exact hσ.trans (List.perm_cons_erase h1)
    exact (List.perm_cons 1).mp hp
  have hP : ∀ b ∈ hardLabels (σ.length + 1), 2 ≤ b ∧ b ≤ σ.length := fun b hb => by
    have := mem_hardLabels_succ hb
    omega
  have hcol : ∀ δ ∈ columns (σ.length + 1), ∀ b ∈ δ, 2 ≤ b ∧ b ≤ σ.length := fun δ hδ b hb =>
    hP b ((List.mem_permutations'.mp hδ).subset hb)
  have hcv : ∀ δ ∈ columns (σ.length + 1),
      Cv (blockTable (s0 G q Q n) T) σ.tail (δ.map (lab σ) ++ [lab σ σ.length]) =
        actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
          (hardLabels (σ.length + 1)) δ := by
    intro δ hδ
    rw [local_period_eq_Pv _ σ hδ, htail, Cv_ends_anchored, if_pos rfl]
    symm
    apply Pv_relabel (blockTable (s0 G q Q n) T)
      (DiskPeriodBG.sp (BGLabelTransport144.pullback (lab σ) (s0 G q Q n)))
      (fun i => 2 ≤ i ∧ i ≤ σ.length) he
    · intro i j hi hj
      rw [BGLabelTransport144.sp_pullback,
        blockTable_of_mem _ (hTmem i (by omega) hi.2) (hTmem j (by omega) hj.2)]
    · intro i hi
      rw [BGLabelTransport144.sp_pullback, hlab1, blockTable_of_mem _ (hTmem i (by omega) hi.2) h1]
    · exact ⟨by omega, le_rfl⟩
    · exact hP
    · exact hcol δ hδ
  rw [blockBf_of_mem G q Q n h1 σ]
  unfold localContraction
  rw [list_sum_reindex (T.erase 1).permutations' (columns (σ.length + 1))
    (perms_nodup _ (hTnd.erase 1)) (perms_nodup _ List.nodup_range')
    (fun δ => δ.map (lab σ) ++ [lab σ σ.length])
    (fun τ => TDomainFactorisation240.BlockAlgebra.Cv (blockTable (s0 G q Q n) T) σ.tail τ *
      CayleyTrees.numer (Matrix.toBilin' G) ((1 :: τ).map (k0 q Q n)))]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro δ hδ
    beta_reduce
    rw [hcv δ hδ]
    congr 2
    simp [hlab1]
  · intro δ hδ
    apply List.mem_permutations'.mpr
    have hp : (δ.map (lab σ) ++ [lab σ σ.length]).Perm
        ((hardLabels (σ.length + 1)).map (lab σ) ++ [lab σ σ.length]) :=
      ((List.mem_permutations'.mp hδ).map (lab σ)).append_right _
    rw [← htail] at hp
    exact hp.trans hσt
  · intro x _ y _ hxy
    exact (map_eq_iff he _ _).mp (List.append_cancel_right hxy)
  · intro τ hτ hnot
    have hτp := List.mem_permutations'.mp hτ
    have hlen : 1 ≤ τ.length := by
      rw [hτp.length_eq, List.length_erase_of_mem h1]
      omega
    obtain ⟨δ, y, rfl⟩ := exists_last hlen
    beta_reduce
    rw [htail, Cv_ends_anchored]
    by_cases hy : lab σ σ.length = y
    · exfalso
      subst hy
      have hp : (δ ++ [lab σ σ.length]).Perm
          ((hardLabels (σ.length + 1)).map (lab σ) ++ [lab σ σ.length]) := by
        rw [← htail]
        exact hτp.trans hσt.symm
      obtain ⟨δ', hδ'p, hδ'e⟩ :=
        perm_map_preimage he ((List.perm_append_right_iff _).mp hp)
      apply hnot δ' (List.mem_permutations'.mpr hδ'p)
      simp [hδ'e]
    · rw [if_neg hy, zero_mul]

/-- **Headline 1.** At every valid filling (`σ` starts with `1` when the block contains the anchor),
the frozen 246 `blockBf` is the local period contraction. -/
theorem blockBf_eq_local (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (hTnd : T.Nodup) (h3 : 3 ≤ T.length)
    (hσ : σ.Perm T) (hσ1 : 1 ∈ T → σ.head? = some 1) :
    blockBf G q Q n T σ = localContraction G q Q n σ := by
  by_cases h1 : 1 ∈ T
  · exact blockBf_eq_local_anchored G q Q n hTnd h1 hσ (hσ1 h1) h3
  · exact blockBf_eq_local_interior G q Q n hTnd h1 hσ h3

end

/-! ## D. `cayleyN2` is the local period contraction (144 naturality + 137 + 156) -/

section

open DiskKernelRows HardCutResidueFormula229 FunctionalRowDefs246
open DiskActualPeriodSpecialization (actualPeriod)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- The table of 156 built from the 229 endpoint legs `k₀` is the 229 endpoint table `s₀`. -/
theorem mandelstam_k0 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) :
    DiskSource.mandelstam (Matrix.toBilin' G) (k0 q Q n) (ChiralSoftRegular.atZero Q) n =
      s0 G q Q n := by
  have h : ∀ l, DiskSource.endpointLegN K (k0 q Q n) (ChiralSoftRegular.atZero Q) n l =
      DiskSource.endpointLegN K (fun j => ChiralSoftRegular.atZero (q j))
        (ChiralSoftRegular.atZero Q) n l := by
    intro l
    unfold DiskSource.endpointLegN
    by_cases hl : 1 ≤ l ∧ l ≤ n - 2
    · rw [if_pos hl, if_pos hl, TDomainFactorisation240.k0_hard q Q hl]
    · rw [if_neg hl, if_neg hl]
  funext i j
  unfold s0
  simp only [DiskSource.mandelstam, h]

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Local copy of the private 156 `column_word_perm`: the leading BG column words are fillings. -/
theorem column_perm (H : List ℕ) (b a : ℕ) (hnd : H.Nodup) (hb : b ∈ H) (ha : a ∈ H)
    (hab : a ≠ b) {γ : List ℕ} (hγ : γ.Perm (ActualCayleyBAS156.middle H b a)) :
    (a :: γ ++ [b]).Perm H := by
  have hae : a ∈ H.erase b := (hnd.mem_erase_iff).mpr ⟨hab, ha⟩
  have hrot : (a :: γ ++ [b]).Perm (b :: a :: γ) := by
    simpa only [List.cons_append, List.singleton_append, List.nil_append] using
      (List.perm_append_comm (l₁ := a :: γ) (l₂ := [b]))
  exact hrot.trans (((hγ.cons a).cons b).trans
    (((List.perm_cons_erase hae).symm.cons b).trans (List.perm_cons_erase hb).symm))

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The columns of the local problem are fillings of the block. -/
theorem local_col_perm {T σ : List ℕ} (hσ : σ.Perm T) (h2 : 2 ≤ σ.length) {δ : List ℕ}
    (hδ : δ ∈ columns (σ.length + 1)) : ((1 :: δ ++ [σ.length]).map (lab σ)).Perm T := by
  have hp : (1 :: δ ++ [σ.length]).Perm (1 :: hardLabels (σ.length + 1) ++ [σ.length]) :=
    ((List.mem_permutations'.mp hδ).cons 1).append_right [σ.length]
  have := hp.map (lab σ)
  rw [lab_word σ h2] at this
  exact this.trans hσ

omit [CharZero K] in
/-- Null hard legs of the block at the endpoint. -/
theorem null_k0_T (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {T : List ℕ} (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0) :
    ∀ i ∈ T, Matrix.toBilin' G (k0 q Q n i) (k0 q Q n i) = 0 := fun i hi => by
  rw [TDomainFactorisation240.k0_hard q Q (hTb i hi)]
  exact hKnull i (hTb i hi).1 (hTb i hi).2

omit [CharZero K] in
/-- The Cayley propagator of a sub-block is its `s₀` mass. -/
theorem prop_k0_eq_sA (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {U : List ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2) :
    CayleyTrees.prop (Matrix.toBilin' G) (U.map (k0 q Q n)) = DiskPeriodBG.sA (s0 G q Q n) U := by
  rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hUb]
  rfl

omit [CharZero K] in
/-- 156's odd sub-block hypothesis (vector form) from `ProperRegular` of the block. -/
theorem odd_props_of_regular (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T : List ℕ}
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hreg : DiskAmputatedSine085.ProperRegular (s0 G q Q n) T) :
    ∀ T' : List (ι → K), T'.Subperm (T.map (k0 q Q n)) → 3 ≤ T'.length →
      T'.length < T.length → T'.length % 2 = 1 → CayleyTrees.prop (Matrix.toBilin' G) T' ≠ 0 := by
  intro T' hT' h3 hlt _
  obtain ⟨l, hlp, hls⟩ := hT'
  obtain ⟨U, hU, rfl⟩ := List.sublist_map_iff.mp hls
  have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hU.subset hi)
  have hlen : U.length = T'.length := by rw [← hlp.length_eq, List.length_map]
  have hprop : CayleyTrees.prop (Matrix.toBilin' G) T' =
      CayleyTrees.prop (Matrix.toBilin' G) (U.map (k0 q Q n)) := by
    unfold CayleyTrees.prop CayleyTrees.total
    rw [← hlp.sum_eq]
  rw [hprop, prop_k0_eq_sA G q Q n hsymm hKnull hUb]
  exact hreg U hU (by omega) U (List.Sublist.refl U) (by omega)

/-- **Headline 2.** Under the cut `sA s₀ T = 0` and `ProperRegular s₀ T` (the regularity that 137 and
156 need), for every filling `σ` of an odd block and every anchor pair `a ≠ b ∈ T`, the frozen 246
`cayleyN2` is the local period contraction. -/
theorem cayleyN2_eq_local (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (b a : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTnd : T.Nodup) (h3 : 3 ≤ T.length) (hodd : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b)
    (hroot : DiskPeriodBG.sA (s0 G q Q n) T = 0)
    (hreg : DiskAmputatedSine085.ProperRegular (s0 G q Q n) T) (hσ : σ.Perm T) :
    cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ =
      localContraction G q Q n σ := by
  have hm3 : 3 ≤ σ.length := hσ.length_eq ▸ h3
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr hTnd
  have he := lab_injective hσnd
  have hw := lab_word σ (by omega)
  have h156 : ∀ r : List ℕ, r.Perm T →
      CayleyTrees.numer (Matrix.toBilin' G) (r.map (k0 q Q n)) =
        ActualCayleyBAS156.bgCombination (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a r := by
    intro r hr
    have hprop : CayleyTrees.prop (Matrix.toBilin' G) (T.map (k0 q Q n)) = 0 := by
      rw [prop_k0_eq_sA G q Q n hsymm hKnull hTb, hroot]
    have h := ActualCayleyBAS156.actual_cayley_BG_expansion (Matrix.toBilin' G) (k0 q Q n)
      (ChiralSoftRegular.atZero Q) n T b a hsymm hTnd h3 hodd hb ha hab hTb
      (null_k0_T G q Q n hTb hKnull) hprop (odd_props_of_regular G q Q n hsymm hKnull hTb hreg)
      (by rw [mandelstam_k0]; exact hreg) (by rw [mandelstam_k0]; exact hroot) r hr
    rwa [mandelstam_k0] at h
  have hW : DiskAmputatedSine085.ProperRegular
      (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
      (1 :: hardLabels (σ.length + 1) ++ [σ.length + 1 - 1]) := by
    rw [Nat.add_sub_cancel]
    apply BGLabelTransport144.proper_regular_pullback
    rw [hw]
    exact ActualPeriodReconstruction137.proper_regular_perm _ hσ.symm hreg
  have hR : DiskPeriodBG.sA (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
      (1 :: hardLabels (σ.length + 1) ++ [σ.length + 1 - 1]) = 0 := by
    rw [Nat.add_sub_cancel, BGLabelTransport144.sA_pullback, hw,
      DiskLeadingDuality.sA_perm _ hσ, hroot]
  have h137 : ∀ C : List ℕ, C.Perm T →
      (DiskPeriodBG.numer (s0 G q Q n) σ C).2 =
        ((columns (σ.length + 1)).map fun δ =>
          actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
              (hardLabels (σ.length + 1)) δ *
            (DiskPeriodBG.numer (s0 G q Q n) ((1 :: δ ++ [σ.length]).map (lab σ)) C).1).sum := by
    intro C hC
    obtain ⟨C', hC'p, hC'e⟩ :=
      perm_map_preimage he (hC.trans (hσ.symm.trans (List.Perm.of_eq hw.symm)))
    have h := ActualPeriodReconstruction137.actual_period_reconstruction
      (BGLabelTransport144.pullback (lab σ) (s0 G q Q n)) (σ.length + 1) (by omega)
      (hardLabels (σ.length + 1)) C' (List.mem_permutations'.mpr (List.Perm.refl _)) hW hR
      (by rw [Nat.add_sub_cancel]; exact hC'p)
    simp only [Nat.add_sub_cancel, BGLabelTransport144.numer_pullback (lab σ) he, hw, hC'e] at h
    exact h
  unfold cayleyN2 localContraction
  calc (((ActualCayleyBAS156.middle T b a).permutations').map fun γ =>
        ActualCayleyBAS156.cayleyCoefficient (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a γ *
          (DiskPeriodBG.numer (s0 G q Q n) σ (a :: γ ++ [b])).2).sum
      = (((ActualCayleyBAS156.middle T b a).permutations').map fun γ =>
          ((columns (σ.length + 1)).map fun δ =>
            ActualCayleyBAS156.cayleyCoefficient (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n)
                T b a γ *
              (actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
                  (hardLabels (σ.length + 1)) δ *
                (DiskPeriodBG.numer (s0 G q Q n) ((1 :: δ ++ [σ.length]).map (lab σ))
                  (a :: γ ++ [b])).1)).sum).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro γ hγ
        rw [h137 _ (column_perm T b a hTnd hb ha hab (List.mem_permutations'.mp hγ)),
          ← List.sum_map_mul_left]
    _ = ((columns (σ.length + 1)).map fun δ =>
          (((ActualCayleyBAS156.middle T b a).permutations').map fun γ =>
            ActualCayleyBAS156.cayleyCoefficient (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n)
                T b a γ *
              (actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
                  (hardLabels (σ.length + 1)) δ *
                (DiskPeriodBG.numer (s0 G q Q n) ((1 :: δ ++ [σ.length]).map (lab σ))
                  (a :: γ ++ [b])).1)).sum).sum :=
        HardCutRowReduction234.list_sum_comm _ _ _
    _ = ((columns (σ.length + 1)).map fun δ =>
          actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
              (hardLabels (σ.length + 1)) δ *
            ActualCayleyBAS156.bgCombination (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a
              ((1 :: δ ++ [σ.length]).map (lab σ))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro δ _
        unfold ActualCayleyBAS156.bgCombination
        rw [← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro γ _
        ring
    _ = ((columns (σ.length + 1)).map fun δ =>
          actualPeriod K (σ.length + 1) (BGLabelTransport144.pullback (lab σ) (s0 G q Q n))
              (hardLabels (σ.length + 1)) δ *
            CayleyTrees.numer (Matrix.toBilin' G)
              (((1 :: δ ++ [σ.length]).map (lab σ)).map (k0 q Q n))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro δ hδ
        rw [h156 _ (local_col_perm hσ (by omega) hδ)]

/-! ## E. The dictionary, anchor independence, the `hdict` shape, three letters -/

/-- **Headline 3 (AN2, the dictionary).** On the cut, with `ProperRegular s₀ T`, for an odd block, at
every valid filling (starting with `1` when `1 ∈ T`) and every anchor pair `a ≠ b ∈ T`:
`blockBf = cayleyN2`. -/
theorem blockBf_eq_cayleyN2 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (b a : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTnd : T.Nodup) (h3 : 3 ≤ T.length) (hodd : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b)
    (hroot : DiskPeriodBG.sA (s0 G q Q n) T = 0)
    (hreg : DiskAmputatedSine085.ProperRegular (s0 G q Q n) T) (hσ : σ.Perm T)
    (hσ1 : 1 ∈ T → σ.head? = some 1) :
    blockBf G q Q n T σ = cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ :=
  (blockBf_eq_local G q Q n hTnd h3 hσ hσ1).trans
    (cayleyN2_eq_local G q Q n b a hsymm hKnull hTnd h3 hodd hTb hb ha hab hroot hreg hσ).symm

/-- **AN3 (anchor independence).** Under the same hypotheses `cayleyN2` does not depend on the anchor
pair, on every filling (not only the valid ones). -/
theorem cayleyN2_anchor_indep (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T σ : List ℕ} (b a b' a' : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTnd : T.Nodup) (h3 : 3 ≤ T.length) (hodd : T.length % 2 = 1)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b)
    (hb' : b' ∈ T) (ha' : a' ∈ T) (hab' : a' ≠ b')
    (hroot : DiskPeriodBG.sA (s0 G q Q n) T = 0)
    (hreg : DiskAmputatedSine085.ProperRegular (s0 G q Q n) T) (hσ : σ.Perm T) :
    cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ =
      cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b' a' σ :=
  (cayleyN2_eq_local G q Q n b a hsymm hKnull hTnd h3 hodd hTb hb ha hab hroot hreg hσ).trans
    (cayleyN2_eq_local G q Q n b' a' hsymm hKnull hTnd h3 hodd hTb hb' ha' hab' hroot hreg hσ).symm

omit [CharZero K] in
/-- **223 → 085.** The endpoint genericity `HardGenericExcept … T` (every hard channel other than
`T`, of size between `2` and `n - 3`, is off shell) gives `ProperRegular s₀ T`. -/
theorem properRegular_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) {T : List ℕ} (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset) :
    DiskAmputatedSine085.ProperRegular (s0 G q Q n) T := by
  have hTle : T.length ≤ n - 2 := by
    rw [← List.toFinset_card_of_nodup hTnd]
    calc T.toFinset.card ≤ (Finset.Icc 1 (n - 2)).card :=
          Finset.card_le_card fun i hi => by
            rw [List.mem_toFinset] at hi
            exact Finset.mem_Icc.mpr (hTb i hi)
      _ = n - 2 := by simp
  intro U hU hlt V hV h2
  have hVT : V.Sublist T := hV.trans hU
  have hVnd : V.Nodup := hTnd.sublist hVT
  have hVb : ∀ i ∈ V, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hVT.subset hi)
  have hVlen : V.length ≤ U.length := hV.length_le
  have hne : V.toFinset ≠ T.toFinset := by
    intro h
    have := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hVnd, List.toFinset_card_of_nodup hTnd] at this
    omega
  rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hVb]
  have hmap : V.map (k0 q Q n) = V.map fun i => ChiralSoftRegular.atZero (q i) :=
    List.map_congr_left fun i hi => TDomainFactorisation240.k0_hard q Q (hVb i hi)
  rw [hmap]
  exact HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hVnd hVb h2
    (by omega) hne

/-- **AN3 (`hdict`, task AG's binder list).** With 242's endpoint hypotheses (`hTcut`,
`HardGenericExcept`), for every anchor pair `a ≠ b ∈ T`, the dictionary holds at every valid filling.
For an anchored block the restriction `σ.head? = some 1` cannot be dropped (AN0 witness:
`n = 8`, `T = [1, 3, 5]`, `σ = [3, 1, 5]` gives `blockBf σ = 0 ≠ cayleyN2 σ`). -/
theorem hdict_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b a : ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : T.length % 2 = 1) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b) :
    ∀ σ, σ.Perm T → (1 ∈ T → σ.head? = some 1) →
      blockBf G q Q n T σ = cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ := by
  intro σ hσ hσ1
  have hroot : DiskPeriodBG.sA (s0 G q Q n) T = 0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  exact blockBf_eq_cayleyN2 G q Q n b a hsymm hKnull hTnd hT3 hTodd hTb hb ha hab hroot
    (properRegular_of_hard G q Q n hTnd hTb hsymm hKnull hhard) hσ hσ1

/-- **AN3 (`hdict`, literal AG shape, interior blocks).** For `1 ∉ T` the dictionary holds at every
filling `σ.Perm T` — exactly task AG's named hypothesis `hdict`. -/
theorem hdict_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b a : ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : T.length % 2 = 1) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b) (h1 : 1 ∉ T) :
    ∀ σ, σ.Perm T →
      blockBf G q Q n T σ = cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ :=
  fun σ hσ => hdict_of_hard G q Q n T b a hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut hb ha hab σ
    hσ (fun h => absurd h h1)

/-- **AN1 (three letters).** At every valid filling of a three-letter block, `blockBf` is 240's
diagonal constant `e3 s₀ a₁ a₂ a₃`. No cut hypothesis is needed. -/
theorem blockBf_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) {a₁ a₂ a₃ : ℕ} (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    {σ : List ℕ} (hσ : σ.Perm [a₁, a₂, a₃]) (hσ1 : 1 ∈ [a₁, a₂, a₃] → σ.head? = some 1) :
    blockBf G q Q n [a₁, a₂, a₃] σ = HardCutRowReduction234.e3 (s0 G q Q n) a₁ a₂ a₃ := by
  rw [blockBf_eq_local G q Q n hTnd (by simp) hσ hσ1]
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, σ = [x, y, z] :=
    List.length_eq_three.mp (by simpa using hσ.length_eq)
  have hs := TDomainFactorisation240.s0_symm G q Q n hsymm
  have hnum := TDomainFactorisation240.numer_block G q Q hsymm hKnull hTb hσ
  have hh : hardLabels ([x, y, z].length + 1) = [2] := rfl
  have hcol : columns ([x, y, z].length + 1) = [[2]] := by
    unfold columns
    rw [hh]
    rfl
  have hl1 : lab [x, y, z] 1 = x := by
    rw [lab_of_le (by simp) (by simp)]
    rfl
  have hl2 : lab [x, y, z] 2 = y := by
    rw [lab_of_le (by simp) (by simp)]
    rfl
  have hl3 : lab [x, y, z] [x, y, z].length = z := by
    rw [lab_of_le (by simp) (by simp)]
    rfl
  have hw := lab_word [x, y, z] (by simp)
  rw [hh] at hw
  have hper : actualPeriod K ([x, y, z].length + 1)
      (BGLabelTransport144.pullback (lab [x, y, z]) (s0 G q Q n)) (hardLabels ([x, y, z].length + 1))
        [2] = -(DiskPeriodBG.sp (s0 G q Q n) y z * DiskPeriodBG.sp (s0 G q Q n) y x) := by
    rw [local_period_eq_Pv _ _ (by rw [hcol]; exact List.mem_singleton_self _), hh]
    unfold Pv Bv
    rw [Cv_one, splitSum_cons, splitSum_nil]
    unfold kd
    rw [lr_one, if_pos rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      BGLabelTransport144.sp_pullback, hl1, hl2, hl3]
    ring
  have he3 := TDomainFactorisation240.BlockAlgebra.e3_perm (s0 G q Q n) hs
    (List.mem_permutations'.mpr hσ)
  have hg0 : [x, y, z].getD 0 0 = x := rfl
  have hg2 : [x, y, z].getD 2 0 = z := rfl
  unfold localContraction
  rw [hcol, List.map_singleton, List.sum_singleton, hper, hw, hnum]
  unfold TDomainFactorisation240.blockNumer3 HardCutRowReduction234.e3
  rw [hg0, hg2, he3]
  rw [TDomainFactorisation240.sp_of_symm _ hs]
  rw [hs y x]
  ring

end

/-! ## F. The dictionary on the fillings of a contracted word (task AG's use site) -/

section

open DiskKernelRows HardCutResidueFormula229 FunctionalRowDefs246

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Every filling of a contracted word of an anchored block starts with the anchor `1`: the column
word `1 :: r ++ [n - 1]` contains `1` only in front. -/
theorem head_of_blockPerms {n : ℕ} {T : List ℕ} {c : List ℕ × List ℕ} {τ : List ℕ}
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T)
    (hτ : τ ∈ HardCutRowReduction234.blockPerms n T c) : τ.head? = some 1 := by
  obtain ⟨hp, r, hr, hw⟩ := HardCutRowReduction234.mem_blockPerms.mp hτ
  have h1τ : 1 ∈ τ := hp.symm.subset h1
  have hn : 1 ≤ n - 2 := (hTb 1 h1).2
  have h1r : 1 ∉ r := by
    intro h
    have h' := (List.mem_permutations'.mp hr).subset h
    unfold hardLabels at h'
    rw [List.mem_range'_1] at h'
    omega
  have hne : 1 ∉ r ++ [n - 1] := by
    intro h
    rw [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact h1r h
    · omega
  rcases hc : c.1 with _ | ⟨x, L⟩
  · rw [hc, List.nil_append] at hw
    obtain ⟨y, τ', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h1τ)
    simp only [List.cons_append, List.cons.injEq] at hw
    simp only [List.head?_cons, hw.1]
  · rw [hc] at hw
    simp only [List.cons_append, List.cons.injEq] at hw
    have hmem : 1 ∈ L ++ τ ++ c.2 := List.mem_append_left _ (List.mem_append_right _ h1τ)
    rw [hw.2] at hmem
    exact absurd hmem hne

/-- **AN3 (`hdict` at the use site).** On the fillings `blockPerms n T c` of any contracted word —
the only fillings at which task AG's `HardCutRowZeroFun` evaluates the diagonal function — the
dictionary holds for interior and anchored blocks alike. -/
theorem hdict_blockPerms (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b a : ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : T.length % 2 = 1) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b) (c : List ℕ × List ℕ) :
    ∀ σ ∈ HardCutRowReduction234.blockPerms n T c,
      blockBf G q Q n T σ = cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ :=
  fun σ hσ => hdict_of_hard G q Q n T b a hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut hb ha hab σ
    (HardCutRowReduction234.mem_blockPerms.mp hσ).1 (fun h1 => head_of_blockPerms hTb h1 hσ)

omit [CharZero K] in
/-- `HardCutRowZeroFun` only reads the diagonal function on `blockPerms n T c`. -/
theorem hardCutRowZeroFun_congr (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (c : List ℕ × List ℕ) {bf bf' : List ℕ → K}
    (h : ∀ σ ∈ HardCutRowReduction234.blockPerms n T c, bf σ = bf' σ) :
    HardCutRowZeroFun G q Q n T bf c ↔ HardCutRowZeroFun G q Q n T bf' c := by
  unfold HardCutRowZeroFun
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [h σ hσ]

/-- **AN3 (task AG's reduction, discharged).** Under 242's endpoint hypotheses the functional N4
row for the recursion-side `blockBf` is equivalent to the one for the BG-side `cayleyN2`, for every
contracted word `c` and every anchor pair `a ≠ b ∈ T`, interior and anchored blocks alike. -/
theorem hardCutRowZeroFun_blockBf_iff (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (b a : ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : T.length % 2 = 1) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hb : b ∈ T) (ha : a ∈ T) (hab : a ≠ b) (c : List ℕ × List ℕ) :
    HardCutRowZeroFun G q Q n T (blockBf G q Q n T) c ↔
      HardCutRowZeroFun G q Q n T (cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a) c :=
  hardCutRowZeroFun_congr G q Q n T c
    (hdict_blockPerms G q Q n T b a hTnd hTb hTodd hT3 hsymm hKnull hhard hTcut hb ha hab c)

end

end

end YMEYM.BlockDiagonalDictionary252
