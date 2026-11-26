import YMEYM.DotsCorrectionOffDiagonal

/-!
# 258 (helper, task AV) — the diagonal companion of `Cv_off` (S2) and the terminal diagonal

Pure field algebra of the 240 division-free recursion (`linearRec`, `Bv`, `Cv`) for a block `T` with
`1 ∉ T` behind a common block-free prefix `X` of the row and the column word. No kinematics, no
genericity, no BG residue.

* `colTable`, `AnchorColumnIndependence`: the two definitions shared with task AU (component 257),
  copied verbatim from the packets `task-AU-257.md` / `task-AV-258.md`.
* AV1: `linearRec_prefix` (item 1), `Bv_prefix` (item 2), `Cv_prefix` (item 3 = S2).
* The terminal diagonal for an arbitrary table and block weight: `C_end_diag_col` (unconditional,
  anchor column `x ↦ wt t x (P.map g)`) and `C_end_diag_of_P4` (anchor column `0`, from
  `AnchorColumnIndependence`, i.e. a reduction to P4).
* `colTable_sp_zero`: `colTable (sp s) T 0 = FunctionalRowDefs246.blockTable s T`.

Theorem 1 of the paper remains OPEN. Author-side development, not accepted. No paper statement is
proved.
-/

set_option autoImplicit false

namespace YMEYM.InteriorDiagonalAlgebra258

noncomputable section

open DiskTwoCurrentLinear TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral

variable {K : Type*} [Field K]

/-! ### A. The shared definitions (verbatim from the packets) -/

/-- The block table with anchor column `c` (`1 ∉ T`): block entries of `t`, the anchor slot `(x, 1)`
replaced by `c x`, zero elsewhere. -/
def colTable (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) (i j : ℕ) : K :=
  if i ∈ T ∧ j ∈ T then t i j else if i ∈ T ∧ j = 1 then c i else if i = 1 ∧ j ∈ T then c j else 0

/-- **(P4), task AU's target.** The weighted block correction does not depend on the anchor
column. Used here only as the hypothesis `hP4` of theorems reported as reductions. -/
def AnchorColumnIndependence (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K) : Prop :=
  ∀ (c : ℕ → K) (σ : List ℕ), σ.Perm T →
    WS T f (fun τ => Cv (colTable t T c) σ τ) = WS T f (fun τ => Cv (colTable t T 0) σ τ)

/-! ### B. Elementary facts about `colTable` -/

theorem colTable_block (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) {i j : ℕ} (hi : i ∈ T)
    (hj : j ∈ T) : colTable t T c i j = t i j := by
  simp [colTable, hi, hj]

theorem colTable_anchor (t : ℕ → ℕ → K) {T : List ℕ} (c : ℕ → K) (h1 : 1 ∉ T) {i : ℕ}
    (hi : i ∈ T) : colTable t T c i 1 = c i := by
  simp [colTable, hi, h1]

theorem wt_eq (t : ℕ → ℕ → K) (x : ℕ) (U : List ℕ) : wt t x U = t x 1 + (U.map (t x)).sum := by
  simp [wt]

/-- The singleton-source weight of a block letter against block letters: the prefix `X` moves into
the anchor column. -/
theorem wt_colTable (t : ℕ → ℕ → K) {T : List ℕ} (h1 : 1 ∉ T) (X : List ℕ) {b : ℕ} (hb : b ∈ T)
    {A : List ℕ} (hA : ∀ x ∈ A, x ∈ T) :
    wt (colTable t T (fun x => wt t x X)) b A = wt t b (X ++ A) := by
  have hmap : A.map (colTable t T (fun x => wt t x X) b) = A.map (t b) :=
    List.map_congr_left fun a ha => colTable_block t T _ hb (hA a ha)
  rw [wt_eq (colTable t T fun x => wt t x X) b A, hmap, colTable_anchor t _ h1 hb,
    wt_eq t b (X ++ A), wt_eq t b X, List.map_append, List.sum_append]
  ring

theorem kd_colTable (t : ℕ → ℕ → K) {T : List ℕ} (c : ℕ → K) {a : ℕ} (ha : a ∈ T)
    {V : List ℕ} (hV : ∀ x ∈ V, x ∈ T) : kd (colTable t T c) a V = kd t a V := by
  unfold kd
  congr 1
  exact List.map_congr_left fun i hi => colTable_block t T c (hV i hi) ha

/-! ### C. AV1: the recursion behind a common block-free prefix -/

/-- **AV1, item 1.** Behind a common block-free prefix `X` of the first word and the column word,
the 079 recursion against block letters is the recursion of the block table whose anchor column is
`x ↦ wt t x X`. -/
theorem linearRec_prefix (t : ℕ → ℕ → K) {T X : List ℕ} (h1 : 1 ∉ T) (hX : ∀ u ∈ X, u ∉ T) :
    ∀ B A₁ A₂ : List ℕ, (∀ x ∈ A₁, x ∈ T) → (∀ x ∈ A₂, x ∈ T) → (∀ x ∈ B, x ∈ T) →
      B.length = A₁.length + A₂.length →
      linearRec t (X ++ A₁) A₂ (X ++ B) =
        linearRec (colTable t T (fun x => wt t x X)) A₁ A₂ B := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro A₁ A₂ _ _ _ hl
    have hA₁ : A₁ = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    have hA₂ : A₂ = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    subst hA₁
    subst hA₂
    rw [List.append_nil, L_nil_V, L_nil_V]
  | append_singleton B b ih =>
    intro A₁ A₂ hA₁ hA₂ hB hl
    have hbT : b ∈ T := hB b (by simp)
    have hbX : b ∉ X := fun m => hX b m hbT
    have hB' : ∀ x ∈ B, x ∈ T := fun x hx => hB x (by simp [hx])
    simp only [List.length_append, List.length_singleton] at hl
    rw [← List.append_assoc, L_snoc, L_snoc]
    have e1 : (if (X ++ A₁).getLast? = some b then
        linearRec t (X ++ A₁).dropLast A₂ (X ++ B) else 0) =
        (if A₁.getLast? = some b then
          linearRec (colTable t T (fun x => wt t x X)) A₁.dropLast A₂ B else 0) := by
      cases A₁ using List.reverseRecOn with
      | nil =>
        rw [List.append_nil, ite_eq_right (getLast_ne_of_not_mem hbX),
          ite_eq_right (by simp)]
      | append_singleton A₀ a _ =>
        rw [← List.append_assoc, List.getLast?_concat, List.getLast?_concat,
          List.dropLast_concat, List.dropLast_concat]
        by_cases hab : a = b
        · subst hab
          have hA₀ : ∀ x ∈ A₀, x ∈ T := fun x hx => hA₁ x (by simp [hx])
          simp only [List.length_append, List.length_singleton] at hl
          rw [ite_eq_left rfl, ite_eq_left rfl,
            ih A₀ A₂ hA₀ hA₂ hB' (by omega)]
        · rw [ite_eq_right (fun e => hab (Option.some.inj e)),
            ite_eq_right (fun e => hab (Option.some.inj e))]
    have e2 : (if A₂.getLast? = some b then
        linearRec t (X ++ A₁) A₂.dropLast (X ++ B) else 0) =
        (if A₂.getLast? = some b then
          linearRec (colTable t T (fun x => wt t x X)) A₁ A₂.dropLast B else 0) := by
      by_cases h : A₂.getLast? = some b
      · have hne : A₂ ≠ [] := by
          rintro rfl
          simp at h
        have hlen := List.length_pos_iff.mpr hne
        rw [ite_eq_left h, ite_eq_left h,
          ih A₁ A₂.dropLast hA₁ (fun x hx => hA₂ x (List.dropLast_subset _ hx)) hB'
            (by rw [List.length_dropLast]; omega)]
      · rw [ite_eq_right h, ite_eq_right h]
    have e3 : (if A₂.head? = some b then
        linearRec t (X ++ A₁) A₂.tail (X ++ B) else 0) =
        (if A₂.head? = some b then
          linearRec (colTable t T (fun x => wt t x X)) A₁ A₂.tail B else 0) := by
      by_cases h : A₂.head? = some b
      · have hne : A₂ ≠ [] := by
          rintro rfl
          simp at h
        have hlen := List.length_pos_iff.mpr hne
        rw [ite_eq_left h, ite_eq_left h,
          ih A₁ A₂.tail hA₁ (fun x hx => hA₂ x (List.mem_of_mem_tail hx)) hB'
            (by rw [List.length_tail]; omega)]
      · rw [ite_eq_right h, ite_eq_right h]
    have e4 : (if A₂ = [b] ∧ X ++ A₁ = X ++ B then wt t b (X ++ A₁) else 0) =
        (if A₂ = [b] ∧ A₁ = B then wt (colTable t T (fun x => wt t x X)) b A₁ else 0) := by
      by_cases h : A₂ = [b] ∧ A₁ = B
      · rw [ite_eq_left ⟨h.1, by rw [h.2]⟩, ite_eq_left h, wt_colTable t h1 X hbT hA₁]
      · rw [ite_eq_right (fun h' => h ⟨h'.1, List.append_cancel_left h'.2⟩), ite_eq_right h]
    rw [e1, e2, e3, e4]

/-- **AV1, item 2.** The first-word boundary sum behind a common block-free prefix: the splits inside
`X` survive only on the diagonal (`cf_Vr`), the splits of the block move to the block table with
anchor column `x ↦ wt t x X` (item 1). -/
theorem Bv_prefix (t : ℕ → ℕ → K) {T X : List ℕ} (h1 : 1 ∉ T) (hX : ∀ u ∈ X, u ∉ T)
    {a : ℕ} (ha : a ∈ T) {A B : List ℕ} (hA : ∀ x ∈ A, x ∈ T) (hB : ∀ x ∈ B, x ∈ T)
    (hl : A.length = B.length) :
    Bv t a (X ++ A) (X ++ B) =
      (if A = B then Bv t a X X + kd t a A * splitSum (fun U V => linearRec t U V X) X
        else 0) +
        Bv (colTable t T (fun x => wt t x X)) a A B := by
  unfold Bv
  rw [splitSum_append]
  have hfr : ∀ U V : List ℕ, U ++ V = X → ∀ r ∈ B, r ∉ U ∧ V.head? ≠ some r := by
    intro U V hUV r hr
    refine ⟨fun m => hX r (hUV ▸ List.mem_append_left _ m) (hB r hr), fun e => ?_⟩
    exact hX r (hUV ▸ List.mem_append_right _ (List.mem_of_head? e)) (hB r hr)
  have h1' : splitSum (fun U V => kd t a (V ++ A) * linearRec t U (V ++ A) (X ++ B)) X =
      if A = B then splitSum (fun U V => kd t a V * linearRec t U V X) X +
        kd t a A * splitSum (fun U V => linearRec t U V X) X else 0 := by
    by_cases hAB : A = B
    · rw [ite_eq_left hAB, ← splitSum_mul, ← splitSum_add]
      apply splitSum_congr
      intro U V hUV hV
      rw [cf_Vr t U V X hV B A hl (hfr U V hUV), ite_eq_left hAB, kd_append]
      ring
    · rw [ite_eq_right hAB, ← splitSum_zero X]
      apply splitSum_congr
      intro U V hUV hV
      rw [cf_Vr t U V X hV B A hl (hfr U V hUV), ite_eq_right hAB, mul_zero]
  have h2 : splitSum (fun U V => kd t a V * linearRec t (X ++ U) V (X ++ B)) A =
      splitSum (fun U V => kd (colTable t T (fun x => wt t x X)) a V *
        linearRec (colTable t T (fun x => wt t x X)) U V B) A := by
    apply splitSum_congr
    intro U V hUV _
    have hU : ∀ x ∈ U, x ∈ T := fun x hx => hA x (hUV ▸ List.mem_append_left _ hx)
    have hV : ∀ x ∈ V, x ∈ T := fun x hx => hA x (hUV ▸ List.mem_append_right _ hx)
    rw [kd_colTable t _ ha hV, linearRec_prefix t h1 hX B U V hU hV hB
      (by rw [← hl, ← hUV, List.length_append])]
  rw [h1', h2]

/-- **AV1, item 3 (S2): the diagonal companion of `Cv_off`.** Behind a common block-free prefix `X`,
the correction splits into a diagonal prefix part and the correction of the block table with
anchor column `x ↦ wt t x X`. Any table, no relation. -/
theorem Cv_prefix (t : ℕ → ℕ → K) {T X : List ℕ} (h1 : 1 ∉ T) (hX : ∀ u ∈ X, u ∉ T) :
    ∀ B A : List ℕ, (∀ x ∈ A, x ∈ T) → (∀ x ∈ B, x ∈ T) → A.length = B.length →
      Cv t (X ++ A) (X ++ B) =
        (if A = B then Cv t X X - (A.map fun y => Bv t y X X).sum -
          pairSum t A * splitSum (fun U V => linearRec t U V X) X else 0) +
          Cv (colTable t T (fun x => wt t x X)) A B := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro A _ _ hl
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hA
    simp [pairSum, Cv_nil_row]
  | append_singleton B b ih =>
    intro A hA hB hl
    cases A using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton A a _ =>
      have hA' : ∀ x ∈ A, x ∈ T := fun x hx => hA x (by simp [hx])
      have hB' : ∀ x ∈ B, x ∈ T := fun x hx => hB x (by simp [hx])
      have hl' : A.length = B.length := by simpa using hl
      have hbT : b ∈ T := hB b (by simp)
      rw [← List.append_assoc, ← List.append_assoc, Cv_snoc t (X ++ A) (X ++ B) a b,
        Cv_snoc (colTable t T (fun x => wt t x X)) A B a b, ih A hA' hB' hl',
        Bv_prefix t h1 hX hbT hA' hB' hl']
      simp only [snoc_inj]
      by_cases hab : a = b
      · subst hab
        by_cases h : A = B
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩,
            ite_eq_left rfl, List.map_append, List.sum_append, pairSum_snoc]
          simp only [List.map_singleton, List.sum_singleton]
          ring
        · rw [ite_eq_left rfl, ite_eq_right h, ite_eq_right h, ite_eq_right (fun e => h e.1),
            ite_eq_left rfl]
          ring
      · rw [ite_eq_right hab, ite_eq_right (fun e => hab e.2), ite_eq_right hab]
        ring

/-! ### D. The terminal diagonal for an arbitrary table and block weight -/

section

variable {g : ℕ → ℕ} {κ : ℕ}

/-- **Terminal diagonal, unconditional form.** For a row and a column with the same block-free
prefix `P` and the marker at the end, on the block cut `pairSum t σ = 0`: the weighted correction is
the collapsed correction plus the weighted correction of the block table whose anchor column is
`x ↦ wt t x (P.map g)`. Any table, any block weight. -/
theorem C_end_diag_col (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (h1 : 1 ∉ T) (hσ : σ.Perm T)
    (GG : GoodB g κ T) (hcut : pairSum t σ = 0) (P : List ℕ) (hP : κ ∉ P) :
    WS T f (fun τ => Cv t (E g κ σ (P ++ [κ])) (E g κ τ (P ++ [κ]))) =
      f σ * Cv (ctab t g κ σ) (P ++ [κ]) (P ++ [κ]) +
        WS T f (fun τ => Cv (colTable t T (fun x => wt t x (P.map g))) σ τ) := by
  have hσne : σ ≠ [] := by
    intro h
    subst σ
    exact hTne (by simpa using hσ.symm)
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil T hTne
  have G := GG.toGood hr
  have hX : ∀ u ∈ P.map g, u ∉ T := fun u hu huT => GG.free hP huT hu
  have hword := WS_congr T f
    (fun τ => Cv t (P.map g ++ σ) (P.map g ++ τ))
    (fun τ => (if σ = τ then Cv t (P.map g) (P.map g) -
      (σ.map fun y => Bv t y (P.map g) (P.map g)).sum else 0) +
        Cv (colTable t T (fun x => wt t x (P.map g))) σ τ) (by
        intro τ hτ
        rw [Cv_prefix t h1 hX τ σ (fun a ha => hσ.subset ha) (fun a ha => hτ.subset ha)
          (hσ.length_eq.trans hτ.length_eq.symm), hcut, zero_mul, sub_zero])
  simp only [E_snoc_k_free _ hP]
  rw [hword, WS_add, WS_point T f hTnd hσ, Cv_snoc, ite_eq_left rfl,
    Cv_free t σ G P P hP hP, Bv_free_kB t GG hσne (fun a ha => hσ.subset ha) hP hP]
  ring

/-- **Terminal diagonal, reduction to P4.** As `C_end_diag_col`, with the anchor column set to zero
by `AnchorColumnIndependence` (task AU's target, the only non-structural hypothesis). -/
theorem C_end_diag_of_P4 (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (h1 : 1 ∉ T) (hσ : σ.Perm T)
    (GG : GoodB g κ T) (hcut : pairSum t σ = 0) (P : List ℕ) (hP : κ ∉ P)
    (hP4 : AnchorColumnIndependence t T f) :
    WS T f (fun τ => Cv t (E g κ σ (P ++ [κ])) (E g κ τ (P ++ [κ]))) =
      f σ * Cv (ctab t g κ σ) (P ++ [κ]) (P ++ [κ]) +
        WS T f (fun τ => Cv (colTable t T 0) σ τ) := by
  rw [C_end_diag_col t T σ f hTnd hTne h1 hσ GG hcut P hP, hP4 _ σ hσ]

end

/-! ### E. The zero anchor column is the frozen block table -/

theorem colTable_sp_zero (s : ℕ → ℕ → K) (T : List ℕ) :
    colTable (DiskPeriodBG.sp s) T 0 = FunctionalRowDefs246.blockTable s T := by
  funext i j
  by_cases h : i ∈ T ∧ j ∈ T
  · rw [FunctionalRowDefs246.blockTable_of_mem s h.1 h.2, colTable_block _ T _ h.1 h.2]
  · rw [FunctionalRowDefs246.blockTable_of_not_mem s h]
    simp only [colTable, h, ite_false, Pi.zero_apply, ite_self]

end

end YMEYM.InteriorDiagonalAlgebra258
