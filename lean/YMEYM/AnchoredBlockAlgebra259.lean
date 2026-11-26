import YMEYM.DotsWeightedBoundary

/-!
# 259 (helper) — block algebra of an anchored block of any length

Pure commutative algebra of the division-free 079/081 recursion (240 `BlockAlgebra`: `linearRec`,
`Bv`, `Cv`, `Pv`) for a block containing the anchor `1`. The anchor of 079 `linearRec` is implicit
(`wt t x U = t x 1 + Σ_{u ∈ U} t x u`); the rest `σh` of the row filling `1 :: σh` sits at the
front of the row word, the column filling `1 :: π` contributes `π` at the front of the column word,
and all remaining letters are images `B.map g`, `D.map g` of lower letters under a letter map `g`
that is injective off `1` and avoids the block.

* `ALgen` (general-length 240 `AL`): the upper recursion is the collapsed lower recursion when
  `π = σh` and vanishes otherwise.
* `Bv_anch_gen` (general-length 240 `Bv_anch`): the upper boundary sum is the block-local straddle
  sum (only when `B = D`) plus the collapsed boundary sum (only when `π = σh`).
* `WB_anch`, `WC_anch`, `WP_anch`: the weighted boundary/correction/period transports with the
  block-local straddle sums as an explicit input `hstr` (**internal reduction lemmas**; the actual
  theorems of `AnchoredTailGluing259` discharge `hstr` from the raw kinematic hypotheses).

No kinematics and no genericity appear here. Theorem 1 of the paper remains OPEN. Author-side
development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.AnchoredBlockAlgebra259

noncomputable section

open DiskTwoCurrentLinear
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral

variable {K : Type*} [Field K] {g : ℕ → ℕ}

/-! ### A. One recursion step (general length) -/

theorem an_t1_gen (t : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    {σh : List ℕ} (hgS : ∀ i, i ≠ 1 → g i ∉ σh) {U : List ℕ} (hU : 1 ∉ U) {d : ℕ} (hd : d ≠ 1)
    (W D : List ℕ) :
    (if (σh ++ U.map g).getLast? = some (g d) then
        linearRec t (σh ++ U.map g).dropLast W D else 0) =
      if U.getLast? = some d then linearRec t (σh ++ U.dropLast.map g) W D else 0 := by
  cases U using List.reverseRecOn with
  | nil =>
    have h : (σh ++ List.map g []).getLast? ≠ some (g d) := by
      rw [List.map_nil, List.append_nil]
      exact fun e => hgS d hd (List.mem_of_getLast? e)
    rw [if_neg h, if_neg (by simp)]
  | append_singleton U u _ =>
    have hu : u ≠ 1 := fun e => hU (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hiff : g u = g d ↔ u = d := ⟨hg u d hu hd, fun e => e ▸ rfl⟩
    rw [show σh ++ (U ++ [u]).map g = (σh ++ U.map g) ++ [g u] by simp,
      List.getLast?_concat, List.dropLast_concat, List.getLast?_concat, List.dropLast_concat]
    simp only [Option.some.injEq, hiff]

theorem an_t4_gen (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) {σh U V D π : List ℕ}
    (hU : 1 ∉ U) (hV : 1 ∉ V) (hD : 1 ∉ D) {d : ℕ} (hd : d ≠ 1)
    (hπ : π.length = σh.length) (w : K) :
    (if V.map g = [g d] ∧ σh ++ U.map g = π ++ D.map g then w else 0) =
      if π = σh then (if V = [d] ∧ U = D then w else 0) else 0 := by
  have h1 : V.map g = [g d] ↔ V = [d] := by
    constructor
    · intro h
      exact an_map_inj hg hV (by simp only [List.mem_singleton]; exact fun e => hd e.symm)
        (by simpa using h)
    · rintro rfl
      rfl
  have h2 : σh ++ U.map g = π ++ D.map g ↔ π = σh ∧ U = D := by
    constructor
    · intro h
      obtain ⟨e1, e2⟩ := List.append_inj h hπ.symm
      exact ⟨e1.symm, an_map_inj hg hU hD e2⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [h1, h2]
  by_cases hp : π = σh <;> simp [hp]

theorem an_wt_gen (t c : ℕ → ℕ → K) {σh : List ℕ}
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum) {U : List ℕ}
    (hU : 1 ∉ U) {d : ℕ} (hd : d ≠ 1) : wt t (g d) (σh ++ U.map g) = wt c d U := by
  unfold wt
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
  rw [hc1 d hd]
  have hs : (U.map (c d)).sum = (U.map (t (g d) ∘ g)).sum := by
    congr 1
    exact List.map_congr_left fun u hu => hc d u hd (fun e => hU (e ▸ hu))
  rw [hs]
  ring

/-! ### B. The anchored recursion and the anchored boundary sum, any block length -/

/-- **Anchored recursion (general length).** With the rest `σh` of the anchored row filling at the
front of the row word, the upper recursion against a column starting with `π` (`|π| = |σh|`) is
the collapsed lower recursion when `π = σh` and vanishes otherwise. -/
theorem ALgen (t c : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    {σh : List ℕ} (hgS : ∀ i, i ≠ 1 → g i ∉ σh)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum) {π : List ℕ}
    (hπ : π.length = σh.length) (D : List ℕ) :
    ∀ U V : List ℕ, 1 ∉ U → 1 ∉ V → 1 ∉ D →
      linearRec t (σh ++ U.map g) (V.map g) (π ++ D.map g) =
        if π = σh then linearRec c U V D else 0 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro U V _ _ _
    have h0 : linearRec c U V [] = 0 := rfl
    rw [h0, ite_self, List.map_nil, List.append_nil]
    by_cases hV : V = []
    · rw [hV, List.map_nil, L_nil_V]
    · have := List.length_pos_iff.mpr hV
      exact L_len t π _ _ (by
        simp only [List.length_append, List.length_map, hπ]
        omega)
  | append_singleton D d ih =>
    intro U V hU hV hD
    have hd : d ≠ 1 := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    have hU1 : 1 ∉ U.dropLast := fun h => hU (List.dropLast_subset _ h)
    have hV1 : 1 ∉ V.dropLast := fun h => hV (List.dropLast_subset _ h)
    have hV2 : 1 ∉ V.tail := fun h => hV (List.mem_of_mem_tail h)
    rw [List.map_append, List.map_singleton, ← List.append_assoc, L_snoc, L_snoc,
      an_t1_gen t hg hgS hU hd, an_t2 t hg hV hd, an_t3 t hg hV hd,
      an_t4_gen hg hU hV hD' hd hπ, an_wt_gen t c hc hc1 hU hd,
      ih _ _ hU1 hV hD', ih _ _ hU hV1 hD', ih _ _ hU hV2 hD']
    split_ifs <;> ring

/-- **Anchored boundary sum (general length).** The splits of the row word inside `σh` give the
block-local straddle sum (present only when the external words agree, 240 `AS`); the splits inside
`B.map g` give the collapsed boundary sum (present only when `π = σh`, `ALgen`). -/
theorem Bv_anch_gen (t c : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    {σh : List ℕ} (hgS : ∀ i, i ≠ 1 → g i ∉ σh)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum) {π : List ℕ}
    (hπ : π.length = σh.length) {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    Bv t (g e) (σh ++ B.map g) (π ++ D.map g) =
      (if B = D then
          splitSum (fun P S => kd t (g e) (S ++ B.map g) * linearRec t P S π) σh else 0) +
        if π = σh then Bv c e B D else 0 := by
  have hstr : splitSum (fun U V => kd t (g e) (V ++ B.map g) *
      linearRec t U (V ++ B.map g) (π ++ D.map g)) σh =
      if B = D then
        splitSum (fun P S => kd t (g e) (S ++ B.map g) * linearRec t P S π) σh else 0 := by
    have hAS : ∀ P S : List ℕ, P ++ S = σh → S ≠ [] →
        linearRec t P (S ++ B.map g) (π ++ D.map g) = if B = D then linearRec t P S π else 0 := by
      intro P S hPS hS
      have hP' : ∀ i, i ≠ 1 → g i ∉ P := fun i hi m => hgS i hi (hPS ▸ List.mem_append_left _ m)
      have hS' : ∀ i, i ≠ 1 → g i ∉ S := fun i hi m => hgS i hi (hPS ▸ List.mem_append_right _ m)
      have hlen : P.length + S.length = π.length := by rw [hπ, ← hPS, List.length_append]
      exact AS t hg hP' hS' hS hlen D B hB hD
    by_cases hBD : B = D
    · rw [if_pos hBD]
      apply splitSum_congr
      intro P S hPS hS
      rw [hAS P S hPS hS, if_pos hBD]
    · rw [if_neg hBD]
      refine (splitSum_congr σh _ (fun _ _ => (0 : K)) ?_).trans (splitSum_zero σh)
      intro P S hPS hS
      rw [hAS P S hPS hS, if_neg hBD, mul_zero]
  have hreg : splitSum (fun U V => kd t (g e) (V.map g) *
      linearRec t (σh ++ U.map g) (V.map g) (π ++ D.map g)) B =
      if π = σh then Bv c e B D else 0 := by
    by_cases hp : π = σh
    · rw [if_pos hp]
      unfold Bv
      apply splitSum_congr
      intro U V hUV _
      have hU : 1 ∉ U := fun h => hB (hUV ▸ List.mem_append_left _ h)
      have hV : 1 ∉ V := fun h => hB (hUV ▸ List.mem_append_right _ h)
      rw [ALgen t c hg hgS hc hc1 hπ D U V hU hV hD, if_pos hp, an_kd t c hc hV he]
    · rw [if_neg hp]
      refine (splitSum_congr B _ (fun _ _ => (0 : K)) ?_).trans (splitSum_zero B)
      intro U V hUV _
      have hU : 1 ∉ U := fun h => hB (hUV ▸ List.mem_append_left _ h)
      have hV : 1 ∉ V := fun h => hB (hUV ▸ List.mem_append_right _ h)
      rw [ALgen t c hg hgS hc hc1 hπ D U V hU hV hD, if_neg hp, mul_zero]
  unfold Bv
  rw [splitSum_append, splitSum_map]
  unfold Bv at hreg
  rw [hstr, hreg]

/-! ### C. Weighted transports (internal reduction lemmas; `hstr` is discharged downstream) -/

theorem WS_point_right (Th : List ℕ) (f : List ℕ → K) (hTh : Th.Nodup) {σh : List ℕ}
    (hσ : σh.Perm Th) (x : K) :
    WS Th f (fun π => if π = σh then x else 0) = f σh * x := by
  rw [WS_congr Th f _ (fun π => if σh = π then x else 0)
    (fun π _ => if_congr eq_comm rfl rfl), WS_point Th f hTh hσ x, mul_comm]

/-- **Weighted anchored boundary transport** (reduction form: the block-local straddle sums are the
input `hstr`). -/
theorem WB_anch (t c : ℕ → ℕ → K) (f : List ℕ → K) {Th σh : List ℕ} (hTh : Th.Nodup)
    (hσ : σh.Perm Th) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgT : ∀ i, i ≠ 1 → g i ∉ Th)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum)
    (hstr : ∀ P S : List ℕ, P ++ S = σh → S ≠ [] → WS Th f (fun π => linearRec t P S π) = 0)
    {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    WS Th f (fun π => Bv t (g e) (σh ++ B.map g) (π ++ D.map g)) = f σh * Bv c e B D := by
  have hgS : ∀ i, i ≠ 1 → g i ∉ σh := fun i hi m => hgT i hi (hσ.subset m)
  rw [WS_congr Th f _ (fun π => (if B = D then
      splitSum (fun P S => kd t (g e) (S ++ B.map g) * linearRec t P S π) σh else 0) +
        if π = σh then Bv c e B D else 0)
    (fun π hπ => Bv_anch_gen t c hg hgS hc hc1 (hπ.length_eq.trans hσ.length_eq.symm) hB hD he)]
  rw [WS_add, WS_ite, WS_point_right Th f hTh hσ]
  have hz : WS Th f (fun π =>
      splitSum (fun P S => kd t (g e) (S ++ B.map g) * linearRec t P S π) σh) = 0 := by
    rw [DotsWeightedBoundary.WS_splitSum Th f σh
      (fun π P S => kd t (g e) (S ++ B.map g) * linearRec t P S π)]
    refine (splitSum_congr σh _ (fun _ _ => (0 : K)) ?_).trans (splitSum_zero σh)
    intro P S hPS hS
    rw [WS_mul, hstr P S hPS hS, mul_zero]
  rw [hz, ite_self, zero_add]

/-- **Weighted anchored correction transport** (reduction form). Peeling the common external
suffix with `Cv_snoc`, the boundary terms transport by `WB_anch`; when the external words are
exhausted the remainder is the block-local correction `WS Th f (fun π => Cv t σh π)`. -/
theorem WC_anch (t c : ℕ → ℕ → K) (f : List ℕ → K) {Th σh : List ℕ} (hTh : Th.Nodup)
    (hσ : σh.Perm Th) (hThne : Th ≠ []) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgT : ∀ i, i ≠ 1 → g i ∉ Th)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum)
    (hstr : ∀ P S : List ℕ, P ++ S = σh → S ≠ [] → WS Th f (fun π => linearRec t P S π) = 0)
    (D : List ℕ) :
    ∀ B : List ℕ, 1 ∉ B → 1 ∉ D →
      WS Th f (fun π => Cv t (σh ++ B.map g) (π ++ D.map g)) =
        f σh * Cv c B D + if B = D then WS Th f (fun π => Cv t σh π) else 0 := by
  have hne : ∀ π : List ℕ, π.Perm Th → π ≠ [] := by
    intro π hπ h
    subst h
    exact hThne (List.Perm.nil_eq hπ).symm
  have hlast : ∀ π : List ℕ, π.Perm Th → ∃ π' a, π = π' ++ [a] ∧ a ∈ Th := by
    intro π hπ
    refine ⟨π.dropLast, π.getLast (hne π hπ), (List.dropLast_append_getLast (hne π hπ)).symm, ?_⟩
    exact hπ.subset (List.getLast_mem _)
  induction D using List.reverseRecOn with
  | nil =>
    intro B hB _
    cases B using List.reverseRecOn with
    | nil => simp [Cv_nil_col]
    | append_singleton B b _ =>
      have hb : b ≠ 1 := fun e => hB (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hz : WS Th f (fun π => Cv t (σh ++ (B ++ [b]).map g) (π ++ List.map g [])) = 0 := by
        apply WS_zero
        intro π hπ
        obtain ⟨π', a, rfl, ha⟩ := hlast π hπ
        rw [List.map_nil, List.append_nil, List.map_append, List.map_singleton,
          ← List.append_assoc]
        exact Cv_snoc_ne t _ _ (fun e => hgT b hb (e ▸ ha))
      rw [hz, Cv_nil_col, mul_zero, zero_add, if_neg (by simp)]
  | append_singleton D d ih =>
    intro B hB hD
    have hd : d ≠ 1 := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    cases B using List.reverseRecOn with
    | nil =>
      have hz : WS Th f (fun π => Cv t (σh ++ List.map g []) (π ++ (D ++ [d]).map g)) = 0 := by
        apply WS_zero
        intro π _
        obtain ⟨σ', a, hσa, ha⟩ := hlast σh hσ
        rw [List.map_nil, List.append_nil, hσa, List.map_append, List.map_singleton,
          ← List.append_assoc]
        exact Cv_snoc_ne t _ _ (fun e => hgT d hd (e ▸ ha))
      rw [hz, Cv_nil_row, mul_zero, zero_add, if_neg (by simp)]
    | append_singleton B b _ =>
      have hb : b ≠ 1 := fun e => hB (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hB' : 1 ∉ B := fun h => hB (List.mem_append_left _ h)
      have hre : ∀ π : List ℕ, Cv t (σh ++ (B ++ [b]).map g) (π ++ (D ++ [d]).map g) =
          Cv t ((σh ++ B.map g) ++ [g b]) ((π ++ D.map g) ++ [g d]) := by
        intro π
        simp
      by_cases hbd : b = d
      · subst d
        have hs : ∀ π : List ℕ, Cv t (σh ++ (B ++ [b]).map g) (π ++ (D ++ [b]).map g) =
            Cv t (σh ++ B.map g) (π ++ D.map g) - Bv t (g b) (σh ++ B.map g) (π ++ D.map g) := by
          intro π
          rw [hre, Cv_snoc, if_pos rfl]
        rw [WS_congr Th f _ _ (fun π _ => hs π), WS_sub, ih B hB' hD',
          WB_anch t c f hTh hσ hg hgT hc hc1 hstr hB' hD' hb, Cv_snoc, if_pos rfl]
        simp only [snoc_inj, and_true]
        ring
      · have hg' : g b ≠ g d := fun e => hbd (hg b d hb hd e)
        have hz : WS Th f (fun π => Cv t (σh ++ (B ++ [b]).map g) (π ++ (D ++ [d]).map g)) = 0 := by
          apply WS_zero
          intro π _
          rw [hre]
          exact Cv_snoc_ne t _ _ hg'
        have hne' : ¬ (B ++ [b] = D ++ [d]) := fun h => hbd (snoc_inj.mp h).2
        rw [hz, Cv_snoc, if_neg hbd, mul_zero, zero_add, if_neg hne']

/-- **Weighted anchored period transport** (reduction form): `Pv = Cv - Bv`. -/
theorem WP_anch (t c : ℕ → ℕ → K) (f : List ℕ → K) {Th σh : List ℕ} (hTh : Th.Nodup)
    (hσ : σh.Perm Th) (hThne : Th ≠ []) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgT : ∀ i, i ≠ 1 → g i ∉ Th)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + (σh.map (t (g i))).sum)
    (hstr : ∀ P S : List ℕ, P ++ S = σh → S ≠ [] → WS Th f (fun π => linearRec t P S π) = 0)
    {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    WS Th f (fun π => Pv t (g e) (σh ++ B.map g) (π ++ D.map g)) =
      f σh * Pv c e B D + if B = D then WS Th f (fun π => Cv t σh π) else 0 := by
  unfold Pv
  rw [WS_sub, WC_anch t c f hTh hσ hThne hg hgT hc hc1 hstr D B hB hD,
    WB_anch t c f hTh hσ hg hgT hc hc1 hstr hB hD he]
  ring

end

end YMEYM.AnchoredBlockAlgebra259
