import YMEYM.TerminalDiagonalShuffle257
import YMEYM.CyclicAnchoredDefect

/-!
# 257 — anchor-column independence of the block diagonal (task AU)

For a block `T` of letters with `1 ∉ T`, `colTable t T c` is the block table with anchor column `c`
(packet definition, verbatim). `AnchorColumnIndependence t T f` (packet definition, verbatim) says that the
`f`-weighted block correction `WS T f (Cv (colTable t T c) σ)` does not depend on `c`.

* `anchorColumn_difference` (identity F): for every table `t`, every shuffle-primitive `f` and every
  filling `σ` of `T`, the `c`-dependence is exactly
  `− Σ_{σ = M ++ z :: W} c z (−1)^{|M|} Σ_{ω ∈ Sh(M^T, W)} leftWeight t z W ω · f (z :: ω)`.
* `anchorColumnIndependence_iff_moment`: for primitive `f`, P4 is equivalent to the anchored
  generalized-KK first moment `AnchoredFirstMoment t T f`.
* `actual_anchorColumnIndependence`: the actual Cayley block numerator satisfies P4 under the standard
  hypothesis block of `actual_C_fact_off` and `1 ∉ T`; the moment is the proved 246
  `actual_cayley_GKK_first_moment`, the primitivity is 153 (`masked_primitive_of_hard`).

Primitivity and the fundamental BCJ rows alone do NOT imply P4 (exact rational counterexample at an even
block `|T| = 6`, recorded in the README). Author-side development, not accepted; Claude same-family review
pending. Theorem 1 of the paper remains OPEN. No paper statement is proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace YMEYM.TerminalDiagonal257

noncomputable section

open DiskKernelRows CayleyRowIdentity DiskShufflePrimitive DiskTwoCurrentLinear
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral

section

variable {K : Type*} [Field K]

/-! ### Packet definitions (verbatim) -/

/-- The block table with anchor column `c` (`1 ∉ T`): block entries of `t`, the anchor slot `(x, 1)` replaced by `c x`, zero elsewhere. -/
def colTable (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) (i j : ℕ) : K :=
  if i ∈ T ∧ j ∈ T then t i j else if i ∈ T ∧ j = 1 then c i else if i = 1 ∧ j ∈ T then c j else 0

def AnchorColumnIndependence (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K) : Prop :=
  ∀ (c : ℕ → K) (σ : List ℕ), σ.Perm T →
    WS T f (fun τ => Cv (colTable t T c) σ τ) = WS T f (fun τ => Cv (colTable t T 0) σ τ)

/-- **The anchored generalized-KK first moment** (the reversed conclusion of 246
`actual_cayley_GKK_first_moment`): for every split `M ++ z :: W` of a filling of `T`,
`Σ_{ω ∈ Sh(M^T, W)} leftWeight t z W ω · f (z :: ω) = 0`. -/
def AnchoredFirstMoment (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K) : Prop :=
  ∀ (M : List ℕ) (z : ℕ) (W : List ℕ), (M ++ z :: W).Perm T →
    ((shuffles M.reverse W).map fun ω => leftWeight t z W ω * f (z :: ω)).sum = 0

/-! ### B1. Linearity of the explicit recursion in the table -/

theorem wt_add_table (t₁ t₂ : ℕ → ℕ → K) (x : ℕ) (U : List ℕ) :
    wt (fun i j => t₁ i j + t₂ i j) x U = wt t₁ x U + wt t₂ x U := by
  unfold wt
  exact List.sum_map_add

theorem linearRec_add_table (t₁ t₂ : ℕ → ℕ → K) :
    ∀ (D U V : List ℕ), linearRec (fun i j => t₁ i j + t₂ i j) U V D =
      linearRec t₁ U V D + linearRec t₂ U V D := by
  intro D
  induction D using List.reverseRecOn with
  | nil => intro U V; simp [linearRec_nil]
  | append_singleton D x ih =>
    intro U V
    rw [L_snoc, L_snoc t₁, L_snoc t₂]
    simp only [ih, wt_add_table]
    split_ifs <;> ring

/-! ### B2. The column table -/

theorem colTable_split (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) :
    colTable t T c = fun i j => colTable t T 0 i j + colTable 0 T c i j := by
  funext i j
  unfold colTable
  split_ifs <;> simp

theorem kd_colTable (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) {y : ℕ} (hy : y ∈ T)
    (V : List ℕ) (hV : ∀ v ∈ V, v ∈ T) : kd (colTable t T c) y V = kd t y V := by
  unfold kd
  refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
  simp [colTable, hV v hv, hy]

theorem wt_colTable_zero (T : List ℕ) (c : ℕ → K) (h1 : 1 ∉ T) {r : ℕ} (hr : r ∈ T)
    (U : List ℕ) (hU : ∀ p ∈ U, p ∈ T) : wt (colTable 0 T c) r U = c r := by
  unfold wt
  rw [List.map_cons, List.sum_cons]
  have h0 : (U.map (colTable 0 T c r)).sum = 0 := List.sum_eq_zero fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    simp [colTable, hr, hU p hp]
  rw [h0, add_zero]
  simp [colTable, hr, h1]

/-! ### B3. Closed form of the pure anchor-column recursion -/

theorem linearRec_col_closed (T : List ℕ) (c : ℕ → K) (h1 : 1 ∉ T) :
    ∀ (D U V : List ℕ), (∀ p ∈ U, p ∈ T) → (∀ p ∈ V, p ∈ T) →
      linearRec (colTable 0 T c) U V D = RC c U V (fun w => if w = D then (1 : K) else 0) := by
  intro D
  induction D using List.reverseRecOn with
  | nil => intro U V _ _; rw [linearRec_nil, RC_nil_word]
  | append_singleton D x ih =>
    intro U V hU hV
    have hUd : ∀ p ∈ U.dropLast, p ∈ T := fun p hp => hU p (List.dropLast_subset U hp)
    have hVd : ∀ p ∈ V.dropLast, p ∈ T := fun p hp => hV p (List.dropLast_subset V hp)
    have hVt : ∀ p ∈ V.tail, p ∈ T := fun p hp => hV p (List.mem_of_mem_tail hp)
    rw [L_snoc, RC_snoc, ih _ _ hUd hV, ih _ _ hU hVd, ih _ _ hU hVt]
    congr 1
    by_cases h : V = [x] ∧ U = D
    · rw [ite_eq_left h, ite_eq_left h]
      exact wt_colTable_zero T c h1 (hV x (by rw [h.1]; exact List.mem_singleton_self x)) U hU
    · rw [ite_eq_right h, ite_eq_right h]

theorem WS_linearRec_col (T : List ℕ) (c : ℕ → K) (h1 : 1 ∉ T) (U V : List ℕ)
    (hU : ∀ p ∈ U, p ∈ T) (hV : ∀ p ∈ V, p ∈ T) (hnd : (U ++ V).Nodup) (h : List ℕ → K) :
    WS (U ++ V) h (linearRec (colTable 0 T c) U V) = RC c U V h := by
  unfold WS
  have e : ∀ D : List ℕ, linearRec (colTable 0 T c) U V D * h D =
      RC c U V (fun w => h D * (if w = D then (1 : K) else 0)) := by
    intro D
    rw [linearRec_col_closed T c h1 D U V hU hV, RC_mul]
    ring
  rw [List.map_congr_left fun D _ => e D,
    ← RC_list c U V _ (fun D w => h D * (if w = D then (1 : K) else 0))]
  apply RC_congr
  intro p hp ρ hρ w hw
  have hV' : V = p.1 ++ p.2.1 :: p.2.2 := (mem_cuts1.mp hp).symm
  have hwp : w.Perm (U ++ V) := by
    refine (perm_of_mem_shuffles _ _ w hw).trans (List.Perm.append_left U ?_)
    rw [hV']
    exact ((perm_of_mem_shuffles _ _ ρ hρ).cons p.2.1).trans
      (List.perm_middle.symm.trans ((List.reverse_perm p.1).append_right _))
  rw [List.map_congr_left fun D _ => (show h D * (if w = D then (1 : K) else 0) =
    if w = D then h D else 0 by split_ifs <;> simp)]
  exact sum_perms_point hnd hwp h

/-! ### B4. Unrolling the common-suffix correction -/

theorem WS_Cv_unroll (t : ℕ → ℕ → K) : ∀ (σ : List ℕ), σ.Nodup → ∀ g : List ℕ → K,
    WS σ g (Cv t σ) = -((cuts1 σ).map fun p =>
      WS p.1 (fun D => g (D ++ p.2.1 :: p.2.2)) (Bv t p.2.1 p.1)).sum := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro _ g; simp [WS, Cv_nil_row, cuts1_nil]
  | append_singleton σ b ih =>
    intro hnd g
    have hσnd : σ.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hb : b ∉ σ := (List.nodup_cons.mp (List.nodup_append_comm.mp hnd)).1
    have hne : σ ++ [b] ≠ [] := by simp
    have hterm : ∀ y ∈ σ ++ [b], (((σ ++ [b]).erase y).permutations'.map fun u =>
        Cv t (σ ++ [b]) (u ++ [y]) * g (u ++ [y])).sum =
        if y = b then WS σ (fun u => g (u ++ [b])) (fun u => Cv t σ u - Bv t b σ u) else 0 := by
      intro y _
      by_cases hy : y = b
      · subst hy
        rw [ite_eq_left rfl, List.erase_append_right _ hb, List.erase_cons_head, List.append_nil]
        unfold WS
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        rw [Cv_snoc, ite_eq_left rfl]
      · rw [ite_eq_right hy]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
        rw [Cv_snoc, ite_eq_right (fun e => hy e.symm), zero_mul]
    have hL : WS (σ ++ [b]) g (Cv t (σ ++ [b])) =
        WS σ (fun u => g (u ++ [b])) (fun u => Cv t σ u - Bv t b σ u) := by
      rw [show WS (σ ++ [b]) g (Cv t (σ ++ [b])) =
          ((σ ++ [b]).permutations'.map fun τ => Cv t (σ ++ [b]) τ * g τ).sum from rfl,
        sum_perms_snoc hnd hne, List.map_congr_left hterm,
        sum_ite_eq_nodup hnd (List.mem_append_right _ (List.mem_singleton_self b))]
    rw [hL, WS_sub, ih hσnd, cuts1_concat, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.append_assoc, List.cons_append]
    ring

/-! ### C. Assembly: identity F -/

theorem list_sum_map_sub {ι : Type*} (L : List ι) (F G : ι → K) :
    (L.map fun i => F i - G i).sum = (L.map F).sum - (L.map G).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem Bv_colTable_sub (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) {y : ℕ} (hy : y ∈ T)
    (A : List ℕ) (hA : ∀ a ∈ A, a ∈ T) (D : List ℕ) :
    Bv (colTable t T c) y A D - Bv (colTable t T 0) y A D =
      splitSum (fun U V => kd t y V * linearRec (colTable 0 T c) U V D) A := by
  have hsub : ∀ U V : List ℕ, U ++ V = A → ∀ v ∈ V, v ∈ T :=
    fun U V hUV v hv => hA v (by rw [← hUV]; exact List.mem_append_right _ hv)
  have e1 : Bv (colTable t T c) y A D =
      splitSum (fun U V => kd t y V * linearRec (colTable t T 0) U V D) A +
        splitSum (fun U V => kd t y V * linearRec (colTable 0 T c) U V D) A := by
    unfold Bv
    rw [← splitSum_add]
    apply splitSum_congr
    intro U V hUV _
    rw [kd_colTable t T c hy V (hsub U V hUV), colTable_split t T c, linearRec_add_table]
    ring
  have e0 : Bv (colTable t T 0) y A D =
      splitSum (fun U V => kd t y V * linearRec (colTable t T 0) U V D) A := by
    unfold Bv
    apply splitSum_congr
    intro U V hUV _
    rw [kd_colTable t T 0 hy V (hsub U V hUV)]
  rw [e1, e0]
  ring

theorem anchor_difference_RC (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) (f : List ℕ → K)
    (hT : T.Nodup) (h1 : 1 ∉ T) {σ : List ℕ} (hσ : σ.Perm T) :
    WS T f (fun τ => Cv (colTable t T c) σ τ) - WS T f (fun τ => Cv (colTable t T 0) σ τ) =
      -((cuts1 σ).map fun p => splitSum (fun U V => kd t p.2.1 V *
        RC c U V (fun D => f (D ++ p.2.1 :: p.2.2))) p.1).sum := by
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr hT
  have hWS : ∀ F : List ℕ → K, WS T f F = WS σ f F := fun F => sum_perms_perm hσ.symm _
  rw [hWS, hWS]
  change WS σ f (Cv (colTable t T c) σ) - WS σ f (Cv (colTable t T 0) σ) = _
  rw [WS_Cv_unroll _ σ hσnd f, WS_Cv_unroll _ σ hσnd f]
  have hp : ∀ p ∈ cuts1 σ,
      WS p.1 (fun D => f (D ++ p.2.1 :: p.2.2)) (Bv (colTable t T c) p.2.1 p.1) -
        WS p.1 (fun D => f (D ++ p.2.1 :: p.2.2)) (Bv (colTable t T 0) p.2.1 p.1) =
      splitSum (fun U V => kd t p.2.1 V * RC c U V (fun D => f (D ++ p.2.1 :: p.2.2))) p.1 := by
    intro p hpm
    have hpσ : p.1 ++ p.2.1 :: p.2.2 = σ := mem_cuts1.mp hpm
    have hmem : ∀ a ∈ p.1 ++ p.2.1 :: p.2.2, a ∈ T := fun a ha => hσ.subset (hpσ ▸ ha)
    have hy : p.2.1 ∈ T := hmem _ (List.mem_append_right _ List.mem_cons_self)
    have hA : ∀ a ∈ p.1, a ∈ T := fun a ha => hmem a (List.mem_append_left _ ha)
    have hAnd : p.1.Nodup := (hpσ ▸ hσnd : (p.1 ++ p.2.1 :: p.2.2).Nodup).sublist
      (List.sublist_append_left _ _)
    rw [← WS_sub, WS_congr _ _ _ _ (fun D _ => Bv_colTable_sub t T c hy p.1 hA D), DotsWeightedBoundary.WS_splitSum]
    apply splitSum_congr
    intro U V hUV _
    rw [WS_mul, ← hUV]
    rw [← hUV] at hA hAnd
    exact congrArg (kd t p.2.1 V * ·) (WS_linearRec_col T c h1 U V
      (fun a ha => hA a (List.mem_append_left _ ha))
      (fun a ha => hA a (List.mem_append_right _ ha)) hAnd _)
  have hsum : ((cuts1 σ).map fun p => splitSum (fun U V => kd t p.2.1 V *
      RC c U V (fun D => f (D ++ p.2.1 :: p.2.2))) p.1).sum =
      ((cuts1 σ).map fun p => WS p.1 (fun D => f (D ++ p.2.1 :: p.2.2))
          (Bv (colTable t T c) p.2.1 p.1)).sum -
        ((cuts1 σ).map fun p => WS p.1 (fun D => f (D ++ p.2.1 :: p.2.2))
          (Bv (colTable t T 0) p.2.1 p.1)).sum := by
    rw [← list_sum_map_sub]
    exact congrArg List.sum (List.map_congr_left fun p hpm => (hp p hpm).symm)
  rw [hsum]
  ring

theorem RC_lemmaK (c : ℕ → K) (f : List ℕ → K) (hf : Primitive f) (U V R : List ℕ) (y : ℕ) :
    RC c U V (fun D => f (D ++ y :: R)) =
      ((cuts1 V).map fun q => (-1 : K) ^ q.1.length * c q.2.1 * (-1 : K) ^ U.length *
        ((shuffles q.1.reverse q.2.2).map fun ρ =>
          ((shuffles U.reverse R).map fun π => f (q.2.1 :: ρ ++ y :: π)).sum).sum).sum := by
  unfold RC
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  rw [List.map_congr_left fun ρ _ => lemmaK f hf U (q.2.1 :: ρ) R y, List.sum_map_mul_left]
  ring

/-- The anchored moment in cut coordinates (`M = U ++ V₁`, `W = V₂ ++ y :: R`). -/
theorem moment_form (t : ℕ → ℕ → K) (f : List ℕ → K) (M W : List ℕ) (z : ℕ)
    (hnd : (M ++ z :: W).Nodup) :
    ((shuffles M.reverse W).map fun ω => leftWeight t z W ω * f (z :: ω)).sum =
      ((cuts1 W).map fun p => ((cuts M).map fun u =>
        kd t p.2.1 (u.2 ++ z :: p.1) *
          ((shuffles u.2.reverse p.1).map fun ρ => ((shuffles u.1.reverse p.2.2).map fun π =>
            f (z :: ρ ++ p.2.1 :: π)).sum).sum).sum).sum := by
  have hdisj : ∀ a ∈ M.reverse, a ∉ W := fun a ha haW =>
    List.disjoint_of_nodup_append hnd (List.mem_reverse.mp ha) (List.mem_cons_of_mem z haW)
  rw [moment_decomp t z M.reverse W hdisj (fun ω => f (z :: ω)), sum_cuts_reverse M]
  dsimp only
  rw [ActualLocalLStraddle.sum_swap]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun π _ => ?_)
  have hk : kd t p.2.1 (z :: ρ) = kd t p.2.1 (u.2 ++ z :: p.1) := by
    unfold kd
    apply List.Perm.sum_eq
    apply List.Perm.map
    exact ((perm_of_mem_shuffles _ _ ρ hρ).cons z).trans
      (List.perm_middle.symm.trans ((List.reverse_perm u.2).append_right _))
  rw [hk]
  rfl

/-- **Identity F.** The exact anchor-column dependence of the weighted block correction, for every
table and every shuffle-primitive block weight (no cut, no symmetry, no relation beyond primitivity). -/
theorem anchorColumn_difference (t : ℕ → ℕ → K) (T : List ℕ) (c : ℕ → K) (f : List ℕ → K)
    (hT : T.Nodup) (h1 : 1 ∉ T) (hf : Primitive f) {σ : List ℕ} (hσ : σ.Perm T) :
    WS T f (fun τ => Cv (colTable t T c) σ τ) - WS T f (fun τ => Cv (colTable t T 0) σ τ) =
      -((cuts1 σ).map fun r => c r.2.1 * (-1 : K) ^ r.1.length *
        ((shuffles r.1.reverse r.2.2).map fun ω =>
          leftWeight t r.2.1 r.2.2 ω * f (r.2.1 :: ω)).sum).sum := by
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr hT
  rw [anchor_difference_RC t T c f hT h1 hσ]
  congr 1
  have step1 : ∀ p ∈ cuts1 σ, splitSum (fun U V => kd t p.2.1 V *
      RC c U V (fun D => f (D ++ p.2.1 :: p.2.2))) p.1 =
      ((cuts1 p.1).map fun r => ((cuts r.1).map fun u =>
        kd t p.2.1 (u.2 ++ r.2.1 :: r.2.2) * ((-1 : K) ^ u.2.length * c r.2.1 *
          (-1 : K) ^ u.1.length *
          ((shuffles u.2.reverse r.2.2).map fun ρ => ((shuffles u.1.reverse p.2.2).map fun π =>
            f (r.2.1 :: ρ ++ p.2.1 :: π)).sum).sum)).sum).sum := by
    intro p _
    rw [splitSum_eq_cuts1]
    rw [← sum_cuts1_cuts1_cons p.1 (fun U V₁ z V₂ => kd t p.2.1 (V₁ ++ z :: V₂) *
      ((-1 : K) ^ V₁.length * c z * (-1 : K) ^ U.length *
        ((shuffles V₁.reverse V₂).map fun ρ => ((shuffles U.reverse p.2.2).map fun π =>
          f (z :: ρ ++ p.2.1 :: π)).sum).sum))]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [RC_lemmaK c f hf, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [← mem_cuts1.mp hs]
  rw [List.map_congr_left step1]
  rw [sum_cuts1_nested σ (fun M z V₂ y R => ((cuts M).map fun u =>
    kd t y (u.2 ++ z :: V₂) * ((-1 : K) ^ u.2.length * c z * (-1 : K) ^ u.1.length *
      ((shuffles u.2.reverse V₂).map fun ρ => ((shuffles u.1.reverse R).map fun π =>
        f (z :: ρ ++ y :: π)).sum).sum)).sum)]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hrσ : r.1 ++ r.2.1 :: r.2.2 = σ := mem_cuts1.mp hr
  rw [moment_form t f r.1 r.2.2 r.2.1 (hrσ ▸ hσnd), ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have hl : u.1.length + u.2.length = r.1.length := by
    rw [← List.length_append, mem_cuts.mp hu]
  rw [← hl, pow_add]
  ring

/-! ### AU1: P4 from primitivity and the anchored first moment, and the converse -/

/-- **AU1 (achievable form).** Primitivity and the anchored first moment imply P4. No cut, symmetry or
fundamental BCJ hypothesis is needed in this abstract statement; for primitive `f` the moment is also
necessary (`moment_of_anchorColumnIndependence`). -/
theorem anchorColumnIndependence_of_moment (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K)
    (hT : T.Nodup) (h1 : 1 ∉ T) (hf : Primitive f) (hmom : AnchoredFirstMoment t T f) :
    AnchorColumnIndependence t T f := by
  intro c σ hσ
  have h := anchorColumn_difference t T c f hT h1 hf hσ
  have h0 : ((cuts1 σ).map fun r => c r.2.1 * (-1 : K) ^ r.1.length *
      ((shuffles r.1.reverse r.2.2).map fun ω =>
        leftWeight t r.2.1 r.2.2 ω * f (r.2.1 :: ω)).sum).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [hmom r.1 r.2.1 r.2.2 (by rw [mem_cuts1.mp hr]; exact hσ), mul_zero]
  rw [h0, neg_zero] at h
  exact sub_eq_zero.mp h

theorem sum_cuts1_select (z : ℕ) (W : List ℕ) :
    ∀ (M : List ℕ), (M ++ z :: W).Nodup → ∀ F : List ℕ → ℕ → List ℕ → K,
      (∀ A y B, y ≠ z → F A y B = 0) →
      ((cuts1 (M ++ z :: W)).map fun r => F r.1 r.2.1 r.2.2).sum = F M z W := by
  intro M
  induction M with
  | nil =>
    intro hnd F hF
    rw [List.nil_append, cuts1_cons, List.map_cons, List.sum_cons, List.map_map]
    have hz : z ∉ W := (List.nodup_cons.mp hnd).1
    have h0 : ((cuts1 W).map ((fun r => F r.1 r.2.1 r.2.2) ∘ fun r => (z :: r.1, r.2.1, r.2.2))).sum
        = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      apply hF
      intro e
      apply hz
      rw [← e, ← mem_cuts1.mp hr]
      simp
    rw [h0, add_zero]
  | cons m M ih =>
    intro hnd F hF
    rw [List.cons_append, cuts1_cons, List.map_cons, List.sum_cons, List.map_map]
    have hm : m ≠ z := by
      intro e
      apply (List.nodup_cons.mp hnd).1
      rw [e]
      simp
    rw [hF _ _ _ hm, zero_add]
    exact ih (List.nodup_cons.mp hnd).2 (fun A y B => F (m :: A) y B)
      (fun A y B hy => hF _ _ _ hy)

theorem moment_of_anchorColumnIndependence (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K)
    (hT : T.Nodup) (h1 : 1 ∉ T) (hf : Primitive f) (hP4 : AnchorColumnIndependence t T f) :
    AnchoredFirstMoment t T f := by
  intro M z W hperm
  have hnd : (M ++ z :: W).Nodup := hperm.nodup_iff.mpr hT
  have h := anchorColumn_difference t T (fun x => if x = z then 1 else 0) f hT h1 hf hperm
  rw [hP4 _ _ hperm, sub_self] at h
  rw [sum_cuts1_select z W M hnd (fun A y B => (if y = z then (1 : K) else 0) * (-1 : K) ^ A.length *
      ((shuffles A.reverse B).map fun ω => leftWeight t y B ω * f (y :: ω)).sum)
    (fun A y B hy => by rw [ite_eq_right hy, zero_mul, zero_mul]), ite_eq_left rfl, one_mul] at h
  have hs : (-1 : K) ^ M.length ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 := neg_eq_zero.mp h.symm
  exact (mul_eq_zero.mp h2).resolve_left hs

/-- For shuffle-primitive block weights, P4 is equivalent to the anchored first moment. -/
theorem anchorColumnIndependence_iff_moment (t : ℕ → ℕ → K) (T : List ℕ) (f : List ℕ → K)
    (hT : T.Nodup) (h1 : 1 ∉ T) (hf : Primitive f) :
    AnchorColumnIndependence t T f ↔ AnchoredFirstMoment t T f :=
  ⟨moment_of_anchorColumnIndependence t T f hT h1 hf,
    anchorColumnIndependence_of_moment t T f hT h1 hf⟩

end

/-! ### D1. The 246 weight as a left weight -/

section

variable {K : Type*} [Field K]

open BraidedShuffleCoefficient102 (IsListShuffle internalPairs invertedCrossPairs)

theorem leftWeight_snoc (t : ℕ → ℕ → K) (z : ℕ) (W ω : List ℕ) (a : ℕ) :
    leftWeight t z W (ω ++ [a]) =
      leftWeight t z W ω + (if a ∈ W then kd t a (z :: ω) else 0) := by
  unfold leftWeight
  rw [cuts1_concat, List.map_append, List.sum_append, List.map_map]
  simp [Function.comp_def]

theorem leftWeight_congr (t : ℕ → ℕ → K) (z : ℕ) (W W' ω : List ℕ)
    (h : ∀ a ∈ ω, (a ∈ W ↔ a ∈ W')) : leftWeight t z W ω = leftWeight t z W' ω := by
  unfold leftWeight
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have ha : p.2.1 ∈ ω := by rw [← mem_cuts1.mp hp]; simp
  by_cases hW : p.2.1 ∈ W
  · rw [ite_eq_left hW, ite_eq_left ((h _ ha).mp hW)]
  · rw [ite_eq_right hW, ite_eq_right (fun h' => hW ((h _ ha).mpr h'))]

theorem icp_cons_not_mem {x : ℕ} {U : List ℕ} : ∀ {P : List ℕ}, x ∉ P →
    invertedCrossPairs P (x :: U) = invertedCrossPairs P U
  | [], _ => rfl
  | y :: P, hx => by
    have hxy : y ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    have hxP : x ∉ P := fun h => hx (List.mem_cons_of_mem _ h)
    have hfil : P.filter (· ∈ x :: U) = P.filter (· ∈ U) := by
      apply List.filter_congr
      intro a ha
      have hax : a ≠ x := fun e => hxP (e ▸ ha)
      simp [hax]
    show (if y ∈ x :: U then [] else (P.filter (· ∈ x :: U)).map (fun w => (y, w))) ++
        invertedCrossPairs P (x :: U) =
      (if y ∈ U then [] else (P.filter (· ∈ U)).map (fun w => (y, w))) ++ invertedCrossPairs P U
    rw [icp_cons_not_mem hxP, hfil]
    by_cases hyU : y ∈ U
    · simp [hyU]
    · simp [hyU, hxy]

theorem internalPairs_snoc_sum (s : ℕ → ℕ → K) (L : List ℕ) (x : ℕ) :
    ((internalPairs (L ++ [x])).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
      ((internalPairs L).map fun p => DiskPeriodBG.sp s p.1 p.2).sum +
        kd (DiskPeriodBG.sp s) x L := by
  rw [CyclicAnchoredDefect.internalPairs_sum, CyclicAnchoredDefect.internalPairs_sum,
    ← DotsCorrectionOffDiagonal.pairSum_sp, ← DotsCorrectionOffDiagonal.pairSum_sp, pairSum_snoc]

/-- **The 246 phase is the left weight.** For `P ∈ Sh(U, V)` (letters distinct), the weight
`Σ_{w ∈ V^T} sp s z w + inversionExponent s P U V^T` of 246 at the reversed word is `leftWeight`. -/
theorem moment_weight_dict (s : ℕ → ℕ → K) (z : ℕ) :
    ∀ {U V P : List ℕ}, IsListShuffle U V P → (U ++ V).Nodup →
      (V.reverse.map (DiskPeriodBG.sp s z)).sum +
          ((internalPairs V.reverse).map fun p => DiskPeriodBG.sp s p.1 p.2).sum +
          ((invertedCrossPairs P U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
        leftWeight (DiskPeriodBG.sp s) z V.reverse P.reverse := by
  intro U V P h
  induction h with
  | nil => intro _; simp [leftWeight, internalPairs, invertedCrossPairs, cuts1_nil]
  | @takeLeft U V P x h ih =>
    intro hnd
    rw [List.cons_append] at hnd
    have hUV : (U ++ V).Nodup := (List.nodup_cons.mp hnd).2
    have hx : x ∉ U ++ V := (List.nodup_cons.mp hnd).1
    have hxP : x ∉ P := fun hp => hx ((HardRowIdentities232.isListShuffle_perm h).subset hp)
    have hxV : x ∉ V.reverse := fun hv => hx (List.mem_append_right _ (List.mem_reverse.mp hv))
    have hicp : invertedCrossPairs (x :: P) (x :: U) = invertedCrossPairs P U := by
      show (if x ∈ x :: U then [] else (P.filter (· ∈ x :: U)).map (fun w => (x, w))) ++
        invertedCrossPairs P (x :: U) = _
      rw [ite_eq_left List.mem_cons_self, List.nil_append, icp_cons_not_mem hxP]
    rw [hicp, List.reverse_cons, leftWeight_snoc, ite_eq_right hxV, add_zero]
    exact ih hUV
  | @takeRight U V P x h ih =>
    intro hnd
    have hmid : (x :: (U ++ V)).Nodup := (List.perm_middle.nodup_iff).mp hnd
    have hUV : (U ++ V).Nodup := (List.nodup_cons.mp hmid).2
    have hx : x ∉ U ++ V := (List.nodup_cons.mp hmid).1
    have hxU : x ∉ U := fun hu => hx (List.mem_append_left _ hu)
    have hPp : P.Perm (U ++ V) := HardRowIdentities232.isListShuffle_perm h
    have hxP : x ∉ P := fun hp => hx (hPp.subset hp)
    have ih' := ih hUV
    have hicp : ((invertedCrossPairs (x :: P) U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
        (U.map fun u => DiskPeriodBG.sp s x u).sum +
          ((invertedCrossPairs P U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
      show (((if x ∈ U then [] else (P.filter (· ∈ U)).map fun y => (x, y)) ++
        invertedCrossPairs P U).map fun p => DiskPeriodBG.sp s p.1 p.2).sum = _
      rw [ite_eq_right hxU, List.map_append, List.sum_append, CyclicAnchoredDefect.map_pair_sum]
      congr 1
      have h1 : U.filter (fun a => decide (a ∈ U)) = U :=
        List.filter_eq_self.mpr (fun a ha => by simp [ha])
      have h2 : V.filter (fun a => decide (a ∈ U)) = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha => by
          simp only [decide_eq_true_eq]
          exact fun hu => List.disjoint_of_nodup_append hUV hu ha)
      have hf := hPp.filter (fun a => decide (a ∈ U))
      rw [List.filter_append, h1, h2, List.append_nil] at hf
      exact (hf.map _).sum_eq
    have hkd : kd (DiskPeriodBG.sp s) x (z :: P.reverse) = DiskPeriodBG.sp s z x +
        (U.map fun u => DiskPeriodBG.sp s x u).sum + kd (DiskPeriodBG.sp s) x V.reverse := by
      rw [kd_cons]
      have e1 : kd (DiskPeriodBG.sp s) x P.reverse = kd (DiskPeriodBG.sp s) x (U ++ V) := by
        unfold kd
        exact (((List.reverse_perm P).trans hPp).map _).sum_eq
      have e2 : kd (DiskPeriodBG.sp s) x V.reverse = kd (DiskPeriodBG.sp s) x V := by
        unfold kd
        exact ((List.reverse_perm V).map _).sum_eq
      have e3 : kd (DiskPeriodBG.sp s) x U = (U.map fun u => DiskPeriodBG.sp s x u).sum := by
        unfold kd
        exact congrArg List.sum (List.map_congr_left fun u _ => DiskPeriodBG.sp_comm s u x)
      rw [e1, e2, kd_append, e3]
      ring
    have hlw : leftWeight (DiskPeriodBG.sp s) z (V.reverse ++ [x]) P.reverse =
        leftWeight (DiskPeriodBG.sp s) z V.reverse P.reverse := by
      apply leftWeight_congr
      intro a ha
      have hax : a ≠ x := fun e => hxP (List.mem_reverse.mp (e ▸ ha))
      simp [hax]
    rw [List.reverse_cons, List.reverse_cons, leftWeight_snoc, hlw,
      ite_eq_left (List.mem_append_right _ (List.mem_singleton_self x)), hkd, hicp,
      internalPairs_snoc_sum, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linear_combination ih'

end

/-! ### D2. AU2: the actual Cayley block numerator -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open BraidedShuffleCoefficient102 (IsListShuffle)
open HardCutResidueFormula229 (k0 s0)

/-- **The actual anchored first moment** (246 `actual_cayley_GKK_first_moment` at `H = T`, anchor `z`,
reversed through `moment_weight_dict` and 039 `numer_reverse`). -/
theorem actual_anchoredFirstMoment (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    AnchoredFirstMoment (DiskPeriodBG.sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))) := by
  intro M z W hperm
  have hnd : (M ++ z :: W).Nodup := hperm.nodup_iff.mpr hTnd
  have hzT : z ∈ T := hperm.subset (List.mem_append_right _ List.mem_cons_self)
  have hzM : z ∉ M := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
  have hsA : DiskPeriodBG.sA (s0 G q Q n) T = 0 := by
    rw [TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull hTb, hTcut]
  have hEne : T.erase z ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_erase_of_mem hzT] at hl
    simp only [List.length_nil] at hl
    omega
  obtain ⟨b, hbE⟩ := List.exists_mem_of_ne_nil _ hEne
  have hbT := hTnd.mem_erase_iff.mp hbE
  have h246 := ActualGKKFirstMoment246.actual_cayley_GKK_first_moment (Matrix.toBilin' G)
    (k0 q Q n) (ChiralSoftRegular.atZero Q) n T M W z b hsymm hTnd hT3 hTodd hzT hbT.2
    (Ne.symm hbT.1) hTb
    (fun i hi => by
      rw [HardRowIdentities232.k0_hard q Q (hTb i hi).1 (hTb i hi).2]
      exact hKnull i (hTb i hi).1 (hTb i hi).2)
    (by rw [CyclicRowFactorisation243.prop_map_k0]; exact hTcut)
    (fun T' hT' h3 hlt ho => by
      rw [KLTCutAnnihilation233.map_k0_eq q Q n hTb] at hT'
      exact KLTCutAnnihilation233.proper_odd_regular_of_hardExcept (Matrix.toBilin' G)
        (fun i => ChiralSoftRegular.atZero (q i)) n _ hTnd hTb hhard T' hT' h3 hlt ho)
    (by
      rw [CyclicAnchoredDefect.mandelstam_k0]
      exact CyclicAnchoredDefect.properRegular_of_hard G q Q hsymm hKnull hTnd hTb hhard)
    (by rw [CyclicAnchoredDefect.mandelstam_k0]; exact hsA)
    (by simpa using hperm)
  rw [CyclicAnchoredDefect.mandelstam_k0] at h246
  have he : (M ++ z :: W).erase z = M ++ W := by
    rw [List.erase_append_right _ hzM, List.erase_cons_head]
  have hpe : (M ++ W.reverse).Perm (T.erase z) := by
    refine ((List.reverse_perm W).append_left M).trans ?_
    rw [← he]
    exact hperm.erase z
  have hMW : (M ++ W.reverse).Nodup := hpe.nodup_iff.mpr (hTnd.erase z)
  have hperm2 := ActualBGFolded126.filtered_permutations_perm_shuffles (T.erase z) M W.reverse
    (hTnd.erase z) hpe
  have hsh := ((hperm2.map _).sum_eq).symm.trans h246
  have hrev := ActualPeriodReconstruction137.sum_shuffles_reverse M.reverse W
    (fun P => ((W.map (DiskPeriodBG.sp (s0 G q Q n) z)).sum +
        BraidedPhaseDictionary111.inversionExponent (s0 G q Q n) P M W) *
      CayleyTrees.numer (Matrix.toBilin' G) ((P ++ [z]).map (k0 q Q n)))
  simp only [List.reverse_reverse] at hrev
  refine Eq.trans ?_ (hrev.trans hsh)
  refine congrArg List.sum (List.map_congr_left fun ω hω => ?_)
  have hP : IsListShuffle M W.reverse ω.reverse := by
    rw [ActualBGFolded126.listShuffle_iff_mem, DotsBlockAlgebraGeneral.mem_shuffles_reverse]
    simpa using hω
  have hd := moment_weight_dict (s0 G q Q n) z hP hMW
  simp only [List.reverse_reverse] at hd
  rw [BraidedPhaseDictionary111.inversionExponent, ← add_assoc, hd,
    show ω.reverse ++ [z] = (z :: ω).reverse by simp, List.map_reverse,
    CayleyShuffleReverse.numer_reverse]

/-- **AU2: anchor-column independence for the actual Cayley block numerator** of an odd interior hard
block on the cut, under the standard hypothesis block of `actual_C_fact_off` and `1 ∉ T`. -/
theorem actual_anchorColumnIndependence (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (h1 : 1 ∉ T) :
    AnchorColumnIndependence (DiskPeriodBG.sp (s0 G q Q n)) T
      (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n))) := by
  have hf := ActualWeightedBoundary.masked_primitive_of_hard G q Q n T hTnd hTb hT3 hTodd hsymm
    hKnull hhard hTcut
  have hmom := actual_anchoredFirstMoment G q Q n T hTnd hTb hT3 hTodd hsymm hKnull hhard hTcut
  have hmask : AnchoredFirstMoment (DiskPeriodBG.sp (s0 G q Q n)) T
      (ActualCayleyPrimitive153.maskedNumer (Matrix.toBilin' G) (k0 q Q n) T) := by
    intro M z W hperm
    rw [← hmom M z W hperm]
    refine congrArg List.sum (List.map_congr_left fun ω hω => ?_)
    have hzω : (z :: ω).Perm T :=
      ((perm_of_mem_shuffles _ _ ω hω).cons z).trans
        (List.perm_middle.symm.trans (((List.reverse_perm M).append_right _).trans hperm))
    rw [ActualCayleyPrimitive153.maskedNumer_on_support _ _ T _ hzω]
  have hACI := anchorColumnIndependence_of_moment _ T _ hTnd h1 hf hmask
  intro c σ hσ
  have h := hACI c σ hσ
  rwa [ActualWeightedBoundary.WS_masked_eq, ActualWeightedBoundary.WS_masked_eq] at h

end

end

end YMEYM.TerminalDiagonal257
