import YMEYM.ShiftPionLabelOne227
import YMEYM.TDomainFactorisation240
import YMEYM.CayleyPionLimit
import YMEYM.CayleyReroot
import YMEYM.CayleyShuffleReverse
import YMEYM.CayleySingleSoft

/-!
# 253 — the Adler zero of the actual shifted disk source at a pion label other than 1

**Author-side development (task AZ, component 253), not accepted; Claude same-family review
pending.  Theorem 1 of the paper remains OPEN; nothing here closes it.**

At a soft hard label `l ∈ {2, …, n-2}` (not the root label `1` of the 029 disk word) every term
of the double sum `diskSourceCanonical n s P₂ C = 2 (Σ_r K₃(r) C(r) + ⅙ Σ_r K₁(r) Σ_{r'} P₂(r,r') C(r'))`
vanishes separately at the soft endpoint:

* a column `r` whose last hard letter is not `l` has a vanishing endpoint Cayley entry (on-shell
  Adler zero of the actual Cayley numerator, `CayleySingleSoft.amplitude_soft_zero_of_conservation`);
* a column/row `r` ending in `l` has `K₁(r) = K₃(r) = 0` (every signed term carries `q_l = s_{l,n-1}`);
* a period entry `P₂(β, δ)` with `δ` ending in `l` and `β` not ending in `l` equals
  `t_{l,n-1} · linearRec t (β before l) (β after l) (δ.dropLast)` (`Bv_split`, exact), hence `0`;
* the column ending in `l` stays regular: 039 reversal and 010 rerooting turn it into the 055 shape
  with soft first letter `l`, whose limit is `½ numer` of the lower word (`Cvec_last_specializes`).

Sections: A kernel rows, B period, Z the endpoint algebraic zero, C Cayley columns,
D the power-series path theorem, E the 031 shift and the 244 `hrest` shape.
No hypothesis is the target, a level-`n` disk = tree identity, or a relabelling invariance of the
level-`n` disk source.  Kinematic hypotheses are channel norms of the endpoint momenta.
-/

set_option autoImplicit false

namespace YMEYM.NonRootPionZero253

noncomputable section

open DiskKernelRows DiskActualPeriodSpecialization
open TDomainFactorisation240.BlockAlgebra DiskTwoCurrentLinear

/-! ### A. The kernel rows vanish on columns ending in the soft label -/

section

/-- Every signed term `(ℓ, ρ)` of a canonical row has `ρ` ending in `ℓ`. -/
theorem getLast_of_mem_termsOf {n : ℕ} {r : List ℕ} {t : ℕ × List ℕ}
    (h : t ∈ termsOf n r) : r.getLast? = some t.1 := by
  simp only [termsOf, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨ht, rfl⟩ := h
  simp only [terms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨l, _, r', hr', rfl⟩ := ht
  simp only [orderings, List.mem_map] at hr'
  obtain ⟨w, _, rfl⟩ := hr'
  simp

variable {K : Type*} [Field K]

theorem fst_eq_of_mem_termsOf {n l : ℕ} {r : List ℕ} {t : ℕ × List ℕ}
    (hr : r.getLast? = some l) (h : t ∈ termsOf n r) : t.1 = l := by
  have e := getLast_of_mem_termsOf h
  rw [hr] at e
  exact (Option.some.inj e).symm

/-- `K₁(r) = 0` on a column ending in `l` when `s_{l,n-1} = 0`. -/
theorem K1row_soft (n l : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) (hr : r.getLast? = some l)
    (hq : s l (n - 1) = 0) : K1row n s r = 0 := by
  unfold K1row
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp [q, fst_eq_of_mem_termsOf hr ht, hq]

/-- `K₃(r) = 0` on a column ending in `l` when `s_{l,n-1} = 0`. -/
theorem K3row_soft (n l : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) (hr : r.getLast? = some l)
    (hq : s l (n - 1) = 0) : K3row n s r = 0 := by
  unfold K3row
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp [q, fst_eq_of_mem_termsOf hr ht, hq]

end

/-! ### B. The period entries with a soft last column letter -/

section

variable {K : Type*} [CommRing K]

theorem getLast_ne_of_not_mem {W : List ℕ} {l : ℕ} (h : l ∉ W) : W.getLast? ≠ some l := by
  intro e
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp e
  simp at h

theorem head_ne_of_not_mem {W : List ℕ} {l : ℕ} (h : l ∉ W) : W.head? ≠ some l := by
  intro e
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp e
  simp at h

theorem ne_singleton_of_not_mem {W : List ℕ} {l : ℕ} (h : l ∉ W) : W ≠ [l] := by
  rintro rfl
  simp at h

/-- The correction part vanishes when the last letters differ. -/
theorem Cv_snoc_off (t : ℕ → ℕ → K) (l : ℕ) (β D : List ℕ) (h : β.getLast? ≠ some l) :
    Cv t β (D ++ [l]) = 0 := by
  cases β using List.reverseRecOn with
  | nil => exact Cv_nil_row t _
  | append_singleton β b _ =>
    rw [Cv_snoc]
    have hb : b ≠ l := by
      intro e
      apply h
      simp [e]
    simp [hb]

/-- A split summand whose letters avoid `l` vanishes after one `L_snoc` step. -/
theorem linearRec_snoc_avoid (t : ℕ → ℕ → K) (l : ℕ) (U V D : List ℕ) (hU : l ∉ U)
    (hV : l ∉ V) : linearRec t U V (D ++ [l]) = 0 := by
  rw [L_snoc]
  simp [getLast_ne_of_not_mem hU, getLast_ne_of_not_mem hV, head_ne_of_not_mem hV,
    ne_singleton_of_not_mem hV]

/-- The boundary part with a soft last column letter that does not occur in the row. -/
theorem Bv_snoc_not_mem (t : ℕ → ℕ → K) (e l : ℕ) (β D : List ℕ) (h : l ∉ β) :
    Bv t e β (D ++ [l]) = 0 := by
  unfold Bv
  rw [← splitSum_zero β]
  apply splitSum_congr
  intro U V hUV _
  have hU : l ∉ U := fun m => h (hUV ▸ List.mem_append_left _ m)
  have hV : l ∉ V := fun m => h (hUV ▸ List.mem_append_right _ m)
  rw [linearRec_snoc_avoid t l U V D hU hV, mul_zero]

/-- **The boundary part at a soft last column letter (exact).**  For a row `A ++ l :: C` with
`l ∉ A`, `l ∉ C`, `C ≠ []`, only the two splits at the letter `l` survive and they combine to
`-t_{l,e} · linearRec t A C D`. -/
theorem Bv_split (t : ℕ → ℕ → K) (e l : ℕ) (A C D : List ℕ) (hA : l ∉ A) (hC : l ∉ C)
    (hC0 : C ≠ []) :
    Bv t e (A ++ l :: C) (D ++ [l]) = -(t l e) * linearRec t A C D := by
  have hlastC : C.getLast? ≠ some l := getLast_ne_of_not_mem hC
  have hlastlC : (l :: C).getLast? ≠ some l := by
    rw [show l :: C = [l] ++ C from rfl, List.getLast?_append_of_ne_nil _ hC0]
    exact hlastC
  unfold Bv
  rw [splitSum_append]
  have h1 : splitSum (fun U V => kd t e (V ++ l :: C) * linearRec t U (V ++ l :: C) (D ++ [l]))
      A = 0 := by
    rw [← splitSum_zero A]
    apply splitSum_congr
    intro U V hUV hV0
    have hU : l ∉ U := fun m => hA (hUV ▸ List.mem_append_left _ m)
    have hV : l ∉ V := fun m => hA (hUV ▸ List.mem_append_right _ m)
    have hl1 : (V ++ l :: C).getLast? ≠ some l := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hlastlC
    have hl2 : (V ++ l :: C).head? ≠ some l := by
      rw [List.head?_append_of_ne_nil _ hV0]
      exact head_ne_of_not_mem hV
    have hl3 : V ++ l :: C ≠ [l] := by
      intro e'
      have := congrArg List.length e'
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have : V.length ≠ 0 := by simpa using hV0
      omega
    rw [L_snoc, if_neg (getLast_ne_of_not_mem hU), if_neg hl1, if_neg hl2,
      if_neg (fun h => hl3 h.1)]
    simp
  rw [h1, zero_add, splitSum_cons]
  obtain ⟨c, C', rfl⟩ := List.exists_cons_of_ne_nil hC0
  rw [splitSum_cons]
  have hc : c ≠ l := fun e' => hC (e' ▸ List.mem_cons_self)
  have hC' : l ∉ C' := fun m => hC (List.mem_cons_of_mem _ m)
  have h2 : splitSum (fun U V => kd t e V * linearRec t (A ++ l :: c :: U) V (D ++ [l])) C' = 0 := by
    rw [← splitSum_zero C']
    apply splitSum_congr
    intro U V hUV _
    have hU : l ∉ c :: U := by
      intro m
      rcases List.mem_cons.mp m with m | m
      · exact hc m.symm
      · exact hC' (hUV ▸ List.mem_append_left _ m)
    have hV : l ∉ V := fun m => hC' (hUV ▸ List.mem_append_right _ m)
    have hl0 : (A ++ l :: c :: U).getLast? ≠ some l := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rw [show l :: c :: U = [l] ++ (c :: U) from rfl,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact getLast_ne_of_not_mem hU
    rw [L_snoc, if_neg hl0, if_neg (getLast_ne_of_not_mem hV), if_neg (head_ne_of_not_mem hV),
      if_neg (fun h => ne_singleton_of_not_mem hV h.1)]
    simp
  rw [h2, add_zero, List.append_nil, L_snoc, L_snoc]
  have hA' : A.getLast? ≠ some l := getLast_ne_of_not_mem hA
  have hne1 : (l :: c :: C') ≠ [l] := by simp
  have hne2 : (c :: C') ≠ [l] := ne_singleton_of_not_mem hC
  have hlast2 : (A ++ l :: []).getLast? = some l := by simp
  have hdrop : (A ++ [l]).dropLast = A := by simp
  simp only [hA', hlastlC, hne1, hlastC, hne2, ite_false, List.head?_cons, ite_true,
    List.tail_cons, show (A ++ [l]).getLast? = some l by simp, hdrop, Option.some.injEq, hc,
    false_and]
  rw [kd_cons]
  ring

theorem Bv_snoc_soft (t : ℕ → ℕ → K) (e l : ℕ) (β D : List ℕ) (hnd : β.Nodup)
    (hlast : β.getLast? ≠ some l) (h0 : t l e = 0) : Bv t e β (D ++ [l]) = 0 := by
  by_cases hm : l ∈ β
  · obtain ⟨A, C, rfl⟩ := List.append_of_mem hm
    have hnd' := List.nodup_middle.mp hnd
    have hlA : l ∉ A := fun m => (List.nodup_cons.mp hnd').1 (List.mem_append_left _ m)
    have hlC : l ∉ C := fun m => (List.nodup_cons.mp hnd').1 (List.mem_append_right _ m)
    have hC0 : C ≠ [] := by
      rintro rfl
      apply hlast
      simp
    rw [Bv_split t e l A C D hlA hlC hC0, h0]
    ring
  · exact Bv_snoc_not_mem t e l β D hm

/-- **The period entry at a soft last column letter.** -/
theorem Pv_snoc_soft (t : ℕ → ℕ → K) (e l : ℕ) (β D : List ℕ) (hnd : β.Nodup)
    (hlast : β.getLast? ≠ some l) (h0 : t l e = 0) : Pv t e β (D ++ [l]) = 0 := by
  unfold Pv
  rw [Cv_snoc_off t l β D hlast, Bv_snoc_soft t e l β D hnd hlast h0, sub_zero]

end

section

variable {K : Type*} [Field K] [CharZero K]

theorem nodup_of_mem_columns {n : ℕ} {β : List ℕ} (h : β ∈ columns n) : β.Nodup :=
  (List.mem_permutations'.mp h).nodup_iff.mpr List.nodup_range'

/-- **The actual period vanishes** on a legal entry whose column ends in `l` and whose row does not,
as soon as `s_{l,n-1} = 0`. -/
theorem actualPeriod_soft (n l : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ) (hβ : β ∈ columns n)
    (hδ : δ ∈ columns n) (hδl : δ.getLast? = some l) (hβl : β.getLast? ≠ some l)
    (hl : l ≤ n - 1) (hq : s l (n - 1) = 0) : actualPeriod K n s β δ = 0 := by
  rw [TDomainFactorisation240.actualPeriod_eq_Pv n s β δ hβ hδ]
  obtain ⟨D, rfl⟩ := List.getLast?_eq_some_iff.mp hδl
  exact Pv_snoc_soft _ _ l β D (nodup_of_mem_columns hβ) hβl
    (by simp [DiskPeriodBG.sp, hl, hq])

/-! ### Z. The endpoint algebraic zero -/

/-- **The canonical disk source with the actual period vanishes** whenever `s_{l,n-1} = 0` and the
column vector is supported on the columns ending in `l`. -/
theorem diskSourceCanonical_soft_zero (n l : ℕ) (s : ℕ → ℕ → K) (C : List ℕ → K)
    (hl : l ≤ n - 1) (hq : s l (n - 1) = 0)
    (hC : ∀ r ∈ columns n, r.getLast? ≠ some l → C r = 0) :
    diskSourceCanonical n s (actualPeriod K n s) C = 0 := by
  unfold diskSourceCanonical
  have h3 : ((columns n).map fun r => K3row n s r * C r).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    by_cases h : r.getLast? = some l
    · rw [K3row_soft n l s r h hq, zero_mul]
    · rw [hC r hr h, mul_zero]
  have h1 : ((columns n).map fun r => K1row n s r *
      ((columns n).map fun r' => actualPeriod K n s r r' * C r').sum).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    by_cases h : r.getLast? = some l
    · rw [K1row_soft n l s r h hq, zero_mul]
    · have hin : ((columns n).map fun r' => actualPeriod K n s r r' * C r').sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
        by_cases h' : r'.getLast? = some l
        · rw [actualPeriod_soft n l s r r' hr hr' h' h hl hq, zero_mul]
        · rw [hC r' hr' h', mul_zero]
      rw [hin, mul_zero]
  rw [h3, h1]
  simp

end


/-! ### C. The Cayley columns at the soft endpoint -/

section

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The contiguous channel exclusions of 029 give `CayleySingleSoft.Reg` on an odd word. -/
theorem reg_of_regularWord (B : LinearMap.BilinForm K V) (w : List V) (hw : w.length % 2 = 1)
    (h : DiskSource.RegularWord B w) : CayleySingleSoft.Reg B w := by
  intro u hu ho h3 hl
  obtain ⟨s, t, hst⟩ := hu
  have hsub : DiskSource.subBlock w s.length u.length = u := by
    rw [← hst, DiskSource.subBlock, List.append_assoc, List.drop_left, List.take_left]
  have hlen : w.length = s.length + u.length + t.length := by
    rw [← hst]; simp only [List.length_append]
  have := h s.length u.length h3 (by omega) ho (by omega)
  rw [hsub] at this
  exact this

theorem length_of_mem_columns {n : ℕ} {r : List ℕ} (hr : r ∈ columns n) : r.length = n - 3 := by
  simpa [hardLabels] using (List.mem_permutations'.mp hr).length_eq

/-- **(A) Endpoint Adler zero of a column not ending in the soft label.**  The actual Cayley entry of
a column `r` containing the soft label `l` at a position other than the last one vanishes at a null
conserved endpoint, under the contiguous channel exclusions (029 `RegularWord`) of the amputated
word. -/
theorem Cvec_endpoint_zero (B : LinearMap.BilinForm K V) (p : ℕ → V) (P : V) (n l : ℕ)
    (hn : 6 ≤ n) (he : Even n) (r : List ℕ) (hr : r ∈ columns n) (hlr : l ∈ r)
    (hlast : r.getLast? ≠ some l) (hx : p l = 0) (hnull : ∀ i ∈ 1 :: r, B (p i) (p i) = 0)
    (hP : B P P = 0) (hc : p 1 + (r.map p).sum + P = 0)
    (hreg : DiskSource.RegularWord B (DiskSource.diskWord K p P r).dropLast) :
    DiskSource.Cvec B p P n r = 0 := by
  have hlen := length_of_mem_columns hr
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hlr
  have hr2 : r2 ≠ [] := by
    rintro rfl
    apply hlast
    simp
  have hodd : ((p 1 :: r1.map p) ++ 0 :: (r2.map p ++ [(1 / 2 : K) • P])).length % 2 = 1 := by
    obtain ⟨m, hm⟩ := he
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at hlen ⊢
    omega
  have hword : [p 1] ++ (r1 ++ l :: r2).map p ++ [(1 / 2 : K) • P, (1 / 2 : K) • P] =
      (p 1 :: r1.map p) ++ 0 :: ((r2.map p ++ [(1 / 2 : K) • P]) ++ [(1 / 2 : K) • P]) := by
    simp [hx]
  have hdrop : (DiskSource.diskWord K p P (r1 ++ l :: r2)).dropLast =
      (p 1 :: r1.map p) ++ 0 :: (r2.map p ++ [(1 / 2 : K) • P]) := by
    rw [DiskSource.diskWord, hword,
      show (p 1 :: r1.map p) ++ 0 :: ((r2.map p ++ [(1 / 2 : K) • P]) ++ [(1 / 2 : K) • P]) =
        ((p 1 :: r1.map p) ++ 0 :: (r2.map p ++ [(1 / 2 : K) • P])) ++ [(1 / 2 : K) • P] by simp,
      List.dropLast_concat]
  rw [DiskSource.Cvec, hword]
  refine CayleySingleSoft.amplitude_soft_zero_of_conservation _ _ _ ?_ ?_ hodd ?_ ?_
  · intro v hv
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | rfl)
    · exact hnull 1 List.mem_cons_self
    · exact hnull i (by simp [hi])
    · exact hnull i (by simp [hi])
    · simp [hP]
  · exact reg_of_regularWord B _ hodd (hdrop ▸ hreg)
  · simp [hP]
  · have h2 : (1 / 2 : K) • P + (1 / 2 : K) • P = P := by
      rw [← add_smul]; norm_num
    have e : CayleyTrees.total ((p 1 :: r1.map p) ++ 0 :: (r2.map p ++ [(1 / 2 : K) • P])) +
        (1 / 2 : K) • P = p 1 + ((r1 ++ l :: r2).map p).sum + P := by
      simp only [CayleyTrees.total, List.sum_append, List.sum_cons, List.sum_nil,
        List.map_append, List.map_cons, hx]
      generalize (1 / 2 : K) • P = h at h2 ⊢
      rw [← h2]
      abel
    rw [e]
    exact hc

end

section

variable {L : Type*} [Field L] [CharZero L] {W : Type*} [AddCommGroup W] [Module L W]

/-- **Reversal and rerooting of the column ending in the soft label.**  039 `numer_reverse` and 010
`numer_reroot` turn the actual Cayley entry of `r₀ ++ [l]` into the numerator with first letter `l`,
the reversed lower word `(1 :: r₀).reverse` and the half-parent last. -/
theorem Cvec_last_reroot (D : LinearMap.BilinForm L W) (q : ℕ → W) (P : W) (n l : ℕ)
    (r0 : List ℕ) (h0 : r0.length % 2 = 0) (hc : q 1 + ((r0 ++ [l]).map q).sum + P = 0) :
    DiskSource.Cvec D q P n (r0 ++ [l]) =
      CayleyTrees.numer D (q l :: (((1 :: r0).reverse).map q ++ [(1 / 2 : L) • P])) := by
  have e1 : DiskSource.Cvec D q P n (r0 ++ [l]) =
      CayleyTrees.numer D (q 1 :: (r0.map q ++ [q l, (1 / 2 : L) • P])) := by
    rw [DiskSource.Cvec, CayleyTrees.amplitude]
    congr 1
    rw [show [q 1] ++ (r0 ++ [l]).map q ++ [(1 / 2 : L) • P, (1 / 2 : L) • P] =
        (q 1 :: (r0.map q ++ [q l, (1 / 2 : L) • P])) ++ [(1 / 2 : L) • P] by simp,
      List.dropLast_concat]
  rw [e1, ← CayleyShuffleReverse.numer_reverse D]
  have e2 : (q 1 :: (r0.map q ++ [q l, (1 / 2 : L) • P])).reverse =
      (1 / 2 : L) • P :: (q l :: ((r0.map q).reverse ++ [q 1])) := by
    simp
  have hw : (q l :: ((r0.map q).reverse ++ [q 1])).length % 2 = 0 := by
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_map,
      List.length_nil]
    omega
  rw [e2, CayleyReroot.numer_reroot D _ _ hw]
  congr 1
  have h2 : (1 / 2 : L) • P + (1 / 2 : L) • P = P := by
    rw [← add_smul]; norm_num
  have hsum : -((1 / 2 : L) • P + (q l :: ((r0.map q).reverse ++ [q 1])).sum) =
      (1 / 2 : L) • P := by
    have hs : (q l :: ((r0.map q).reverse ++ [q 1])).sum =
        q 1 + ((r0 ++ [l]).map q).sum := by
      simp only [List.sum_cons, List.sum_append, List.sum_reverse, List.sum_nil, List.map_append,
        List.map_cons, List.map_nil]
      abel
    rw [hs, eq_neg_of_add_eq_zero_left hc]
    calc -((1 / 2 : L) • P + -P) = P - (1 / 2 : L) • P := by abel
      _ = (1 / 2 : L) • P := by rw [sub_eq_iff_eq_add, h2]
  rw [hsum]
  simp

end

section

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module (LaurentSeries K) W]

open CayleySoftRegular CayleyRemainderSpecialization

/-- **(D) The column ending in the soft label specializes** (to half the endpoint numerator of the
reversed lower word), through `Cvec_last_reroot` and 055 `numerator_specializes_half` with soft
first letter `l`. -/
theorem Cvec_last_specializes (B : LinearMap.BilinForm K V)
    (D : LinearMap.BilinForm (LaurentSeries K) W) (p : ℕ → V) (q : ℕ → W) (P : W)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j))) (n l : ℕ) (r0 : List ℕ)
    (h2 : 2 ≤ r0.length) (h0 : r0.length % 2 = 0) (hx : p l = 0)
    (hn : ∀ i ∈ 1 :: r0, B (p i) (p i) = 0) (ha : B (p (n - 1)) (p (n - 1)) = 0)
    (hrem : RemainingChannels B p (l :: ((1 :: r0).reverse ++ [n - 1])))
    (hpro : ProperChannels B p (1 :: r0).reverse)
    (hs : ∀ u v, D u v = D v u) (hql : D (q l) (q l) = 0) (hP : D P P = 0)
    (hc : q 1 + ((r0 ++ [l]).map q).sum + P = 0) (hne : D (q l) P ≠ 0)
    (hqa : q (n - 1) = (1 / 2 : LaurentSeries K) • P) :
    Specializes (DiskSource.Cvec D q P n (r0 ++ [l]))
      ((1 / 2 : K) * CayleyTrees.numer B (((1 :: r0).reverse).map p)) := by
  rw [Cvec_last_reroot D q P n l r0 h0 hc, ← hqa]
  have hc' : q l + (((1 :: r0).reverse).map q).sum + P = 0 := by
    have hs : q l + (((1 :: r0).reverse).map q).sum = q 1 + ((r0 ++ [l]).map q).sum := by
      simp only [List.map_reverse, List.sum_reverse, List.map_cons, List.sum_cons,
        List.map_append, List.map_nil, List.sum_append, List.sum_nil]
      abel
    rw [hs]
    exact hc
  exact CayleyPionLimit.numerator_specializes_half B D p q hpair l (n - 1) ((1 :: r0).reverse) P
    (by simp; omega) (by simp; omega) hx (fun i hi => hn i (by simp at hi ⊢; tauto)) ha hrem hpro hs
    hql hP hc' hne hqa

end


/-! ### D. The power-series path theorem (227 form) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open ChiralSoftRegular CayleyRemainderSpecialization

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem atZero_add_vec (u v : ι → PowerSeries K) : atZero (u + v) = atZero u + atZero v := by
  funext j
  simp [atZero]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem legS_hard (k : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ n - 2) : DiskShiftFamily.legS k Q n i = k i := by
  simp [DiskShiftFamily.legS, h1, h2]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem legS_half (k : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn : 3 ≤ n) :
    DiskShiftFamily.legS k Q n (n - 1) = DiskShiftFamily.halfVec Q := by
  simp only [DiskShiftFamily.legS, ite_eq_right (show ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega),
    true_or, ite_true]

omit [CharZero K] in
theorem endpoint_null (G : Matrix ι ι K) (u : ι → PowerSeries K) (h : seriesMetric G u u = 0) :
    Matrix.toBilin' G (atZero u) (atZero u) = 0 := by
  rw [← metric_zero, h, map_zero]

omit [CharZero K] in
theorem lift_null (G : Matrix ι ι K) (u : ι → PowerSeries K) (h : seriesMetric G u u = 0) :
    metric G (lift u) (lift u) = 0 := by
  rw [metric_lift, h, map_zero]

theorem mem_hardLabels_bounds {n i : ℕ} (hi : i ∈ hardLabels n) : 2 ≤ i ∧ i ≤ n - 2 := by
  simp only [hardLabels, List.mem_range'_1] at hi
  omega

/-- **The Adler zero of the actual disk source at a non-root soft label, on a power-series path.**
The actual polynomial-period disk source `sourceAlong` of a null conserved power-series path whose
hard leg `l ∈ {2, …, n-2}` is soft specializes to `0`.  Hypotheses: the pairing condition `hne`
of the soft leg with the parent, and three endpoint channel conditions (029 `RegularWord` of the
amputated words of the columns not ending in `l`; 055 `RemainingChannels`/`ProperChannels` of the
rerooted words of the columns ending in `l`). -/
theorem sourceAlong_specializes_zero_nonroot (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n l : ℕ) (hn : 6 ≤ n) (he : Even n) (hl2 : 2 ≤ l)
    (hln : l ≤ n - 2)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hx : atZero (k l) = 0)
    (hknull : ∀ i, 1 ≤ i → i ≤ n - 2 → seriesMetric G (k i) (k i) = 0)
    (hQ : seriesMetric G Q Q = 0)
    (hc : CayleyTrees.total ((1 :: hardLabels n).map k) + Q = 0)
    (hne : metric G (lift (k l)) (lift Q) ≠ 0)
    (hregw : ∀ r ∈ columns n, r.getLast? ≠ some l →
      DiskSource.RegularWord (Matrix.toBilin' G)
        (DiskSource.diskWord K (fun i => atZero (DiskShiftFamily.legS k Q n i)) (atZero Q) r).dropLast)
    (hrem : ∀ r0 : List ℕ, r0 ++ [l] ∈ columns n →
      RemainingChannels (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
        (l :: ((1 :: r0).reverse ++ [n - 1])))
    (hpro : ∀ r0 : List ℕ, r0 ++ [l] ∈ columns n →
      ProperChannels (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
        (1 :: r0).reverse) :
    CayleySoftRegular.Specializes (ActualSourceCutSpecialization203.sourceAlong G k Q n) 0 := by
  have hleg : ∀ i, 1 ≤ i → i ≤ n - 2 → DiskShiftFamily.legS k Q n i = k i :=
    fun i h1 h2 => legS_hard k Q n i h1 h2
  have hc1 : k 1 + ((hardLabels n).map k).sum + Q = 0 := by
    simpa only [CayleyTrees.total, List.map_cons, List.sum_cons, add_assoc] using hc
  have hsumperm : ∀ r ∈ columns n, (r.map k).sum = ((hardLabels n).map k).sum :=
    fun r hr => ((List.mem_permutations'.mp hr).map k).sum_eq
  have hmapq : ∀ r ∈ columns n,
      r.map (fun i => lift (DiskShiftFamily.legS k Q n i)) = (r.map k).map lift := by
    intro r hr
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hb := mem_hardLabels_bounds ((List.mem_permutations'.mp hr).subset hi)
    simp only [Function.comp_apply, hleg i (by omega) hb.2]
  have hmapp : ∀ r ∈ columns n,
      r.map (fun i => atZero (DiskShiftFamily.legS k Q n i)) = (r.map k).map atZero := by
    intro r hr
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hb := mem_hardLabels_bounds ((List.mem_permutations'.mp hr).subset hi)
    simp only [Function.comp_apply, hleg i (by omega) hb.2]
  have hcq : ∀ r ∈ columns n, lift (DiskShiftFamily.legS k Q n 1) +
      (r.map (fun i => lift (DiskShiftFamily.legS k Q n i))).sum + lift Q = 0 := by
    intro r hr
    rw [hmapq r hr, lift_sum, hsumperm r hr, hleg 1 le_rfl (by omega),
      ← ShiftPionLabelOne227.lift_add_vec, ← ShiftPionLabelOne227.lift_add_vec, hc1]
    exact DiskShiftFamily.lift_zero
  have hc0 : ∀ r ∈ columns n, atZero (DiskShiftFamily.legS k Q n 1) +
      (r.map (fun i => atZero (DiskShiftFamily.legS k Q n i))).sum + atZero Q = 0 := by
    intro r hr
    rw [hmapp r hr, zero_sum, hsumperm r hr, hleg 1 le_rfl (by omega), ← atZero_add_vec,
      ← atZero_add_vec, hc1]
    exact DiskShiftFamily.atZero_zero
  have hx0 : atZero (DiskShiftFamily.legS k Q n l) = 0 := by rw [hleg l (by omega) hln, hx]
  have hnull0 : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (DiskShiftFamily.legS k Q n i))
        (atZero (DiskShiftFamily.legS k Q n i)) = 0 := by
    intro i h1 h2
    rw [hleg i h1 h2]
    exact endpoint_null G _ (hknull i h1 h2)
  have hQ0 : Matrix.toBilin' G (atZero Q) (atZero Q) = 0 := endpoint_null G Q hQ
  have hlmem : l ∈ hardLabels n := by
    simp only [hardLabels, List.mem_range'_1]
    omega
  -- the endpoint limit vector of the Cayley columns
  let cLim : List ℕ → K := fun r => if r.getLast? = some l then
      (1 / 2 : K) * CayleyTrees.numer (Matrix.toBilin' G)
        (((1 :: r.dropLast).reverse).map fun i => atZero (DiskShiftFamily.legS k Q n i))
    else DiskSource.Cvec (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
      (atZero Q) n r
  have hC : ∀ r ∈ columns n, CayleySoftRegular.Specializes
      (DiskSource.Cvec (metric G) (fun i => lift (DiskShiftFamily.legS k Q n i)) (lift Q) n r)
      (cLim r) := by
    intro r hr
    by_cases h : r.getLast? = some l
    · obtain ⟨r0, rfl⟩ := List.getLast?_eq_some_iff.mp h
      have hlen := length_of_mem_columns hr
      simp only [List.length_append, List.length_singleton] at hlen
      simp only [cLim, if_pos h, List.dropLast_concat]
      refine Cvec_last_specializes (Matrix.toBilin' G) (metric G) _ _ (lift Q)
        (fun i j => ShiftPionLabelOne227.pairing_specializes G _ _) n l r0 (by omega)
        (by obtain ⟨m, hm⟩ := he; omega) hx0 ?_ ?_ (hrem r0 hr) (hpro r0 hr)
        (ShiftPionLabelOne227.metric_symm G hG) ?_ (lift_null G Q hQ) (hcq _ hr) ?_ ?_
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hnull0 1 le_rfl (by omega)
        · have hb := mem_hardLabels_bounds ((List.mem_permutations'.mp hr).subset
            (List.mem_append_left _ hi))
          exact hnull0 i (by omega) hb.2
      · rw [legS_half k Q n (by omega), DiskShiftFamily.atZero_halfVec]
        simp [hQ0]
      · rw [hleg l (by omega) hln]
        exact lift_null G _ (hknull l (by omega) hln)
      · simpa only [hleg l (by omega) hln] using hne
      · simp only [legS_half k Q n (by omega)]
        exact DiskShiftFamily.lift_halfVec Q
    · simp only [cLim, if_neg h]
      exact DiskShiftFamily.Cvec_specializes G (DiskShiftFamily.legS k Q n) Q n r (hregw r hr h)
  have hCz : ∀ r ∈ columns n, r.getLast? ≠ some l → cLim r = 0 := by
    intro r hr h
    simp only [cLim, if_neg h]
    refine Cvec_endpoint_zero (Matrix.toBilin' G) _ (atZero Q) n l hn he r hr
      ((List.mem_permutations'.mp hr).symm.subset hlmem) h hx0 ?_ hQ0 (hc0 r hr) (hregw r hr h)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hnull0 1 le_rfl (by omega)
    · have hb := mem_hardLabels_bounds ((List.mem_permutations'.mp hr).subset hi)
      exact hnull0 i (by omega) hb.2
  have hq0 : DiskSource.mandelstam (Matrix.toBilin' G)
      (fun i => atZero (DiskShiftFamily.legS k Q n i)) (atZero Q) n l (n - 1) = 0 := by
    simp only [DiskSource.mandelstam, DiskSource.endpointLegN,
      if_pos (show 1 ≤ l ∧ l ≤ n - 2 by omega), hx0, map_zero, LinearMap.zero_apply, mul_zero]
  have hspec := DiskShiftFamily.diskSourceCanonical_specializes n _
    (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
      (atZero Q) n)
    (actualPeriod (LaurentSeries K) n
      (DiskSource.mandelstam (metric G) (fun i => lift (DiskShiftFamily.legS k Q n i)) (lift Q) n))
    (actualPeriod K n
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
        (atZero Q) n)) _ cLim
    (fun i j => DiskShiftFamily.mandelstam_specializes G (DiskShiftFamily.legS k Q n) Q n i j)
    (fun r _ r' _ => DiskShiftFamily.P2of_specializes DiskActualPeriodFamily.family n _ _
      (fun i j => DiskShiftFamily.mandelstam_specializes G (DiskShiftFamily.legS k Q n) Q n i j)
      r r') hC
  rw [diskSourceCanonical_soft_zero n l _ cLim (by omega) hq0 hCz] at hspec
  rw [ShiftPionLabelOne227.sourceAlong_eq_legS G k Q n (by omega)]
  exact hspec

end


/-! ### E. The 031 shift: the Adler zero at the pion point of a label `i ≠ 0` (244 `hrest`) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open ChiralSoftRegular CayleyRemainderSpecialization

/-- **The endpoint channel conditions at a soft label** (a condition on the endpoint momenta
`atZero ∘ legS k Q n` only): 029 `RegularWord` of the amputated words of the columns not ending in
`l`, and 055 `RemainingChannels`/`ProperChannels` of the rerooted words of the columns ending in
`l`.  These are exactly the channel hypotheses of `sourceAlong_specializes_zero_nonroot`. -/
def SoftLabelChannels (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n l : ℕ) : Prop :=
  (∀ r ∈ columns n, r.getLast? ≠ some l →
    DiskSource.RegularWord (Matrix.toBilin' G)
      (DiskSource.diskWord K (fun i => atZero (DiskShiftFamily.legS k Q n i)) (atZero Q) r).dropLast) ∧
  (∀ r0 : List ℕ, r0 ++ [l] ∈ columns n →
    RemainingChannels (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
      (l :: ((1 :: r0).reverse ++ [n - 1]))) ∧
  (∀ r0 : List ℕ, r0 ++ [l] ∈ columns n →
    ProperChannels (Matrix.toBilin' G) (fun i => atZero (DiskShiftFamily.legS k Q n i))
      (1 :: r0).reverse)

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The one-based hard label `i + 1` of the 031 dictionary carries the momentum of `some i`. -/
theorem kOf_succ {V : Type*} [Zero V] {N : ℕ} (s : Option (Fin N) → ι → V) (i : Fin N) :
    DiskShiftFamily.kOf s (i.val + 1) = s (some i) := by
  simp [DiskShiftFamily.kOf, show i.val + 1 ≤ N from i.isLt]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- **The hard leg `i + 1` is soft at the pion point `(a (some i))⁻¹` of the 031 shift.** -/
theorem shift_leg_soft {N : ℕ} (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (i : Fin N) (ha : a (some i) ≠ 0) :
    atZero (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹) (i.val + 1)) =
      0 := by
  rw [kOf_succ, SourceShiftSoft.atZero_shiftSeries, inv_mul_cancel₀ ha, sub_self, zero_smul]

omit [CharZero K] in
/-- The soft-leg/parent pairing condition on the shift path follows from the undeformed pairing
`B(p (some i), p none) ≠ 0` (generalisation of 227 `hne_of_pairing` to every label). -/
theorem hne_of_pairing_label {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (i : Fin N) (b : K)
    (hB : Matrix.toBilin' G (p (some i)) (p none) ≠ 0) :
    metric G (lift (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b) (i.val + 1)))
      (lift (SourceShiftSoft.shiftSeries p a b none)) ≠ 0 := by
  rw [kOf_succ, metric_lift, ShiftPionLabelOne227.seriesMetric_shiftSeries]
  intro h0
  have h1 := SourceShiftSoft.inclusion_injective (h0.trans (map_zero _).symm)
  refine mul_ne_zero (mul_ne_zero (ShiftPionLabelOne227.shiftCoeff_ne_zero _ _)
    (ShiftPionLabelOne227.shiftCoeff_ne_zero _ _)) ?_ h1
  intro hC
  apply hB
  simpa using congrArg PowerSeries.constantCoeff hC

/-- **The Adler zero at the pion point of a hard label `i ≠ 0` on the 031 shift** (226 field (F) at
the label `i`).  Hypotheses: the 031 shift identity, nullness, symmetry, `4 ≤ N`, `Even N`,
`a (some i) ≠ 0`, the undeformed pairing `B(p (some i), p none) ≠ 0`, and the endpoint channel
conditions `SoftLabelChannels` at the pion point. -/
theorem hpion_label_of_generic {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hshift : ∀ z : K, ∑ i, (1 - z * a i) • p i = 0)
    (i : Fin N) (hi : i ≠ ⟨0, by omega⟩) (ha : a (some i) ≠ 0)
    (hB : Matrix.toBilin' G (p (some i)) (p none) ≠ 0)
    (hdom : SoftLabelChannels G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p a (a (some i))⁻¹ none) (N + 2) (i.val + 1)) :
    ∃ A : PowerSeries K,
      SourceShiftSoft.εr (a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a) =
        inclusion (PowerSeries.X * A) := by
  have hi1 : 1 ≤ i.val := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact absurd (Fin.ext h) hi
    · exact h
  have hiN := i.isLt
  obtain ⟨hregw, hrem, hpro⟩ := hdom
  apply ShiftPionLabelOne227.exists_X_mul_of_specializes_zero
  rw [ActualShiftHalfParent209.actual_shift_source_dictionary]
  exact sourceAlong_specializes_zero_nonroot G _ _ (N + 2) (i.val + 1) (by omega)
    (he.add even_two) (by omega) (by omega) hG (shift_leg_soft p a i ha)
    (fun j _ _ => ShiftPionLabelOne227.shift_leg_null G p a _ hnull j)
    (ShiftPionLabelOne227.shift_parent_null G p a _ hnull)
    (ShiftPionLabelOne227.shift_conserve p a hshift _)
    (hne_of_pairing_label G p a i _ hB) hregw hrem hpro

/-- **244 `RowInputsLow.hrest` from kinematic genericity.**  The conclusion is literally the type
of the 244 field `hrest` (226 (F) at every label other than `⟨0, _⟩`) for a 031 `ShiftWitness`;
the hypotheses are the undeformed soft-leg/parent pairings and the endpoint channel conditions at
each pion point, besides nullness, symmetry, `4 ≤ N` and `Even N`. -/
theorem hrest_of_generic {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hB : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → Matrix.toBilin' G (p (some i)) (p none) ≠ 0)
    (hdom : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → SoftLabelChannels G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹ none) (N + 2) (i.val + 1)) :
    ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X * A) :=
  fun i hi => hpion_label_of_generic G p s.a hN he hG hnull s.hshift i hi (s.ha0 _) (hB i hi)
    (hdom i hi)

/-- **226 (F) at every label** from kinematic genericity: 227 at the label `⟨0, _⟩` (its `hne`,
`hother`) together with `hrest_of_generic` at the other labels. -/
theorem hpion_all_labels_of_generic {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (s : DiskFirstDifference.ShiftWitness G p) (hN : 4 ≤ N) (he : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0)
    (hne : metric G
        (lift (DiskShiftFamily.kOf
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹) 1))
        (lift (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none)) ≠ 0)
    (hother : ∀ r ∈ columns (N + 2), ∀ T : List ℕ,
      T.Sublist (r ++ [N + 1]) → 2 ≤ T.length →
      T.length < (r ++ [N + 1]).length → ¬ T.Perm r →
      DiskPeriodBG.sA (PhysicalMassDictionary160.pairTable (Matrix.toBilin' G)
        (fun i => atZero (DiskShiftFamily.legS
          (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹))
          (SourceShiftSoft.shiftSeries p s.a (s.a (some ⟨0, by omega⟩))⁻¹ none) (N + 2) i))) T ≠ 0)
    (hB : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → Matrix.toBilin' G (p (some i)) (p none) ≠ 0)
    (hdom : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → SoftLabelChannels G
      (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹))
      (SourceShiftSoft.shiftSeries p s.a (s.a (some i))⁻¹ none) (N + 2) (i.val + 1)) :
    ∀ i : Fin N, ∃ A : PowerSeries K,
      SourceShiftSoft.εr (s.a (some i))⁻¹
          (DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p s.a) =
        inclusion (PowerSeries.X * A) :=
  ShiftPionLabelOne227.hpion_expansions_of_other_labels G p s.a hN he hG hnull s.hshift (s.ha0 _)
    hne hother (hrest_of_generic G p s hN he hG hnull hB hdom)

end

end

end YMEYM.NonRootPionZero253
