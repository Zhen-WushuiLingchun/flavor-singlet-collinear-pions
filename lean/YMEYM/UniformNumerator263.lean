import YMEYM.EndgameFrame262
import YMEYM.GramTableDeterminacy256
import YMEYM.DiskPresentationDenominator143
import YMEYM.SourceDenominator
import YMEYM.ActualSourceCutSpecialization203
import YMEYM.LinearDivisorCriterion255

/-!
# Component 263 (task BF): one uniform cleared-denominator numerator for `A_disk − A_χ`

Author-side development, not accepted; Claude same-family review pending.
**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it or any paper
statement.**

The frozen subring results (026 `numer_curr_mem`, 027 `treeSum_mul_cden_mem`, 143
`actual_source_mul_presentationDen_mem`) give one numerator per configuration; their proofs case-split
on `prop B w = 0` and erase denominators by value, so they are not uniform.  Here the numerator is
built **once**, as an explicit polynomial with rational coefficients, by a fuelled recursion on label
words that mirrors the literal Cayley recursion with every division cleared (fraction-free
recursion).  No ring homomorphism out of a fraction field, no localization and no choice from a
universe-specific existential is used.

* A. label-word polynomial Cayley calculus (`ppair`, `pprop`, `pvertex`, `pcdFuel`, `pndFuel`, `pcd`,
  `pnd`, `ppden`, `pVlist`, `ptBlock`, `ptreeNum`) and its evaluation lemmas;
* B. polynomial copies of the 029 rows `E`, `K1row`, `K3row`;
* C. the disk part (`pdiskNum` = `diskSource · presentationDen`);
* D. BF2: `N029`, `table_numerator`;
* E. BF1: `tab029`, `sub029`, `Nd`, `uniformNumeratorRep`, `exists_uniform_numerator`;
* F. BF3 (path instantiation) and BF4.
-/

set_option autoImplicit false

namespace YMEYM.UniformNumerator263

open MvPolynomial CayleyTrees CayleyDenominator SourceDenominator ChiralAction

noncomputable section

/-! ### A. Label-word polynomial Cayley calculus -/

section

variable {σ ι : Type*}

/-- Polynomial pair sum of two label lists: `Σ_{a ∈ X} Σ_{b ∈ Y} g a b` (`g a b` stands for
`B (f a) (f b)`). -/
def ppair (g : ι → ι → MvPolynomial σ ℚ) (X Y : List ι) : MvPolynomial σ ℚ :=
  (X.map fun a => (Y.map fun b => g a b).sum).sum

/-- Polynomial propagator of a label word. -/
def pprop (g : ι → ι → MvPolynomial σ ℚ) (u : List ι) : MvPolynomial σ ℚ := ppair g u u

/-- Polynomial Cayley vertex of a partition of a label word. -/
def pvertex (g : ι → ι → MvPolynomial σ ℚ) (p : List (List ι)) : MvPolynomial σ ℚ :=
  (-1) ^ ((p.length - 1) / 2) * ppair g (alt p).flatten (alt p).flatten

/-- One partition term of the cleared numerator: vertex, cleared block currents, and the
propagators of the proper intervals of `u` that are not intervals of a block. -/
def pterm (g : ι → ι → MvPolynomial σ ℚ) (F : List ι → MvPolynomial σ ℚ) (u : List ι)
    (p : List (List ι)) : MvPolynomial σ ℚ :=
  pvertex g p * (p.map F).prod * ∏ q ∈ pivs u.length \ shiftIvs id 0 p, pprop g (seg u q)

/-- Fuelled cleared current (`curr · den`). -/
def pcdFuel (g : ι → ι → MvPolynomial σ ℚ) : ℕ → List ι → MvPolynomial σ ℚ
  | 0, _ => 0
  | m + 1, u => if u.length = 1 then 1 else
      -((oddSplits u).map fun p => pterm g (fun b => pcdFuel g m b) u p).sum

/-- Fuelled cleared amputated numerator (`numer · pden`). -/
def pndFuel (g : ι → ι → MvPolynomial σ ℚ) (m : ℕ) (u : List ι) : MvPolynomial σ ℚ :=
  ((oddSplits u).map fun p => pterm g (fun b => pcdFuel g m b) u p).sum

theorem pcdFuel_succ (g : ι → ι → MvPolynomial σ ℚ) (m : ℕ) (u : List ι) :
    pcdFuel g (m + 1) u = if u.length = 1 then 1 else -pndFuel g m u := rfl

/-- Cleared current at fuel = length. -/
def pcd (g : ι → ι → MvPolynomial σ ℚ) (u : List ι) : MvPolynomial σ ℚ := pcdFuel g u.length u

/-- Cleared amputated numerator at fuel = length. -/
def pnd (g : ι → ι → MvPolynomial σ ℚ) (u : List ι) : MvPolynomial σ ℚ := pndFuel g u.length u

/-- Polynomial proper channel product of a label word (the 026 `pden`). -/
def ppden (g : ι → ι → MvPolynomial σ ℚ) (u : List ι) : MvPolynomial σ ℚ :=
  ∏ q ∈ pivs u.length, pprop g (seg u q)

/-- Polynomial cyclic channel product of a label word (the 027 `cden`). -/
def pcden (g : ι → ι → MvPolynomial σ ℚ) (u : List ι) : MvPolynomial σ ℚ :=
  ∏ q ∈ civs u.length, pprop g (cseg u q)

/-- Polynomial `V_{φ,r}` on a list of block polynomials (the frozen `oddGapSum` is reused
literally; `1/12` and the sign are a rational constant). -/
def pVlist (ts : List (MvPolynomial σ ℚ)) : MvPolynomial σ ℚ :=
  C ((-1) ^ (ts.length / 2 - 2) / 12 : ℚ) * oddGapSum ts.length (fun i => ts.getD i 0)

/-- Polynomial block variable `t_b = 2 B(Σ b, P)` (`gP a` stands for `B (f a) P`). -/
def ptBlock (gP : ι → MvPolynomial σ ℚ) (b : List ι) : MvPolynomial σ ℚ := 2 * (b.map gP).sum

/-- Cleared source tree sum (`treeSum · cden`). -/
def ptreeNum (g : ι → ι → MvPolynomial σ ℚ) (gP : ι → MvPolynomial σ ℚ) (u : List ι) :
    MvPolynomial σ ℚ :=
  ((List.range u.length).map fun j =>
    ((srcSplits (u.rotate j)).map fun p =>
      C (1 / (p.length : ℚ)) * pVlist (p.map (ptBlock gP)) *
        (∏ q ∈ civs u.length \ shiftIvs (fun x => (j + x) % u.length) 0 p, pprop g (cseg u q)) *
        (p.map (pcd g)).prod).sum).sum

end

/-! ### A'. List bookkeeping -/

section

theorem shiftIvs_map {α β : Type*} (f : α → β) (φ : ℕ → ℕ) :
    ∀ (o : ℕ) (T : List (List α)), shiftIvs φ o (T.map (List.map f)) = shiftIvs φ o T
  | _, [] => rfl
  | o, b :: T => by
    rw [List.map_cons, shiftIvs, shiftIvs, List.length_map, shiftIvs_map f φ (o + b.length) T]

theorem seg_map {α β : Type*} (f : α → β) (u : List α) (q : ℕ × ℕ) :
    seg (u.map f) q = (seg u q).map f := by
  simp [seg, List.map_take, List.map_drop]

theorem cseg_map {α β : Type*} (f : α → β) (u : List α) (q : ℕ × ℕ) :
    cseg (u.map f) q = (cseg u q).map f := by
  simp [cseg, ← List.map_rotate, List.map_take]

/-- Local generic copy of 026 `shiftIvs_subset_pivs` (the frozen statement carries the module
instances of its section and is stated for words in a vector space). -/
theorem shiftIvs_subset_pivs_gen {α : Type*} (p : List (List α)) (w : List α) (hp : p.flatten = w)
    (hb : ∀ b ∈ p, b.length + 2 ≤ w.length) : shiftIvs id 0 p ⊆ pivs w.length := by
  intro q hq
  obtain ⟨x, m, rfl, -, hxm, hm, h3, b, hbp, hmb⟩ := mem_shiftIvs hq
  have := hb b hbp
  rw [hp] at hxm
  simp only [mem_pivs, id_eq]
  omega

theorem ivs_one : ivs 1 = ∅ := by
  ext q
  simp only [mem_ivs, Finset.notMem_empty, iff_false]
  omega

end

/-! ### A''. Evaluation of the calculus -/

section

variable {σ ι : Type*}
variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Channel exclusion along infixes: every odd infix `c` of `w` with `3 ≤ |c|` and `|c| + 2 ≤ L`
has nonzero propagator.  Internal bookkeeping only; derived from `DiskSource.RegularWord` in
`regInf_of_regularWord`, never a hypothesis of a headline. -/
def RegInf (B : V →ₗ[K] V →ₗ[K] K) (w : List V) (L : ℕ) : Prop :=
  ∀ c : List V, c <:+: w → c.length % 2 = 1 → 3 ≤ c.length → c.length + 2 ≤ L → prop B c ≠ 0

omit [CharZero K] in
theorem RegInf.mono {B : V →ₗ[K] V →ₗ[K] K} {w : List V} {L L' : ℕ} (h : RegInf B w L)
    (hL : L' ≤ L) : RegInf B w L' :=
  fun c hc h1 h3 hl => h c hc h1 h3 (by omega)

omit [CharZero K] in
theorem RegInf.infix {B : V →ₗ[K] V →ₗ[K] K} {w w' : List V} {L L' : ℕ} (h : RegInf B w L)
    (hw : w' <:+: w) (hL : L' ≤ L) : RegInf B w' L' :=
  fun c hc h1 h3 hl => h c (hc.trans hw) h1 h3 (by omega)

omit [CharZero K] in
/-- `RegularWord` (contiguous sub-blocks) gives the infix form. -/
theorem regInf_of_regularWord (B : LinearMap.BilinForm K V) (w : List V)
    (hw : DiskSource.RegularWord B w) : RegInf B w w.length := by
  intro c hc h1 h3 hl
  obtain ⟨s, t, rfl⟩ := hc
  have := hw s.length c.length h3 hl h1 (by simp only [List.length_append]; omega)
  have hsub : DiskSource.subBlock (s ++ c ++ t) s.length c.length = c := by
    simp [DiskSource.subBlock, List.append_assoc]
  rw [hsub] at this
  exact this

variable (B : V →ₗ[K] V →ₗ[K] K) (f : ι → V) (x : σ → K)

theorem aeval_ppair (g : ι → ι → MvPolynomial σ ℚ) (hg : ∀ a b, aeval x (g a b) = B (f a) (f b))
    (X Y : List ι) : aeval x (ppair g X Y) = B (X.map f).sum (Y.map f).sum := by
  induction X with
  | nil => simp [ppair]
  | cons a X ih =>
    have hY : aeval x ((Y.map fun b => g a b).sum) = B (f a) (Y.map f).sum := by
      clear ih
      induction Y with
      | nil => simp
      | cons b Y ihY => simp only [List.map_cons, List.sum_cons, map_add, hg, ihY]
    simp only [ppair, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply] at ih ⊢
    rw [hY, ih]

theorem aeval_pprop (g : ι → ι → MvPolynomial σ ℚ) (hg : ∀ a b, aeval x (g a b) = B (f a) (f b))
    (u : List ι) : aeval x (pprop g u) = prop B (u.map f) := by
  rw [pprop, aeval_ppair B f x g hg]
  rfl

theorem aeval_pvertex (g : ι → ι → MvPolynomial σ ℚ)
    (hg : ∀ a b, aeval x (g a b) = B (f a) (f b)) (p : List (List ι)) :
    aeval x (pvertex g p) = vertex B (p.map (List.map f)) := by
  rw [pvertex, map_mul, aeval_ppair B f x g hg, vertex, oddSum, alt_map, ← List.map_flatten,
    List.length_map]
  simp

theorem aeval_ppden (g : ι → ι → MvPolynomial σ ℚ)
    (hg : ∀ a b, aeval x (g a b) = B (f a) (f b)) (u : List ι) :
    aeval x (ppden g u) = pden B (u.map f) := by
  rw [ppden, map_prod, pden_eq, List.length_map]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [aeval_pprop B f x g hg, seg_map]

theorem aeval_pcden (g : ι → ι → MvPolynomial σ ℚ)
    (hg : ∀ a b, aeval x (g a b) = B (f a) (f b)) (u : List ι) :
    aeval x (pcden g u) = cden B (u.map f) := by
  rw [pcden, map_prod, cden, List.length_map]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [aeval_pprop B f x g hg, cseg_map]

/-- Numerator step: from the cleared block currents at fuel `m` to the cleared numerator. -/
theorem nd_of_cd (g : ι → ι → MvPolynomial σ ℚ) (hg : ∀ a b, aeval x (g a b) = B (f a) (f b))
    (m : ℕ)
    (hcd : ∀ b : List ι, b.length ≤ m → RegInf B (b.map f) (b.length + 2) →
      aeval x (pcdFuel g m b) = curr B (b.map f) * den B (b.map f))
    (u : List ι) (hu : u.length ≤ m + 2) (hreg : RegInf B (u.map f) u.length) :
    aeval x (pndFuel g m u) = numer B (u.map f) * pden B (u.map f) := by
  rw [numer_eq, oddSplits_map, List.map_map, ← List.sum_map_mul_right, pndFuel, map_list_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply]
  have hpf := flatten_of_mem_oddSplits hp
  have hlen : ∀ b ∈ p, b.length + 2 ≤ u.length := fun b hb =>
    length_add_two_le_of_mem_oddSplits hp hb
  have hsub : shiftIvs id 0 p ⊆ pivs u.length := shiftIvs_subset_pivs_gen p u hpf hlen
  have hprod : ∏ q ∈ shiftIvs id 0 p, prop B (seg (u.map f) q) =
      ((p.map (List.map f)).map (den B)).prod := by
    rw [← shiftIvs_map f id 0 p]
    refine prod_shiftIvs B (fun q => prop B (seg (u.map f) q)) id (p.map (List.map f)) 0
      (fun x y _ _ h => h) ?_
    intro a m' _
    simp only [id_eq, zero_add]
    rw [← List.map_flatten, hpf]
  rw [pden_eq, List.length_map, ← Finset.prod_sdiff hsub, hprod]
  have hblocks : (p.map fun b => aeval x (pcdFuel g m b)) =
      p.map fun b => curr B (b.map f) * den B (b.map f) := by
    refine List.map_congr_left fun b hb => hcd b (by have := hlen b hb; omega) ?_
    have hinf : b.map f <:+: u.map f := by
      rw [← hpf]
      exact (List.infix_of_mem_flatten hb).map f
    exact hreg.infix hinf (by have := hlen b hb; omega)
  have hrest : ∏ q ∈ pivs u.length \ shiftIvs id 0 p, aeval x (pprop g (seg u q)) =
      ∏ q ∈ pivs u.length \ shiftIvs id 0 p, prop B (seg (u.map f) q) := by
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [aeval_pprop B f x g hg, seg_map]
  rw [pterm, map_mul, map_mul, aeval_pvertex B f x g hg, map_list_prod, List.map_map, map_prod]
  simp only [Function.comp_def]
  rw [hblocks, hrest, List.prod_map_mul, List.map_map, List.map_map]
  simp only [Function.comp_def]
  ring

/-- Current step: from the cleared numerator at fuel `m` to the cleared current at fuel `m + 1`. -/
theorem cd_succ (g : ι → ι → MvPolynomial σ ℚ) (m : ℕ)
    (hnd : ∀ u : List ι, u.length ≤ m + 2 → RegInf B (u.map f) u.length →
      aeval x (pndFuel g m u) = numer B (u.map f) * pden B (u.map f))
    (u : List ι) (hu : u.length ≤ m + 1) (hreg : RegInf B (u.map f) (u.length + 2)) :
    aeval x (pcdFuel g (m + 1) u) = curr B (u.map f) * den B (u.map f) := by
  rw [pcdFuel_succ, curr_eq, List.length_map]
  by_cases h1 : u.length = 1
  · rw [ite_eq_left h1, ite_eq_left h1, map_one, one_mul, den, List.length_map, h1, ivs_one,
      Finset.prod_empty]
  · rw [ite_eq_right h1, ite_eq_right h1, map_neg, hnd u (by omega) (hreg.mono (by omega))]
    by_cases he : u.length % 2 = 0
    · rw [numer_of_even B (by rw [List.length_map]; exact he)]
      simp
    · have hodd : (u.map f).length % 2 = 1 := by rw [List.length_map]; omega
      have h3 : 3 ≤ (u.map f).length := by rw [List.length_map]; omega
      have hp : prop B (u.map f) ≠ 0 :=
        hreg _ (List.infix_refl _) hodd h3 (by rw [List.length_map])
      rw [den_eq_prop_mul_pden B _ hodd h3]
      field_simp

/-- **Cleared current.**  For every fuel `m ≥ |u|`, the fuelled cleared-current polynomial evaluates
to `curr · den` at every configuration whose odd infixes (length ≥ 3) of `u` have nonzero
propagator. -/
theorem aeval_pcdFuel (g : ι → ι → MvPolynomial σ ℚ)
    (hg : ∀ a b, aeval x (g a b) = B (f a) (f b)) :
    ∀ (m : ℕ) (u : List ι), u.length ≤ m → RegInf B (u.map f) (u.length + 2) →
      aeval x (pcdFuel g m u) = curr B (u.map f) * den B (u.map f)
  | 0, u, hu, _ => by
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    simp only [pcdFuel, map_zero, List.map_nil]
    rw [show curr B ([] : List V) = 0 from rfl, zero_mul]
  | m + 1, u, hu, hreg =>
    cd_succ B f x g m (nd_of_cd B f x g hg m (aeval_pcdFuel g hg m)) u hu hreg

theorem aeval_pcd (g : ι → ι → MvPolynomial σ ℚ) (hg : ∀ a b, aeval x (g a b) = B (f a) (f b))
    (u : List ι) (hreg : RegInf B (u.map f) (u.length + 2)) :
    aeval x (pcd g u) = curr B (u.map f) * den B (u.map f) :=
  aeval_pcdFuel B f x g hg u.length u le_rfl hreg

/-- **Cleared amputated numerator.** -/
theorem aeval_pnd (g : ι → ι → MvPolynomial σ ℚ) (hg : ∀ a b, aeval x (g a b) = B (f a) (f b))
    (u : List ι) (hreg : RegInf B (u.map f) u.length) :
    aeval x (pnd g u) = numer B (u.map f) * pden B (u.map f) :=
  nd_of_cd B f x g hg u.length (fun b hb hr => aeval_pcdFuel B f x g hg u.length b hb hr) u
    (by omega) hreg


theorem getD_map_zero (φ : MvPolynomial σ ℚ →ₐ[ℚ] K) (ts : List (MvPolynomial σ ℚ)) (i : ℕ) :
    (ts.map φ).getD i 0 = φ (ts.getD i 0) := by
  have := List.getD_map ts 0 (n := i) φ
  rwa [map_zero] at this

theorem aeval_pVlist (ts : List (MvPolynomial σ ℚ)) :
    aeval x (pVlist ts) = Vlist (ts.map (aeval x)) := by
  rw [pVlist, Vlist, Vphi, List.length_map, map_mul, aeval_C]
  congr 1
  · simp
  · rw [oddGapSum, oddGapSum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, getD_map_zero]

theorem aeval_ptBlock (gP : ι → MvPolynomial σ ℚ) (P : V)
    (hgP : ∀ a, aeval x (gP a) = B (f a) P) (b : List ι) :
    aeval x (ptBlock gP b) = tBlock B P (b.map f) := by
  rw [ptBlock, tBlock, total, map_mul, map_list_sum, List.map_map,
    GramTableDeterminacy256.bilin_list_sum_left, List.map_map]
  simp [Function.comp_def, hgP]

/-- **Cleared source tree sum.**  The polynomial `ptreeNum` evaluates to `treeSum · cden` at every
configuration whose rotated words have nonzero odd channel norms of the source-block lengths
(`3 ≤ |c| ≤ |u| − 3`). -/
theorem aeval_ptreeNum (g : ι → ι → MvPolynomial σ ℚ)
    (hg : ∀ a b, aeval x (g a b) = B (f a) (f b)) (gP : ι → MvPolynomial σ ℚ) (P : V)
    (hgP : ∀ a, aeval x (gP a) = B (f a) P) (u : List ι)
    (hreg : ∀ j < u.length, RegInf B ((u.map f).rotate j) (u.length - 1)) :
    aeval x (ptreeNum g gP u) = treeSum B P (u.map f) * cden B (u.map f) := by
  rw [ptreeNum, treeSum, ← List.sum_map_mul_right, map_list_sum, List.map_map, List.length_map]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < u.length := List.mem_range.mp hj
  simp only [Function.comp_apply]
  rw [← List.map_rotate, srcSplits_map, List.map_map, ← List.sum_map_mul_right, map_list_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply]
  have hpf : p.flatten = u.rotate j := (mem_srcSplits_iff.mp hp).1
  have hlen : ∀ b ∈ p, b.length + 3 ≤ u.length := fun b hb => by
    have := ChiralDegree.source_block_length hp hb
    rwa [List.length_rotate] at this
  have hb' : ∀ b ∈ p.map (List.map f), b.length + 3 ≤ (u.map f).length := by
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    simpa using hlen b0 hb0
  have hpf' : (p.map (List.map f)).flatten = (u.map f).rotate j := by
    rw [← List.map_flatten, hpf, List.map_rotate]
  rw [cden_eq_rest_mul_prod_den B (u.map f) j (p.map (List.map f)) hpf' hb', shiftIvs_map]
  simp only [List.length_map]
  have hblocks : (p.map fun b => aeval x (pcd g b)) =
      p.map fun b => curr B (b.map f) * den B (b.map f) := by
    refine List.map_congr_left fun b hb => aeval_pcd B f x g hg b ?_
    have hinf : b.map f <:+: (u.map f).rotate j := by
      rw [← List.map_rotate, ← hpf]
      exact (List.infix_of_mem_flatten hb).map f
    exact (hreg j hj').infix hinf (by have := hlen b hb; omega)
  have hrest : ∏ q ∈ civs u.length \ shiftIvs (fun y => (j + y) % u.length) 0 p,
      aeval x (pprop g (cseg u q)) =
      ∏ q ∈ civs u.length \ shiftIvs (fun y => (j + y) % u.length) 0 p,
        prop B (cseg (u.map f) q) := by
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [aeval_pprop B f x g hg, cseg_map]
  have hts : (p.map (ptBlock gP)).map (aeval x) = (p.map (List.map f)).map (tBlock B P) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun b _ => aeval_ptBlock B f x gP P hgP b
  rw [map_mul, map_mul, map_mul, aeval_C, aeval_pVlist, hts, map_prod]
  simp only [map_list_prod, List.map_map, Function.comp_def]
  rw [hblocks, hrest, List.prod_map_mul]
  rw [show algebraMap ℚ K (1 / (p.length : ℚ)) = 1 / (p.length : K) by simp]
  ring

end

/-! ### B. Polynomial copies of the 029 rows `E`, `K1row`, `K3row` -/

section

open DiskKernelRows

/-- Polynomial copy of 029 `DiskKernelRows.E` (the table entry `s i j` is the variable `X (i, j)`). -/
def pE (n l : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  -X (1, n) - X (2, n - 1) + (-1) ^ l * X (l, n - 1)
    + ((oddInner n).map fun j =>
        ((sgn ((pos r j : ℤ) - (pos r (j + 1) : ℤ)) : ℤ) : MvPolynomial (ℕ × ℕ) ℚ) *
          (X (j, n - 1) + X (j + 1, n - 1))).sum
    + ((hardPairs n).map fun p =>
        ((theta ((pos r p.1 : ℤ) - (pos r p.2 : ℤ)) : ℤ) : MvPolynomial (ℕ × ℕ) ℚ) *
          X (p.1, p.2)).sum

/-- Polynomial copy of 029 `DiskKernelRows.K1row`. -/
def pK1 (n : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  ((termsOf n r).map fun t => ((eta n t.1 : ℤ) : MvPolynomial (ℕ × ℕ) ℚ) * X (t.1, n - 1)).sum

/-- Polynomial copy of 029 `DiskKernelRows.K3row` (`/2`, `/6` written as `C (1/2)`, `C (1/6)`). -/
def pK3 (n : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  ((termsOf n r).map fun t => ((eta n t.1 : ℤ) : MvPolynomial (ℕ × ℕ) ℚ) *
    (-(X (t.1, n - 1)) * pE n t.1 t.2 ^ 2 * C (1 / 2) - X (t.1, n - 1) ^ 3 * C (1 / 6))).sum

variable {K : Type*} [Field K] [CharZero K]

theorem aeval_pE (s : ℕ → ℕ → K) (n l : ℕ) (r : List ℕ) :
    aeval (fun ab : ℕ × ℕ => s ab.1 ab.2) (pE n l r) = E n s l r := by
  simp only [pE, E, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, map_list_sum,
    List.map_map, Function.comp_def, map_intCast]

theorem aeval_pK1 (s : ℕ → ℕ → K) (n : ℕ) (r : List ℕ) :
    aeval (fun ab : ℕ × ℕ => s ab.1 ab.2) (pK1 n r) = K1row n s r := by
  simp only [pK1, K1row, q, map_list_sum, List.map_map, Function.comp_def, map_mul, map_intCast,
    aeval_X]

theorem aeval_pK3 (s : ℕ → ℕ → K) (n : ℕ) (r : List ℕ) :
    aeval (fun ab : ℕ × ℕ => s ab.1 ab.2) (pK3 n r) = K3row n s r := by
  simp only [pK3, K3row, q, map_list_sum, List.map_map, Function.comp_def, map_mul, map_sub,
    map_neg, map_pow, map_intCast, aeval_X, aeval_C, aeval_pE]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [map_div₀, map_one, map_ofNat]
  ring

end

/-! ### C. The disk part: `diskSource · presentationDen` -/

section

open DiskKernelRows DiskSource DiskPresentationDenominator143 DiskActualPeriodSpecialization

/-- Pair polynomial of the 029 table: `X (a, b)` stands for `s a b = 2 B(leg a, leg b)`, so
`C (1/2) * X (a, b)` stands for `B(leg a, leg b)`. -/
def gTab : ℕ → ℕ → MvPolynomial (ℕ × ℕ) ℚ := fun a b => C (1 / 2) * X (a, b)

/-- Label word of the amputated column word `(1, ρ, n−1, n).dropLast`. -/
def colWord (n : ℕ) (r : List ℕ) : List ℕ := ([1] ++ r ++ [n - 1, n]).dropLast

/-- Polynomial column denominator (143 `columnDen`). -/
def pcolDen (n : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ := ppden gTab (colWord n r)

/-- Polynomial cleared column amplitude (`Cvec · columnDen`). -/
def pcolNum (n : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ := pnd gTab (colWord n r)

/-- Product of the other column denominators (the column `r` erased by its label word). -/
def prestDen (n : ℕ) (r : List ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  (((columns n).erase r).map (pcolDen n)).prod

/-- Polynomial presentation denominator (143 `presentationDen`). -/
def ppresDen (n : ℕ) : MvPolynomial (ℕ × ℕ) ℚ := ((columns n).map (pcolDen n)).prod

/-- Polynomial cleared disk source (`diskSource · presentationDen` with the 083 period). -/
def pdiskNum (n : ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  2 * (((columns n).map fun r => pK3 n r * (pcolNum n r * prestDen n r)).sum +
    C (1 / 6) * ((columns n).map fun r => pK1 n r *
      ((columns n).map fun r' =>
        DiskActualPeriodFamily.family n r r' * (pcolNum n r' * prestDen n r')).sum).sum)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

theorem aeval_gTab (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n a b : ℕ) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (gTab a b) =
      B (endpointLegN K k P n a) (endpointLegN K k P n b) := by
  simp only [gTab, map_mul, aeval_C, aeval_X, mandelstam, map_div₀, map_one, map_ofNat]
  field_simp

omit [CharZero K] in
theorem colWord_map (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n) (r : List ℕ)
    (hr : r ∈ columns n) :
    (colWord n r).map (endpointLegN K k P n) = (diskWord K k P r).dropLast := by
  have hb := GramTableDeterminacy256.mem_columns_bounds n r hr
  rw [colWord, List.map_dropLast,
    GramTableDeterminacy256.diskWord_eq_map k P n r hn fun x hx =>
      ⟨by have := (hb x hx).1; omega, (hb x hx).2⟩]

theorem aeval_pcolDen (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n)
    (r : List ℕ) (hr : r ∈ columns n) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (pcolDen n r) = columnDen B k P r := by
  rw [pcolDen, aeval_ppden B (endpointLegN K k P n) _ gTab (aeval_gTab B k P n),
    colWord_map k P n hn r hr]
  rfl

theorem aeval_pcolNum (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n)
    (r : List ℕ) (hr : r ∈ columns n) (hreg : RegularWord B (diskWord K k P r).dropLast) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (pcolNum n r) =
      Cvec B k P n r * columnDen B k P r := by
  have hri := regInf_of_regularWord B _ hreg
  rw [← colWord_map k P n hn r hr, List.length_map] at hri
  rw [pcolNum, aeval_pnd B (endpointLegN K k P n) _ gTab (aeval_gTab B k P n) _ hri,
    colWord_map k P n hn r hr]
  rfl

theorem aeval_prestDen (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n)
    (r : List ℕ) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (prestDen n r) =
      (((columns n).erase r).map (columnDen B k P)).prod := by
  rw [prestDen, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun r' hr' =>
    aeval_pcolDen B k P n hn r' (List.mem_of_mem_erase hr'))

theorem aeval_ppresDen (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (ppresDen n) =
      presentationDen B k P n := by
  rw [ppresDen, map_list_prod, List.map_map, presentationDen]
  exact congrArg List.prod (List.map_congr_left fun r hr => aeval_pcolDen B k P n hn r hr)

theorem aeval_col (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n)
    (r : List ℕ) (hr : r ∈ columns n) (hreg : RegularWord B (diskWord K k P r).dropLast) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (pcolNum n r) *
        aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (prestDen n r) =
      presentationDen B k P n * Cvec B k P n r := by
  have hperm := ((List.perm_cons_erase hr).map (columnDen B k P)).prod_eq
  rw [aeval_pcolNum B k P n hn r hr hreg, aeval_prestDen B k P n hn r, presentationDen, hperm,
    List.map_cons, List.prod_cons]
  ring

/-- **The cleared disk source.**  `pdiskNum n` evaluates on the 029 table to
`diskSource (083 period) · presentationDen`, at every configuration whose column words are regular. -/
theorem aeval_pdiskNum (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ) (hn : 3 ≤ n)
    (hreg : ∀ r ∈ columns n, RegularWord B (diskWord K k P r).dropLast) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (pdiskNum n) =
      diskSource B k P n (actualPeriod K n (mandelstam B k P n)) * presentationDen B k P n := by
  have hP2 : ∀ r r', aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2)
      (DiskActualPeriodFamily.family n r r') = actualPeriod K n (mandelstam B k P n) r r' := by
    intro r r'
    rw [aeval_eq_eval₂Hom]
    rfl
  rw [mul_comm, diskSource, ActualSourceCutSpecialization203.diskSourceCanonical_scale,
    diskSourceCanonical, pdiskNum]
  simp only [map_mul, map_add, map_list_sum, List.map_map, Function.comp_def, aeval_C,
    map_ofNat, aeval_pK3, aeval_pK1, hP2]
  rw [show algebraMap ℚ K (1 / 6) = (1 / 6 : K) by simp]
  have e1 : ∀ c : List ℕ → K, (columns n).map (fun r => c r *
      (aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (pcolNum n r) *
        aeval (fun ab : ℕ × ℕ => mandelstam B k P n ab.1 ab.2) (prestDen n r))) =
      (columns n).map (fun r => c r * (presentationDen B k P n * Cvec B k P n r)) := fun c =>
    List.map_congr_left fun r hr => by rw [aeval_col B k P n hn r hr (hreg r hr)]
  simp only [e1]

end

/-! ### D. BF2: the numerator as a polynomial in the 029 table -/

section

open DiskSource DiskPresentationDenominator143 DiskActualPeriodSpecialization

/-- **The difference of 262 `ContactRep`** (literally its left-hand side). -/
def delta {K V} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ) : K :=
  DiskSource.diskSource B k P (h + 2)
      (DiskActualPeriodSpecialization.actualPeriod K (h + 2) (DiskSource.mandelstam B k P (h + 2))) -
    ChiralAction.treeSum B P ((List.range h).map fun i => k (i + 1))

/-- **The denominator**: 143 presentation denominator times 027 cyclic denominator of the hard
word. -/
def den {K V} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ) : K :=
  DiskPresentationDenominator143.presentationDen B k P (h + 2) *
    SourceDenominator.cden B ((List.range h).map fun i => k (i + 1))

/-- The source pairing polynomial at level `h`: `X (a, h + 1)` stands for
`s_{a, h+1} = 2 B(leg a, P/2) = B(leg a, P)`. -/
def gHalf (h : ℕ) : ℕ → MvPolynomial (ℕ × ℕ) ℚ := fun a => X (a, h + 1)

/-- **The table-level numerator** (an explicit polynomial with rational coefficients, independent of
the field, the module, the form and the configuration). -/
def N029 (h : ℕ) : MvPolynomial (ℕ × ℕ) ℚ :=
  pdiskNum (h + 2) * pcden gTab (stdWord (h + 2)) -
    ptreeNum gTab (gHalf h) (stdWord (h + 2)) * ppresDen (h + 2)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem stdWord_map (k : ℕ → V) (P : V) (h : ℕ) :
    (stdWord (h + 2)).map (endpointLegN K k P (h + 2)) = (List.range h).map fun i => k (i + 1) := by
  rw [← GramTableDeterminacy256.hardWord_eq_map]
  rfl

theorem aeval_gHalf (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h a : ℕ) :
    aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) (gHalf h a) =
      B (endpointLegN K k P (h + 2) a) P := by
  rw [gHalf, aeval_X]
  simp only [mandelstam]
  rw [GramTableDeterminacy256.endpointLegN_halfParent k P h (h + 1) (Or.inl rfl), map_smul,
    smul_eq_mul]
  ring

omit [CharZero K] in
/-- A nonzero 026 proper channel product gives `RegularWord` (contiguous sub-blocks are segments). -/
theorem regularWord_of_pden_ne_zero (B : LinearMap.BilinForm K V) (w : List V)
    (hw : pden B w ≠ 0) : RegularWord B w := by
  intro i l h3 hl hodd hil
  rw [pden_eq] at hw
  exact (Finset.prod_ne_zero_iff.mp hw) (i, l) (mem_pivs.mpr ⟨hil, hodd, h3, hl⟩)

omit [CharZero K] in
/-- A nonzero 027 cyclic channel product gives the infix exclusion on every rotation, for the
source-block lengths. -/
theorem regInf_of_cden_ne_zero (B : LinearMap.BilinForm K V) (w : List V) (hw : cden B w ≠ 0)
    (j : ℕ) : RegInf B (w.rotate j) (w.length - 1) := by
  intro c hc h1 h3 hl
  obtain ⟨s, t, hst⟩ := hc
  have hlen : (s ++ c ++ t).length = w.length := by rw [hst, List.length_rotate]
  simp only [List.length_append] at hlen
  have hseg : seg (w.rotate j) (s.length, c.length) = c := by
    rw [← hst]
    simp [seg, List.append_assoc]
  rw [← hseg, ← cseg_rotate w j s.length c.length (by omega)]
  rw [cden] at hw
  exact (Finset.prod_ne_zero_iff.mp hw) _
    (mem_civs.mpr ⟨Nat.mod_lt _ (by omega), h1, h3, by omega⟩)

omit [CharZero K] in
theorem columnDen_ne_zero (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (n : ℕ)
    (hpd : presentationDen B k P n ≠ 0) (r : List ℕ) (hr : r ∈ DiskKernelRows.columns n) :
    columnDen B k P r ≠ 0 := by
  intro h0
  apply hpd
  exact List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩)

omit [CharZero K] in
/-- **BF4 (part).**  The cyclic channel product is nonzero when every rotation is regular. -/
theorem cden_ne_zero (B : LinearMap.BilinForm K V) (w : List V)
    (hreg : ∀ j < w.length, RegularWord B (w.rotate j)) : cden B w ≠ 0 := by
  rw [cden]
  refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
  obtain ⟨h1, hodd, h3, hl⟩ := mem_civs.mp hq
  have := hreg q.1 h1 0 q.2 h3 (by rw [List.length_rotate]; omega) hodd
    (by rw [List.length_rotate]; omega)
  simpa [DiskSource.subBlock, cseg, prop, total] using this

/-- **BF4.**  `RegularChannels` makes the denominator nonzero. -/
theorem den_ne_zero (h : ℕ) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hreg : DiskSource.RegularChannels B k P (h + 2)) : den B k P h ≠ 0 := by
  refine mul_ne_zero (presentationDen_ne_zero B k P (h + 2) hreg.1) (cden_ne_zero B _ ?_)
  intro j hj
  rw [List.length_map, List.length_range] at hj
  have := hreg.2 j (by omega)
  simpa [DiskSource.hardWord] using this

/-- **BF2, strong form.**  For every characteristic-zero field, every module, every bilinear form
and every configuration with `den ≠ 0` (no symmetry, null, conservation or further regularity
hypothesis), the cleared difference is the evaluation of the one polynomial `N029 h` on the 029
table. -/
theorem table_numerator_of_den (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V)
    (P : V) (hden : den B k P h ≠ 0) :
    delta B k P h * den B k P h =
      aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) (N029 h) := by
  have hpd : presentationDen B k P (h + 2) ≠ 0 := left_ne_zero_of_mul hden
  have hcd : cden B ((List.range h).map fun i => k (i + 1)) ≠ 0 := right_ne_zero_of_mul hden
  have hcols : ∀ r ∈ DiskKernelRows.columns (h + 2), RegularWord B (diskWord K k P r).dropLast :=
    fun r hr => regularWord_of_pden_ne_zero B _ (columnDen_ne_zero B k P (h + 2) hpd r hr)
  have hlen : (stdWord (h + 2)).length = h := by simp [stdWord]
  have htree := aeval_ptreeNum B (endpointLegN K k P (h + 2))
    (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) gTab (aeval_gTab B k P (h + 2))
    (gHalf h) P (aeval_gHalf B k P h) (stdWord (h + 2)) (fun j _ => by
      have := regInf_of_cden_ne_zero B _ hcd j
      rw [List.length_map, List.length_range] at this
      rw [stdWord_map, hlen]
      exact this)
  rw [stdWord_map] at htree
  rw [N029, map_sub, map_mul, map_mul, aeval_pdiskNum B k P (h + 2) (by omega) hcols,
    aeval_pcden B (endpointLegN K k P (h + 2)) _ gTab (aeval_gTab B k P (h + 2)), stdWord_map,
    htree, aeval_ppresDen B k P (h + 2) (by omega), delta, den]
  ring

/-- **BF2 (table level, packet form).**  The same identity under `RegularChannels`. -/
theorem table_numerator (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hreg : DiskSource.RegularChannels B k P (h + 2)) :
    delta B k P h * den B k P h =
      aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) (N029 h) :=
  table_numerator_of_den h hh B k P (den_ne_zero h B k P hreg)

/-- The denominator polynomial on the 029 table. -/
def D029 (h : ℕ) : MvPolynomial (ℕ × ℕ) ℚ := ppresDen (h + 2) * pcden gTab (stdWord (h + 2))

/-- The denominator is the evaluation of the explicit polynomial `D029 h` (no hypothesis). -/
theorem den_eq_table (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) :
    den B k P h = aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) (D029 h) := by
  rw [D029, map_mul, aeval_ppresDen B k P (h + 2) (by omega),
    aeval_pcden B (endpointLegN K k P (h + 2)) _ gTab (aeval_gTab B k P (h + 2)), stdWord_map, den]

end


/-! ### E. BF1: substitution of the 029 table into the 262 Mandelstam ring `MQ h` -/

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

open DiskSource

/-- The 029 table entry `s i j` (at `n = h + 2`) written in the 262 pair variables of the `h + 1`
physical legs (`none` = parent `P`, `some a` = hard leg `a + 1`):

* hard–hard (`1 ≤ i, j ≤ h`): `offEntry (some (i-1)) (some (j-1))` (the variable `s_{ij}`; `0` on the
  diagonal, which is `2 B(k_i, k_i) = 0` for null hard legs);
* hard–half-parent and half-parent–hard (`i` or `j` in `{h+1, h+2}`, the other hard):
  `C (1/2) * offEntry none (some _)`, because the 029 entry is `2 B(k, P/2) = B(k, P)` while the 262
  variable is `2 B(P, k)` (factor 2 explicit; root `physTable_parent_hard_twice_half`);
* half–half: `0` (the 029 entry is `B(P,P)/2 = 0` for a null parent); all other labels: `0`. -/
def tab029 (h i j : ℕ) : EndgameFrame262.MQ h :=
  if hi : 1 ≤ i ∧ i ≤ h then
    if hj : 1 ≤ j ∧ j ≤ h then
      ConstrainedGramActual.offEntry (some ⟨i - 1, by omega⟩) (some ⟨j - 1, by omega⟩)
    else if j = h + 1 ∨ j = h + 2 then
      C (1 / 2) * ConstrainedGramActual.offEntry none (some ⟨i - 1, by omega⟩)
    else 0
  else if i = h + 1 ∨ i = h + 2 then
    if hj : 1 ≤ j ∧ j ≤ h then
      C (1 / 2) * ConstrainedGramActual.offEntry none (some ⟨j - 1, by omega⟩)
    else 0
  else 0

/-- The substitution algebra map `X (i, j) ↦ tab029 h i j`. -/
def sub029 (h : ℕ) : MvPolynomial (ℕ × ℕ) ℚ →ₐ[ℚ] EndgameFrame262.MQ h :=
  aeval fun ab => tab029 h ab.1 ab.2

/-- **The uniform numerator** in the 262 Mandelstam ring: one explicit rational polynomial for each
`h`, built from the literal definitions (no choice). -/
def Nd (h : ℕ) : EndgameFrame262.MQ h := sub029 h (N029 h)

/-- **The uniform denominator** in `MQ h` (143 presentation denominator times 027 cyclic
denominator, written in the pair variables). -/
def Dd (h : ℕ) : EndgameFrame262.MQ h := sub029 h (D029 h)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem physTable_eq_offEval (B : LinearMap.BilinForm K V) {h : ℕ} (leg : Option (Fin h) → V) :
    EndgameFrame262.physTable B leg = fun e => (fun a b : Option (Fin h) => 2 * B (leg a) (leg b))
      e.1.1 e.1.2 := rfl

theorem aeval_physTable_offEntry (B : LinearMap.BilinForm K V) {h : ℕ} (leg : Option (Fin h) → V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ o, B (leg o) (leg o) = 0) (a b : Option (Fin h)) :
    aeval (EndgameFrame262.physTable B leg) (ConstrainedGramActual.offEntry (K := ℚ) a b) =
      2 * B (leg a) (leg b) := by
  have := ConstrainedGramActual.offEval_offEntry (K := ℚ)
    (fun a b : Option (Fin h) => 2 * B (leg a) (leg b)) (fun a b => by rw [hsymm]) a b
  rw [physTable_eq_offEval]
  change ConstrainedGramActual.offEval (K := ℚ)
    (fun a b : Option (Fin h) => 2 * B (leg a) (leg b)) _ = _
  rw [this]
  split_ifs with hab
  · subst hab
    simp [hnull]
  · simp

/-- **The substitution evaluates to the 029 table** on the physical table of every symmetric
configuration with null hard legs and null parent (conservation is not used). -/
theorem aeval_physTable_tab029 (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (i j : ℕ) :
    aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (tab029 h i j) =
      mandelstam B k P (h + 2) i j := by
  have hleg := EndgameFrame262.legOf_null B k P h hnull hP
  rw [GramTableDeterminacy256.mandelstam_legOf, tab029]
  split_ifs <;>
    simp only [map_mul, aeval_C, aeval_physTable_offEntry B _ hsymm hleg, map_zero,
      EndgameFrame262.legOf, GramTableDeterminacy256.legOf, map_div₀, map_one, map_ofNat, hP,
      zero_div] <;>
    first
    | rfl
    | (field_simp; done)
    | (rw [hsymm]; field_simp)

theorem aeval_physTable_sub029 (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (h : ℕ)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (p : MvPolynomial (ℕ × ℕ) ℚ) :
    aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (sub029 h p) =
      aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) p := by
  have hc : (aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h))).comp (sub029 h) =
      aeval (fun ab : ℕ × ℕ => mandelstam B k P (h + 2) ab.1 ab.2) := by
    rw [sub029, comp_aeval]
    congr 1
    funext ab
    exact aeval_physTable_tab029 B k P h hsymm hnull hP ab.1 ab.2
  exact DFunLike.congr_fun hc p

/-- **BF1 core, strong form.**  For every `h ≥ 1`, every characteristic-zero field, module,
symmetric form and configuration with null hard legs, null parent and `den ≠ 0` (conservation is not
used): `delta · den = aeval (physTable) (Nd h)`. -/
theorem delta_mul_den_eq_of_den (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V)
    (P : V) (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hden : den B k P h ≠ 0) :
    delta B k P h * den B k P h =
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Nd h) := by
  rw [Nd, aeval_physTable_sub029 B k P h hsymm hnull hP, table_numerator_of_den h hh B k P hden]

/-- **BF1 core.**  The same under `RegularChannels`. -/
theorem delta_mul_den_eq (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hreg : DiskSource.RegularChannels B k P (h + 2)) :
    delta B k P h * den B k P h =
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Nd h) :=
  delta_mul_den_eq_of_den h hh B k P hsymm hnull hP (den_ne_zero h B k P hreg)

/-- **The denominator** as an explicit polynomial in `MQ h`. -/
theorem den_eq_physTable (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) :
    den B k P h =
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Dd h) := by
  rw [Dd, aeval_physTable_sub029 B k P h hsymm hnull hP, den_eq_table h hh B k P]

/-- **BF4 (quotient form).**  Under the hypotheses of `UniformNumeratorRep` minus conservation,
`delta = aeval (physTable) (Nd h) / aeval (physTable) (Dd h)`, and the denominator is nonzero. -/
theorem delta_eq_div (h : ℕ) (hh : 1 ≤ h) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0)
    (hP : B P P = 0) (hreg : DiskSource.RegularChannels B k P (h + 2)) :
    MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Dd h) ≠ 0 ∧
    delta B k P h =
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Nd h) /
        MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) (Dd h) := by
  rw [← den_eq_physTable h hh B k P hsymm hnull hP]
  refine ⟨den_ne_zero h B k P hreg, ?_⟩
  rw [eq_div_iff (den_ne_zero h B k P hreg)]
  exact delta_mul_den_eq h hh B k P hsymm hnull hP hreg

end

/-! ### E'. BF1: the uniform numerator representation -/

/-- **`UniformNumeratorRep`** (packet BF1, literal): under exactly the hypotheses of 262 `ContactRep`,
the cleared difference `delta · den` is the evaluation of the one rational polynomial `Nd` on the
physical table. -/
def UniformNumeratorRep.{u, v} (h : ℕ) (Nd : EndgameFrame262.MQ h) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V),
    (∀ v w, B v w = B w v) →
    (∀ i, 1 ≤ i → i ≤ h → B (k i) (k i) = 0) → B P P = 0 →
    (∑ i ∈ Finset.Icc 1 h, k i) + P = 0 →
    DiskSource.RegularChannels B k P (h + 2) →
    delta B k P h * den B k P h =
      MvPolynomial.aeval (EndgameFrame262.physTable B (EndgameFrame262.legOf k P h)) Nd

/-- **BF1 (universe-polymorphic, explicit polynomial).**  For every `h ≥ 1` the explicit polynomial
`Nd h` is a uniform numerator.  Used hypotheses: symmetry, null hard legs, null parent (only to
substitute the 029 table into `MQ h`) and `RegularChannels`; conservation is not used. -/
theorem uniformNumeratorRep.{u, v} (h : ℕ) (hh : 1 ≤ h) : UniformNumeratorRep.{u, v} h (Nd h) := by
  intro K _ _ V _ _ B k P hsymm hnull hP _ hreg
  exact delta_mul_den_eq h hh B k P hsymm hnull hP hreg

set_option linter.unusedVariables false in
/-- **BF1 (packet form).**  One polynomial for both universe instances (`he` and `4 ≤ h` are not
needed; `1 ≤ h` suffices). -/
theorem exists_uniform_numerator.{u, v} (h : ℕ) (hh : 4 ≤ h) (he : Even h) :
    ∃ Nd : EndgameFrame262.MQ h, UniformNumeratorRep.{0, 0} h Nd ∧ UniformNumeratorRep.{u, v} h Nd :=
  ⟨Nd h, uniformNumeratorRep.{0, 0} h (by omega), uniformNumeratorRep.{u, v} h (by omega)⟩


/-! ### F. BF3: the same numerator along a cut path (instantiation at the Laurent-series field) -/

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

open ChiralSoftRegular ActualSourceCutSpecialization203

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The power-series physical table of a path: `e ↦ 2 · seriesMetric G (leg e.1) (leg e.2)` with
the 262 legs `legOf q Q h` (`none ↦ Q`, `some a ↦ q (a + 1)`).  (262 `physTable` needs a field.) -/
def seriesTable (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (h : ℕ) :
    ConstrainedGramActual.StrictPair (Option (Fin h)) → PowerSeries K :=
  fun e => 2 * seriesMetric G (EndgameFrame262.legOf q Q h e.1.1)
    (EndgameFrame262.legOf q Q h e.1.2)

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem legOf_lift (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (h : ℕ)
    (o : Option (Fin h)) :
    EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h o =
      lift (EndgameFrame262.legOf q Q h o) := by
  cases o <;> rfl

omit [CharZero K] in
/-- The physical table of the lifted configuration is the inclusion of the series table. -/
theorem physTable_lift (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (h : ℕ) :
    EndgameFrame262.physTable (metric G) (EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h) =
      fun e => inclusion (seriesTable G q Q h e) := by
  funext e
  simp only [EndgameFrame262.physTable, seriesTable, legOf_lift, metric_lift, map_mul, map_ofNat]

omit [CharZero K] in
/-- The Laurent metric of a symmetric matrix is symmetric. -/
theorem metric_symm_of (G : Matrix ι ι K) (hG : ∀ i j, G i j = G j i)
    (v w : ι → LaurentSeries K) : metric G v w = metric G w v := by
  simp only [metric, Matrix.toBilin'_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hG b a]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- `inclusion` commutes with rational evaluation (proved by induction on the polynomial, so that the
`ℚ`-algebra structures of the statement are the ones elaborated here). -/
theorem aeval_inclusion {σ : Type*} (t : σ → PowerSeries K) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun e => inclusion (t e)) p = inclusion (MvPolynomial.aeval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    have hext := RingHom.ext_rat ((inclusion (K := K)).comp (algebraMap ℚ (PowerSeries K)))
      (algebraMap ℚ (LaurentSeries K))
    exact (DFunLike.congr_fun hext a).symm
  | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

/-- **BF3 (path form), strong version.**  Along a path `(G, q, Q)` (symmetric `G`, null hard legs and
null parent as power series) with nonzero denominator of the lifted configuration over
`LaurentSeries K`, the cleared difference of the literal 203 source and the lifted tree sum is the
evaluation of the same `Nd h`, both on the Laurent physical table and as the inclusion of the power
series `aeval (seriesTable G q Q h) (Nd h)`.  Conservation is not used. -/
theorem numerator_along_path_of_den (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0)
    (hden : den (metric G) (fun i => lift (q i)) (lift Q) h ≠ 0) :
    (sourceAlong G q Q (h + 2) -
          ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1)))) *
        den (metric G) (fun i => lift (q i)) (lift Q) h =
      MvPolynomial.aeval (EndgameFrame262.physTable (metric G)
        (EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h)) (Nd h) ∧
    (sourceAlong G q Q (h + 2) -
          ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1)))) *
        den (metric G) (fun i => lift (q i)) (lift Q) h =
      inclusion (MvPolynomial.aeval (seriesTable G q Q h) (Nd h)) := by
  have h1 := delta_mul_den_eq_of_den h hh (metric G) (fun i => lift (q i)) (lift Q)
    (metric_symm_of G hG) (fun i hi1 hi2 => by rw [metric_lift, hnull i hi1 hi2, map_zero])
    (by rw [metric_lift, hQ, map_zero]) hden
  have h2 : (sourceAlong G q Q (h + 2) -
          ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1)))) *
        den (metric G) (fun i => lift (q i)) (lift Q) h =
      MvPolynomial.aeval (EndgameFrame262.physTable (metric G)
        (EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h)) (Nd h) := by
    convert h1 using 1
    rfl
  refine ⟨h2, ?_⟩
  rw [h2, physTable_lift]
  exact aeval_inclusion (seriesTable G q Q h) (Nd h)

/-- **BF3 (path form, packet hypotheses).**  The same under `RegularChannels` of the lifted
configuration over the Laurent field. -/
theorem numerator_along_path (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0)
    (hreg : DiskSource.RegularChannels (metric G) (fun i => lift (q i)) (lift Q) (h + 2)) :
    (sourceAlong G q Q (h + 2) -
          ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1)))) *
        den (metric G) (fun i => lift (q i)) (lift Q) h =
      MvPolynomial.aeval (EndgameFrame262.physTable (metric G)
        (EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h)) (Nd h) ∧
    (sourceAlong G q Q (h + 2) -
          ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1)))) *
        den (metric G) (fun i => lift (q i)) (lift Q) h =
      inclusion (MvPolynomial.aeval (seriesTable G q Q h) (Nd h)) :=
  numerator_along_path_of_den G q Q h hh hG hnull hQ (den_ne_zero h _ _ _ hreg)

/-- **The denominator along the path** is the inclusion of the power series
`aeval (seriesTable G q Q h) (Dd h)` (no regularity hypothesis). -/
theorem den_along_path (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0) :
    den (metric G) (fun i => lift (q i)) (lift Q) h =
      inclusion (MvPolynomial.aeval (seriesTable G q Q h) (Dd h)) := by
  have h1 := den_eq_physTable h hh (metric G) (fun i => lift (q i)) (lift Q)
    (metric_symm_of G hG) (fun i hi1 hi2 => by rw [metric_lift, hnull i hi1 hi2, map_zero])
    (by rw [metric_lift, hQ, map_zero])
  have h2 : den (metric G) (fun i => lift (q i)) (lift Q) h =
      MvPolynomial.aeval (EndgameFrame262.physTable (metric G)
        (EndgameFrame262.legOf (fun i => lift (q i)) (lift Q) h)) (Dd h) := by
    convert h1 using 1
  rw [h2, physTable_lift]
  exact aeval_inclusion (seriesTable G q Q h) (Dd h)

/-- **BF3 corollary (the divisor-criterion input).**  If moreover the denominator along the path is
`inclusion (X^m · W)` and the difference is `inclusion A` (hypotheses owned by other tasks), then
`X^m` divides the power series `aeval (seriesTable G q Q h) (Nd h)`.  (No condition on `W` is
needed.) -/
theorem pow_dvd_along_path (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0)
    (hreg : DiskSource.RegularChannels (metric G) (fun i => lift (q i)) (lift Q) (h + 2))
    (m : ℕ) (W A : PowerSeries K)
    (hden : den (metric G) (fun i => lift (q i)) (lift Q) h = inclusion (PowerSeries.X ^ m * W))
    (hdiff : sourceAlong G q Q (h + 2) -
        ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1))) =
      inclusion A) :
    PowerSeries.X ^ m ∣ MvPolynomial.aeval (seriesTable G q Q h) (Nd h) := by
  have hpath := (numerator_along_path G q Q h hh hG hnull hQ hreg).2
  rw [hden, hdiff, ← map_mul] at hpath
  have hinj : Function.Injective (inclusion (K := K)) := HahnSeries.ofPowerSeries_injective
  rw [← hinj hpath]
  exact ⟨A * W, by ring⟩

omit [CharZero K] in
theorem inclusion_X_pow_mul_ne_zero (m : ℕ) (W : PowerSeries K) (hW : W ≠ 0) :
    inclusion (PowerSeries.X ^ m * W) ≠ 0 := by
  have hinj : Function.Injective (inclusion (K := K)) := HahnSeries.ofPowerSeries_injective
  intro h0
  rw [← map_zero (inclusion (K := K))] at h0
  exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hW (hinj h0)

/-- **BF3 corollary without `RegularChannels`.**  A nonzero cofactor `W` already makes the
denominator nonzero, so the regularity hypothesis can be dropped. -/
theorem pow_dvd_along_path_of_ne (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0) (m : ℕ) (W A : PowerSeries K) (hW : W ≠ 0)
    (hden : den (metric G) (fun i => lift (q i)) (lift Q) h = inclusion (PowerSeries.X ^ m * W))
    (hdiff : sourceAlong G q Q (h + 2) -
        ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1))) =
      inclusion A) :
    PowerSeries.X ^ m ∣ MvPolynomial.aeval (seriesTable G q Q h) (Nd h) := by
  have hpath := (numerator_along_path_of_den G q Q h hh hG hnull hQ
    (by rw [hden]; exact inclusion_X_pow_mul_ne_zero m W hW)).2
  rw [hden, hdiff, ← map_mul] at hpath
  have hinj : Function.Injective (inclusion (K := K)) := HahnSeries.ofPowerSeries_injective
  rw [← hinj hpath]
  exact ⟨A * W, by ring⟩

/-- **BF3 corollary, series form.**  The denominator hypothesis stated on the power series
`aeval (seriesTable G q Q h) (Dd h)` (the explicit denominator polynomial along the path), with a
nonzero cofactor `W`; no regularity hypothesis. -/
theorem pow_dvd_along_path_of_series (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (h : ℕ) (hh : 1 ≤ h) (hG : ∀ i j, G i j = G j i)
    (hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric G (q i) (q i) = 0)
    (hQ : seriesMetric G Q Q = 0) (m : ℕ) (W A : PowerSeries K) (hW : W ≠ 0)
    (hden : MvPolynomial.aeval (seriesTable G q Q h) (Dd h) = PowerSeries.X ^ m * W)
    (hdiff : sourceAlong G q Q (h + 2) -
        ChiralAction.treeSum (metric G) (lift Q) ((List.range h).map fun i => lift (q (i + 1))) =
      inclusion A) :
    PowerSeries.X ^ m ∣ MvPolynomial.aeval (seriesTable G q Q h) (Nd h) :=
  pow_dvd_along_path_of_ne G q Q h hh hG hnull hQ m W A hW
    (by rw [den_along_path G q Q h hh hG hnull hQ, hden]) hdiff

end


/-! ### F'. The 210 specialisation and the 255 line input (O2 at a point of a conserved line) -/

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

open ChiralSoftRegular ActualSourceCutSpecialization203 AffineFixedGramCut210
  FixedMetricSeriesGram208

variable {K : Type*} [Field K] [CharZero K]

/-- The `ℕ`-labelled hard legs of the 210 path: `i ↦ leg g₀ t ⟨i − 1⟩` for `1 ≤ i ≤ h`, `0`
otherwise (the 255 README O6 label plumbing). -/
def qOf210 {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K) : ℕ → Sum (Fin h) (Fin h) → PowerSeries K :=
  fun i => if hi : 1 ≤ i ∧ i ≤ h then leg g₀ t ⟨i - 1, by omega⟩ else 0

/-- The identity of strict pairs, from the 009 order (`MQ h`) to the 255 local copy `OPair h`
(definitionally the same type, root `O1Bridge.strictPair_eq_009` / `optionOrder_eq_009`); used as
an explicit `rename` so that no type is identified implicitly. -/
def toO255 {h : ℕ} (e : ConstrainedGramActual.StrictPair (Option (Fin h))) :
    LinearDivisorCriterion255.OPair h :=
  ⟨e.1, e.2⟩

omit [CharZero K] in
theorem legOf_qOf210 {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K) (o : Option (Fin h)) :
    EndgameFrame262.legOf (qOf210 g₀ t) (parent g₀ t) h o =
      LinearDivisorCriterion255.legO g₀ t o := by
  cases o with
  | none => rfl
  | some a =>
    have ha := a.isLt
    simp only [EndgameFrame262.legOf, LinearDivisorCriterion255.legO, qOf210]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 1

/-- The series table of the 210 path is the 255 `pathTable` (after the explicit `rename`). -/
theorem aeval_seriesTable_qOf210 {h : ℕ} (g₀ t : Matrix (Fin h) (Fin h) K)
    (p : EndgameFrame262.MQ h) :
    MvPolynomial.aeval (seriesTable fixedMetric (qOf210 g₀ t) (parent g₀ t) h) p =
      MvPolynomial.aeval (LinearDivisorCriterion255.pathTable g₀ t)
        (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 p)) := by
  have hfun : LinearDivisorCriterion255.pathTable g₀ t ∘ toO255 =
      seriesTable fixedMetric (qOf210 g₀ t) (parent g₀ t) h := by
    funext e
    simp only [Function.comp_apply, seriesTable, LinearDivisorCriterion255.pathTable, toO255,
      legOf_qOf210]
  rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename, hfun]

/-- **BF3 at the 210 path.**  For 210 data `g₀, t` whose legs and parent are null (210 `leg_null`,
`parent_null`, or 255 `realize`), with regular lifted channels, the cleared difference along the path
is the inclusion of `aeval (255 pathTable g₀ t)` of the (renamed, base-changed) `Nd h`; the
denominator likewise with `Dd h`. -/
theorem numerator_along_210 {h : ℕ} (hh : 1 ≤ h) (g₀ t : Matrix (Fin h) (Fin h) K)
    (hleg : ∀ i, seriesMetric (fixedMetric (K := K)) (leg g₀ t i) (leg g₀ t i) = 0)
    (hpar : seriesMetric (fixedMetric (K := K)) (parent g₀ t) (parent g₀ t) = 0)
    (hreg : DiskSource.RegularChannels (metric (fixedMetric (K := K)))
      (fun i => lift (qOf210 g₀ t i)) (lift (parent g₀ t)) (h + 2)) :
    (sourceAlong fixedMetric (qOf210 g₀ t) (parent g₀ t) (h + 2) -
          ChiralAction.treeSum (metric fixedMetric) (lift (parent g₀ t))
            ((List.range h).map fun i => lift (qOf210 g₀ t (i + 1)))) *
        den (metric fixedMetric) (fun i => lift (qOf210 g₀ t i)) (lift (parent g₀ t)) h =
      inclusion (MvPolynomial.aeval (LinearDivisorCriterion255.pathTable g₀ t)
        (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 (Nd h)))) ∧
    den (metric fixedMetric) (fun i => lift (qOf210 g₀ t i)) (lift (parent g₀ t)) h =
      inclusion (MvPolynomial.aeval (LinearDivisorCriterion255.pathTable g₀ t)
        (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 (Dd h)))) := by
  have hnull : ∀ i, 1 ≤ i → i ≤ h →
      seriesMetric (fixedMetric (K := K)) (qOf210 g₀ t i) (qOf210 g₀ t i) = 0 := by
    intro i hi1 hi2
    simp only [qOf210, dite_eq_left (show 1 ≤ i ∧ i ≤ h from ⟨hi1, hi2⟩)]
    exact hleg _
  rw [← aeval_seriesTable_qOf210, ← aeval_seriesTable_qOf210]
  exact ⟨(numerator_along_path fixedMetric (qOf210 g₀ t) (parent g₀ t) h hh fixedMetric_symmetric
      hnull hpar hreg).2,
    den_along_path fixedMetric (qOf210 g₀ t) (parent g₀ t) h hh fixedMetric_symmetric hnull hpar⟩

/-- **O2 at a conserved line (the 255 BE1 line input for `Nd h`).**  Let `x, d` be conserved tables
(255 `row` relations), realised by the 210 path `g₀ = gOf x`, `t = gOf d` (255 `realize`).  If the
explicit denominator polynomial along the path is `X^m · W` with `W ≠ 0`, and the difference along
the path is a power series (`inclusion A`; both owned by other tasks), then `X^m` divides the line
restriction of the base-changed numerator.  No regularity hypothesis is needed. -/
theorem line_dvd_of_path {h : ℕ} (hh : 1 ≤ h) (x d : LinearDivisorCriterion255.OPair h → K)
    (hx : ∀ o : Option (Fin h), MvPolynomial.eval x (LinearDivisorCriterion255.row (K := K) o) = 0)
    (hd : ∀ o : Option (Fin h), MvPolynomial.eval d (LinearDivisorCriterion255.row (K := K) o) = 0)
    (m : ℕ) (W A : PowerSeries K) (hW : W ≠ 0)
    (hden : MvPolynomial.aeval (LinearDivisorCriterion255.pathTable (LinearDivisorCriterion255.gOf x)
        (LinearDivisorCriterion255.gOf d))
        (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 (Dd h))) =
      PowerSeries.X ^ m * W)
    (hdiff : sourceAlong fixedMetric
          (qOf210 (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d))
          (parent (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d)) (h + 2) -
        ChiralAction.treeSum (metric fixedMetric)
          (lift (parent (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d)))
          ((List.range h).map fun i => lift
            (qOf210 (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d) (i + 1))) =
      inclusion A) :
    Polynomial.X ^ m ∣ MvPolynomial.aeval
      (fun e => Polynomial.C (x e) + Polynomial.X * Polynomial.C (d e))
      (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 (Nd h))) := by
  obtain ⟨hleg, -, hpar, -⟩ := LinearDivisorCriterion255.realize x d hx hd
  have hnull : ∀ i, 1 ≤ i → i ≤ h → seriesMetric (fixedMetric (K := K))
      (qOf210 (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d) i)
      (qOf210 (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d) i) = 0 := by
    intro i hi1 hi2
    simp only [qOf210, dite_eq_left (show 1 ≤ i ∧ i ≤ h from ⟨hi1, hi2⟩)]
    exact hleg _
  have hden' := den_along_path fixedMetric _ _ h hh fixedMetric_symmetric hnull hpar
  rw [aeval_seriesTable_qOf210, hden] at hden'
  have hnum := (numerator_along_path_of_den fixedMetric _ _ h hh fixedMetric_symmetric hnull hpar
    (by rw [hden']; exact inclusion_X_pow_mul_ne_zero m W hW)).2
  rw [aeval_seriesTable_qOf210, hden', hdiff, ← map_mul] at hnum
  have hinj : Function.Injective (inclusion (K := K)) := HahnSeries.ofPowerSeries_injective
  have hdvd : PowerSeries.X ^ m ∣ MvPolynomial.aeval (LinearDivisorCriterion255.pathTable
      (LinearDivisorCriterion255.gOf x) (LinearDivisorCriterion255.gOf d))
      (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.rename toO255 (Nd h))) := by
    rw [← hinj hnum]
    exact ⟨A * W, by ring⟩
  exact (LinearDivisorCriterion255.mandelstam_bridge _ x d hx hd m).mp hdvd

end

end

end YMEYM.UniformNumerator263
