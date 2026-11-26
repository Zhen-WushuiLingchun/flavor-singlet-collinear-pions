import YMEYM.CayleyDenominator
import YMEYM.ChiralDegree

/-!
# The literal source tree sum has only cyclic channel-propagator denominators

For a subring `Rg ⊆ K` containing all pairings `B u v` (`u, v ∈ w`), all source pairings `B u P`
and all `(n : K)⁻¹`:

  `treeSum_mul_cden_mem : treeSum B P w * cden B w ∈ Rg`,

where `cden B w` is the product of the propagators `prop B (cseg w q)` of all cyclic positional
intervals `q = (start, length)` of `w` of odd length `3 ≤ length ≤ |w| − 3` (the lengths of source
blocks). Every positional interval is counted once (two positional intervals with the same momentum
sum both appear), so `cden` is in general a multiple of the reduced channel product by further
channel factors.

Route (per rotation `j` and per source partition `p ∈ srcSplits (w.rotate j)`): the shifted block
index sets `CayleyDenominator.shiftIvs (fun x => (j + x) % |w|) 0 p` lie in `civs |w|`, their
product is `∏_{b ∈ p} den B b` (`CayleyDenominator.prod_shiftIvs`), the remaining factors are
pairings, `curr B b · den B b ∈ Rg` by `CayleyDenominator.curr_mul_den_mem`, and the vertex `Vlist`
is a polynomial in the block variables `tBlock B P b = 2 B(Σb, P)` with coefficients `±1/12`.

`treeSum_numer_poly` / `amplitude_numer_poly` restate this for `Rg = (algebraMap R K).range`.
These are denominator-cleared identities. Writing a quotient representation additionally requires
the displayed channel product to be nonzero; no regularity at its zero locus is claimed.
-/

set_option autoImplicit false

namespace YMEYM.SourceDenominator

open CayleyTrees ChiralAction CayleyDenominator

/-! ### A. Cyclic interval index sets -/

section Index

/-- All cyclic positional intervals `(start, length)` of a word of length `n` with odd length
`3 ≤ length ≤ n − 3`. -/
def civs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range (n + 1))).filter
    (fun q => q.2 % 2 = 1 ∧ 3 ≤ q.2 ∧ q.2 + 3 ≤ n)

theorem mem_civs {n : ℕ} {q : ℕ × ℕ} :
    q ∈ civs n ↔ q.1 < n ∧ q.2 % 2 = 1 ∧ 3 ≤ q.2 ∧ q.2 + 3 ≤ n := by
  simp only [civs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h⟩; exact ⟨h1, h⟩
  · rintro ⟨h1, h⟩; exact ⟨⟨h1, by omega⟩, h⟩

variable {V : Type*}

/-- The cyclic positional segment `(start, length)` of a word. -/
def cseg (w : List V) (q : ℕ × ℕ) : List V := (w.rotate q.1).take q.2

theorem mem_of_mem_cseg {w : List V} {q : ℕ × ℕ} {u : V} (h : u ∈ cseg w q) : u ∈ w :=
  List.mem_rotate.mp (List.mem_of_mem_take h)

/-- A cyclic segment of `w` starting at `(j + a) % |w|` is a linear segment of `w.rotate j`. -/
theorem cseg_rotate (w : List V) (j a m : ℕ) (h : a + m ≤ w.length) :
    cseg w ((j + a) % w.length, m) = seg (w.rotate j) (a, m) := by
  simp only [cseg, seg]
  rw [List.rotate_mod, ← List.rotate_rotate,
    List.rotate_eq_drop_append_take (l := w.rotate j) (by rw [List.length_rotate]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, List.length_rotate]; omega)]

theorem mod_add_inj {n j x y : ℕ} (hx : x < n) (hy : y < n) (h : (j + x) % n = (j + y) % n) :
    x = y :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' j (h : Nat.ModEq n (j + x) (j + y))) hx hy

end Index

/-! ### B. The cyclic channel product and its per-presentation factorisation -/

section Den

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- The product of the propagators of all cyclic positional intervals of source-block lengths. -/
noncomputable def cden (w : List V) : K := ∏ q ∈ civs w.length, prop B (cseg w q)

omit [AddCommGroup V] [Module K V] in
/-- The shifted block index sets of a source partition of `w.rotate j` lie in `civs |w|`. -/
theorem shiftIvs_subset_civs (w : List V) (j : ℕ) (p : List (List V))
    (hb : ∀ b ∈ p, b.length + 3 ≤ w.length) :
    shiftIvs (fun x => (j + x) % w.length) 0 p ⊆ civs w.length := by
  intro q hq
  obtain ⟨x, m, rfl, -, -, hm, h3, b, hbp, hmb⟩ := mem_shiftIvs hq
  have := hb b hbp
  rw [mem_civs]
  exact ⟨Nat.mod_lt _ (by omega), hm, h3, by omega⟩

/-- **Per-presentation factorisation**: for a source partition `p` of `w.rotate j`,
`cden B w = rest · ∏_{b ∈ p} den B b` with `rest` a product of cyclic interval propagators. -/
theorem cden_eq_rest_mul_prod_den (w : List V) (j : ℕ) (p : List (List V))
    (hp : p.flatten = w.rotate j) (hb : ∀ b ∈ p, b.length + 3 ≤ w.length) :
    cden B w = (∏ q ∈ civs w.length \ shiftIvs (fun x => (j + x) % w.length) 0 p,
      prop B (cseg w q)) * (p.map (den B)).prod := by
  have hn : p.flatten.length = w.length := by rw [hp, List.length_rotate]
  have hprod : ∏ q ∈ shiftIvs (fun x => (j + x) % w.length) 0 p, prop B (cseg w q) =
      (p.map (den B)).prod := by
    refine prod_shiftIvs B (fun q => prop B (cseg w q)) (fun x => (j + x) % w.length) p 0 ?_ ?_
    · intro x y hx hy h
      rw [hn, zero_add] at hx hy
      exact mod_add_inj hx hy h
    · intro a m ham
      rw [hn] at ham
      simp only [zero_add]
      rw [cseg_rotate w j a m ham, hp]
  rw [cden, ← Finset.prod_sdiff (shiftIvs_subset_civs w j p hb), hprod]

end Den

/-! ### C. The vertex is polynomial in the block variables -/

section Vertex

variable {K : Type*} [Field K] (Rg : Subring K)

theorem Vphi_mem (n : ℕ) (t : Fin n → K) (ht : ∀ i, t i ∈ Rg) (h12 : ((12 : K))⁻¹ ∈ Rg) :
    Vphi n t ∈ Rg := by
  unfold Vphi oddGapSum
  rw [div_eq_mul_inv]
  refine Rg.mul_mem (Rg.mul_mem (Rg.pow_mem (Rg.neg_mem Rg.one_mem) _) h12) ?_
  exact Rg.sum_mem fun p _ =>
    Rg.mul_mem (Rg.mul_mem (Rg.mul_mem (ht _) (ht _)) (ht _)) (ht _)

theorem Vlist_mem (ts : List K) (h : ∀ t ∈ ts, t ∈ Rg) (h12 : ((12 : K))⁻¹ ∈ Rg) :
    Vlist ts ∈ Rg := by
  unfold Vlist
  refine Vphi_mem Rg _ _ (fun i => ?_) h12
  rw [List.getD_eq_getElem?_getD]
  cases hi : ts[(i : ℕ)]? with
  | none => exact Rg.zero_mem
  | some t => exact h t (List.mem_of_getElem? hi)

variable {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

theorem tBlock_mem (P : V) (b : List V) (hP : ∀ u ∈ b, B u P ∈ Rg) : tBlock B P b ∈ Rg := by
  unfold tBlock total
  exact Rg.mul_mem (by simp) (bilin_sum_left_mem B Rg hP)

end Vertex

/-! ### D. Main theorem -/

section Main

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- **The literal source tree sum times the cyclic channel product is polynomial in the
pairings.** -/
theorem treeSum_mul_cden_mem (Rg : Subring K) (P : V) (w : List V)
    (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) (hP : ∀ u ∈ w, B u P ∈ Rg)
    (hnat : ∀ n : ℕ, ((n : K))⁻¹ ∈ Rg) :
    treeSum B P w * cden B w ∈ Rg := by
  have h12 : ((12 : K))⁻¹ ∈ Rg := by simpa using hnat 12
  unfold treeSum
  rw [← List.sum_map_mul_right]
  refine Rg.list_sum_mem fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  rw [← List.sum_map_mul_right]
  refine Rg.list_sum_mem fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  have hpf := (mem_srcSplits_iff.mp hp).1
  have hmem : ∀ b ∈ p, ∀ u ∈ b, u ∈ w := fun b hb u hu => by
    rw [← List.mem_rotate (n := j), ← hpf]
    exact List.mem_flatten.mpr ⟨b, hb, hu⟩
  have hb : ∀ b ∈ p, b.length + 3 ≤ w.length := fun b hb => by
    have := ChiralDegree.source_block_length hp hb
    rwa [List.length_rotate] at this
  rw [cden_eq_rest_mul_prod_den B w j p hpf hb]
  have h1 : (1 / (p.length : K)) ∈ Rg := by rw [one_div]; exact hnat _
  have h2 : Vlist (p.map (tBlock B P)) ∈ Rg := by
    refine Vlist_mem Rg _ (fun t ht => ?_) h12
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact tBlock_mem Rg B P b fun u hu => hP u (hmem b hb u hu)
  have h3 : ∏ q ∈ civs w.length \ shiftIvs (fun x => (j + x) % w.length) 0 p,
      prop B (cseg w q) ∈ Rg :=
    Rg.prod_mem fun q _ => prop_mem_of_forall_mem B Rg fun u hu v hv =>
      hB u (mem_of_mem_cseg hu) v (mem_of_mem_cseg hv)
  have h4 : (p.map (curr B)).prod * (p.map (den B)).prod ∈ Rg := by
    rw [← List.prod_map_mul]
    refine Rg.list_prod_mem fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact curr_mul_den_mem B Rg b fun u hu v hv => hB u (hmem b hb u hu) v (hmem b hb v hv)
  have : 1 / (p.length : K) * Vlist (p.map (tBlock B P)) * (p.map (curr B)).prod *
      ((∏ q ∈ civs w.length \ shiftIvs (fun x => (j + x) % w.length) 0 p, prop B (cseg w q)) *
        (p.map (den B)).prod) =
      1 / (p.length : K) * Vlist (p.map (tBlock B P)) *
        (∏ q ∈ civs w.length \ shiftIvs (fun x => (j + x) % w.length) 0 p, prop B (cseg w q)) *
        ((p.map (curr B)).prod * (p.map (den B)).prod) := by ring
  rw [this]
  exact Rg.mul_mem (Rg.mul_mem (Rg.mul_mem h1 h2) h3) h4

/-! ### E. Polynomial numerators over a coefficient ring -/

/-- **The actual source tree sum times the cyclic channel product has a polynomial preimage.** -/
theorem treeSum_numer_poly (R : Type*) [CommRing R] [Algebra R K] (P : V) (w : List V)
    (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ (algebraMap R K).range)
    (hP : ∀ u ∈ w, B u P ∈ (algebraMap R K).range)
    (hnat : ∀ n : ℕ, ((n : K))⁻¹ ∈ (algebraMap R K).range) :
    ∃ p : R, algebraMap R K p = treeSum B P w * cden B w :=
  RingHom.mem_range.mp (treeSum_mul_cden_mem B _ P w hB hP hnat)

/-- **The actual Cayley amplitude times the proper channel product of `ks.dropLast` has a
polynomial preimage.** -/
theorem amplitude_numer_poly (R : Type*) [CommRing R] [Algebra R K] (ks : List V)
    (hB : ∀ u ∈ ks, ∀ v ∈ ks, B u v ∈ (algebraMap R K).range) :
    ∃ p : R, algebraMap R K p = amplitude B ks * pden B ks.dropLast :=
  RingHom.mem_range.mp (amplitude_mul_pden_mem B _ ks hB)

end Main

end YMEYM.SourceDenominator
