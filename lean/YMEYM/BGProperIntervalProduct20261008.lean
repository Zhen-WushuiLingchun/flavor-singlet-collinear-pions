import YMEYM.BGActualReference20261008
import YMEYM.CayleyDenominator

/-! All first-word positional interval factors for literal DiskPeriodBG.
The interval bounds/disjoint-image arguments adapt the accepted CayleyDenominator
combinatorics, with ALL lengths >=2 and strict properness; no Cayley current is used. -/
set_option autoImplicit false
namespace YMEYM.BGProperIntervalProduct20261008
open scoped BigOperators
section Index
/-- All positional intervals `(start, length)` of length `≥ 2` inside a word of length `n`. -/
def ivs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range (n + 1))).filter
    (fun q => q.1 + q.2 ≤ n ∧ 2 ≤ q.2)

theorem mem_ivs {n : ℕ} {q : ℕ × ℕ} : q ∈ ivs n ↔ q.1 + q.2 ≤ n ∧ 2 ≤ q.2 := by
  simp only [ivs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

/-- The strictly proper ones (`length < n`). -/
def pivs (n : ℕ) : Finset (ℕ × ℕ) := (ivs n).filter (fun q => q.2 < n)

theorem mem_pivs {n : ℕ} {q : ℕ × ℕ} :
    q ∈ pivs n ↔ q.1 + q.2 ≤ n ∧ 2 ≤ q.2 ∧ q.2 < n := by
  simp only [pivs, Finset.mem_filter, mem_ivs]
  tauto

variable {V : Type*}

/-- The positional segment `(start, length)` of a word. -/
def seg (w : List V) (q : ℕ × ℕ) : List V := (w.drop q.1).take q.2

theorem mem_of_mem_seg {w : List V} {q : ℕ × ℕ} {u : V} (h : u ∈ seg w q) : u ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem seg_infix (w : List V) (q : ℕ × ℕ) : seg w q <:+: w :=
  List.infix_iff_prefix_suffix.mpr ⟨w.drop q.1, List.take_prefix _ _, List.drop_suffix _ _⟩

theorem seg_append_left (b F : List V) (q : ℕ × ℕ) (h : q.1 + q.2 ≤ b.length) :
    seg (b ++ F) q = seg b q := by
  unfold seg
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem seg_append_right (b F : List V) (a m : ℕ) :
    seg (b ++ F) (b.length + a, m) = seg F (a, m) := by
  unfold seg
  rw [← List.drop_drop, List.drop_left]

theorem seg_zero_length (w : List V) : seg w (0, w.length) = w := by
  simp [seg]

end Index

/-! ### B. The shifted index sets of the blocks of a partition -/

section Shift

variable {V : Type*}

/-- The union over the blocks `b` of `T` (placed consecutively from offset `o`) of the images of
`ivs |b|` under `q ↦ (φ (offset + q.1), q.2)`. -/
def shiftIvs (φ : ℕ → ℕ) : ℕ → List (List V) → Finset (ℕ × ℕ)
  | _, [] => ∅
  | o, b :: T => (ivs b.length).image (fun q => (φ (o + q.1), q.2)) ∪ shiftIvs φ (o + b.length) T

theorem mem_shiftIvs {φ : ℕ → ℕ} {o : ℕ} {T : List (List V)} {q : ℕ × ℕ}
    (h : q ∈ shiftIvs φ o T) :
    ∃ x m, q = (φ x, m) ∧ o ≤ x ∧ x + m ≤ o + T.flatten.length ∧ 2 ≤ m ∧
      ∃ b ∈ T, m ≤ b.length := by
  induction T generalizing o with
  | nil => simp [shiftIvs] at h
  | cons b T ih =>
    simp only [shiftIvs, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨q₀, hq₀, rfl⟩ | h
    · rw [mem_ivs] at hq₀
      refine ⟨o + q₀.1, q₀.2, rfl, by omega, ?_, hq₀.2, b, List.mem_cons_self .., by omega⟩
      simp only [List.flatten_cons, List.length_append]
      omega
    · obtain ⟨x, m, hq, hx, hxm, h2, b', hb', hmb⟩ := ih h
      refine ⟨x, m, hq, by omega, ?_, h2, b', List.mem_cons_of_mem _ hb', hmb⟩
      simp only [List.flatten_cons, List.length_append]
      omega

variable {R : Type*} [CommRing R]

noncomputable def den (mass : List V → R) (w : List V) : R :=
  ∏ q ∈ ivs w.length, mass (seg w q)

noncomputable def pden (mass : List V → R) (w : List V) : R :=
  ∏ q ∈ pivs w.length, mass (seg w q)

theorem den_eq_mass_mul_pden (mass : List V → R) (w : List V) (h2 : 2 ≤ w.length) :
    den mass w = mass w * pden mass w := by
  have hsplit : (ivs w.length).filter (fun q => ¬ (q.2 < w.length)) = {(0, w.length)} := by
    ext q
    simp only [Finset.mem_filter, mem_ivs, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · intro h; omega
    · intro h; omega
  rw [den, pden, ← Finset.prod_filter_mul_prod_filter_not (ivs w.length)
    (fun q => q.2 < w.length), hsplit, Finset.prod_singleton, seg_zero_length, mul_comm]
  rfl

theorem prod_shiftIvs (mass : List V → R) (S : ℕ × ℕ → R) (φ : ℕ → ℕ) (T : List (List V)) (o : ℕ)
    (hinj : ∀ x y, x < o + T.flatten.length → y < o + T.flatten.length → φ x = φ y → x = y)
    (hS : ∀ a m, a + m ≤ T.flatten.length → S (φ (o + a), m) = mass (seg T.flatten (a, m))) :
    ∏ q ∈ shiftIvs φ o T, S q = (T.map (den mass)).prod := by
  induction T generalizing o with
  | nil => simp [shiftIvs]
  | cons b T ih =>
    have hlen : (b :: T).flatten.length = b.length + T.flatten.length := by simp
    rw [hlen] at hinj hS
    have hdisj : Disjoint ((ivs b.length).image (fun q => (φ (o + q.1), q.2)))
        (shiftIvs φ (o + b.length) T) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
      rw [mem_ivs] at hq₀
      obtain ⟨x, m, hxm, hx, hxm', h2, -⟩ := mem_shiftIvs hq'
      simp only [Prod.mk.injEq] at hxm
      have := hinj _ _ (by omega) (by omega) hxm.1
      omega
    rw [shiftIvs, Finset.prod_union hdisj, List.map_cons, List.prod_cons]
    congr 1
    · rw [Finset.prod_image]
      · unfold den
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [mem_ivs] at hq
        rw [hS q.1 q.2 (by omega), List.flatten_cons, seg_append_left _ _ _ hq.1]
      · intro q hq q' hq' hqq
        simp only [Finset.mem_coe, mem_ivs] at hq hq'
        simp only [Prod.mk.injEq] at hqq
        have := hinj _ _ (by omega) (by omega) hqq.1
        exact Prod.ext (by omega) hqq.2
    · refine ih (o + b.length) (fun x y hx hy h => hinj x y (by omega) (by omega) h) ?_
      intro a m ham
      have := hS (b.length + a) m (by omega)
      rw [List.flatten_cons, seg_append_right, ← Nat.add_assoc] at this
      exact this

/-- The shifted index sets of a partition of `w` into blocks strictly shorter than the word lie in the proper
index set of `w`. -/
theorem shiftIvs_subset_pivs (p : List (List V)) (w : List V) (hp : p.flatten = w)
    (hb : ∀ b ∈ p, b.length < w.length) : shiftIvs id 0 p ⊆ pivs w.length := by
  intro q hq
  obtain ⟨x, m, rfl, -, hxm, h2, b, hbp, hmb⟩ := mem_shiftIvs hq
  have := hb b hbp
  rw [hp] at hxm
  simp only [mem_pivs, id_eq]
  omega

end Shift
section Clearing
variable {V R : Type*} [CommRing R]

theorem list_prod_mul {ι : Type*} (ps : List ι) (f g : ι → R) :
    (ps.map (fun p => f p * g p)).prod = (ps.map f).prod * (ps.map g).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ih]; ring

theorem partition_cleared_product_mem (Rg : Subring R) (mass : List V → R)
    (hmass : ∀ w, mass w ∈ Rg) (w : List V) (ps : List (List V × R))
    (hflat : (ps.map Prod.fst).flatten = w)
    (hshort : ∀ p ∈ ps, p.1.length < w.length)
    (hclear : ∀ p ∈ ps, p.2 * den mass p.1 ∈ Rg) :
    (ps.map Prod.snd).prod * pden mass w ∈ Rg := by
  classical
  let bs := ps.map Prod.fst
  let S := shiftIvs id 0 bs
  have hsub : S ⊆ pivs w.length := by
    apply shiftIvs_subset_pivs bs w hflat
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact hshort p hp
  have hprod : ∏ q ∈ S, mass (seg w q) = (bs.map (den mass)).prod := by
    apply prod_shiftIvs mass (fun q => mass (seg w q)) id bs 0
    · intro x y _ _ h; exact h
    · intro a m _; simp only [id_eq, zero_add, bs, hflat]
  have hrest : (∏ q ∈ pivs w.length \ S, mass (seg w q)) ∈ Rg :=
    Rg.prod_mem (fun q _ => hmass _)
  have hsplit : pden mass w =
      (bs.map (den mass)).prod * ∏ q ∈ pivs w.length \ S, mass (seg w q) := by
    rw [← hprod, pden, mul_comm]
    exact (Finset.prod_sdiff hsub).symm
  rw [hsplit, ← mul_assoc]
  apply Rg.mul_mem _ hrest
  have h : (ps.map (fun p => p.2 * den mass p.1)).prod ∈ Rg := by
    apply Rg.list_prod_mem
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact hclear p hp
  simpa only [list_prod_mul, List.map_map, Function.comp_def, bs] using h
end Clearing
end YMEYM.BGProperIntervalProduct20261008
