import YMEYM.CayleyTrees
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The actual Cayley currents have only channel-propagator denominators

For a subring `Rg ⊆ K` containing all pairings `B u v` of the letters of `w`:

* `prop_mem`: every interval propagator `prop B c` (`c` an infix of `w`) lies in `Rg`;
* `numer_mul_pden_mem`: `numer B w · pden B w ∈ Rg`, where `pden B w` is the product of the
  propagators of all **proper** odd positional intervals of `w` of length `≥ 3`;
* `curr_mul_den_mem`: `curr B w · den B w ∈ Rg`, where `den B w` also includes the interval `w`
  itself;
* `amplitude_mul_pden_mem`: the amplitude version (`amplitude B ks = numer B ks.dropLast`).

Index sets are `Finset (ℕ × ℕ)` of pairs `(start, length)`; `seg w (i, m) = (w.drop i).take m`.
Every positional interval is counted once (two positional intervals with the same momentum sum
both appear), so these products are in general multiples of the reduced channel product by further
channel factors.

Route: strong induction on `|w|`, simultaneously for `numer` and `curr`. For a partition
`p ∈ oddSplits w` the proper index set of `w` contains the disjoint union of the shifted index sets
of the blocks (`shiftIvs`, `prod_shiftIvs`), so `pden B w = (∏_{b ∈ p} den B b) · rest` with
`rest ∈ Rg`; the vertex is a sum of pairings; the blocks are shorter.
-/

set_option autoImplicit false

namespace YMEYM.CayleyDenominator

open CayleyTrees

/-! ### A. Positional interval index sets -/

section Index

/-- All odd positional intervals `(start, length)` of length `≥ 3` inside a word of length `n`. -/
def ivs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range (n + 1))).filter
    (fun q => q.1 + q.2 ≤ n ∧ q.2 % 2 = 1 ∧ 3 ≤ q.2)

theorem mem_ivs {n : ℕ} {q : ℕ × ℕ} : q ∈ ivs n ↔ q.1 + q.2 ≤ n ∧ q.2 % 2 = 1 ∧ 3 ≤ q.2 := by
  simp only [ivs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

/-- The proper ones (`length + 2 ≤ n`). -/
def pivs (n : ℕ) : Finset (ℕ × ℕ) := (ivs n).filter (fun q => q.2 + 2 ≤ n)

theorem mem_pivs {n : ℕ} {q : ℕ × ℕ} :
    q ∈ pivs n ↔ q.1 + q.2 ≤ n ∧ q.2 % 2 = 1 ∧ 3 ≤ q.2 ∧ q.2 + 2 ≤ n := by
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
    ∃ x m, q = (φ x, m) ∧ o ≤ x ∧ x + m ≤ o + T.flatten.length ∧ m % 2 = 1 ∧ 3 ≤ m ∧
      ∃ b ∈ T, m ≤ b.length := by
  induction T generalizing o with
  | nil => simp [shiftIvs] at h
  | cons b T ih =>
    simp only [shiftIvs, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨q₀, hq₀, rfl⟩ | h
    · rw [mem_ivs] at hq₀
      refine ⟨o + q₀.1, q₀.2, rfl, by omega, ?_, hq₀.2.1, hq₀.2.2, b, List.mem_cons_self .., by omega⟩
      simp only [List.flatten_cons, List.length_append]
      omega
    · obtain ⟨x, m, hq, hx, hxm, hm, h3, b', hb', hmb⟩ := ih h
      refine ⟨x, m, hq, by omega, ?_, hm, h3, b', List.mem_cons_of_mem _ hb', hmb⟩
      simp only [List.flatten_cons, List.length_append]
      omega

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

/-- The propagator product over all odd intervals of `w` of length `≥ 3` (including `w`). -/
noncomputable def den (w : List V) : K := ∏ q ∈ ivs w.length, prop B (seg w q)

/-- The propagator product over all **proper** odd intervals of `w` of length `≥ 3`. -/
noncomputable def pden (w : List V) : K :=
  ∏ q ∈ (ivs w.length).filter (fun q => q.2 + 2 ≤ w.length), prop B (seg w q)

theorem pden_eq (w : List V) : pden B w = ∏ q ∈ pivs w.length, prop B (seg w q) := rfl

theorem den_eq_prop_mul_pden (w : List V) (hodd : w.length % 2 = 1) (h3 : 3 ≤ w.length) :
    den B w = prop B w * pden B w := by
  have hsplit : (ivs w.length).filter (fun q => ¬ (q.2 + 2 ≤ w.length)) = {(0, w.length)} := by
    ext q
    simp only [Finset.mem_filter, mem_ivs, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · intro h; omega
    · intro h; omega
  rw [den, pden, ← Finset.prod_filter_mul_prod_filter_not (ivs w.length)
    (fun q => q.2 + 2 ≤ w.length), hsplit, Finset.prod_singleton, seg_zero_length, mul_comm]

/-- **The product over the shifted block index sets is the product of the block denominators.** -/
theorem prod_shiftIvs (S : ℕ × ℕ → K) (φ : ℕ → ℕ) (T : List (List V)) (o : ℕ)
    (hinj : ∀ x y, x < o + T.flatten.length → y < o + T.flatten.length → φ x = φ y → x = y)
    (hS : ∀ a m, a + m ≤ T.flatten.length → S (φ (o + a), m) = prop B (seg T.flatten (a, m))) :
    ∏ q ∈ shiftIvs φ o T, S q = (T.map (den B)).prod := by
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
      obtain ⟨x, m, hxm, hx, hxm', -, h3, -⟩ := mem_shiftIvs hq'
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

/-- The shifted index sets of a partition of `w` into blocks of length `≤ |w| − 2` lie in the proper
index set of `w`. -/
theorem shiftIvs_subset_pivs (p : List (List V)) (w : List V) (hp : p.flatten = w)
    (hb : ∀ b ∈ p, b.length + 2 ≤ w.length) : shiftIvs id 0 p ⊆ pivs w.length := by
  intro q hq
  obtain ⟨x, m, rfl, -, hxm, hm, h3, b, hbp, hmb⟩ := mem_shiftIvs hq
  have := hb b hbp
  rw [hp] at hxm
  simp only [mem_pivs, id_eq]
  omega

end Shift

/-! ### C. Membership -/

section Mem

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)
variable (Rg : Subring K)

theorem bilin_sum_right_mem {c : List V} {a : V} (h : ∀ v ∈ c, B a v ∈ Rg) : B a c.sum ∈ Rg := by
  induction c with
  | nil => simp [Rg.zero_mem]
  | cons b c ih =>
    rw [List.sum_cons, map_add]
    exact Rg.add_mem (h b (List.mem_cons_self ..)) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem bilin_sum_left_mem {c : List V} {P : V} (h : ∀ u ∈ c, B u P ∈ Rg) : B c.sum P ∈ Rg := by
  induction c with
  | nil => simp [Rg.zero_mem]
  | cons a c ih =>
    rw [List.sum_cons, map_add, LinearMap.add_apply]
    exact Rg.add_mem (h a (List.mem_cons_self ..)) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem bilin_sum_mem {c d : List V} (h : ∀ u ∈ c, ∀ v ∈ d, B u v ∈ Rg) : B c.sum d.sum ∈ Rg :=
  bilin_sum_left_mem B Rg fun u hu => bilin_sum_right_mem B Rg (h u hu)

theorem prop_mem_of_forall_mem {c : List V} (hB : ∀ u ∈ c, ∀ v ∈ c, B u v ∈ Rg) :
    prop B c ∈ Rg :=
  bilin_sum_mem B Rg hB

/-- **Interval propagators are pairings.** -/
theorem prop_mem {w : List V} (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) (c : List V) (hc : c <:+: w) :
    prop B c ∈ Rg :=
  prop_mem_of_forall_mem B Rg fun u hu v hv => hB u (hc.subset hu) v (hc.subset hv)

theorem mem_of_mem_alt {α : Type*} : ∀ {l : List α} {a : α}, a ∈ alt l → a ∈ l
  | [], _, h => by simp [alt] at h
  | [_], _, h => by simpa [alt] using h
  | _ :: _ :: rest, a, h => by
    simp only [alt, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (mem_of_mem_alt h))

theorem vertex_mem {w : List V} (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) {p : List (List V)}
    (hp : p.flatten = w) : vertex B p ∈ Rg := by
  unfold vertex oddSum
  have hmem : ∀ u ∈ (alt p).flatten, u ∈ w := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := List.mem_flatten.mp hu
    rw [← hp]
    exact List.mem_flatten.mpr ⟨b, mem_of_mem_alt hb, hub⟩
  exact Rg.mul_mem (Rg.pow_mem (Rg.neg_mem Rg.one_mem) _)
    (bilin_sum_mem B Rg fun u hu v hv => hB u (hmem u hu) v (hmem v hv))

/-- **Simultaneous strong induction for the numerator and the current.** -/
theorem numer_curr_mem : ∀ (n : ℕ) (w : List V), w.length = n →
    (∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) → numer B w * pden B w ∈ Rg ∧ curr B w * den B w ∈ Rg := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hB
  have hnum : numer B w * pden B w ∈ Rg := by
    rw [numer_eq, ← List.sum_map_mul_right]
    refine Rg.list_sum_mem fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpf := flatten_of_mem_oddSplits hp
    have hsub : shiftIvs id 0 p ⊆ pivs w.length :=
      shiftIvs_subset_pivs p w hpf fun b hb => length_add_two_le_of_mem_oddSplits hp hb
    have hprod : ∏ q ∈ shiftIvs id 0 p, prop B (seg w q) = (p.map (den B)).prod := by
      refine prod_shiftIvs B (fun q => prop B (seg w q)) id p 0 (fun x y _ _ h => h) ?_
      intro a m _
      simp only [id_eq, zero_add, hpf]
    rw [pden_eq, ← Finset.prod_sdiff hsub, hprod]
    have h1 : vertex B p ∈ Rg := vertex_mem B Rg hB hpf
    have h2 : ∏ q ∈ pivs w.length \ shiftIvs id 0 p, prop B (seg w q) ∈ Rg :=
      Rg.prod_mem fun q _ => prop_mem B Rg hB _ (seg_infix w q)
    have h3 : (p.map (curr B)).prod * (p.map (den B)).prod ∈ Rg := by
      rw [← List.prod_map_mul]
      refine Rg.list_prod_mem fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hlt := length_lt_of_mem_oddSplits hp hb
      have hmem : ∀ u ∈ b, u ∈ w := fun u hu => by
        rw [← hpf]; exact List.mem_flatten.mpr ⟨b, hb, hu⟩
      exact (ih b.length (by omega) b rfl fun u hu v hv => hB u (hmem u hu) v (hmem v hv)).2
    have : vertex B p * (p.map (curr B)).prod *
        ((∏ q ∈ pivs w.length \ shiftIvs id 0 p, prop B (seg w q)) * (p.map (den B)).prod) =
        vertex B p * (∏ q ∈ pivs w.length \ shiftIvs id 0 p, prop B (seg w q)) *
          ((p.map (curr B)).prod * (p.map (den B)).prod) := by ring
    rw [this]
    exact Rg.mul_mem (Rg.mul_mem h1 h2) h3
  refine ⟨hnum, ?_⟩
  by_cases h1 : w.length = 1
  · rw [curr_eq, if_pos h1, one_mul, den]
    exact Rg.prod_mem fun q _ => prop_mem B Rg hB _ (seg_infix w q)
  by_cases he : w.length % 2 = 0
  · rw [curr_of_length_ne_one _ h1, numer_of_even _ he, neg_zero, zero_div, zero_mul]
    exact Rg.zero_mem
  · have hodd : w.length % 2 = 1 := by omega
    have h3 : 3 ≤ w.length := by omega
    rw [curr_of_length_ne_one _ h1, den_eq_prop_mul_pden B w hodd h3]
    by_cases hp0 : prop B w = 0
    · rw [hp0, div_zero, zero_mul]
      exact Rg.zero_mem
    · have : -numer B w / prop B w * (prop B w * pden B w) = -(numer B w * pden B w) := by
        field_simp
      rw [this]
      exact Rg.neg_mem hnum

/-- **The numerator times the proper channel product is polynomial in the pairings.** -/
theorem numer_mul_pden_mem (w : List V) (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) :
    numer B w * pden B w ∈ Rg :=
  (numer_curr_mem B Rg _ w rfl hB).1

/-- **The current times the full channel product is polynomial in the pairings.** -/
theorem curr_mul_den_mem (w : List V) (hB : ∀ u ∈ w, ∀ v ∈ w, B u v ∈ Rg) :
    curr B w * den B w ∈ Rg :=
  (numer_curr_mem B Rg _ w rfl hB).2

/-- **The amplitude times the proper channel product of `ks.dropLast` is polynomial in the
pairings.** -/
theorem amplitude_mul_pden_mem (ks : List V) (hB : ∀ u ∈ ks, ∀ v ∈ ks, B u v ∈ Rg) :
    amplitude B ks * pden B ks.dropLast ∈ Rg :=
  numer_mul_pden_mem B Rg _ fun u hu v hv =>
    hB u (List.mem_of_mem_dropLast hu) v (List.mem_of_mem_dropLast hv)

end Mem

end YMEYM.CayleyDenominator
