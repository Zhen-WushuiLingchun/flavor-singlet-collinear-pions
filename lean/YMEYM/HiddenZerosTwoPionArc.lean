import YMEYM.HiddenZerosTwoPionShift
import YMEYM.SourceCutCyclic

/-! Rotate the two-pion arc to positions zero and one, and read the missing norm from Regular. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

universe u

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def rotated {r : ℕ} (s : Fin r → Fin r → K) (d i j : Fin r) : K :=
  s (d+i) (d+j)

private theorem rotate_word {r : ℕ} (d : Fin r) :
    (List.finRange r).map (fun i => d+i) = (List.finRange r).rotate d.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Fin.ext
    simp [List.getElem_rotate, Fin.val_add, Nat.add_comm]

omit [CharZero K] in
private theorem rotate_charge {r : ℕ} [NeZero r] (s : Fin r → Fin r → K) (d i : Fin r) :
    charge r (rotated s d) i = charge r s (d+i) := by
  unfold charge rotated
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft d) (s (d+i))

private theorem rotate_data {r : ℕ} [NeZero r] (s : Fin r → Fin r → K) (d : Fin r)
    (hs : IsTable r s) (hr : Regular r s) :
    F r s = F r (rotated s d) ∧ IsTable r (rotated s d) ∧ Regular r (rotated s d) := by
  let f (i : Fin r) := leg K r (d+i)
  have word : (List.finRange r).map f = (vec K r (List.finRange r)).rotate d.val := by
    rw [vec, ← List.map_rotate, ← rotate_word, List.map_map]
    rfl
  have pair (i : Fin r) (_ : i ∈ Set.univ) (j : Fin r) (_ : j ∈ Set.univ) :
      form r s (f i) (f j) = form r (rotated s d) (leg K r i) (leg K r j) := by
    simp only [f, form_leg, rotated]
  have root (i : Fin r) (_ : i ∈ Set.univ) :
      form r s (f i) (src K r) = form r (rotated s d) (leg K r i) (src K r) := by
    have z := rotate_charge s d i
    rw [← tBlock_leg_eq_charge _ _, ← tBlock_leg_eq_charge _ _] at z
    simp only [ChiralAction.tBlock, CayleyTrees.total, List.sum_singleton] at z
    dsimp only [f]
    exact (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) z).symm
  have h := GramTableDeterminacy256.treeSum_gram (form r s) (form r (rotated s d))
    f (leg K r) Set.univ pair (src K r) (src K r) root (List.finRange r) (fun _ _ => Set.mem_univ _)
  rw [word, SourceCutCyclic.treeSum_rotate] at h
  refine ⟨h, ⟨fun i j => hs.1 _ _, fun i => hs.2 _⟩, ?_⟩
  intro j _
  have trans := GramTableDeterminacy256.regularWord_gram (form r s) (form r (rotated s d))
    f (leg K r) Set.univ pair (cyc r j) (fun _ _ => Set.mem_univ _)
  apply trans.mp
  change DiskSource.RegularWord _ (((List.finRange r).rotate j).map f)
  rw [List.map_rotate, word, List.rotate_rotate]
  have reg := hr ((d.val+j)%r) (Nat.mod_lt _ (NeZero.pos r))
  have hmod := List.rotate_mod (vec K r (List.finRange r)) (d.val+j)
  have hlen : (vec K r (List.finRange r)).length = r := by simp [vec]
  rw [hlen] at hmod
  rw [← hmod]
  simpa only [vec, cyc, List.map_rotate] using reg

private theorem arc_from_offset {r origin distance width : ℕ}
    (ho : origin < r) (hd : distance < r) (hw : distance < width) :
    ((origin + distance) % r + r - origin) % r < width := by
  by_cases hs : origin + distance < r
  · rw [Nat.mod_eq_of_lt hs]
    rw [show origin + distance + r - origin = distance + r by omega, Nat.add_mod_right]
    simpa only [Nat.mod_eq_of_lt hd] using hw
  · have hh : r ≤ origin + distance := by omega
    have hrem : origin + distance - r < r := by omega
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt hrem]
    rw [show origin + distance - r + r - origin = distance by omega]
    simpa only [Nat.mod_eq_of_lt hd] using hw

private theorem charge_after_rotation {r c : ℕ} (hr : 6 ≤ r) (s : Fin r → Fin r → K)
    (rect : Rectangle r s c 2) (i : Fin r) (hi : i.val < 2)
    [NeZero r] :
    charge r (rotated s ⟨c % r, Nat.mod_lt _ (by omega)⟩) i = 0 := by
  rw [rotate_charge]
  apply rect.1
  change ((c % r + i.val) % r + r - c % r) % r < 2
  exact arc_from_offset (Nat.mod_lt _ (by omega)) i.isLt hi

omit [CharZero K] in
private theorem cross_after_rotation {r c : ℕ} (hr : 6 ≤ r) (s : Fin r → Fin r → K)
    (rect : Rectangle r s c 2) (i j : Fin r) (hi : i.val < 2) (hj : 3 ≤ j.val)
    (hju : j.val ≤ r-2) :
    rotated s ⟨c % r, Nat.mod_lt _ (by omega)⟩ i j = 0 := by
  apply rect.2
  · change ((c % r + i.val) % r + r - c % r) % r < 2
    exact arc_from_offset (Nat.mod_lt _ (by omega)) i.isLt hi
  · change ((c % r + j.val) % r + r - (c+2+1) % r) % r < r-2-2
    have h : (c % r + j.val) % r = ((c+2+1)%r + (j.val-3))%r := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    rw [h]
    exact arc_from_offset (Nat.mod_lt _ (by omega)) (by omega) (by omega)

private theorem regular_first_triple {r : ℕ} (hr : 6 ≤ r) (s : Fin r → Fin r → K)
    (ht : IsTable r s) (hg : Regular r s) (a b c : Fin r)
    (ha : a.val = 0) (hb : b.val = 1) (hc : c.val = 2) :
    s a b + s a c + s b c ≠ 0 := by
  have hlen : (vec K r (cyc r 0)).length = r := by simp [vec, cyc]
  have h := hg 0 (by omega) 0 3 (by decide) (by rw [hlen]; omega)
    (by decide) (by rw [hlen]; omega)
  have hlist : (List.finRange r).take 3 = [a,b,c] := by
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro i hi hright
      have hsmall : i < 3 := by simpa using hright
      interval_cases i <;> apply Fin.ext <;> simp [ha,hb,hc]
  have e : DiskSource.subBlock (vec K r (cyc r 0)) 0 3 = [leg K r a, leg K r b, leg K r c] := by
    simp only [DiskSource.subBlock, vec, cyc, List.rotate_zero, List.drop_zero, ← List.map_take, hlist,
      List.map_cons, List.map_nil]
  rw [e] at h
  simpa only [CayleyTrees.total, List.sum_cons, List.sum_nil, add_zero, ← add_assoc,
    tripleNorm s ht] using h

private theorem gap_ne_zero {r : ℕ} (hr : 6 ≤ r) (s : Fin r → Fin r → K) (ht : IsTable r s)
    (hg : Regular r s) (a b c d : Fin r) (ha : a.val = 0) (hb : b.val = 1) (hc : c.val = 2)
    (hd : d.val = r - 1) (hcharge : charge r s b = 0)
    (hcross : ∀ i : Fin r, 3 ≤ i.val → i.val ≤ r-2 → s b i = 0) :
    s a c - s b d ≠ 0 := by
  classical
  have hac : a ≠ c := fun he => by have := congrArg Fin.val he; omega
  have had : a ≠ d := fun he => by have := congrArg Fin.val he; omega
  have hcd : c ≠ d := fun he => by have := congrArg Fin.val he; omega
  let S : Finset (Fin r) := {a,c,d}
  have hsupp (i : Fin r) (h : i ∉ S) : s b i = 0 := by
    by_cases hbi : i = b
    · simpa [hbi] using ht.2 b
    · have h0 : i.val ≠ a.val := fun he => h (by simp [S, Fin.ext he])
      have h1 : i.val ≠ b.val := fun he => hbi (Fin.ext he)
      have h2 : i.val ≠ c.val := fun he => h (by simp [S, Fin.ext he])
      have h3 : i.val ≠ d.val := fun he => h (by simp [S, Fin.ext he])
      have hi := i.isLt
      exact hcross i (by omega) (by omega)
  have hsum : (∑ i, s b i) = s b a + s b c + s b d := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hsupp i hi)]
    simp [S, Finset.sum_insert, hac, had, hcd]
    ring
  unfold charge at hcharge
  rw [hsum, ht.1 b a] at hcharge
  have hmain := regular_first_triple hr s ht hg a b c ha hb hc
  have heq : s a c - s b d = s a b + s a c + s b c := by linear_combination hcharge
  rwa [heq]

theorem twoPionArc_over_im (hroot : TwoRootContract.{u}) (hsupport : TwoRootSupportContract.{u}) :
    ∀ (K : Type u) [Field K] [CharZero K] (im : K), im^2 = -1 →
    ∀ (r : ℕ), 6 ≤ r → r % 2 = 0 → ∀ (s : Fin r → Fin r → K) (c : ℕ),
      IsTable r s → Regular r s → Rectangle r s c 2 → F r s = 0 := by
  intro K _ _ im him r hr he s c htable hregular hrect
  let _ : NeZero r := ⟨by omega⟩
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  let first : Fin r := ⟨2, by omega⟩
  let last : Fin r := ⟨r-1, by omega⟩
  let pivot : Fin r := ⟨c % r, Nat.mod_lt _ (by omega)⟩
  let s' := rotated s pivot
  obtain ⟨heq, ht, hg⟩ := rotate_data s pivot htable hregular
  have hza : charge r s' a = 0 := charge_after_rotation hr s hrect a (by change 0 < 2; decide)
  have hzb : charge r s' b = 0 := charge_after_rotation hr s hrect b (by change 1 < 2; decide)
  have hsa (y : Fin r) (hlo : 3 ≤ y.val) (hhi : y.val ≤ r-2) : s' a y = 0 :=
    cross_after_rotation hr s hrect a y (by change 0 < 2; decide) hlo hhi
  have hsb (y : Fin r) (hlo : 3 ≤ y.val) (hhi : y.val ≤ r-2) : s' b y = 0 :=
    cross_after_rotation hr s hrect b y (by change 1 < 2; decide) hlo hhi
  have hgap := gap_ne_zero hr s' ht hg a b first last rfl rfl rfl rfl hzb hsb
  rw [heq]
  exact twoPionArc_from_coefficients hroot hsupport K im him r hr he s' a b first last
    rfl rfl rfl rfl ht hg hza hzb hsa hsb hgap

end
end PionProjection.HiddenZeros

