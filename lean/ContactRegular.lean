import ContactCharge
import FiniteEdges

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM FiniteEdges
open scoped BigOperators

private abbrev Table (r : ℕ) := Fin r → Fin r → ℚ

def channel {r : ℕ} (I : Finset (Fin r)) : Table r →ₗ[ℚ] ℚ where
  toFun s := (∑ a ∈ I, ∑ b ∈ I, s a b) / 2
  map_add' s t := by simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' c s := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc,
    RingHom.id_apply]

theorem charge_add (r : ℕ) (s t : Table r) (i : Fin r) :
    charge r (s + t) i = charge r s i + charge r t i := by
  simp [charge, Finset.sum_add_distrib, add_comm]

theorem charge_smul (r : ℕ) (c : ℚ) (s : Table r) (i : Fin r) :
    charge r (c • s) i = c * charge r s i := by
  simp [charge, Finset.mul_sum, smul_eq_mul]

private def neutralTables (r : ℕ) (Z : Finset (Fin r)) : Submodule ℚ (Table r) where
  carrier := {s | IsTable r s ∧ (∀ i, charge r s i = 0) ∧ (∀ i ∈ Z, ∀ j, s i j = 0)}
  zero_mem' := ⟨⟨by simp, by simp⟩, by simp [charge], by simp⟩
  add_mem' := by
    rintro s t ⟨⟨hs, hsd⟩, hsc, hsz⟩ ⟨⟨ht, htd⟩, htc, htz⟩
    exact ⟨⟨by simp [hs, ht], by simp [hsd, htd]⟩,
      by simp [charge_add, hsc, htc], fun i hi j => by simp [hsz i hi j, htz i hi j]⟩
  smul_mem' := by
    rintro c s ⟨⟨hs, hsd⟩, hsc, hsz⟩
    exact ⟨⟨by simp [hs], by simp [hsd]⟩,
      by simp [charge_smul, hsc], fun i hi j => by simp [hsz i hi j]⟩

abbrev ChannelIndex (r : ℕ) := {I : Finset (Fin r) // 3 ≤ I.card ∧ I.card + 3 ≤ r}

private theorem channel_edge {r : ℕ} (I : Finset (Fin r)) (a b : Fin r) :
    channel I (edge a b) = if a ∈ I ∧ b ∈ I then 1 else 0 := by
  change (∑ x ∈ I, ∑ y ∈ I, (edge a b x y : ℚ)) / 2 = _
  simp only [edge, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, indicator, Finset.sum_ite_eq', ← Finset.sum_mul]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> norm_num [ha, hb]

/-- There are two usable pions on each side of every channel, even with one forbidden row. -/
private theorem choose_pair {r : ℕ} {I Z : Finset (Fin r)} (hI : 3 ≤ I.card) (hZ : Z.card ≤ 1) :
    ∃ a ∈ I, ∃ b ∈ I, a ∉ Z ∧ b ∉ Z ∧ a ≠ b := by
  have hInter : (I ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
  have hCount := Finset.card_sdiff_add_card_inter I Z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (I \ Z).card by omega)
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1,
    (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2, hab⟩

private theorem neutral_channel_ne_zero {r : ℕ} (Z : Finset (Fin r)) (hZ : Z.card ≤ 1)
    (I : ChannelIndex r) : ∃ s : neutralTables r Z, channel I.val s.val ≠ 0 := by
  obtain ⟨a, ha, b, hb, hza, hzb, hab⟩ := choose_pair I.property.1 hZ
  have hIc : 3 ≤ I.valᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := I.property.2
    omega
  obtain ⟨c, hc, d, hd, hzc, hzd, hcd⟩ := choose_pair hIc hZ
  have hnc := Finset.mem_compl.mp hc
  have hnd := Finset.mem_compl.mp hd
  have hac : a ≠ c := fun h => hnc (h ▸ ha)
  have hbd : b ≠ d := fun h => hnd (h ▸ hb)
  let s : Table r := edge a b + edge c d - edge a c - edge b d
  have hneutral : s ∈ neutralTables r Z := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      simp only [s, Pi.add_apply, Pi.sub_apply, edge_symm a b x y, edge_symm c d x y,
        edge_symm a c x y, edge_symm b d x y]
    · intro x
      simp [s, edge_diag hab, edge_diag hcd, edge_diag hac, edge_diag hbd]
    · intro x
      simp only [charge, s, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, edge_sum]
      ring
    · intro x hx y
      have hxa : x ≠ a := fun h => hza (h ▸ hx)
      have hxb : x ≠ b := fun h => hzb (h ▸ hx)
      have hxc : x ≠ c := fun h => hzc (h ▸ hx)
      have hxd : x ≠ d := fun h => hzd (h ▸ hx)
      simp [s, edge, indicator, hxa, hxb, hxc, hxd]
  refine ⟨⟨s, hneutral⟩, ?_⟩
  norm_num [s, channel_edge, ha, hb, hnc, hnd]

private theorem avoid_finite_affine_zeros {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    (f : ι → M →ₗ[ℚ] ℚ) (q : ι → ℚ) (hdir : ∀ i, ∃ y, f i y ≠ 0) :
    ∃ x, ∀ i, f i x + q i ≠ 0 := by
  classical
  have h (S : Finset ι) : ∃ x, ∀ i ∈ S, f i x + q i ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S hi hS =>
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy⟩ := hdir i
      let bad := (insert i S).image fun j => -(f j x + q j) / (f j y)
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad
      refine ⟨x + a • y, fun j hj hz => ?_⟩
      simp only [map_add, map_smul, smul_eq_mul] at hz
      by_cases hb : f j y = 0
      · have hjS : j ∈ S := by
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact (hy hb).elim
          · exact hmem
        exact hx j hjS (by simpa [hb] using hz)
      · have heq : a = -(f j x + q j) / (f j y) := (eq_div_iff hb).mpr (by linarith)
        rw [heq] at ha
        exact ha (Finset.mem_image_of_mem _ hj)
  obtain ⟨x, hx⟩ := h Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

private theorem form_block {r : ℕ} (s : Table r) (b : List (Fin r)) (hn : b.Nodup) :
    form r s (CayleyTrees.total (vec ℚ r b)) (CayleyTrees.total (vec ℚ r b)) =
      channel b.toFinset s := by
  have hvec : CayleyTrees.total (vec ℚ r b) = fun i => if i ∈ b.toFinset then 1 else 0 := by
    funext i
    simp only [CayleyTrees.total, vec, ← List.sum_toFinset (leg ℚ r) hn, Finset.sum_apply]
    simp [leg, Pi.single_apply]
  rw [hvec, form, Matrix.toBilin'_apply]
  change (∑ a, ∑ b', (ite (a ∈ b.toFinset) 1 0 : ℚ) * (s a b' / 2) *
    (ite (b' ∈ b.toFinset) 1 0 : ℚ)) = (∑ a ∈ b.toFinset, ∑ b' ∈ b.toFinset, s a b') / 2
  simp only [ite_mul, mul_ite, zero_mul, one_mul, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]

theorem regular_of_channels {r : ℕ} (s : Table r) (he : r % 2 = 0)
    (h : ∀ I : ChannelIndex r, channel I.val s ≠ 0) : Regular r s := by
  intro j _ start len h3 h2 hodd hb
  have hwl : (vec ℚ r (cyc r j)).length = r := by simp [vec, cyc]
  rw [hwl] at h2 hb
  let b := ((cyc r j).drop start).take len
  have hbl : b.length = len := by
    have hcyc : (cyc r j).length = r := by simp [cyc]
    simp only [b, List.length_take, List.length_drop, hcyc]
    omega
  have hbn : b.Nodup := ((List.nodup_rotate.mpr (List.nodup_finRange r)).drop).take
  have hcard : b.toFinset.card = len := by rw [List.toFinset_card_of_nodup hbn, hbl]
  let I : ChannelIndex r := ⟨b.toFinset, by rw [hcard]; omega⟩
  have hword : DiskSource.subBlock (vec ℚ r (cyc r j)) start len = vec ℚ r b := by
    simp [DiskSource.subBlock, vec, b]
  rw [hword, form_block s b hbn]
  exact h I

/-- Perturb a table in its full charge fiber, fixing the indicated row if present. -/
theorem exists_regular_all_channels {r : ℕ} (s : Table r) (Z : Finset (Fin r))
    (he : r % 2 = 0) (hZ : Z.card ≤ 1) (hT : IsTable r s) (hV : virtuality r s = 0) :
    ∃ t : Table r, OnShell r t ∧ (∀ i, charge r t i = charge r s i) ∧
      (∀ i ∈ Z, ∀ j, t i j = s i j) ∧ (∀ I : ChannelIndex r, channel I.val t ≠ 0) := by
  classical
  let f (I : ChannelIndex r) := (channel I.val).comp (neutralTables r Z).subtype
  let q (I : ChannelIndex r) := channel I.val s
  obtain ⟨x, hx⟩ := avoid_finite_affine_zeros f q (neutral_channel_ne_zero Z hZ)
  have hmem : IsTable r x.val ∧ (∀ i, charge r x.val i = 0) ∧ (∀ i ∈ Z, ∀ j, x.val i j = 0) :=
    x.property
  have hcharge (i : Fin r) : charge r (s + x.val) i = charge r s i := by
    simp [charge_add, hmem.2.1]
  have hvirt : virtuality r (s + x.val) = 0 := by
    have h₀ := charge_sum_eq_virtuality r s
    have h₁ := charge_sum_eq_virtuality r (s + x.val)
    rw [hV] at h₀
    simp only [hcharge] at h₁
    linarith
  have hchannels (I : ChannelIndex r) : channel I.val (s + x.val) ≠ 0 := by
    rw [map_add, add_comm]
    exact hx I
  exact ⟨s + x.val, ⟨⟨by simp [hT.1, hmem.1.1], by simp [hT.2, hmem.1.2]⟩, hvirt,
    regular_of_channels _ he hchannels⟩, hcharge, fun i hi j => by simp [hmem.2.2 i hi j], hchannels⟩

theorem exists_regular_same_charge {r : ℕ} (s : Table r) (Z : Finset (Fin r))
    (he : r % 2 = 0) (hZ : Z.card ≤ 1) (hT : IsTable r s) (hV : virtuality r s = 0) :
    ∃ t : Table r, OnShell r t ∧ (∀ i, charge r t i = charge r s i) ∧
      ∀ i ∈ Z, ∀ j, t i j = s i j := by
  obtain ⟨t, ht, hcharge, hfix, _⟩ := exists_regular_all_channels s Z he hZ hT hV
  exact ⟨t, ht, hcharge, hfix⟩

private theorem charges_nonzero_on {r : ℕ} (S : Finset (Fin r)) (hS : 2 ≤ S.card) :
    ∃ t : Fin r → ℚ, (∑ i, t i) = 0 ∧ (∀ i ∉ S, t i = 0) ∧ ∀ i ∈ S, t i ≠ 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let t (i : Fin r) : ℚ := (if i ∈ S then 1 else 0) - (S.card : ℚ) * indicator a i
  refine ⟨t, ?_, ?_, ?_⟩
  · simp [t, Finset.sum_sub_distrib, indicator_sum]
  · intro i hi
    have hia : i ≠ a := fun h => hi (h ▸ ha)
    simp [t, indicator, hi, hia]
  · intro i hi
    have hcast : (2 : ℚ) ≤ S.card := by exact_mod_cast hS
    by_cases hia : i = a
    · simp only [t, ite_eq_left hi, indicator, ite_eq_left hia, mul_one]
      linarith
    · simp [t, indicator, hi, hia]

theorem regular_point : RegularPointContract := by
  intro r hr he
  constructor
  · intro S hS
    obtain ⟨t, ht, hzero, hnz⟩ := charges_nonzero_on S (by omega)
    obtain ⟨s, htab, hshell, hrows⟩ := charge_map.{0}.2.2.1 r t (by omega) ht
    obtain ⟨u, hu, hnew, _⟩ := exists_regular_same_charge s ∅ he (by simp) htab hshell
    have ht' (i : Fin r) : charge r u i = t i := (hnew i).trans (hrows i)
    exact ⟨u, hu, by simpa only [ht'] using hzero, by simpa only [ht'] using hnz⟩
  · intro i
    let S := (Finset.univ : Finset (Fin r)).erase i
    have hS : 2 ≤ S.card := by simp [S]; omega
    obtain ⟨t, ht, hzero, hnz⟩ := charges_nonzero_on S hS
    have hi : t i = 0 := hzero i (by simp [S])
    obtain ⟨s, htab, hshell, hrow, hrows⟩ := exists_zero_row_of_charge i t hr hi ht
    obtain ⟨u, hu, hnew, hfix⟩ := exists_regular_same_charge s {i} he (by simp) htab hshell
    have ht' (j : Fin r) : charge r u j = t j := (hnew j).trans (hrows j)
    exact ⟨u, hu, ⟨(ht' i).trans hi, fun j _ _ => (hfix i (by simp) j).trans (hrow j)⟩,
      fun j hj => (ht' j).symm ▸ hnz j (by simp [S, hj])⟩

end PionProjection.HiddenZeros
