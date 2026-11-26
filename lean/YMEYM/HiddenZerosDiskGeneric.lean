import YMEYM.HiddenZerosDiskChart
import YMEYM.CayleyGramWords
import YMEYM.V118TrustedContracts

/-! The generic chart meets all channels of Theorem 1, including those with one half-parent. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

universe u v

noncomputable section

private def sampleLabel {α : Type*} : Option α → CayleyGramWords.Label α
  | none => .half
  | some i => .hard i

private theorem sampleLabel_injective {α : Type*} : Function.Injective (@sampleLabel α) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem sampleNorm_nonzero {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (hα : 3 ≤ Fintype.card α) (w : List (Option α))
    (hn : w.Nodup) (h2 : 3 ≤ w.length) (hL : w.length < Fintype.card α) :
    CayleyTrees.prop (CayleyGramFamily.metric i j) (w.map (CayleyGramWords.leaf ∘ sampleLabel)) ≠ 0 := by
  let L := w.map sampleLabel
  have hLnd : L.Nodup := hn.map sampleLabel_injective
  have hsoft : CayleyGramWords.Label.soft ∉ L := by
    intro h
    obtain ⟨a, _, h⟩ := List.mem_map.mp h
    cases a <;> cases h
  have hcount := CayleyGramWords.length_eq L hLnd
  simp only [hsoft, ite_false, add_zero, L, List.length_map] at hcount
  rw [← List.map_map]
  change CayleyTrees.prop (CayleyGramFamily.metric i j) (L.map CayleyGramWords.leaf) ≠ 0
  rw [CayleyTrees.prop, CayleyTrees.total, CayleyGramWords.sum_leaf L hLnd]
  by_cases hh : CayleyGramWords.Label.half ∈ L
  · rw [ite_eq_left hh]
    change CayleyGramWords.Label.half ∈ w.map sampleLabel at hh
    apply CayleyGramFamily.half_norm_nonzero i j _ hα
    · dsimp only [L]
      simp only [hh, ite_true] at hcount
      omega
    · dsimp only [L]
      simp only [hh, ite_true] at hcount
      omega
  · rw [ite_eq_right hh, add_zero]
    change CayleyGramWords.Label.half ∉ w.map sampleLabel at hh
    apply CayleyGramFamily.hard_norm_nonzero
    · dsimp only [L]
      simp only [hh, ite_false, add_zero] at hcount
      omega
    · dsimp only [L]
      simp only [hh, ite_false, add_zero] at hcount
      omega

private theorem basis_single {α : Type*} [DecidableEq α] (i : α) :
    CayleyGramFamily.basis i = Pi.single i (1 : ℚ) := by
  ext j
  simp [CayleyGramFamily.basis, CayleyGramFamily.mask, Pi.single_apply]

private theorem weighted_pairs {n : ℕ} (hn : 6 ≤ n) (i j : Axis (n-1)) (hij : i ≠ j) :
    let B := CayleyGramFamily.metric i j
    let ev := hardEval n B (chartLeg ℚ (n-1))
    let G := Matrix.toBilin' (gram (n-1))
    let y : Option (Axis (n-1)) → Axis (n-1) → Func (n-1) :=
      fun a => if a.isNone then (1 / 2 : Func (n-1)) • chartMomentum (n-1) a else chartMomentum (n-1) a
    ∀ a b : Option (Axis (n-1)), RegularAt ev (G (y a) (y b))
      (B ((CayleyGramWords.leaf ∘ sampleLabel) a) ((CayleyGramWords.leaf ∘ sampleLabel) b)) := by
  dsimp only
  let m := n-1
  let B := CayleyGramFamily.metric i j
  let P : Axis m → ℚ := (2 : ℚ) • (CayleyGramFamily.half : Axis m → ℚ)
  have hk (a : ℕ) (hal : 1 ≤ a) (hau : a ≤ n-2) : B (chartLeg ℚ m a) (chartLeg ℚ m a) = 0 := by
    let d : Axis m := ⟨a-1, by omega⟩
    have hd : d.val + 1 = a := by dsimp [d]; omega
    rw [← hd, chartLeg_axis, ← basis_single]
    exact CayleyGramFamily.basis_null i j d hij
  have hp : B P P = 0 := by
    simp only [P, map_smul, LinearMap.smul_apply, B, CayleyGramFamily.half_null, smul_zero]
  have hc : (∑ a ∈ Finset.Icc 1 (n-2), chartLeg ℚ m a) + P = 0 := by
    rw [show n-2 = m-1 by omega, ← sum_axis_labels]
    simp_rw [chartLeg_axis, ← basis_single]
    simpa only [P, two_smul, two_nsmul] using (CayleyGramFamily.conserving (ι := Axis m))
  have hh := chart_pairs_regular hn B (chartLeg ℚ m) P (CayleyGramFamily.metric_symmetric i j) hk hp hc
  have halfR : RegularAt (hardEval n B (chartLeg ℚ m)) (1 / 2 : Func m) (1 / 2 : ℚ) := by
    have h2 : RegularAt (hardEval n B (chartLeg ℚ m)) (2 : Func m) (2 : ℚ) := by
      simpa only [map_ofNat] using regularAt_of_base (ev := hardEval n B (chartLeg ℚ m)) (2 : Base m)
    exact (regularAt_one (ev := hardEval n B (chartLeg ℚ m))).div h2 (by norm_num)
  intro a b
  have h := hh a b
  have hhalf : (1 / 2 : ℚ) • P = CayleyGramFamily.half := by
    change (1 / 2 : ℚ) • ((2 : ℚ) • CayleyGramFamily.half) = _
    rw [smul_smul]
    norm_num
  cases a with
  | none =>
    cases b with
    | none =>
      simpa only [Option.isNone_none, ite_true, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Function.comp_apply, sampleLabel, CayleyGramWords.leaf, physicalMomentum, ← hhalf] using
          halfR.mul (halfR.mul h)
    | some b =>
      simpa only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Function.comp_apply, sampleLabel,
        CayleyGramWords.leaf, physicalMomentum, chartLeg_axis, basis_single, ← hhalf] using halfR.mul h
  | some a =>
    cases b with
    | none =>
      simpa only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Function.comp_apply, sampleLabel,
        CayleyGramWords.leaf, physicalMomentum, chartLeg_axis, basis_single, ← hhalf] using halfR.mul h
    | some b =>
      simpa only [Option.isNone_some, Bool.false_eq_true, ite_false, Function.comp_apply, sampleLabel,
        CayleyGramWords.leaf, physicalMomentum, chartLeg_axis, basis_single] using h

private def halfChartMomentum (m : ℕ) (a : Option (Axis m)) : Axis m → Func m :=
  if a.isNone then (1 / 2 : Func m) • chartMomentum m a else chartMomentum m a

private theorem chart_word_regular {n : ℕ} (hn : 6 ≤ n) (w : List (Option (Axis (n-1))))
    (hnd : w.Nodup) (hlen : w.length ≤ n - 1) :
    DiskSource.RegularWord (Matrix.toBilin' (gram (n-1))) (w.map (halfChartMomentum (n-1))) := by
  let m := n-1
  let i : Axis m := ⟨0, by omega⟩
  let j : Axis m := ⟨1, by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; contradiction
  let B := CayleyGramFamily.metric i j
  let ev := hardEval n B (chartLeg ℚ m)
  let G := Matrix.toBilin' (gram m)
  let y := halfChartMomentum m
  let x := CayleyGramWords.leaf ∘ @sampleLabel (Axis m)
  intro a l h3 hl _ ha
  let c := (w.drop a).take l
  have hcl : c.length = l := by
    simp only [c, List.length_take, List.length_drop, List.length_map] at ha ⊢
    omega
  have hcsub : c.Sublist w := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hsample := sampleNorm_nonzero i j (by simp [m, Axis]; omega) c (hnd.sublist hcsub)
    (by omega) (by simp only [Fintype.card_fin, List.length_map] at hl ⊢; omega)
  have hpair : ∀ a b, RegularAt ev (G (y a) (y b)) (B (x a) (x b)) := weighted_pairs hn i j hij
  change G (CayleyTrees.total (DiskSource.subBlock (w.map y) a l))
    (CayleyTrees.total (DiskSource.subBlock (w.map y) a l)) ≠ 0
  simp only [DiskSource.subBlock, ← List.map_drop, ← List.map_take, CayleyTrees.total]
  intro hzero
  have h := regularPairSum ev G B y x hpair c c
  rw [hzero] at h
  exact hsample (regularValueUnique _ _ ev _ _ _ h (regularAt_zero (ev := ev)))

private def indexOfNat (m a : ℕ) : Option (Axis m) :=
  if h : 1 ≤ a ∧ a < m then some ⟨a-1, by omega⟩ else none

private theorem indexOfNat_injOn (m : ℕ) :
    Set.InjOn (indexOfNat m) {a | 1 ≤ a ∧ a ≤ m} := by
  intro a ha b hb he
  have ha' : 1 ≤ a ∧ a ≤ m := ha
  have hb' : 1 ≤ b ∧ b ≤ m := hb
  by_cases haa : a < m <;> by_cases hbb : b < m
  · simp only [indexOfNat, ha'.1, hb'.1, true_and, haa, hbb, dite_true, Option.some.injEq] at he
    have heqn : a - 1 = b - 1 := congrArg Fin.val he
    omega
  · simp [indexOfNat, ha'.1, haa, hbb] at he
  · simp [indexOfNat, hb'.1, haa, hbb] at he
  · omega

private def halfQ (m a : ℕ) : Axis m → Func m :=
  if a = m then (1 / 2 : Func m) • q m m else q m a

private theorem halfChart_eq_halfQ {m a : ℕ} (ha : 1 ≤ a ∧ a ≤ m) :
    halfChartMomentum m (indexOfNat m a) = halfQ m a := by
  by_cases h : a < m
  · have hval : a-1+1 = a := by omega
    simp [indexOfNat, ha.1, h, halfChartMomentum, halfQ, ne_of_lt h, chartMomentum_some, hval]
  · have he : a = m := by omega
    subst a
    simp [indexOfNat, halfChartMomentum, halfQ, chartMomentum_none]

private theorem genericRegularWord {n : ℕ} (hn : 6 ≤ n) (w : List ℕ) (hnd : w.Nodup)
    (hlen : w.length ≤ n-1) (hall : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n-1) :
    DiskSource.RegularWord (Matrix.toBilin' (gram (n-1))) (w.map (halfQ (n-1))) := by
  let m := n-1
  have hn' : (w.map (indexOfNat m)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro a ha b hb
    exact indexOfNat_injOn m (hall a ha) (hall b hb)
  have h := chart_word_regular hn (w.map (indexOfNat m)) hn' (by simpa using hlen)
  rw [List.map_map] at h
  have hm : w.map (halfChartMomentum m ∘ indexOfNat m) = w.map (halfQ m) := by
    apply List.map_congr_left
    intro a ha
    exact halfChart_eq_halfQ (hall a ha)
  exact hm ▸ h

private theorem genericConfiguration_regular {n : ℕ} (hn : 6 ≤ n) :
    DiskSource.RegularChannels (Matrix.toBilin' (gram (n-1))) (q (n-1)) (q (n-1) (n-1)) n := by
  let m := n-1
  let G := Matrix.toBilin' (gram m)
  constructor
  · intro ρ hρ
    let w := 1 :: ρ ++ [m]
    obtain ⟨hnd, hlen, _⟩ := endpointWord_data (show 4 ≤ n by omega) hρ
    have e : ([1] ++ ρ ++ [n-1, n]).dropLast = w := by
      rw [List.dropLast_append_cons]
      rfl
    have hwnd : w.Nodup := by rw [← e]; exact hnd.sublist (List.dropLast_sublist _)
    have hwlen : w.length ≤ n-1 := by rw [← e, List.length_dropLast, hlen]
    have hb (a : ℕ) (ha : a ∈ ρ) : 2 ≤ a ∧ a ≤ n - 2 := by
      have hp := List.mem_permutations'.mp hρ
      rw [hp.mem_iff, DiskKernelRows.hardLabels, List.mem_range'_1] at ha
      omega
    have hwall (a : ℕ) (ha : a ∈ w) : 1 ≤ a ∧ a ≤ n-1 := by
      rcases List.mem_cons.mp ha with rfl | ht
      · omega
      · rcases List.mem_append.mp ht with hρ' | ht
        · have := hb a hρ'
          omega
        · have he := List.mem_singleton.mp ht
          omega
    have he' : (DiskSource.diskWord (Func m) (q m) (q m m) ρ).dropLast = w.map (halfQ m) := by
      have hmap : ρ.map (halfQ m) = ρ.map (q m) := by
        apply List.map_congr_left
        intro a ha
        have := (hb a ha).2
        simp [halfQ, show a ≠ m by omega]
      unfold DiskSource.diskWord
      rw [List.dropLast_append_cons]
      simp [w, hmap, halfQ, show (1:ℕ) ≠ m by omega]
    rw [he']
    exact genericRegularWord hn w hwnd hwlen hwall
  · intro j _
    let labels := (List.range (n-2)).map (·+1)
    have hbound a (ha : a ∈ labels.rotate j) : 1 ≤ a ∧ a ≤ n-2 := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_rotate.mp ha)
      have := List.mem_range.mp hb
      omega
    have hnd : (labels.rotate j).Nodup :=
      List.nodup_rotate.mpr (List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h))
    have hL : (labels.rotate j).length ≤ n-1 := by simp [labels]; omega
    have hw := genericRegularWord hn (labels.rotate j) hnd hL
      (fun a ha => let h := hbound a ha; ⟨h.1, by omega⟩)
    have he : (labels.rotate j).map (halfQ m) = (labels.rotate j).map (q m) := by
      apply List.map_congr_left
      intro a ha
      have := (hbound a ha).2
      simp [halfQ, show a ≠ m by omega]
    rw [he, List.map_rotate] at hw
    simpa only [DiskSource.hardWord, labels, List.map_map, Function.comp_def, m] using hw

theorem genericDisk_identity : GenericDiskContract := by
  intro n hn hpar
  let m := n - 1
  let G := Matrix.toBilin' (gram m)
  have hm : 4 ≤ m := by omega
  have hg : (gram m).IsSymm := mappedGram_symm (algebraMap (Base m) (Func m))
  have hsym := QTDSQuarticAction238.metric_bilin_symm hg
  have hnull a (ha : 1 ≤ a) (hb : a ≤ n-2) : G (q m a) (q m a) = 0 :=
    chartLeg_null (algebraMap (Base m) (Func m)) hm a ha (by omega)
  have hP : G (q m m) (q m m) = 0 :=
    chartLeg_null (algebraMap (Base m) (Func m)) hm m (by omega) le_rfl
  have hcons : (∑ a ∈ Finset.Icc 1 (n-2), q m a) + q m m = 0 := by
    rw [show n-2 = m-1 by omega, ← sum_axis_labels, ← chartMomentum_none]
    rw [chartMomentum_parent_sum, sum_finRange_map]
    simp only [chartMomentum_some, add_neg_cancel]
  exact V118TrustedContracts.t1_disk_source G n hn hpar (q m) (q m m) hsym hnull hP hcons
    (genericConfiguration_regular hn)

theorem diskValue : DiskValueContract.{u, v} := by
  intro K _ _ V _ _ B n k P hn hpar hB hk hp hcons hr
  rw [genericDisk_identity n hn hpar]
  exact genericSource_regular hn B k P hB hk hp hcons hr

end
end PionProjection.HiddenZeros

