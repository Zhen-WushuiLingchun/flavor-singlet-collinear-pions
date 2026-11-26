import YMEYM.HiddenZerosBase
import YMEYM.ChiralDegree
import YMEYM.HiddenZerosFixtureVertices

/-! Cache exact rational currents by cyclic subword before evaluating the source sum. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM CayleyTrees ChiralAction
open scoped BigOperators

noncomputable section

variable {r : ℕ}

private def pairValue (s : Fin r → Fin r → ℚ) (a b : List (Fin r)) : ℚ :=
  (a.map fun i => (b.map fun j => s i j / 2).sum).sum

private theorem pairValue_eq (s : Fin r → Fin r → ℚ) (a b : List (Fin r)) :
    pairValue s a b = form r s (total (vec ℚ r a)) (total (vec ℚ r b)) := by
  rw [total, total, GramTableDeterminacy256.bilin_list_sum_left]
  simp only [vec, List.map_map]
  unfold pairValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  rw [map_list_sum]
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact (form_leg s x j).symm

theorem fixtureBlockCharge_eq (s : Fin r → Fin r → ℚ) (a : List (Fin r)) :
    (a.map (charge r s)).sum = tBlock (form r s) (src ℚ r) (vec ℚ r a) := by
  induction a with
  | nil => simp [vec, tBlock, total]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, ← tBlock_leg_eq_charge]
    simp only [vec, tBlock, total, List.map_cons, List.sum_cons, List.sum_nil, add_zero]
    simp only [map_add, LinearMap.add_apply]
    ring

private def segments {α : Type*} (w : List α) : List (List α) :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length-i+1)).map fun l => (w.drop i).take l

private theorem segments_spec {α : Type*} {a w : List α} : a ∈ segments w ↔ a <:+: w := by
  constructor
  · intro h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · rintro ⟨left, right, h⟩
    have hh : w = left ++ (a ++ right) := by rw [← h, List.append_assoc]
    refine List.mem_flatMap.mpr ⟨left.length, ?_, List.mem_map.mpr ⟨a.length, ?_, ?_⟩⟩
    · rw [List.mem_range, hh]
      simp only [List.length_append]
      omega
    · rw [List.mem_range, hh]
      simp only [List.length_append]
      omega
    · rw [hh, List.drop_left' (by simp), List.take_left' (by simp)]

private def cyclicSegments (r : ℕ) : List (List (Fin r)) :=
  ((List.range r).flatMap fun j => segments (cyc r j)).eraseDups

private theorem cyclicSegments_spec {w : List (Fin r)} :
    w ∈ cyclicSegments r ↔ ∃ j < r, w <:+: cyc r j := by
  simp only [cyclicSegments, List.mem_eraseDups, List.mem_flatMap, List.mem_range,
    segments_spec]

private def currStep (s : Fin r → Fin r → ℚ) (fetch : List (Fin r) → ℚ) (w : List (Fin r)) : ℚ :=
  if w.length = 1 then 1 else
    -((oddSplits w).map fun p =>
      (-1 : ℚ) ^ ((p.length - 1) / 2) * pairValue s (alt p).flatten (alt p).flatten *
        (p.map fetch).prod).sum / pairValue s w w

def fixtureCurrStep (s : Fin r → Fin r → ℚ) (fetch : List (Fin r) → ℚ)
    (w : List (Fin r)) : ℚ := currStep s fetch w

theorem fixtureCurrStep_eq (s : Fin r → Fin r → ℚ) (fetch : List (Fin r) → ℚ)
    (w : List (Fin r))
    (hf : ∀ c : List (Fin r), c <:+: w → 1 ≤ c.length → c.length < w.length →
      c.length % 2 = 1 → fetch c = curr (form r s) (vec ℚ r c)) :
    fixtureCurrStep s fetch w = curr (form r s) (vec ℚ r w) := by
  unfold fixtureCurrStep
  by_cases h1 : w.length = 1
  · rw [currStep, ite_eq_left h1, curr_eq, ite_eq_left (by simpa [vec] using h1)]
  · rw [currStep, ite_eq_right h1, curr_of_length_ne_one _ (by simpa [vec] using h1),
      prop, pairValue_eq]
    let f := leg ℚ r
    change -_ / _ = -(numer (form r s) (w.map f)) / _
    rw [numer_eq, oddSplits_map, List.map_map]
    congr 2
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hcurr : (p.map fetch).prod = ((p.map (List.map f)).map (curr (form r s))).prod := by
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro b hb
      apply hf
      · rw [← flatten_of_mem_oddSplits hp]
        exact List.infix_of_mem_flatten hb
      · exact List.length_pos_of_ne_nil ((CayleyTrees.mem_oddSplits_iff.mp hp).2.1 b hb)
      · exact length_lt_of_mem_oddSplits hp hb
      · exact (CayleyTrees.mem_oddSplits_iff.mp hp).2.2.2.2 b hb
    rw [hcurr]
    simp only [Function.comp_apply, vertex, List.length_map, oddSum, alt_map, ← List.map_flatten,
      pairValue_eq, vec, f, total]

private abbrev Cache (r : ℕ) := List (List (Fin r) × ℚ)

private def cached (memo : Cache r) (w : List (Fin r)) : ℚ :=
  (memo.lookup w).getD 0

private def layer (s : Fin r → Fin r → ℚ) (words : List (List (Fin r)))
    (n : ℕ) (memo : Cache r) : Cache r :=
  (words.filter fun w => w.length = n).map (fun w => (w, currStep s (cached memo) w))

private def currentCache (s : Fin r → Fin r → ℚ) (words : List (List (Fin r))) : ℕ → Cache r
  | 0 => []
  | n+1 =>
    let prev := currentCache s words n
    layer s words (n+1) prev ++ prev

private theorem currentCache_sound (s : Fin r → Fin r → ℚ) :
    ∀ n : ℕ,
      (∀ v ∈ currentCache s (cyclicSegments r) n, v.2 = curr (form r s) (vec ℚ r v.1)) ∧
      ∀ w ∈ cyclicSegments r, 1 ≤ w.length → w.length ≤ n →
        (currentCache s (cyclicSegments r) n).lookup w = some (curr (form r s) (vec ℚ r w)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [currentCache]
    · intro w h hw hn
      omega
  | succ n ih =>
    let prev := currentCache s (cyclicSegments r) n
    let fresh := layer s (cyclicSegments r) (n+1) prev
    have hnew : ∀ v ∈ fresh, v.2 = curr (form r s) (vec ℚ r v.1) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hoc, hn⟩ := List.mem_filter.mp hw
      have hlen : w.length = n+1 := of_decide_eq_true hn
      apply fixtureCurrStep_eq
      intro c hc hcp hcl _
      obtain ⟨j, hj, hwJ⟩ := cyclicSegments_spec.mp hoc
      have hcMem : c ∈ cyclicSegments r := cyclicSegments_spec.mpr ⟨j, hj, hc.trans hwJ⟩
      simp only [cached, prev, ih.2 c hcMem hcp (by omega), Option.getD_some]
    have hboth : ∀ v ∈ fresh ++ prev, v.2 = curr (form r s) (vec ℚ r v.1) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hnew v hv
      · exact ih.1 v hv
    refine ⟨hboth, ?_⟩
    intro w hw hw1 hlen
    have hex : ∃ v, (w, v) ∈ fresh ++ prev := by
      by_cases hnew : w.length = n+1
      · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨w, ?_, rfl⟩)⟩
        exact List.mem_filter.mpr ⟨hw, decide_eq_true hnew⟩
      · have hp := ih.2 w hw hw1 (by omega)
        obtain ⟨l₁, l₂, he, _⟩ := List.lookup_eq_some_iff.mp hp
        refine ⟨curr (form r s) (vec ℚ r w), List.mem_append_right _ ?_⟩
        change (w, curr (form r s) (vec ℚ r w)) ∈ currentCache s (cyclicSegments r) n
        rw [he]
        simp
    obtain ⟨v, hv⟩ := hex
    cases he : (fresh ++ prev).lookup w with
    | none =>
      have hnone := List.lookup_eq_none_iff.mp he (w,v) hv
      simp at hnone
    | some v =>
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp he
      have hmem : (w,v) ∈ fresh ++ prev := by rw [e]; simp
      change (fresh ++ prev).lookup w = _
      exact he.trans (congrArg some (hboth (w,v) hmem))

private def fixtureRotationWith (ver : List ℚ → ℚ) (r : ℕ) (j : ℕ)
    (q : Fin r → ℚ) (memo : Cache r) : ℚ :=
  ((srcSplits (cyc r j)).map fun p =>
    let v := ver (p.map fun w => (w.map q).sum)
    if v = 0 then 0 else
      (1 / (p.length : ℚ)) * v * (p.map (cached memo)).prod).sum

private def fixtureValueWith (ver : List ℚ → ℚ) (r : ℕ) (L : List ℚ) : ℚ :=
  let s := tableOfPairs r L
  let memo := currentCache s (cyclicSegments r) (r-3)
  ((List.range r).map fun j => fixtureRotationWith ver r j (charge r s) memo).sum

def fixtureValue (r : ℕ) (L : List ℚ) : ℚ :=
  fixtureValueWith Vlist r L

theorem fixtureValue_eq (r : ℕ) (L : List ℚ) :
    fixtureValue r L = F r (tableOfPairs r L) := by
  let s := tableOfPairs r L
  let memo := currentCache s (cyclicSegments r) (r-3)
  unfold fixtureValue fixtureValueWith F treeSum
  simp only [vec, List.length_map, List.length_finRange, ← List.map_rotate, srcSplits_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  unfold fixtureRotationWith
  change ((_ : List ℚ).sum) = (_ : List ℚ).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  change p ∈ srcSplits (cyc r j) at hp
  have hd (b : List (Fin r)) (hb : b ∈ p) :
      cached memo b = curr (form r s) (vec ℚ r b) := by
    have hi : b <:+: cyc r j := by
      rw [← (mem_srcSplits_iff.mp hp).1]
      exact List.infix_of_mem_flatten hb
    have hm := cyclicSegments_spec.mpr ⟨j, List.mem_range.mp hj, hi⟩
    have hpos := List.length_pos_of_ne_nil ((mem_srcSplits_iff.mp hp).2.1 b hb)
    have hproper : b.length + 3 ≤ r := by
      simpa [cyc] using ChiralDegree.source_block_length hp hb
    have hlen : b.length ≤ r-3 := by omega
    simp only [cached, memo, (currentCache_sound s (r-3)).2 _ hm hpos hlen, Option.getD_some]
  have hcurrent : (p.map (cached memo)).prod =
      ((p.map (List.map (leg ℚ r))).map (curr (form r s))).prod := by
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro b hb
    exact hd b hb
  have hcharge : (p.map fun w => (w.map (charge r s)).sum) =
      (p.map (List.map (leg ℚ r))).map (tBlock (form r s) (src ℚ r)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    exact fixtureBlockCharge_eq s b
  simp only [Function.comp_apply, List.length_map]
  rw [← hcharge, ← hcurrent]
  split_ifs with hv
  · rw [hv, mul_zero, zero_mul]
  · rfl

def fixtureFastValue (r : ℕ) (L : List ℚ) : ℚ :=
  fixtureValueWith fixtureVertex r L

theorem fixtureFastValue_eq (r : ℕ) (L : List ℚ) :
    fixtureFastValue r L = F r (tableOfPairs r L) := by
  have hver : fixtureVertex = Vlist (K := ℚ) := funext fixtureVertex_eq
  rw [fixtureFastValue, hver, ← fixtureValue, fixtureValue_eq]

def fixtureRegular (r : ℕ) (L : List ℚ) : Bool :=
  let s := tableOfPairs r L
  (cyclicSegments r).all fun w =>
    if 3 ≤ w.length ∧ w.length + 2 ≤ r ∧ w.length % 2 = 1 then
      decide (pairValue s w w ≠ 0)
    else true

theorem regular_of_fixtureRegular (r : ℕ) (L : List ℚ) (h : fixtureRegular r L = true) :
    Regular r (tableOfPairs r L) := by
  let s := tableOfPairs r L
  intro j hj i l h3 hl ho hc
  let w := (cyc r j).drop i |>.take l
  have hw : w ∈ cyclicSegments r := cyclicSegments_spec.mpr ⟨j, hj,
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have hlen : w.length = l := by
    simp only [vec, List.length_map, cyc, List.length_rotate, List.length_finRange] at hc
    simp only [w, List.length_take, List.length_drop, cyc, List.length_rotate, List.length_finRange]
    omega
  have hbound : 3 ≤ w.length ∧ w.length + 2 ≤ r ∧ w.length % 2 = 1 := by
    simp only [vec, List.length_map, cyc, List.length_rotate, List.length_finRange] at hl
    rw [hlen]
    exact ⟨h3, hl, ho⟩
  have hp := (List.all_eq_true.mp h) w hw
  rw [ite_eq_left hbound] at hp
  have hne := of_decide_eq_true hp
  rw [pairValue_eq] at hne
  simpa only [DiskSource.subBlock, vec, ← List.map_drop, ← List.map_take, s, w] using hne

def fixtureVerified (c : Fixture) : Bool :=
  fixtureRegular c.r c.pairs && decide (fixtureValue c.r c.pairs = c.value)

theorem fixtureVerified_sound (c : Fixture) (h : fixtureVerified c = true) :
    Regular c.r (tableOfPairs c.r c.pairs) ∧ F c.r (tableOfPairs c.r c.pairs) = c.value := by
  obtain ⟨hr, hval⟩ : fixtureRegular c.r c.pairs = true ∧ fixtureValue c.r c.pairs = c.value := by
    simpa [fixtureVerified] using h
  rw [← fixtureValue_eq]
  exact ⟨regular_of_fixtureRegular c.r c.pairs hr, hval⟩

def fixtureFastVerified (c : Fixture) : Bool :=
  fixtureRegular c.r c.pairs && decide (fixtureFastValue c.r c.pairs = c.value)

theorem fixtureFastVerified_sound (c : Fixture) (h : fixtureFastVerified c = true) :
    Regular c.r (tableOfPairs c.r c.pairs) ∧ F c.r (tableOfPairs c.r c.pairs) = c.value := by
  have heq : fixtureFastValue c.r c.pairs = fixtureValue c.r c.pairs :=
    (fixtureFastValue_eq _ _).trans (fixtureValue_eq _ _).symm
  apply fixtureVerified_sound c
  simpa only [fixtureFastVerified, fixtureVerified, heq] using h


end
end PionProjection.HiddenZeros

