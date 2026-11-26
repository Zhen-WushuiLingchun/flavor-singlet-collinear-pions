import YMEYM.HiddenZerosFixtureEval
import YMEYM.HiddenZerosFixturePrefixes
import YMEYM.SourceCyclicTrees

/-! Check proposed rational cache entries against the Cayley recurrence and use each
planar source diagram once. The numerical certificate supplies no unchecked values. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM CayleyTrees ChiralAction

noncomputable section

def fixtureLookup {r : ℕ} (memo : List (List ℚ)) (w : List (Fin r)) : ℚ :=
  (memo.getD (w.length / 2) []).getD ((w.head?.map Fin.val).getD 0) 0

def fixtureCurrentsOK (r : ℕ) (L : List ℚ) (memo : List (List ℚ)) : Bool :=
  (fixturePrefixes r).all fun w =>
    if w.length ≤ r - 3 ∧ w.length % 2 = 1 then
      decide (fixtureLookup memo w = fixtureCurrStep (tableOfPairs r L) (fixtureLookup memo) w)
    else true

theorem fixtureLookup_eq (r : ℕ) (L : List ℚ) (memo : List (List ℚ))
    (hcheck : fixtureCurrentsOK r L memo = true) (w : List (Fin r))
    (hw : ∃ j < r, w <:+: cyc r j) (hlen : w.length ≤ r - 3) (ho : w.length % 2 = 1) :
    fixtureLookup memo w = curr (form r (tableOfPairs r L)) (vec ℚ r w) := by
  suffices h : ∀ n (a : List (Fin r)), a.length = n → (∃ j < r, a <:+: cyc r j) →
      n ≤ r - 3 → n % 2 = 1 →
      fixtureLookup memo a = curr (form r (tableOfPairs r L)) (vec ℚ r a) from
    h w.length w rfl hw hlen ho
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hw hbound ho
    have hword := fixturePrefixes_spec.mpr hw
    have hc := List.all_eq_true.mp hcheck w hword
    have hvalid : w.length ≤ r - 3 ∧ w.length % 2 = 1 := by rw [hlen]; exact ⟨hbound, ho⟩
    change (if w.length ≤ r - 3 ∧ w.length % 2 = 1 then
      decide (fixtureLookup memo w = fixtureCurrStep (tableOfPairs r L) (fixtureLookup memo) w)
      else true) = true at hc
    rw [ite_eq_left hvalid] at hc
    rw [of_decide_eq_true hc]
    apply fixtureCurrStep_eq
    intro b hb _ hlt hodd
    obtain ⟨j, hj, hi⟩ := hw
    exact ih b.length (by omega) b rfl ⟨j, hj, hb.trans hi⟩ (by omega) hodd

def fixtureChargesOK (r : ℕ) (L qs : List ℚ) : Bool :=
  (List.finRange r).all fun i => decide (qs.getD i.val 0 = charge r (tableOfPairs r L) i)

private theorem fixtureCharge_eq (r : ℕ) (L qs : List ℚ)
    (h : fixtureChargesOK r L qs = true) (i : Fin r) :
    qs.getD i.val 0 = charge r (tableOfPairs r L) i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

private theorem canon_iff_last {α : Type*} (p : List (List α)) (j : ℕ) (hp : p ≠ []) :
    SourceCyclicTrees.Canon p.flatten.length j p ↔ j < (p.getLastD []).length := by
  obtain ⟨pre, b, rfl⟩ := (List.eq_nil_or_concat p).resolve_left hp
  have hlast : (pre ++ [b]).getLastD [] = b := by rw [List.getLastD_concat]
  simp only [List.concat_eq_append, hlast, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append, List.length_singleton, SourceCyclicTrees.Canon]
  constructor
  · intro h
    have hlast := h pre.length (by simp)
    rw [SourceCyclicTrees.off_append_left _ _ le_rfl, SourceCyclicTrees.off_length] at hlast
    omega
  · intro h k hk
    have hk' : k ≤ pre.length := by omega
    rw [SourceCyclicTrees.off_append_left _ _ hk']
    have hle : SourceCyclicTrees.off pre k ≤ pre.flatten.length := by
      obtain ⟨s, hs⟩ := List.take_prefix k pre
      conv_rhs => rw [← hs, List.flatten_append, List.length_append]
      unfold SourceCyclicTrees.off
      omega
    omega

private theorem canon_map {α β : Type*} (p : List (List α)) (n j : ℕ) (f : α → β) :
    SourceCyclicTrees.Canon n j (p.map (List.map f)) ↔ SourceCyclicTrees.Canon n j p := by
  simp only [SourceCyclicTrees.Canon, List.length_map, SourceCyclicTrees.off, ← List.map_take,
    ← List.map_flatten]

def fixtureCandidateRotation (r j : ℕ) (qs : List ℚ) (memo : List (List ℚ)) : ℚ :=
  (((srcSplits (cyc r j)).filter fun p => decide (j < (p.getLastD []).length)).map fun p =>
    let v := fixtureVertex (p.map fun b => (b.map fun i => qs.getD i.val 0).sum)
    if v = 0 then 0 else v * (p.map (fixtureLookup memo)).prod).sum

theorem fixtureCandidate_eq (r : ℕ) (L qs : List ℚ) (memo : List (List ℚ))
    (hq : fixtureChargesOK r L qs = true) (hm : fixtureCurrentsOK r L memo = true) :
    ((List.range r).map fun j => fixtureCandidateRotation r j qs memo).sum =
      F r (tableOfPairs r L) := by
  let s := tableOfPairs r L
  unfold F
  rw [SourceCyclicTrees.treeSum_eq_canonSum]
  unfold SourceCyclicTrees.canonSum
  simp only [vec, List.length_map, List.length_finRange, ← List.map_rotate, srcSplits_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [List.filter_map, List.map_map]
  unfold fixtureCandidateRotation
  have hf :
      (srcSplits ((List.finRange r).rotate j)).filter
        ((fun p => decide (SourceCyclicTrees.Canon r j p)) ∘ List.map (List.map (leg ℚ r))) =
      (srcSplits ((List.finRange r).rotate j)).filter (fun p => decide (j < (p.getLastD []).length)) := by
    apply List.filter_congr
    intro p hp
    simp only [Function.comp_apply]
    apply decide_eq_decide.mpr
    rw [canon_map]
    have hall := mem_srcSplits_iff.mp hp
    have hlen : p.flatten.length = r := by simpa [cyc] using congrArg List.length hall.1
    have hpne : p ≠ [] := fun he => by simp [he] at hall
    simpa only [hlen] using canon_iff_last p j hpne
  change (_ : List ℚ).sum = (_ : List ℚ).sum
  rw [hf]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hp' := (List.mem_filter.mp hp).1
  have hcurr : (p.map (fixtureLookup memo)).prod =
      ((p.map (List.map (leg ℚ r))).map (curr (form r s))).prod := by
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro b hb
    have hi : b <:+: cyc r j := by
      rw [← (mem_srcSplits_iff.mp hp').1]
      exact List.infix_of_mem_flatten hb
    have hlen : b.length + 3 ≤ r := by
      simpa [cyc] using ChiralDegree.source_block_length hp' hb
    exact fixtureLookup_eq r L memo hm b ⟨j, List.mem_range.mp hj, hi⟩ (by omega)
      ((mem_srcSplits_iff.mp hp').2.2.2.2 b hb)
  have hcharges : (p.map fun b => (b.map fun i => qs.getD i.val 0).sum) =
      (p.map (List.map (leg ℚ r))).map (tBlock (form r s) (src ℚ r)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [fixtureCharge_eq r L qs hq]
    exact fixtureBlockCharge_eq s b
  simp only [Function.comp_apply, fixtureVertex_eq]
  rw [hcurr, hcharges]
  split_ifs with hv
  · rw [hv, zero_mul]
  · rfl

theorem fixtureCheckedCertificate (c : Fixture) (qs : List ℚ) (memo : List (List ℚ))
    (hreg : fixtureRegular c.r c.pairs = true)
    (hcharges : fixtureChargesOK c.r c.pairs qs = true)
    (hcurrents : fixtureCurrentsOK c.r c.pairs memo = true)
    (hval : ((List.range c.r).map fun j => fixtureCandidateRotation c.r j qs memo).sum = c.value) :
    fixtureFastVerified c = true := by
  rw [fixtureCandidate_eq _ _ _ _ hcharges hcurrents] at hval
  simp [fixtureFastVerified, hreg, fixtureFastValue_eq, hval]

end
end PionProjection.HiddenZeros
