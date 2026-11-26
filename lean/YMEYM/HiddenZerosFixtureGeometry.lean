import YMEYM.HiddenZerosFixtureCertificates
import YMEYM.HiddenZerosBulk
import YMEYM.HiddenZerosRootedSkinny
import YMEYM.HiddenZerosSevenPoints

/-! Discharge frozen fixture values using the previously proved geometric zeros. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

noncomputable section

private def fixtureSegmentVisits (r : ℕ) : List (List (Fin r)) :=
  ((List.range r).flatMap fun j =>
    (List.range ((cyc r j).length + 1)).flatMap fun i =>
      (List.range ((cyc r j).length - i + 1)).map fun len => ((cyc r j).drop i).take len).eraseDups

private theorem fixtureSegmentVisits_spec {r : ℕ} {w : List (Fin r)} :
    w ∈ fixtureSegmentVisits r ↔ ∃ j < r, w <:+: cyc r j := by
  unfold fixtureSegmentVisits
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, i, _, len, _, rfl⟩
    exact ⟨j, hj, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  · rintro ⟨j, hj, left, right, eq⟩
    have word : cyc r j = left ++ (w ++ right) := by rw [← eq, List.append_assoc]
    refine ⟨j, hj, left.length, ?_, w.length, ?_, ?_⟩
    · rw [word]
      simp only [List.length_append]
      omega
    · rw [word]
      simp only [List.length_append]
      omega
    · rw [word, List.drop_left' (by simp), List.take_left' (by simp)]

/-- Test the same odd channels by taking the prefixes at all cyclic starts once. -/
def fixturePrefixRegular (r : ℕ) (L : List ℚ) : Bool :=
  let s := tableOfPairs r L
  (fixturePrefixes r).all fun w =>
    if 3 ≤ w.length ∧ w.length + 2 ≤ r ∧ w.length % 2 = 1 then
      decide ((w.map fun i => (w.map fun j => s i j / 2).sum).sum ≠ 0)
    else true

theorem fixtureRegular_eq_fixturePrefixRegular (r : ℕ) (L : List ℚ) :
    fixtureRegular r L = fixturePrefixRegular r L := by
  let test (w : List (Fin r)) :=
    if 3 ≤ w.length ∧ w.length + 2 ≤ r ∧ w.length % 2 = 1 then
      decide ((w.map fun i => (w.map fun j => tableOfPairs r L i j / 2).sum).sum ≠ 0)
    else true
  change (fixtureSegmentVisits r).all test = (fixturePrefixes r).all test
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  simp only [fixtureSegmentVisits_spec, fixturePrefixes_spec]

def fixtureChargeSupport (r : ℕ) (qs : List ℚ) : Finset (Fin r) :=
  Finset.univ.filter fun i => qs.getD i.val 0 ≠ 0

theorem fixture_F_zero_of_bulk (r : ℕ) (L qs : List ℚ)
    (hcharges : fixtureChargesOK r L qs = true)
    (hsupport : (fixtureChargeSupport r qs).card ≤ 3) : F r (tableOfPairs r L) = 0 := by
  let w := vec ℚ r (List.finRange r)
  have hlen : w.length = r := by simp [w, vec]
  let e : Fin r ≃ Fin w.length := finCongr hlen.symm
  let S := (fixtureChargeSupport r qs).map e.toEmbedding
  have hcard : S.card ≤ 3 := by simpa [S] using hsupport
  have zeroPair (i : Fin w.length) (h : i ∉ S) :
      form r (tableOfPairs r L) (w.get i) (src ℚ r) = 0 := by
    let a := e.symm i
    have ha : a ∉ fixtureChargeSupport r qs := by
      intro ha
      exact h (Finset.mem_map.mpr ⟨a, ha, e.apply_symm_apply i⟩)
    have hq0 : qs.getD a.val 0 = 0 := by simpa [fixtureChargeSupport] using ha
    have hq := of_decide_eq_true (List.all_eq_true.mp hcharges a (List.mem_finRange a))
    have hc : charge r (tableOfPairs r L) a = 0 := hq.symm.trans hq0
    have hg : w.get i = leg ℚ r a := by
      have hi : i.val < ((List.finRange r).map (leg ℚ r)).length := by
        simpa only [w, vec] using i.isLt
      change ((List.finRange r).map (leg ℚ r))[i.val]'hi = leg ℚ r a
      simp only [List.getElem_map, List.getElem_finRange] <;> rfl
    rw [hg]
    have ht := tBlock_leg_eq_charge (tableOfPairs r L) a
    rw [hc] at ht
    have hmul : 2 * form r (tableOfPairs r L) (leg ℚ r a) (src ℚ r) = 0 := by
      simpa [ChiralAction.tBlock, CayleyTrees.total] using ht
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact bulkZero ℚ (Fin r → ℚ) (form r (tableOfPairs r L)) (src ℚ r) w S hcard zeroPair

/-- A complete Boolean witness for the frozen skinny hypothesis at a given label. -/
def fixtureSkinnyCheck (r : ℕ) (L : List ℚ) (i : Fin r) : Bool :=
  decide (charge r (tableOfPairs r L) i = 0) &&
    (List.finRange r).all fun j =>
      decide (j = i ∨ (i.val + 1) % r = j.val ∨ (j.val + 1) % r = i.val ∨
        tableOfPairs r L i j = 0)

theorem skinny_of_fixtureSkinnyCheck (r : ℕ) (L : List ℚ) (i : Fin r)
    (h : fixtureSkinnyCheck r L i = true) : Skinny r (tableOfPairs r L) i := by
  simp only [fixtureSkinnyCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro j hne hna
  have hj := of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_finRange j))
  rcases hj with e | e | e | e
  · exact (hne e).elim
  · exact (hna (Or.inl e)).elim
  · exact (hna (Or.inr e)).elim
  · exact e

theorem fixtureFastVerified_of_bulk (c : Fixture) (qs : List ℚ)
    (hreg : fixtureRegular c.r c.pairs = true)
    (hcharges : fixtureChargesOK c.r c.pairs qs = true)
    (hsupport : (fixtureChargeSupport c.r qs).card ≤ 3)
    (hz : c.value = 0) : fixtureFastVerified c = true := by
  have h := fixture_F_zero_of_bulk c.r c.pairs qs hcharges hsupport
  simp [fixtureFastVerified, hreg, fixtureFastValue_eq, h, hz]

theorem fixtureFastVerified_of_skinny (c : Fixture) (i : Fin c.r)
    (hreg : fixtureRegular c.r c.pairs = true)
    (hsize : 4 ≤ c.r) (heven : c.r % 2 = 0)
    (hskinny : fixtureSkinnyCheck c.r c.pairs i = true)
    (hz : c.value = 0) : fixtureFastVerified c = true := by
  have h := skinnyZero ℚ c.r (tableOfPairs c.r c.pairs) i hsize heven
    (tableOfPairs_isTable _ _) (regular_of_fixtureRegular _ _ hreg)
    (skinny_of_fixtureSkinnyCheck _ _ _ hskinny)
  simp [fixtureFastVerified, hreg, fixtureFastValue_eq, h, hz]

end
end PionProjection.HiddenZeros
