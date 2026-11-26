import YMEYM.HiddenZerosFixtureArithmetic
import YMEYM.HiddenZerosFixtureCertificates

/-! Relate the rational computation's small import closure to the frozen form factor. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros
open YMEYM CayleyTrees ChiralAction

namespace FixtureArithmetic

theorem partitions_eq {α : Type*} (w : List α) : partitions w = splits w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [partitions, splits_cons, ih]
    congr 1

private theorem alternating_eq {α : Type*} : ∀ w : List α, alternating w = alt w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by rw [alternating, alt, alternating_eq w]

private theorem currentStep_eq {r : ℕ} (L : List ℚ) (fetch : List (Fin r) → ℚ) (w : List (Fin r)) :
    currentStep L fetch w = fixtureCurrStep (tableOfPairs r L) fetch w := by
  change currentStep L fetch w = if w.length = 1 then 1 else
    -((oddSplits w).map fun p =>
      (-1 : ℚ) ^ ((p.length - 1) / 2) *
        pair L (alt p).flatten (alt p).flatten * (p.map fetch).prod).sum / pair L w w
  simp only [currentStep, currentPartitions, partitions_eq, alternating_eq, oddSplits]

private theorem currentsOK_eq (r : ℕ) (L : List ℚ) (memo : List (List ℚ)) :
    currentsOK r L memo = fixtureCurrentsOK r L memo := by
  have hp : prefixes r = fixturePrefixes r := rfl
  have hm : @lookup r memo = fixtureLookup memo := rfl
  simp only [currentsOK, fixtureCurrentsOK, hp, currentStep_eq, hm]

private theorem chargesOK_eq (r : ℕ) (L qs : List ℚ) :
    chargesOK r L qs = fixtureChargesOK r L qs := by
  have heq (i : Fin r) : legCharge r L i = charge r (tableOfPairs r L) i := by
    unfold legCharge charge
    rw [sum_finRange_map]
    rfl
  simp only [chargesOK, fixtureChargesOK, heq]

private theorem vertex_eq (ts : List ℚ) (hlo : 4 ≤ ts.length) (hhi : ts.length ≤ 14)
    (he : ts.length % 2 = 0) : vertex ts = fixtureVertex ts := by
  have hh : ts.length = 4 ∨ ts.length = 6 ∨ ts.length = 8 ∨ ts.length = 10 ∨
      ts.length = 12 ∨ ts.length = 14 := by omega
  rcases hh with h | h | h | h | h | h <;> simp only [vertex, fixtureVertex, h] <;> rfl

private theorem length_le_flatten {α : Type*} (p : List (List α))
    (hne : ∀ b ∈ p, b ≠ []) : p.length ≤ p.flatten.length := by
  induction p with
  | nil => simp
  | cons b p ih =>
    have hb := List.length_pos_of_ne_nil (hne b (by simp))
    have hp := ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem rotation_eq (r j : ℕ) (qs : List ℚ) (memo : List (List ℚ)) (hr : r ≤ 14) :
    rotation r j qs memo = fixtureCandidateRotation r j qs memo := by
  have hcyc : cyclic r j = cyc r j := rfl
  have hsrc : sourcePartitions (cyc r j) = srcSplits (cyc r j) := by
    simp only [sourcePartitions, partitions_eq, srcSplits]
  simp only [rotation, fixtureCandidateRotation, hcyc, hsrc]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hflat, hnonempty, hlo, he, _⟩ := mem_srcSplits_iff.mp (List.mem_filter.mp hp).1
  have hlen : p.flatten.length = r := by simpa [cyc] using congrArg List.length hflat
  have hh := length_le_flatten p hnonempty
  rw [vertex_eq _ (by simpa using hlo) (by simpa using show p.length ≤ 14 by omega)
    (by simpa using he)]
  rfl

theorem checked_sound (c : Fixture) (hc : Checked c) : fixtureFastVerified c = true := by
  obtain ⟨hr, qs, memo, hp, hq, hm, hf⟩ := hc
  apply fixtureCheckedCertificate c qs memo hp
  · rwa [← chargesOK_eq]
  · rwa [← currentsOK_eq]
  · simpa only [rotation_eq _ _ _ _ hr] using hf

end FixtureArithmetic
end PionProjection.HiddenZeros
