import YMEYM.Round8ContactBlocks
import YMEYM.Round8Denominator
import YMEYM.Round8CutChart
import YMEYM.CayleyDenominator

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275
open scoped BigOperators

abbrev coordinateSubring (n : ℕ) : Subring (Func n) := (algebraMap (Base n) (Func n)).range

private theorem gram_polynomial (n : ℕ) (a b : Axis n) : gram n a b ∈ coordinateSubring n := by
  refine ⟨smallS n a b * MvPolynomial.C (1 / 2), ?_⟩
  rw [map_mul, ← MvPolynomial.algebraMap_eq]
  rw [← IsScalarTower.algebraMap_apply ℚ (Base n) (Func n)]
  simp [gram, div_eq_mul_inv]

private theorem coordinates_polynomial (n r : ℕ) : entriesIn (coordinateSubring n) (q n r) := by
  intro a
  unfold q
  split_ifs
  · exact (coordinateSubring n).neg_mem (coordinateSubring n).one_mem
  · exact (coordinateSubring n).one_mem
  · exact (coordinateSubring n).zero_mem

theorem chan_polynomial (n : ℕ) (X : List ℕ) : chan n X ∈ coordinateSubring n :=
  ⟨Residues.channelPoly n X, Residues.channelPoly_generic n X⟩

private theorem ym_clear_channels (n i j : ℕ) :
    ((blocks n).map (chan n)).prod * rawYM n i j (List.range' 1 n) ∈ coordinateSubring n := by
  let W := List.range' 1 n
  let M := DRFrame.drMetric (gram n)
  let p : ℕ → DRFrame.DRIndex (Axis n) → Func n := fun r => DRFrame.phys (q n r)
  let e : ℕ → DRFrame.DRIndex (Axis n) → Func n := fun r =>
    if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (q n r)
  let R := coordinateSubring n
  have hG (a b : DRFrame.DRIndex (Axis n)) : M a b ∈ R := by
    rcases a with a | (a | ⟨⟩) <;> rcases b with b | (b | ⟨⟩) <;>
      simp only [M, DRFrame.drMetric]
    all_goals first | exact R.zero_mem | exact R.one_mem
                    | exact gram_polynomial n a b | exact R.neg_mem (gram_polynomial n a b)
  have hp (r : ℕ) : entriesIn R (p r) := by
    rintro (a | (a | ⟨⟩))
    · exact coordinates_polynomial n r a
    · exact R.zero_mem
    · exact R.zero_mem
  have he (r : ℕ) : entriesIn R (e r) := by
    unfold e
    split_ifs
    · rintro (a | (a | ⟨⟩))
      · exact R.zero_mem
      · exact R.zero_mem
      · exact R.one_mem
    · rintro (a | (a | ⟨⟩))
      · exact R.zero_mem
      · exact coordinates_polynomial n r a
      · exact R.zero_mem
  have hmem (X : List ℕ) :
      X ∈ (blocks n).toFinset ↔ X <:+: W.dropLast ∧ 2 ≤ X.length ∧ X.length < W.dropLast.length := by
    rw [List.mem_toFinset, mem_blocks_iff]
    simp only [W, List.length_dropLast, List.length_range']
    constructor <;> rintro ⟨hi, h₂, h₃⟩ <;> exact ⟨hi, h₂, by omega⟩
  have hn := ymNumer_mul_all_channels (blocks n).toFinset M p R e hG hp he
    (fun X hX => block_not_empty (List.mem_toFinset.mp hX)) W.dropLast
      ((List.dropLast_sublist W).nodup List.nodup_range')
      (fun X hi h₂ hlt => (hmem X).mpr ⟨hi, h₂, hlt⟩)
      (fun X hX => ⟨((hmem X).mp hX).1, ((hmem X).mp hX).2.2⟩)
  have mass (X : List ℕ) : dot M (mom p X) (mom p X) = chan n X := by
    dsimp only [p, M]
    rw [phys_mom, phys_pair]
    exact (Residues.prop_dot (gram n) (q n) X).symm
  have hd := dot_entriesIn hG hn (he (W.getLastD 0))
  simp only [mass, dot_smul_left, ← blocks_finset_prod] at hd
  exact hd

private theorem cayley_clear_channels (n : ℕ) :
    ((blocks n).map (chan n)).prod * genericPions n (List.range' 1 n) ∈ coordinateSubring n := by
  let W := List.range' 1 n
  let B := Matrix.toBilin' (gram n)
  let S := CayleyDenominator.pivs W.dropLast.length
  let pick : ℕ × ℕ → List ℕ := fun p => List.range' (p.1 + 1) p.2
  have hmap : S.image pick ⊆ (blocks n).toFinset := by
    intro X hX
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hpos, _, h3, hlt⟩ := CayleyDenominator.mem_pivs.mp hq
    have hx : W.dropLast.length = n - 1 := by simp [W]
    rw [hx] at hpos hlt
    have hform := standard_append_block (n-1) q.1 q.2 hpos
    apply List.mem_toFinset.mpr
    apply mem_blocks_iff.mpr
    refine ⟨?_, by simp [pick]; omega, by simp [pick]; omega⟩
    rw [dropLast_standard]
    exact ⟨_, _, hform⟩
  have pick_inj {a b : ℕ × ℕ} (ha : a ∈ S) (hb : b ∈ S) (h : pick a = pick b) : a = b := by
    have hals := (CayleyDenominator.mem_pivs.mp ha).2.2.1
    have hbls := (CayleyDenominator.mem_pivs.mp hb).2.2.1
    have h₂ : a.2 = b.2 := by simpa only [pick, List.length_range'] using congrArg List.length h
    have h₁ : a.1 + 1 = b.1 + 1 := by
      simpa only [pick, List.head?_range', ite_eq_right (show a.2 ≠ 0 by omega),
        ite_eq_right (show b.2 ≠ 0 by omega), Option.some.injEq] using congrArg List.head? h
    exact Prod.ext (Nat.add_right_cancel h₁) h₂
  have hpden : CayleyDenominator.pden B (W.map (q n)).dropLast =
      ∏ X ∈ S.image pick, chan n X := by
    have hinj : Set.InjOn pick (S : Set (ℕ × ℕ)) := by
      intro a ha b hb heq
      exact pick_inj ha hb heq
    rw [CayleyDenominator.pden_eq, ← List.map_dropLast, List.length_map, Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro q₀ hq₀
    have h := (CayleyDenominator.mem_pivs.mp (show q₀ ∈ S from hq₀)).1
    have hlen : W.dropLast.length = n-1 := by simp [W]
    rw [hlen] at h
    have hseg : CayleyDenominator.seg W.dropLast q₀ = pick q₀ := by
      change ((List.range' 1 n).dropLast.drop q₀.1).take q₀.2 = _
      rw [dropLast_standard, List.drop_range',
        List.take_range'_of_length_ge (by omega)]
      simp [pick, Nat.add_comm]
    simpa only [chan, CayleyDenominator.seg, List.map_take, List.map_drop] using
      congrArg (fun X => CayleyTrees.prop B (X.map (q n))) hseg
  have hy : ∀ u ∈ W.map (q n), ∀ v ∈ W.map (q n), B u v ∈ coordinateSubring n := by
    intro u hu v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    rw [← dot_eq_bilin]
    exact dot_entriesIn (gram_polynomial n) (coordinates_polynomial n a) (coordinates_polynomial n b)
  have hnum := CayleyDenominator.amplitude_mul_pden_mem B (coordinateSubring n) (W.map (q n)) hy
  rw [hpden] at hnum
  change ((blocks n).map (chan n)).prod * CayleyTrees.amplitude B (W.map (q n)) ∈ _
  rw [blocks_finset_prod, ← Finset.prod_sdiff hmap]
  have hextra : (∏ X ∈ (blocks n).toFinset \ S.image pick, chan n X) ∈ coordinateSubring n :=
    (coordinateSubring n).prod_mem fun X _ => chan_polynomial n X
  have := (coordinateSubring n).mul_mem hextra hnum
  convert this using 1
  ring

theorem simplePoles : SimplePolesContract := by
  intro n i j _
  obtain ⟨NY, hNY⟩ := ym_clear_channels n i j
  obtain ⟨NC, hNC⟩ := cayley_clear_channels n
  exact ⟨NY, NC, hNY.symm, hNC.symm⟩

#print axioms simplePoles

end
end PionProjection.Contact
