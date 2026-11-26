import YMEYM.CyclicCauchyBijection094

/-! The four actual K-coefficients on positional word cuts equal the rooted
quartic coefficient of the source action, with no distinct-momentum premise. -/
set_option autoImplicit false
namespace YMEYM.CyclicCauchyActual094

noncomputable section
open CayleyTrees ChiralAction CyclicK4Direct CyclicK4Semantic
  CyclicCauchyChoices094 CyclicCauchyData094 CyclicCauchyBijection094

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

theorem raw_sum_eq_unflattenedK4 (w : List V) :
    ((rawIndices w).map (rawWeight B P)).sum = unflattenedK4 B P w := by
  rw [unflattenedK4_eq_choices]
  unfold rawIndices
  rw [List.map_flatMap, sum_flatMap]
  simp only [List.map_map, Function.comp_def, rawWeight]

theorem flat_sum_eq_source_quartic (w : List V) :
    ((flatIndices w).map (flatWeight B P)).sum =
      ((srcSplits w).map (fourKSegmentsSafe B P)).sum := by
  unfold flatIndices
  rw [List.map_flatMap, sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [List.map_map, Function.comp_def]
  have hne : p.length ≠ 0 := by
    have h4 := (mem_srcSplits_iff.mp hp).2.2.1
    omega
  haveI : NeZero p.length := ⟨hne⟩
  have hterm :
      ((Kset p.length).toList.map fun k => flatWeight B P (p, k)).sum =
        fourKSegments B P p := by
    calc
      ((Kset p.length).toList.map fun k => flatWeight B P (p, k)).sum =
          ∑ k ∈ Kset p.length, flatWeight B P (p, k) := by
            rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
            simp
      _ = fourKSegments B P p := by
        simpa only [flatWeight, partSegments, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, mul_assoc] using
          (fourKSegments_eq_KwordTerm_sum B P p).symm
  simpa only [fourKSegmentsSafe, dif_neg hne] using hterm

/-- Exact Cauchy expansion of four actual finite `Kcoeff` factors. Both sides
sum over every positional cyclic start; repeated momenta do not collapse
different starts or cuts. -/
theorem cyclicUnflattenedK4_eq_cyclicK4 (w : List V) :
    cyclicUnflattenedK4 B P w = cyclicK4 B P w := by
  unfold cyclicUnflattenedK4 cyclicK4
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  calc
    unflattenedK4 B P (w.rotate j) =
        ((rawIndices (w.rotate j)).map (rawWeight B P)).sum :=
      (raw_sum_eq_unflattenedK4 B P (w.rotate j)).symm
    _ = ((flatIndices (w.rotate j)).map (flatWeight B P)).sum :=
      sum_raw_eq_sum_flat B P (w.rotate j)
    _ = ((srcSplits (w.rotate j)).map (fourKSegmentsSafe B P)).sum :=
      flat_sum_eq_source_quartic B P (w.rotate j)

/-- The actual unflattened fourfold K Cauchy expression equals the Cayley
source-tree sum with the inherited normalization 48. -/
theorem cyclicUnflattenedK4_eq_48_treeSum (w : List V) :
    cyclicUnflattenedK4 B P w = 48 * treeSum B P w := by
  rw [cyclicUnflattenedK4_eq_cyclicK4, cyclicK4_eq_48_treeSum]

end
end YMEYM.CyclicCauchyActual094
