import YMEYM.HiddenZerosDiskGeneric
import YMEYM.HiddenZerosSevenPoints

/-! The exact chiral fixture values induce regular values of the frozen disk coefficient. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM
open scoped BigOperators

noncomputable section

theorem form_src_src {K : Type*} [Field K] (r : ℕ) (s : Fin r → Fin r → K) :
    form r s (src K r) (src K r) = virtuality r s := by
  simp only [form, gmat, Matrix.toBilin'_apply, Matrix.of_apply, src, neg_mul, one_mul, mul_neg, mul_one,
    neg_neg, virtuality]

private def fixtureLeg (j : ℕ) : Fin 6 → ℚ := leg ℚ 6 ⟨(j-1)%6, by omega⟩

private theorem fixtureLeg_on_axis (j : Fin 6) : fixtureLeg (j.val + 1) = leg ℚ 6 j := by
  unfold fixtureLeg
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]

set_option synthInstance.maxHeartbeats 200000 in
theorem diskPoints_regularValue : DiskPointsContract := by
  intro c hc
  obtain ⟨hr, htable, hv, hreg, hF⟩ := diskPointsChiral c hc
  refine ⟨hr, htable, hv, hreg, hF, ?_⟩
  let s := tableOfPairs 6 c.pairs
  change IsTable 6 s at htable
  change Regular 6 s at hreg
  change F 6 s = c.value at hF
  have hsym : (gmat 6 s).IsSymm := by
    apply Matrix.ext
    intro a b
    change s b a / 2 = s a b / 2
    rw [htable.1 a b]
  have hnull (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 8-2) :
      form 6 s (fixtureLeg j) (fixtureLeg j) = 0 := by
    unfold fixtureLeg
    rw [form_leg, htable.2, zero_div]
  have ht : (∑ j ∈ Finset.Icc 1 (8-2), fixtureLeg j) + src ℚ 6 = 0 := by
    rw [← sum_axis_labels 7]
    simp only [fixtureLeg_on_axis, src_eq_neg_sum_legs, vec, sum_finRange_map, add_neg_cancel]
  have hword : DiskSource.hardWord fixtureLeg 8 = vec ℚ 6 (List.finRange 6) := by
    rw [← hardWord_on_indices fixtureLeg (show 6 = 8-2 by decide)]
    exact List.map_congr_left fun i _ => fixtureLeg_on_axis i
  have hD := diskValue ℚ (Fin 6 → ℚ) (form 6 s) 8 fixtureLeg (src ℚ 6) (by decide) (by decide)
    (QTDSQuarticAction238.metric_bilin_symm hsym) hnull ((form_src_src 6 s).trans hv) ht
    (fun j hj => by
      rw [hword, vec, ← List.map_rotate]
      exact hreg j hj)
  have heval : hardEval 8 (form 6 s) fixtureLeg =
      (MvPolynomial.eval fun e : Edge 7 => pairEntry 6 c.pairs e.val.1.val e.val.2.val) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [hardEval, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
      rfl
    · intro e
      simp only [hardEval, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, fixtureLeg_on_axis,
        form_leg, s, tableOfPairs]
      ring
  rw [heval, hword] at hD
  change RegularAt _ (genericDisk 8) (F 6 s) at hD
  rw [hF] at hD
  exact hD

end
end PionProjection.HiddenZeros

