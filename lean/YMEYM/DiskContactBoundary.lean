import YMEYM.DiskCorrectionInsertionClosed
import YMEYM.DiskCorrectionCollapse

/-! The anchored contact in the corrected-current insertion is exactly the
leading-current endpoint boundary when the first letter occurs only once. -/
set_option autoImplicit false
namespace YMEYM.DiskContactBoundary

open DiskPeriodBG DiskKernelRows DiskLeadingCollapse DiskInsertionQuadratic
open DiskWordConvolution DiskContactMass DiskContactVertices
open DiskCorrectionContactCalculus DiskCorrectionCollapse

variable {K : Type*} [Field K]

theorem current0_empty_right (s : ℕ → ℕ → K) (A : List ℕ)
    (ha : A ≠ []) : current0 s A [] = 0 := by
  have hlen : A.length ≠ ([] : List ℕ).length := by
    have hp := List.length_pos_iff.mpr ha
    simp only [List.length_nil]
    omega
  simpa [current0] using congrArg Prod.fst (phi_zero_length s A [] hlen)

theorem kdot_singleton_right (s : ℕ → ℕ → K) (x : ℕ) (A : List ℕ) :
    kdot s A [x] = (A.map (sp s x)).sum := by
  simp only [kdot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  exact sp_comm s i x

/-- At an anchored first word, the reversed commutator term vanishes by
word support.  Thus the 064 contact is literally the 051 cubic boundary;
this does not use `Regular`, KLT inversion, or a polynomiality premise. -/
theorem rightContact_eq_cubicBoundary (s : ℕ → ℕ → K) (x : ℕ)
    (U C : List ℕ) (hU : 1 ∉ U) :
    rightContact s x (1 :: U) (1 :: C) =
      cubicBoundary s x (1 :: U) (1 :: C) := by
  unfold rightContact cubicBoundary
  rw [bracketSum_decomp _ _
    (by intro B; simp [current0, phi_nil])
    (by intro B; simp [grade])]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp1, hp2, _⟩ := decomp2_spec _ _ hp
  have hf : current0 s p.1 [] = 0 := current0_empty_right s p.1 hp1
  have hg : current0 s p.2 [] = 0 := current0_empty_right s p.2 hp2
  have hnot : 1 ∉ p.2 := head_not_right hU hp
  have hrev : ((decomp2 (1 :: C)).map fun q =>
      current0 s p.2 q.1 * current0 s p.1 q.2).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    have hzero := phi_zero_missing s p.2 q.1 1 hnot (head_mem_left hq)
    simp [current0, hzero]
  change DiskWordConvolution.commutator (current0 s p.1)
    (fun W => (p.2.map (sp s x)).sum * current0 s p.2 W) (1 :: C) = _
  rw [commutator_smul_right]
  unfold DiskWordConvolution.commutator
  rw [convolution_decomp (current0 s p.1) (current0 s p.2) hf hg,
    convolution_decomp (current0 s p.2) (current0 s p.1) hg hf, hrev]
  rw [sub_zero, kdot_singleton_right]
  simp only [List.sum_map_mul_left, mul_assoc]
  rfl

end YMEYM.DiskContactBoundary
