import YMEYM.SepwordHalfCutSums20261003
import YMEYM.SepwordGapDictionary283
import YMEYM.RootE1Sewing20261002
import YMEYM.ActualVectorCutSewing

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-cut-assembly-20261003/SepwordActualHalfCut20261003.lean`.
Original SHA-256 `4b0a2250146cbbcf1e5395dac6b479605be7c699221f7bfe0a4c4921c81c3c85`. -/

set_option autoImplicit false

namespace YMEYM.SepwordActualHalfCut20261003

open YMEYM.TensorGenerators275 YMEYM.SepwordGapDictionary283 YMEYM.SepwordHalfCutSums20261003 YMEYM.SepwordHalfCutAssembly20261003 YMEYM.ActualVectorCutSewing

noncomputable section

section Kinematics

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
theorem mom_split_hard (h L : ℕ) (hL : L ≤ h) (p : ℕ → σ → K) (P : σ → K) :
    mom (splitMom h p P) (hardI L) = mom p (hardI L) := by
  apply mom_congr_on_word
  intro i hi
  have hir := (mem_range'_iff 1 L i).1 hi
  simp only [splitMom]
  split_ifs with hp
  · omega
  · rfl

theorem halfMass_split (G : Matrix σ σ K) (p : ℕ → σ → K)
    (h L : ℕ) (hL : L ≤ h) :
    halfMass G (splitMom h p (Pdisk h p)) h L =
      dot G (mom p (hardI L) + (2 : K)⁻¹ • Pdisk h p)
        (mom p (hardI L) + (2 : K)⁻¹ • Pdisk h p) := by
  simp only [halfMass, sideL, mom_parentSide, mom_split_hard h L hL]
  have hb : splitMom h p (Pdisk h p) (h + 2) = (2 : K)⁻¹ • Pdisk h p := by simp [splitMom]
  rw [hb, add_comm]

theorem lower_node_words (h L i j node : ℕ) :
    sideL h L i ++ [node] = RootE1Sewing20261002.lowerOrder false (hardI L) (h+2) node i ∧
    node :: sideR h L j = RootE1Sewing20261002.lowerOrder true (hardJ h L) (h+1) node j := by
  simp [sideL, sideR, parentSide, RootE1Sewing20261002.lowerOrder, List.append_assoc]

end Kinematics

end

end YMEYM.SepwordActualHalfCut20261003

