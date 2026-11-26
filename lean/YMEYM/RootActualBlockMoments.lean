import YMEYM.BlockMomentIdentities247
import YMEYM.BlockDiagonalDictionary252

/-!
Private root continuation: actual functional N4 for the frozen 246 blockBf.

This combines 247's actual two-block moment theorem with 252's dictionary only
on supported fillings. The endpoint theorem assumes raw HardGenericExcept,
null hard legs and the cut equation, and chooses the two BG basis anchors
internally. It does not assume hdict, either moment, or upper-cut gluing.
Theorem 1 and the physical paper sewing dictionary remain open.
-/

set_option autoImplicit false

namespace YMEYM.RootActualBlockMoments

noncomputable section

open HardCutResidueFormula229 (k0 s0)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)
open HardRowIdentities232 (CyclicBlock)
open HardCutRowReduction234 (cwords)
open FunctionalRowDefs246 (HardCutRowZeroFun blockBf)

theorem exists_two_anchors {T : List ℕ} (hTnd : T.Nodup) (hT2 : 2 ≤ T.length) :
    ∃ a b : ℕ, a ∈ T ∧ b ∈ T ∧ a ≠ b := by
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨a, U, rfl⟩ := List.exists_cons_of_ne_nil hTne
  have hUne : U ≠ [] := by
    rintro rfl
    simp at hT2
  obtain ⟨b, R, rfl⟩ := List.exists_cons_of_ne_nil hUne
  refine ⟨a, b, by simp, by simp, ?_⟩
  intro hab
  exact (List.nodup_cons.mp hTnd).1 (by simp [hab])

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Supported-row combination of 247 and 252, with any fixed admissible basis anchors. -/
theorem hardCutRowZeroFun_blockBf_with_anchors
    (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∀ c ∈ cwords n T, HardCutRowZeroFun G q Q n T (blockBf G q Q n T) c := by
  intro c hc
  exact BlockMomentIdentities247.hardCutRowZeroFun_blockBf_of_dict G q Q n hn4 T hTnd hTb hTodd
    hsymm hKnull hhard hTcut hnc a b ha hb hab c hc
    (BlockDiagonalDictionary252.hdict_blockPerms G q Q n T b a hTnd hTb (Nat.odd_iff.mp hTodd)
      hT3 hsymm hKnull hhard hTcut hb ha hab c)

/-- Actual functional N4 for every odd non-cyclic hard block, from raw endpoint hypotheses.
No auxiliary basis anchors or dictionary/moment assumptions occur in its type. -/
theorem hardCutRowZeroFun_blockBf
    (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length) (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) :
    ∀ c ∈ cwords n T, HardCutRowZeroFun G q Q n T (blockBf G q Q n T) c := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_anchors hTnd (by omega)
  exact hardCutRowZeroFun_blockBf_with_anchors G q Q n hn4 T hTnd hTb hTodd hT3 hsymm hKnull
    hhard hTcut hnc a b ha hb hab

/-- Actual N4 at a separated spurious root of the all-line family, for arbitrary shift
coefficients. This is the N4 entry only; no upper-cut factorisation is asserted. -/
theorem hardCutRowZeroFun_blockBf_at_shift
    {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hNe : Even N) (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (z : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a z)
    (T : List ℕ) (hTnd : T.Nodup)
    (hsp : ShiftRootClassification230.SpuriousClass N T.toFinset)
    (hm : ShiftRootClassification230.hardMass G p a z T.toFinset = 0) :
    ∀ c ∈ cwords (N + 2) T,
      HardCutRowZeroFun G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
        (SourceShiftSoft.shiftSeries p a z none) (N + 2) T
        (blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
          (SourceShiftSoft.shiftSeries p a z none) (N + 2) T) c := by
  obtain ⟨hn4, hTb, hTodd, hT3⟩ := HardRowDictionary242.spurious_facts hTnd hsp
  exact hardCutRowZeroFun_blockBf G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a z))
    (SourceShiftSoft.shiftSeries p a z none) (N + 2) hn4 T hTnd hTb hTodd hT3 hG
    (ShiftRootRegularity228.shift_hKnull G p a hnull z)
    (ShiftRootClassification230.hardGenericExcept_of_separated G p a z hsep _
      (ShiftRootClassification230.hardRange_of_class hsp.1) hm).1
    (ThreeLetterClosure245.hTcut_of_hardMass G p a z hTnd hTb hm)
    (HardRowIdentities232.not_cyclicBlock_of_spurious hNe hTnd hsp)

end

end

end YMEYM.RootActualBlockMoments
