import YMEYM.DiskKernelAnchor106
import YMEYM.TruncatedPhase095

/-! The literal S3-deformed right-to-left momentum kernel. -/
set_option autoImplicit false
namespace YMEYM.DeformedKLT107
noncomputable section
open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskKernelInverse
open KLTArbitraryAnchor106 TruncatedPhase095
variable {K : Type*} [Field K] [CharZero K]

def SrecSAtAux (s : ℕ → ℕ → K) (a : ℕ) : List ℕ → List ℕ → R3 K
  | [], _ => 1
  | j :: t, B =>
      if j ∈ B then
        S3 K (sp s a j + ((B.take (B.idxOf j)).map fun b => sp s b j).sum) *
          SrecSAtAux s a t (B.erase j)
      else 0

def SrecSAt (s : ℕ → ℕ → K) (a : ℕ) (A B : List ℕ) : R3 K :=
  SrecSAtAux s a A.reverse B

def CorrAux (s : ℕ → ℕ → K) (a : ℕ) : List ℕ → List ℕ → K
  | [], _ => 0
  | j :: t, B =>
      if j ∈ B then
        let w := sp s a j + ((B.take (B.idxOf j)).map fun b => sp s b j).sum
        w * CorrAux s a t (B.erase j) + w ^ 3 / 6 * SrecAtAux s a t (B.erase j)
      else 0

def Corr (s : ℕ → ℕ → K) (a : ℕ) (A B : List ℕ) : K :=
  CorrAux s a A.reverse B

omit [CharZero K] in
theorem z3_pow_four : z3 K ^ 4 = 0 := by
  rw [show (4 : ℕ) = 3 + 1 by omega, pow_succ, TruncatedPhase095.z3_pow_three, zero_mul]

omit [CharZero K] in
theorem const3_add (x y : K) : const3 K (x + y) = const3 K x + const3 K y := by
  simp [const3]

omit [CharZero K] in
theorem const3_mul (x y : K) : const3 K (x * y) = const3 K x * const3 K y := by
  simp [const3]

omit [CharZero K] in
theorem S3_step (w m c : K) :
    S3 K w * (const3 K m + z3 K ^ 2 * const3 K c) =
      const3 K (w * m) + z3 K ^ 2 * const3 K (w * c + w ^ 3 / 6 * m) := by
  rw [S3_expansion, const3_mul, const3_add, const3_mul, const3_mul]
  have hz : (z3 K ^ 2) ^ 2 = 0 := by
    rw [← pow_mul, show (2 : ℕ) * 2 = 4 by omega, z3_pow_four]
  calc
    _ = const3 K w * const3 K m +
        z3 K ^ 2 * (const3 K w * const3 K c + const3 K (w ^ 3 / 6) * const3 K m) +
        (z3 K ^ 2) ^ 2 * (const3 K (w ^ 3 / 6) * const3 K c) := by ring
    _ = _ := by rw [hz]; ring

omit [CharZero K] in
theorem SrecSAtAux_decomp (s : ℕ → ℕ → K) (a : ℕ) (A B : List ℕ) :
    SrecSAtAux s a A B =
      const3 K (SrecAtAux s a A B) + z3 K ^ 2 * const3 K (CorrAux s a A B) := by
  induction A generalizing B with
  | nil => simp [SrecSAtAux, SrecAtAux, CorrAux, const3]
  | cons j t ih =>
    simp only [SrecSAtAux, SrecAtAux, CorrAux]
    split
    · rename_i h
      rw [ih]
      exact S3_step (sp s a j +
        ((B.take (B.idxOf j)).map fun b => sp s b j).sum)
        (SrecAtAux s a t (B.erase j)) (CorrAux s a t (B.erase j))
    · simp [const3]

omit [CharZero K] in
theorem SrecSAt_decomp (s : ℕ → ℕ → K) (a : ℕ) (A B : List ℕ) :
    SrecSAt s a A B =
      const3 K (SrecAt s a A B) + z3 K ^ 2 * const3 K (Corr s a A B) :=
  SrecSAtAux_decomp s a A.reverse B

omit [CharZero K] in
theorem left_last (s : ℕ → ℕ → K) (a : ℕ) (A L R : List ℕ) (j : ℕ)
    (hj : j ∉ L) :
    SrecSAt s a (A ++ [j]) (L ++ j :: R) =
      S3 K (sp s a j + (L.map fun b => sp s b j).sum) *
        SrecSAt s a A (L ++ R) := by
  have ht : (L ++ j :: R).take ((L ++ j :: R).idxOf j) = L := by
    rw [List.idxOf_append_of_notMem hj]
    simp
  have he : (L ++ j :: R).erase j = L ++ R := by
    rw [List.erase_append_right _ hj]
    simp
  unfold SrecSAt
  rw [List.reverse_append]
  change SrecSAtAux s a (j :: A.reverse) (L ++ j :: R) = _
  rw [SrecSAtAux, if_pos (by simp), ht, he]

end
end YMEYM.DeformedKLT107
