import Mathlib.Tactic

/-! Arithmetic nonvanishing for the explicit all-length endpoint Gram family.
Combinatorial identification with physical subsets is stated separately in
the accompanying derivation; the actual eight-input domain is also checked.
-/
set_option autoImplicit false
namespace YMEYM.GramSubsetArithmetic

theorem cross_nonzero (L m : ℕ) (hL : 3 ≤ L) (hm : 0 < m) (hmL : m < L) :
    (m : ℚ) * ((L : ℚ)-m) ≠ 0 ∧
      (m : ℚ) * ((L : ℚ)-m) - (L : ℚ)*((L : ℚ)-1)/2 ≠ 0 := by
  have hL' : (3 : ℚ) ≤ L := by exact_mod_cast hL
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hmL' : (m : ℚ) < L := by exact_mod_cast hmL
  constructor
  · exact ne_of_gt (mul_pos hm' (sub_pos.mpr hmL'))
  · have hs := sq_nonneg ((L : ℚ)-2*m)
    have hp : (0 : ℚ) < (L : ℚ)*((L : ℚ)-2) := mul_pos (by linarith) (by linarith)
    intro hz
    nlinarith

theorem hard_nonzero (L m : ℕ) (hm : 2 ≤ m) (hmL : m < L) :
    (m : ℚ)*((m : ℚ)-1) ≠ 0 ∧
      (m : ℚ)*((m : ℚ)-1) - (L : ℚ)*((L : ℚ)-1) ≠ 0 := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hmL' : (m : ℚ) < L := by exact_mod_cast hmL
  constructor
  · exact ne_of_gt (mul_pos (by linarith) (by linarith))
  · have hp : (0 : ℚ) < ((L : ℚ)-m)*((L : ℚ)+m-1) :=
      mul_pos (by linarith) (by linarith)
    intro hz
    nlinarith

end YMEYM.GramSubsetArithmetic
