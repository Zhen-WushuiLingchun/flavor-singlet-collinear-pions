import YMEYM.CayleyTrees

/-!
# The actual Cayley amplitude on the equal-split endpoint

Paper v1.14 `eq:cn-definition`, `eq:finite`. This module substitutes physical
vectors into the recursion-derived six-input amplitude. Masslessness,
conservation and excluded channels are explicit; the endpoint formula is not
an independent definition of the amplitude.
-/

namespace YMEYM.CayleyEndpoint

noncomputable section

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

theorem ordered_equal_split (B : LinearMap.BilinForm K V)
    (k1 k2 k3 k4 P : V) (hsymm : ∀ v w, B v w = B w v)
    (h1 : B k1 k1 = 0) (h2 : B k2 k2 = 0)
    (h3 : B k3 k3 = 0) (h4 : B k4 k4 = 0) (hP : B P P = 0)
    (hcons : k1+k2+k3+k4+P = 0)
    (h123 : B (k1+k2+k3) (k1+k2+k3) ≠ 0)
    (h234 : B (k2+k3+k4) (k2+k3+k4) ≠ 0)
    (hm : B k1 k2+B k3 k4 ≠ 0) :
    CayleyTrees.amp6 B k1 k2 k3 k4 ((1/2 : K) • P) ((1/2 : K) • P) =
      -(B k2 P * B k3 P)/(B k1 k2+B k3 k4) := by
  have hhalf : B ((1/2 : K) • P) ((1/2 : K) • P) = 0 := by
    simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hP]
  have hc6 : k1+k2+k3+k4+(1/2 : K) • P+(1/2 : K) • P = 0 := by
    calc
      _ = k1+k2+k3+k4+P := by module
      _ = 0 := hcons
  have hp : P = -(k1+k2+k3+k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hcons
  have s21 := hsymm k2 k1
  have s31 := hsymm k3 k1
  have s32 := hsymm k3 k2
  have s41 := hsymm k4 k1
  have s42 := hsymm k4 k2
  have s43 := hsymm k4 k3
  have hsum : B k1 k2+B k1 k3+B k1 k4+B k2 k3+B k2 k4+B k3 k4 = 0 := by
    rw [hp] at hP
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      h1, h2, h3, h4, s21, s31, s32, s41, s42, s43] at hP
    linear_combination hP/2
  have h345eq : B (k3+k4+(1/2 : K) • P) (k3+k4+(1/2 : K) • P) =
      B k1 k2+B k3 k4 := by
    rw [hp]
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
      h1, h2, h3, h4, s21, s31, s32, s41, s42, s43]
    linear_combination (-1/2 : K)*hsum
  rw [CayleyTrees.amp6_eq_cayleySix B k1 k2 k3 k4 _ _ hsymm
    h1 h2 h3 h4 hhalf hhalf hc6 h123 (by rwa [h345eq]) h234]
  unfold SixPointScalar.cayleySix
  rw [h345eq, hp]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    h1, h2, h3, h4, s21, s31, s32, s41, s42, s43] at h123 h234 ⊢
  have hs34 : B k3 k4 = -(B k1 k2+B k1 k3+B k1 k4+B k2 k3+B k2 k4) := by
    linear_combination hsum
  rw [hs34] at h234 hm ⊢
  field_simp
  ring

/-- The six orderings are evaluated by the actual root-last Cayley recursion. -/
def recursiveVector (B : LinearMap.BilinForm K V) (k1 k2 k3 k4 P : V) : Fin 6 → K :=
  let h := (1/2 : K) • P
  ![CayleyTrees.amp6 B k1 k2 k3 k4 h h, CayleyTrees.amp6 B k1 k2 k4 k3 h h,
    CayleyTrees.amp6 B k1 k3 k2 k4 h h, CayleyTrees.amp6 B k1 k3 k4 k2 h h,
    CayleyTrees.amp6 B k1 k4 k2 k3 h h, CayleyTrees.amp6 B k1 k4 k3 k2 h h]

set_option maxHeartbeats 0 in
/-- All six recursive amplitudes coincide with the paper's five-invariant vector.
The four three-hard-leg channels and three mixed channels are kept explicit. -/
theorem recursive_vector_eq (B : LinearMap.BilinForm K V)
    (k1 k2 k3 k4 P : V) (hsymm : ∀ v w, B v w = B w v)
    (h1 : B k1 k1 = 0) (h2 : B k2 k2 = 0)
    (h3 : B k3 k3 = 0) (h4 : B k4 k4 = 0) (hP : B P P = 0)
    (hcons : k1+k2+k3+k4+P = 0)
    (hc1 : B (k2+k3+k4) (k2+k3+k4) ≠ 0)
    (hc2 : B (k1+k3+k4) (k1+k3+k4) ≠ 0)
    (hc3 : B (k1+k2+k4) (k1+k2+k4) ≠ 0)
    (hc4 : B (k1+k2+k3) (k1+k2+k3) ≠ 0)
    (hm0 : B k1 k2+B k3 k4 ≠ 0)
    (hm1 : B k1 k3+B k2 k4 ≠ 0)
    (hm2 : B k1 k4+B k2 k3 ≠ 0) :
    recursiveVector B k1 k2 k3 k4 P =
      SixPointScalar.finiteVector (2*B k1 k2) (2*B k1 k3) (2*B k1 k4)
        (2*B k2 k3) (2*B k2 k4) := by
  have r1 := ordered_equal_split B k1 k2 k3 k4 P hsymm h1 h2 h3 h4 hP hcons hc4 hc1 hm0
  have r2 := ordered_equal_split B k1 k2 k4 k3 P hsymm h1 h2 h4 h3 hP
    (by convert hcons using 1; abel) hc3
    (by convert hc1 using 1; congr 1 <;> abel_nf) (by simpa [hsymm k4 k3] using hm0)
  have r3 := ordered_equal_split B k1 k3 k2 k4 P hsymm h1 h3 h2 h4 hP
    (by convert hcons using 1; abel)
    (by convert hc4 using 1; congr 1 <;> abel_nf)
    (by convert hc1 using 1; congr 1 <;> abel_nf) hm1
  have r4 := ordered_equal_split B k1 k3 k4 k2 P hsymm h1 h3 h4 h2 hP
    (by convert hcons using 1; abel) hc2
    (by convert hc1 using 1; congr 1 <;> abel_nf) (by simpa [hsymm k4 k2] using hm1)
  have r5 := ordered_equal_split B k1 k4 k2 k3 P hsymm h1 h4 h2 h3 hP
    (by convert hcons using 1; abel)
    (by convert hc3 using 1; congr 1 <;> abel_nf)
    (by convert hc1 using 1; congr 1 <;> abel_nf) hm2
  have r6 := ordered_equal_split B k1 k4 k3 k2 P hsymm h1 h4 h3 h2 hP
    (by convert hcons using 1; abel)
    (by convert hc2 using 1; congr 1 <;> abel_nf)
    (by convert hc1 using 1; congr 1 <;> abel_nf) (by simpa [hsymm k3 k2] using hm2)
  have hp : P = -(k1+k2+k3+k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hcons
  have s21 := hsymm k2 k1
  have s31 := hsymm k3 k1
  have s32 := hsymm k3 k2
  have s41 := hsymm k4 k1
  have s42 := hsymm k4 k2
  have s43 := hsymm k4 k3
  have hs34 : B k3 k4 = -(B k1 k2+B k1 k3+B k1 k4+B k2 k3+B k2 k4) := by
    rw [hp] at hP
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      h1, h2, h3, h4, s21, s31, s32, s41, s42, s43] at hP
    linear_combination hP/2
  simp only [hs34] at hm0
  have hsum0 : B k1 k3+B k1 k4+B k2 k3+B k2 k4 ≠ 0 := by
    intro hz
    apply hm0
    linear_combination -hz
  have hnegative0 : -B k2 k4-B k2 k3-B k1 k3-B k1 k4 ≠ 0 := by
    intro hz
    apply hsum0
    linear_combination -hz
  simp only [recursiveVector, r1, r2, r3, r4, r5, r6]
  ext i
  fin_cases i <;>
    simp [SixPointScalar.finiteVector, SixPointScalar.charges,
      hp, map_add, map_neg, h2, h3, h4, s21, s31, s32, s41, s42, s43, hs34] <;>
    field_simp [hsum0, hnegative0, hm1, hm2] <;>
    ring_nf <;> field_simp [hnegative0] <;> ring

end

end YMEYM.CayleyEndpoint
