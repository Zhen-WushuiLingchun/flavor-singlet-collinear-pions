import YMEYM.DiskLeadingShuffle

namespace YMEYM.DiskWordConvolution
open YMEYM.DiskShufflePrimitive YMEYM.DiskLeadingShuffle
open YMEYM.CayleyRowIdentity YMEYM.CayleyShuffleSplits YMEYM.DiskPeriodBG

variable {α K : Type*} [CommRing K]

theorem convolution_nil (f g : List α → K) : convolution f g [] = f [] * g [] := by
  simp [convolution, cutSum, cuts_nil]

theorem convolution_cons (f g : List α → K) (x : α) (w : List α) :
    convolution f g (x :: w) = f [] * g (x :: w) +
      convolution (fun v => f (x :: v)) g w :=
  cutSum_cons _ x w

theorem convolution_add_left (f g h : List α → K) (w : List α) :
    convolution (fun v => f v + g v) h w = convolution f h w + convolution g h w := by
  simp [convolution, cutSum, add_mul, sum_map_add]

theorem convolution_add_right (f g h : List α → K) (w : List α) :
    convolution f (fun v => g v + h v) w = convolution f g w + convolution f h w := by
  simp [convolution, cutSum, mul_add, sum_map_add]

theorem convolution_sub_left (f g h : List α → K) (w : List α) :
    convolution (fun v => f v - g v) h w = convolution f h w - convolution g h w := by
  simp [convolution, cutSum, sub_mul, sum_map_sub]

theorem convolution_sub_right (f g h : List α → K) (w : List α) :
    convolution f (fun v => g v - h v) w = convolution f g w - convolution f h w := by
  simp [convolution, cutSum, mul_sub, sum_map_sub]

theorem convolution_smul_left (c : K) (f g : List α → K) (w : List α) :
    convolution (fun v => c * f v) g w = c * convolution f g w := by
  simp [convolution, cutSum, mul_assoc, List.sum_map_mul_left]

theorem convolution_smul_right (c : K) (f g : List α → K) (w : List α) :
    convolution f (fun v => c * g v) w = c * convolution f g w := by
  simp only [convolution, cutSum]
  simp_rw [show ∀ a b : K, a * (c * b) = c * (a * b) by intros; ring]
  rw [List.sum_map_mul_left]

theorem convolution_assoc (f g h : List α → K) (w : List α) :
    convolution (convolution f g) h w = convolution f (convolution g h) w := by
  induction w generalizing f g h with
  | nil => simp [convolution_nil, mul_assoc]
  | cons x w ih =>
    rw [convolution_cons, convolution_nil, convolution_cons]
    have heq : (fun v => convolution f g (x :: v)) =
        (fun v => f [] * g (x :: v) + convolution (fun v => f (x :: v)) g v) := by
      funext v; exact convolution_cons f g x v
    rw [heq, convolution_add_left, convolution_smul_left, ih, convolution_cons]
    ring

def commutator (f g : List α → K) (w : List α) : K :=
  convolution f g w - convolution g f w

theorem commutator_primitive (f g : List α → K) (hf : Primitive f) (hg : Primitive g) :
    Primitive (commutator f g) := primitive_commutator f g hf hg

theorem primitive_smul (c : K) (f : List α → K) (hf : Primitive f) :
    Primitive (fun w => c * f w) := by
  constructor
  · simp [hf.1]
  · intro u v hu hv
    simp only [shuffleSum, List.sum_map_mul_left]
    change c * shuffleSum f u v = 0
    rw [hf.2 u v hu hv, mul_zero]

theorem convolution_decomp (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0)
    (w : List ℕ) :
    convolution f g w = ((decomp2 w).map fun ab => f ab.1 * g ab.2).sum := by
  by_cases hw : w = []
  · subst w; simp [convolution_nil, decomp2, hf]
  · simp [convolution, cutSum, cuts_eq_decomp w hw, hf, hg]

theorem convolution_three (f g h : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) (w : List ℕ) :
    convolution f (convolution g h) w =
      ((decomp3 w).map fun abc => f abc.1 * g abc.2.1 * h abc.2.2).sum := by
  rw [convolution_decomp f _ hf (by simp [convolution_nil, hg])]
  simp only [decomp3, sum_map_flatMap, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro ab _
  rw [convolution_decomp g h hg hh, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun bc _ => by simp [mul_assoc]

theorem convolution_four (f g h j : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) (hj : j [] = 0) (w : List ℕ) :
    convolution f (convolution g (convolution h j)) w =
      ((decomp4 w).map fun a => f a.1 * g a.2.1 * h a.2.2.1 * j a.2.2.2).sum := by
  rw [convolution_decomp f _ hf (by simp [convolution_nil, hg])]
  simp only [decomp4, sum_map_flatMap, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro ab _
  rw [convolution_three g h j hg hh hj, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun bc _ => by simp [mul_assoc]

end YMEYM.DiskWordConvolution
