import YMEYM.ActualYMSecondDoubleTrace20261003
import YMEYM.ActualYMBlockContractions20261003
import YMEYM.ActualYMContractions20261003
import YMEYM.ActualYMCovariant20261003
import YMEYM.ActualYMQuadraticCoefficients20261003
import YMEYM.ActualYMSecondT8Blocks20261003
import YMEYM.ActualYMT8Dictionary20261003
import YMEYM.ActualYMTensorIntegration20261003
import YMEYM.ActualYMTensorTrace20261003
import YMEYM.ActualYMTwistedDerivative20261003
import YMEYM.ActualYMWilsonTrace20261003
import YMEYM.CayleyShuffleSplits
import YMEYM.DiskShufflePrimitive
import YMEYM.F4RowCutProduct20261003
import YMEYM.F4RowInterface20261003
import YMEYM.F4RowZero20261003
import YMEYM.TensorGenerators275

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-ym-second-row-20261003/ActualYMSecondRow20261003.lean`.
Original SHA-256 `0ee4b94d868a23932c3b02ce4c2a58996f464144ce3ad13a4cb96a61c16648ed`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMSecondRow20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285 CayleyRowIdentity
open DiskWordConvolution DiskShufflePrimitive F4RowCutProduct20261003 F4RowZero20261003 F4RowInterface20261003
open ActualYMContractions20261003 ActualYMCovariant20261003
open ActualYMWilsonTrace20261003 ActualYMTwistedDerivative20261003 ActualYMTensorTrace20261003
open ActualYMTensorIntegration20261003 ActualYMQuadraticCoefficients20261003
open ActualYMBlockContractions20261003 ActualYMSecondT8Blocks20261003 ActualYMSecondDoubleTrace20261003

section Generic

variable {K : Type*} [Field K]

theorem T0_full3_eq_cyclic3 (wt : ℕ → K) (c : List ℕ)
    (H : List ℕ → List ℕ → List ℕ → K)
    (h1 : ∀ y z, H [] y z = 0) (h2 : ∀ x z, H x [] z = 0) (h3 : ∀ x y, H x y [] = 0) :
    T0 wt c (full3 H) = cyclic3 c H := by
  simp only [T0, traceMoment, pow_zero, one_mul]
  simp_rw [full3_eq_sum3 H _ h1 h2 h3]
  rfl

end Generic

section Actual

variable {K σ : Type*} [Field K] [Fintype σ]

theorem actual_T0_X_eq_cyclic3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    T0 (wt G p a) c (X G (B G p e a) (F G p e) (E G p e a)) =
      cyclic3 c (triple G p e a) := by
  have hx : X G (B G p e a) (F G p e) (E G p e a) = full3 (triple G p e a) := by
    funext w
    change X G (B G p e a) (F G p e) (E G p e a) w =
      full3 (fun x y z => triple G p e a x y z) w
    simpa only [B, E, F, response, fieldWith_actual, fieldRawWith_mul_metric_actual,
      triple, ActualYMT8Dictionary20261003.tripleBE, ActualYMT8Dictionary20261003.B] using
      X_eq_full3 hG (B G p e a) (E G p e a) (F G p e) w
  rw [hx]
  apply T0_full3_eq_cyclic3
  all_goals intros; simp [triple, ActualYMT8Dictionary20261003.tripleBE, field_nil,
    ActualYMT8Dictionary20261003.B, dot]

theorem actual_T0_Y_eq_cyclic3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    T0 (wt G p a) c (Y G (B G p e a) (F G p e) (E G p e a)) =
      cyclic3 c (fun x y z => triple G p e a x z y) := by
  have hy : Y G (B G p e a) (F G p e) (E G p e a) =
      full3 (fun x y z => triple G p e a y x z) := by
    funext w
    simpa only [B, E, F, response, fieldWith_actual, fieldRawWith_mul_metric_actual,
      triple, ActualYMT8Dictionary20261003.tripleBE, ActualYMT8Dictionary20261003.B] using
      Y_eq_full3 hG (B G p e a) (E G p e a) (F G p e) w
  rw [hy, T0_full3_eq_cyclic3]
  · exact cyclic3_rotate_twice c (fun x y z => triple G p e a x z y)
  all_goals intros; simp [triple, ActualYMT8Dictionary20261003.tripleBE, field_nil,
    ActualYMT8Dictionary20261003.B, dot]

theorem actual_T0_double_eq_negative_cyclic3 {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a : ℕ) (c : List ℕ) :
    T0 (wt G p a) c (convolution (fun u => dot G (e a) (B G p e a u))
      (tPair G (F G p e) (F G p e))) = -cyclic3 c (doubleTrace G p e a) := by
  have hd : convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e)) =
      (fun w => (-1 : K) * full3 (doubleTrace G p e a) w) := by
    funext w
    rw [actual_double_convolution_eq_full3 hG]
    simpa only [neg_mul, one_mul] using
      full3_smul (-1 : K) (doubleTrace G p e a) w
  rw [hd, T0_smul, T0_full3_eq_cyclic3]
  · ring
  all_goals intros; simp [doubleTrace, field_nil, ActualYMT8Dictionary20261003.B,
    dot_zero_right]

theorem actual_rowS0_eq_second_cubic {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a b : ℕ) (W : List ℕ) :
    rowS0 G p e a b W = 12 *
      (2 * T0 (wt G p a) (W ++ [b]) (X G (B G p e a) (F G p e) (E G p e a)) +
       2 * T0 (wt G p a) (W ++ [b]) (Y G (B G p e a) (F G p e) (E G p e a)) -
       T0 (wt G p a) (W ++ [b])
         (convolution (fun u => dot G (e a) (B G p e a u)) (tPair G (F G p e) (F G p e)))) := by
  rw [actual_rowS0_cubic_dictionary hG, actual_T0_X_eq_cyclic3 hG,
    actual_T0_Y_eq_cyclic3 hG, actual_T0_double_eq_negative_cyclic3 hG]
  ring

theorem actual_ym_second_row [CharZero K] {G : Matrix σ σ K} {p e : ℕ → σ → K}
    {a b : ℕ} {W : List ℕ} (h : RowHypotheses G p e a b W) : G2Second G p e a b W := by
  change 6 * ymRowMoment 2 G p e a b W = rowS0 G p e a b W
  rw [actual_rowS0_eq_second_cubic h.1, ← actual_YM_second_cubic h]
  field_simp
  ring

end Actual

end YMEYM.ActualYMSecondRow20261003

