import YMEYM.MinkowskiMomentCurve20261016

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/extensions/actual-disk-soft-germ-20261016/ActualDiskSoftGermDefs20261016.lean`.
Original SHA-256 `4efc88e5a73e2006a6efd2a349ce74dbfa1458b651ce0aa23973018ed0f6579e`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.ActualDiskSoftGerm20261016

noncomputable section

open scoped BigOperators

open YMEYM.MinkowskiMomentCurve20261016 (V4 B B_apply B_symmetric)

abbrev V10 := Fin 10 → ℂ

def sgn10 (μ : Fin 10) : ℂ := if μ = 0 then -1 else 1

def eta10 : Matrix (Fin 10) (Fin 10) ℂ := Matrix.diagonal sgn10

def B10 : LinearMap.BilinForm ℂ V10 := Matrix.toBilin' eta10

theorem B10_expand (x y : V10) :
    B10 x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 +
      x 6 * y 6 + x 7 * y 7 + x 8 * y 8 + x 9 * y 9 := by
  simp [B10, eta10, sgn10, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_succ]
  ring

theorem B10_symm (x y : V10) : B10 x y = B10 y x := by
  rw [B10_expand, B10_expand]
  ring

def embed : V4 →ₗ[ℂ] V10 where
  toFun x := ![x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
  map_add' x y := by
    ext μ
    fin_cases μ <;> simp
  map_smul' c x := by
    ext μ
    fin_cases μ <;> simp

def copy : V4 →ₗ[ℂ] V10 where
  toFun x := ![0, 0, 0, 0, x 0, Complex.I * x 1, Complex.I * x 2, Complex.I * x 3, 0, 0]
  map_add' x y := by
    ext μ
    fin_cases μ <;> simp <;> ring
  map_smul' c x := by
    ext μ
    fin_cases μ <;> simp <;> ring

def anchor : V10 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem B10_embed (x y : V4) : B10 (embed x) (embed y) = B x y := by
  rw [B10_expand, B_apply]
  simp [embed]

theorem B10_copy (x y : V4) : B10 (copy x) (copy y) = -B x y := by
  rw [B10_expand, B_apply]
  simp [copy]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem B10_embed_copy (x y : V4) : B10 (embed x) (copy y) = 0 := by
  rw [B10_expand]
  simp [embed, copy]

theorem B10_copy_embed (x y : V4) : B10 (copy x) (embed y) = 0 := by
  rw [B10_symm, B10_embed_copy]

theorem B10_anchor_anchor : B10 anchor anchor = 1 := by
  rw [B10_expand]
  simp [anchor]

theorem B10_anchor_embed (x : V4) : B10 anchor (embed x) = 0 := by
  rw [B10_expand]
  simp [anchor, embed]

theorem B10_embed_anchor (x : V4) : B10 (embed x) anchor = 0 := by
  rw [B10_symm, B10_anchor_embed]

theorem B10_anchor_copy (x : V4) : B10 anchor (copy x) = 0 := by
  rw [B10_expand]
  simp [anchor, copy]

theorem B10_copy_anchor (x : V4) : B10 (copy x) anchor = 0 := by
  rw [B10_symm, B10_anchor_copy]

end

end YMEYM.ActualDiskSoftGerm20261016
