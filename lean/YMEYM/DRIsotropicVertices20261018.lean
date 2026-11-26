import YMEYM.DRFrame
import YMEYM.TensorWardYM282Sums

/-! Direct substitutions in literal275 binary and ternary vertices. The
isotropic waves are physical+copy, with momentum-dependent copy polarization.
These identities cover zero/one anchor children, with no shell/domain input. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.Isotropic

open Matrix TensorGenerators275 DRFrame
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

def z (x : σ → K) : DRIndex σ → K := phys x+copy x

theorem z_add (x y : σ → K) : z (x+y)=z x+z y := by
  ext i; cases i with
  | inl i => simp [z,phys,copy]
  | inr i => cases i <;> simp [z,phys,copy]

theorem z_smul (c : K) (x : σ → K) : z (c • x)=c • z x := by
  ext i; cases i with
  | inl i => simp [z,phys,copy]
  | inr i => cases i <;> simp [z,phys,copy]

theorem z_sub (x y : σ → K) : z (x-y)=z x-z y := by
  ext i; cases i with
  | inl i => simp [z,phys,copy]
  | inr i => cases i <;> simp [z,phys,copy]

theorem dot_z_z (g : Matrix σ σ K) (x y : σ → K) :
    dot (drMetric g) (z x) (z y)=0 := by simp [dot_dr,z,phys,copy]

theorem dot_z_phys (g : Matrix σ σ K) (x y : σ → K) :
    dot (drMetric g) (z x) (phys y)=dot g x y := by
  rw [dot_dr]
  simp [z,phys,copy,TensorGenerators275.dot]
  change dot g x 0=0
  exact dot_zero_right g x

theorem dot_anchor_z (g : Matrix σ σ K) (x : σ → K) :
    dot (drMetric g) anchor (z x)=0 := by
  simp [dot_dr,z,phys,copy,anchor,dot_zero_left]

theorem dot_z_anchor (g : Matrix σ σ K) (x : σ → K) :
    dot (drMetric g) (z x) anchor=0 := by
  simp [dot_dr,z,phys,copy,anchor,dot_zero_right]

theorem dot_anchor_phys (g : Matrix σ σ K) (x : σ → K) :
    dot (drMetric g) anchor (phys x)=0 := by
  rw [dot_dr]
  simp [phys,copy,anchor,TensorGenerators275.dot]

theorem dot_phys_anchor (g : Matrix σ σ K) (x : σ → K) :
    dot (drMetric g) (phys x) anchor=0 := by
  rw [dot_dr]
  simp [phys,anchor,TensorGenerators275.dot]
  change dot g x 0=0
  exact dot_zero_right g x

theorem dot_anchor_anchor (g : Matrix σ σ K) :
    dot (drMetric g) (anchor : DRIndex σ → K) anchor=1 := by
  simp [dot_dr,anchor,dot_zero_left]

theorem binary_z_z (g : Matrix σ σ K) (a b pa pb : σ → K) :
    bin (drMetric g) (z a) (z b) (phys pa) (phys pb)=
      z ((2*dot g a pb) • b-(2*dot g b pa) • a) := by
  rw [bin,dot_z_z,dot_z_phys,dot_z_phys,zero_smul,zero_add,z_sub,z_smul,z_smul]

theorem binary_anchor_z (g : Matrix σ σ K) (c : K) (b pa pb : σ → K) :
    bin (drMetric g) (c • anchor) (z b) (phys pa) (phys pb)=
      (-(2*dot g b pa)*c) • anchor := by
  simp only [bin,dot_smul_left,dot_smul_right,dot_anchor_z,dot_anchor_phys,
    dot_z_phys,mul_zero,zero_smul,zero_add,smul_smul]
  rw [zero_sub,←neg_smul]
  congr 1
  ring

theorem binary_z_anchor (g : Matrix σ σ K) (c : K) (a pa pb : σ → K) :
    bin (drMetric g) (z a) (c • anchor) (phys pa) (phys pb)=
      (2*dot g a pb*c) • anchor := by
  simp only [bin,dot_smul_left,dot_smul_right,dot_z_anchor,dot_anchor_phys,
    dot_z_phys,mul_zero,zero_smul,zero_add,sub_zero,smul_smul]

theorem ternary_z (g : Matrix σ σ K) (a b c : σ → K) :
    tri (drMetric g) (z a) (z b) (z c)=0 := by
  simp [tri,dot_z_z]

theorem ternary_anchor_left (g : Matrix σ σ K) (a : K) (b c : σ → K) :
    tri (drMetric g) (a • anchor) (z b) (z c)=0 := by
  simp [tri,dot_smul_left,dot_smul_right,dot_anchor_z,dot_z_z]

theorem ternary_anchor_middle (g : Matrix σ σ K) (b : K) (a c : σ → K) :
    tri (drMetric g) (z a) (b • anchor) (z c)=0 := by
  simp [tri,dot_smul_left,dot_smul_right,dot_anchor_z,dot_z_anchor,dot_z_z]

theorem ternary_anchor_right (g : Matrix σ σ K) (c : K) (a b : σ → K) :
    tri (drMetric g) (z a) (z b) (c • anchor)=0 := by
  simp [tri,dot_smul_left,dot_smul_right,dot_z_anchor,dot_z_z]

end YMEYM.PureYMDR20261018.Isotropic
