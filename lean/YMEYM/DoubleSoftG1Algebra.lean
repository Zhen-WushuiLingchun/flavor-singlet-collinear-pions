import YMEYM.DoubleSoftContract

namespace PionProjection.DoubleSoft.G1
open YMEYM ChiralSoftRegular CayleyCollinearInterpolation
noncomputable section

variable {K ι : Type*} [Field K]

def first (x : ι → PowerSeries K) : ι → K := fun i => PowerSeries.coeff 1 (x i)

@[simp] theorem first_zero : first (0 : ι → PowerSeries K) = 0 := by ext; simp [first]
@[simp] theorem first_const (x : ι → K) : first (constVec x) = 0 := by
  ext; simp [first,constVec]
@[simp] theorem zero_const (x : ι → K) : atZero (constVec x) = x := by ext; simp [atZero,constVec]
@[simp] theorem first_parent (d : ι → K) : first (parent d) = d := by
  ext; simp [first,parent,soft]
@[simp] theorem zero_parent (d : ι → K) : atZero (parent d) = 0 := by ext; simp [atZero,parent,soft]
@[simp] theorem first_add (x y : ι → PowerSeries K) : first (x+y) = first x + first y := by
  ext; simp [first]
@[simp] theorem zero_add_vec (x y : ι → PowerSeries K) : atZero (x+y) = atZero x + atZero y := by
  ext; simp [atZero]
@[simp] theorem parent_add (p q : ι → K) : parent (p+q) = parent p + parent q := by
  ext i; simp [parent,soft,mul_add]
@[simp] theorem parent_neg (p : ι → K) : parent (-p) = -parent p := by ext i; simp [parent,soft]
@[simp] theorem parent_zero : parent (0 : ι → K) = 0 := by ext i; simp [parent,soft]
theorem lift_add (x y : ι → PowerSeries K) : lift (x+y) = lift x + lift y := by
  ext; simp [lift]

theorem parent_smul_const (d : ι → K) :
    parent d = (PowerSeries.X : PowerSeries K) • constVec d := by
  funext i; simp [parent,soft,constVec,smul_eq_mul]

variable [Fintype ι] [DecidableEq ι]

theorem series_symm (G : Matrix ι ι K) (symm : ∀ i j, G i j = G j i)
    (x y : ι → PowerSeries K) : seriesMetric G x y = seriesMetric G y x := by
  simp only [seriesMetric,Matrix.toBilin'_apply,Matrix.map_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm j i]
  ring

private def factor (G : Matrix ι ι K) (x : ι → PowerSeries K) (d : ι → K) : PowerSeries K :=
  2 * seriesMetric G x (constVec d) + PowerSeries.X * seriesMetric G (constVec d) (constVec d)

private theorem square_shift (G : Matrix ι ι K) (symm : ∀ i j, G i j = G j i)
    (x : ι → PowerSeries K) (d : ι → K) (hx : seriesMetric G x x = 0) :
    seriesMetric G (x+parent d) (x+parent d) = PowerSeries.X * factor G x d := by
  rw [parent_smul_const]
  simp only [factor,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hx]
  rw [series_symm G symm (constVec d) x]
  ring

private def denom (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :
    PowerSeries K := 2 * seriesMetric G (x+parent d) y
private def beta (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :
    PowerSeries K := PowerSeries.X * (-(factor G x d) * (denom G x y d)⁻¹)

def recoilFirst (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :=
  x + parent d + beta G x y d • y
def recoilSecond (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :=
  y - beta G x y d • y

theorem recoil_sum (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :
    recoilFirst G x y d + recoilSecond G x y d = x+y+parent d := by
  unfold recoilFirst recoilSecond
  abel

private theorem denom_zero_coeff (G : Matrix ι ι K) (x y : ι → PowerSeries K) (d : ι → K) :
    PowerSeries.constantCoeff (denom G x y d) = 2 * Matrix.toBilin' G (atZero x) (atZero y) := by
  simp [denom,metric_zero,map_ofNat]

private theorem factor_zero_coeff (G : Matrix ι ι K) (x : ι → PowerSeries K) (d : ι → K) :
    PowerSeries.constantCoeff (factor G x d) = 2 * Matrix.toBilin' G (atZero x) d := by
  simp [factor,metric_zero,map_ofNat]

variable [CharZero K]

theorem recoil_data (G : Matrix ι ι K) (symm : ∀ i j, G i j = G j i)
    (x y : ι → PowerSeries K) (d : ι → K)
    (hx : seriesMetric G x x = 0) (hy : seriesMetric G y y = 0)
    (hxy : Matrix.toBilin' G (atZero x) (atZero y) ≠ 0) :
    let z := -(Matrix.toBilin' G (atZero x) d) / (Matrix.toBilin' G (atZero x) (atZero y))
    seriesMetric G (recoilFirst G x y d) (recoilFirst G x y d) = 0 ∧
    seriesMetric G (recoilSecond G x y d) (recoilSecond G x y d) = 0 ∧
    atZero (recoilFirst G x y d) = atZero x ∧
    atZero (recoilSecond G x y d) = atZero y ∧
    first (recoilFirst G x y d) = first x + d + z • atZero y ∧
    first (recoilSecond G x y d) = first y - z • atZero y := by
  dsimp only
  have hu := PowerSeries.mul_inv_cancel (denom G x y d)
    (show PowerSeries.constantCoeff (denom G x y d) ≠ 0 by
      rw [denom_zero_coeff]; exact mul_ne_zero (by norm_num) hxy)
  have hb : beta G x y d * denom G x y d = -(PowerSeries.X * factor G x d) := by
    unfold beta
    linear_combination -(PowerSeries.X * factor G x d) * hu
  have h0 : PowerSeries.constantCoeff (beta G x y d) = 0 := by simp [beta]
  have h1 : PowerSeries.coeff 1 (beta G x y d) =
      -(Matrix.toBilin' G (atZero x) d) / (Matrix.toBilin' G (atZero x) (atZero y)) := by
    rw [beta,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul,map_neg,PowerSeries.constantCoeff_inv,factor_zero_coeff,denom_zero_coeff]
    field_simp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have square (v : ι → PowerSeries K) (s : PowerSeries K) :
        seriesMetric G (v+s•y) (v+s•y) = seriesMetric G v v + s*(2*seriesMetric G v y) := by
      simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hy,
        mul_zero,add_zero]
      rw [series_symm G symm y v]
      ring
    rw [recoilFirst,square]
    have hh := square_shift G symm x d hx
    unfold denom at hb
    linear_combination hh + hb
  · simp [recoilSecond,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hy]
  · funext i
    simp [recoilFirst,atZero,parent,soft,smul_eq_mul,h0]
  · funext i
    simp [recoilSecond,atZero,smul_eq_mul,h0]
  · funext i
    simp [recoilFirst,first,parent,soft,atZero,smul_eq_mul,PowerSeries.coeff_one_mul,h0,h1]
  · funext i
    simp [recoilSecond,first,atZero,smul_eq_mul,PowerSeries.coeff_one_mul,h0,h1]

theorem shiftedSquare_ne (G : Matrix ι ι K) (symm : ∀ i j, G i j = G j i)
    (x : ι → PowerSeries K) (d : ι → K) (hx : seriesMetric G x x = 0)
    (hpair : Matrix.toBilin' G (atZero x) d ≠ 0) :
    metric G (lift x + lift (parent d)) (lift x + lift (parent d)) ≠ 0 := by
  rw [← lift_add,metric_lift,square_shift G symm x d hx]
  intro hz
  have h : PowerSeries.X * factor G x d = 0 := HahnSeries.ofPowerSeries_injective
    (show inclusion (PowerSeries.X * factor G x d) = inclusion 0 by simpa using hz)
  have hf := (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero
  have hv := congrArg PowerSeries.constantCoeff hf
  rw [factor_zero_coeff,map_zero] at hv
  exact mul_ne_zero (by norm_num) hpair hv

end
end PionProjection.DoubleSoft.G1
