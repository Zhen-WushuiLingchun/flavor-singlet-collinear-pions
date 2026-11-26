import YMEYM.ProperEulerFourierModes20261014

/-! Kinetic channel computed from the literal scalar action and frozen Euler.
The channel is not assigned as the intended current/Euler equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.ActualKineticEuler20261014
noncomputable section
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.ProperEulerFourierModes20261014

variable {K F ι P : Type*} [CommRing K] [Fintype F] [Fintype ι] [Fintype P]
local notation "Pos" => MvPolynomial P K
local notation "L" => Low (R := K) (A := F) (ι := ι)
local notation "J" => Jet (R := K) (A := F) (ι := ι)

def kineticLagrangian (half : K) (g : ι → ι → K) : L :=
  C half * ∑ a, ∑ mu, ∑ nu, C (g mu nu) *
    X (.inr (.inl (a,mu))) * X (.inr (.inl (a,nu)))

theorem kinetic_rawQ (half : K) (g : ι → ι → K) (a : F) (mu nu : ι) :
    rawQ (kineticLagrangian half g) a mu nu=0 := by
  classical
  simp [rawQ,kineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply]

theorem kinetic_q (half : K) (g : ι → ι → K) (a : F) (mu nu : ι) :
    q half (kineticLagrangian half g) a mu nu=0 := by
  simp only [q,kinetic_rawQ,zero_add,mul_zero]

theorem kinetic_lphi (half : K) (g : ι → ι → K) (a : F) :
    lphi (kineticLagrangian half g) a=0 := by
  classical
  simp [lphi,kineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply]

theorem kinetic_p_expansion (half : K) (g : ι → ι → K) (a : F) (rho : ι) :
    p (kineticLagrangian half g) a rho = C half *
      ((∑ nu, C (g rho nu)*v a nu) + (∑ mu, C (g mu rho)*v a mu)) := by
  classical
  have hd : pderiv (.inr (.inl (a,rho))) (kineticLagrangian half g) =
      C half * ((∑ nu, C (g rho nu)*X (.inr (.inl (a,nu)))) +
        (∑ mu, C (g mu rho)*X (.inr (.inl (a,mu))))) := by
    simp [kineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply,
      Finset.sum_add_distrib,mul_comm,ite_and]
  rw [p,hd]
  simp only [map_mul,map_add,map_sum,embed_C,embed_X,lowJet]

theorem kinetic_p (half : K) (hhalf : 2*half=1) (g : ι → ι → K)
    (hg : ∀ mu nu, g mu nu=g nu mu) (a : F) (mu : ι) :
    p (kineticLagrangian half g) a mu = ∑ nu, C (g mu nu)*v a nu := by
  rw [kinetic_p_expansion]
  have hs : (∑ nu, C (g nu mu)*v a nu) = ∑ nu, C (g mu nu)*v a nu := by
    apply Finset.sum_congr rfl
    intro nu _
    rw [hg nu mu]
  rw [hs,half_double half hhalf]

/-- Standard scalar kinetic Euler, calculated by actual pderiv and total D. -/
theorem actual_kinetic_Euler (half : K) (hhalf : 2*half=1) (g : ι → ι → K)
    (hg : ∀ mu nu, g mu nu=g nu mu) (a : F) :
    euler half (kineticLagrangian half g) a = -∑ mu, ∑ nu, C (g mu nu)*w a mu nu := by
  simp only [euler,kinetic_lphi,momentum,kinetic_q,map_zero,Finset.sum_const_zero,sub_zero,
    kinetic_p half hhalf g hg,map_sum,total_mul,derivation_C,zero_mul,zero_add,total_v,zero_sub]

theorem Euler_add (half : K) (L0 L1 : L) (a : F) :
    euler half (L0+L1) a=euler half L0 a+euler half L1 a := by
  simp only [euler,lphi,momentum,p,q,rawQ,map_add,map_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add]
  ring

def kineticChannel (g : ι → ι → K) (omega : ι → P → K) (d : P →₀ ℕ) : K :=
  -∑ mu, ∑ nu, g mu nu*momentumWeight (omega mu) d*momentumWeight (omega nu) d

/-- Literal Fourier mode coefficient of the actual kinetic Euler. -/
theorem actual_kinetic_channel (half : K) (hhalf : 2*half=1) (g : ι → ι → K)
    (hg : ∀ mu nu, g mu nu=g nu mu) (omega : ι → P → K) (x : F → Pos)
    (a : F) (d : P →₀ ℕ) :
    actualEulerCoefficient half (kineticLagrangian half g) omega x a d =
      kineticChannel g omega d * (x a).coeff d := by
  rw [actualEulerCoefficient,actual_kinetic_Euler half hhalf g hg]
  have hneg (f : Pos) : (-f).coeff d= -f.coeff d := by rfl
  have hsum (f : ι → Pos) : (∑ mu, f mu).coeff d=∑ mu, (f mu).coeff d := coeff_sum _ _ _
  simp only [modeEvaluation,map_neg,map_sum,map_mul,eval₂Hom_C,
    hneg,hsum,coeff_C_mul,w,
    eval₂Hom_X',coefficient_modeJetValue,jetMultiplier_add,jetMultiplier_single,pow_one,
    kineticChannel,neg_mul,Finset.sum_mul]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro nu _
  ring

theorem actual_Euler_coefficient_decomposition (half : K) (hhalf : 2*half=1)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu)
    (Lint : L) (omega : ι → P → K) (x : F → Pos) (a : F) (d : P →₀ ℕ) :
    actualEulerCoefficient half (kineticLagrangian half g+Lint) omega x a d =
      kineticChannel g omega d*(x a).coeff d + actualEulerCoefficient half Lint omega x a d := by
  simp only [actualEulerCoefficient,Euler_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact congrArg (fun z => z+actualEulerCoefficient half Lint omega x a d)
    (actual_kinetic_channel half hhalf g hg omega x a d)

/-- A symmetric species pairing specified by an involution.  Matrix entries
use `swap (a,b)=(b,a)`, hence this is the literal trace kinetic action. -/
def pairedKineticLagrangian (half : K) (g : ι → ι → K) (swap : F → F) : L :=
  C half * ∑ a, ∑ mu, ∑ nu, C (g mu nu) *
    X (.inr (.inl (a,mu))) * X (.inr (.inl (swap a,nu)))

theorem paired_kinetic_rawQ (half : K) (g : ι → ι → K) (swap : F → F)
    (a : F) (mu nu : ι) : rawQ (pairedKineticLagrangian half g swap) a mu nu=0 := by
  classical
  simp [rawQ,pairedKineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply]

theorem paired_kinetic_q (half : K) (g : ι → ι → K) (swap : F → F)
    (a : F) (mu nu : ι) : q half (pairedKineticLagrangian half g swap) a mu nu=0 := by
  simp only [q,paired_kinetic_rawQ,zero_add,mul_zero]

theorem paired_kinetic_lphi (half : K) (g : ι → ι → K) (swap : F → F)
    (a : F) : lphi (pairedKineticLagrangian half g swap) a=0 := by
  classical
  simp [lphi,pairedKineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply]

theorem paired_kinetic_p (half : K) (hhalf : 2*half=1) (g : ι → ι → K)
    (hg : ∀ mu nu, g mu nu=g nu mu) (swap : F → F) (hinv : Function.Involutive swap)
    (a : F) (rho : ι) :
    p (pairedKineticLagrangian half g swap) a rho = ∑ nu, C (g rho nu)*v (swap a) nu := by
  classical
  have heq (b : F) : swap b=a ↔ b=swap a := by
    constructor
    · intro h
      simpa only [hinv b] using congrArg swap h
    · rintro rfl
      exact hinv a
  have hd : pderiv (.inr (.inl (a,rho))) (pairedKineticLagrangian half g swap) =
      C half * ((∑ nu, C (g rho nu)*X (.inr (.inl (swap a,nu)))) +
        (∑ mu, C (g mu rho)*X (.inr (.inl (swap a,mu))))) := by
    simp [pairedKineticLagrangian,pderiv_mul,pderiv_X,Pi.single_apply,
      Finset.sum_add_distrib,mul_comm,ite_and,heq]
  rw [p,hd]
  simp only [map_mul,map_add,map_sum,embed_C,embed_X,lowJet]
  have hs : (∑ nu, C (g nu rho)*v (swap a) nu) = ∑ nu, C (g rho nu)*v (swap a) nu := by
    apply Finset.sum_congr rfl
    intro nu _
    rw [hg nu rho]
  rw [hs,half_double half hhalf]

theorem actual_paired_kinetic_Euler (half : K) (hhalf : 2*half=1) (g : ι → ι → K)
    (hg : ∀ mu nu, g mu nu=g nu mu) (swap : F → F) (hinv : Function.Involutive swap)
    (a : F) :
    euler half (pairedKineticLagrangian half g swap) a =
      euler half (kineticLagrangian half g) (swap a) := by
  rw [actual_kinetic_Euler half hhalf g hg]
  simp only [euler,paired_kinetic_lphi,momentum,paired_kinetic_q,map_zero,
    Finset.sum_const_zero,sub_zero,paired_kinetic_p half hhalf g hg swap hinv,
    map_sum,total_mul,derivation_C,zero_mul,zero_add,total_v,zero_sub]

/-- Euler at the paired index is the root equation for the original species. -/
theorem actual_paired_Euler_coefficient_decomposition (half : K) (hhalf : 2*half=1)
    (g : ι → ι → K) (hg : ∀ mu nu, g mu nu=g nu mu)
    (swap : F → F) (hinv : Function.Involutive swap) (Lint : L)
    (omega : ι → P → K) (x : F → Pos) (a : F) (d : P →₀ ℕ) :
    actualEulerCoefficient half (pairedKineticLagrangian half g swap+Lint) omega x (swap a) d =
      kineticChannel g omega d*(x a).coeff d +
        actualEulerCoefficient half Lint omega x (swap a) d := by
  rw [actualEulerCoefficient,Euler_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    actual_paired_kinetic_Euler half hhalf g hg swap hinv,hinv]
  exact congrArg (fun z => z+actualEulerCoefficient half Lint omega x (swap a) d)
    (actual_kinetic_channel half hhalf g hg omega x a d)

end
end YMEYM.ActualKineticEuler20261014
