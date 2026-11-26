import YMEYM.CayleyEvenDensity20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyEulerDescent20261014.lean`.
Original SHA-256 `eaba706db1c8db2159cc0309d699e6ca73007908950787d3c9ecf83540eb69c5`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators

namespace YMEYM.CayleyEulerDescent20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyEvenDensity20261014

noncomputable section

section Index

variable {ι : Type*}

def singleIndex (mu : ι) : ι →₀ ℕ := Finsupp.single mu 1

def secondIndex (mu nu : ι) : ι →₀ ℕ := singleIndex mu+singleIndex nu

theorem singleIndex_def (mu : ι) : singleIndex mu=Finsupp.single mu 1 := rfl

theorem secondIndex_def (mu nu : ι) : secondIndex mu nu=singleIndex mu+singleIndex nu := rfl

theorem singleIndex_ne_zero (mu : ι) : singleIndex mu ≠ 0 := by
  simp [singleIndex]

theorem singleIndex_injective : Function.Injective (singleIndex (ι := ι)) :=
  Finsupp.single_left_injective (by decide : (1 : ℕ)≠0)

theorem secondIndex_ne_zero (mu nu : ι) : secondIndex mu nu ≠ 0 := by
  classical
  intro h
  have he := congrArg (fun f : ι →₀ ℕ => f mu) h
  simp [secondIndex,singleIndex,Finsupp.single_apply] at he

theorem secondIndex_ne_single (mu nu rho : ι) : secondIndex mu nu ≠ singleIndex rho := by
  classical
  intro h
  by_cases hr : rho=mu
  · subst rho
    have he := congrArg (fun f : ι →₀ ℕ => f nu) h
    simp only [secondIndex,singleIndex,Finsupp.add_apply,Finsupp.single_apply] at he
    split_ifs at he
    all_goals omega
  · have he := congrArg (fun f : ι →₀ ℕ => f mu) h
    simp [secondIndex,singleIndex,Finsupp.single_apply,hr] at he

theorem secondIndex_eq_iff (mu nu rho sigma : ι) :
    secondIndex mu nu=secondIndex rho sigma ↔
      (mu=rho ∧ nu=sigma) ∨ (mu=sigma ∧ nu=rho) := by
  classical
  constructor
  · intro h
    have hm : mu=rho ∨ mu=sigma := by
      by_contra hn
      push Not at hn
      have he := congrArg (fun f : ι →₀ ℕ => f mu) h
      simp [secondIndex,singleIndex,Finsupp.single_apply,hn.1,hn.2] at he
    rcases hm with hmr|hms
    · subst rho
      have hs : singleIndex nu=singleIndex sigma := add_left_cancel h
      exact Or.inl ⟨rfl,singleIndex_injective hs⟩
    · subst sigma
      have hs : singleIndex nu=singleIndex rho := by
        apply add_left_cancel (a := singleIndex mu)
        simpa only [secondIndex,add_comm] using h
      exact Or.inr ⟨rfl,singleIndex_injective hs⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact add_comm _ _

end Index

section Pullback

variable {R A ι : Type*} [CommRing R]

local instance : DecidableEq A := Classical.decEq A

local instance : DecidableEq ι := Classical.decEq ι

theorem phi_partial_lowJet (a : A) (x : LowVar A ι) :
    pderiv (a,(0 : ι →₀ ℕ)) (lowJet (R := R) x)=
      if x=Sum.inl a then 1 else 0 := by
  classical
  rcases x with b|⟨b,mu⟩|⟨b,mu,nu⟩
  · simp [lowJet,phi,pderiv_X,Pi.single_apply,eq_comm]
  · simp [lowJet,v,pderiv_X,← singleIndex_def,singleIndex_ne_zero]
  · simp [lowJet,w,pderiv_X,← singleIndex_def,← secondIndex_def,secondIndex_ne_zero]

theorem first_partial_lowJet (a : A) (mu : ι) (x : LowVar A ι) :
    pderiv (a,singleIndex mu) (lowJet (R := R) x)=
      if x=Sum.inr (Sum.inl (a,mu)) then 1 else 0 := by
  classical
  rcases x with b|⟨b,nu⟩|⟨b,nu,rho⟩
  · simp [lowJet,phi,pderiv_X,singleIndex_ne_zero]
  · simp [lowJet,v,pderiv_X,Pi.single_apply,← singleIndex_def,singleIndex_injective.eq_iff,eq_comm]
  · simp [lowJet,w,pderiv_X,← singleIndex_def,← secondIndex_def,secondIndex_ne_single]

theorem second_partial_lowJet (a : A) (mu nu : ι) (x : LowVar A ι) :
    pderiv (a,secondIndex mu nu) (lowJet (R := R) x)=
      if x=Sum.inr (Sum.inr (a,mu,nu)) ∨ x=Sum.inr (Sum.inr (a,nu,mu)) then 1 else 0 := by
  classical
  rcases x with b|⟨b,rho⟩|⟨b,rho,sigma⟩
  · simp [lowJet,phi,pderiv_X,secondIndex_ne_zero]
  · simp [lowJet,v,pderiv_X,← singleIndex_def,secondIndex_ne_single,ne_comm]
  · simp only [lowJet,w,pderiv_X,Pi.single_apply,Prod.mk.injEq,
      ← singleIndex_def,← secondIndex_def,secondIndex_eq_iff,Sum.inr.injEq]
    congr 1
    aesop

theorem embedded_unique_partial (x : LowVar A ι) (j : JetVar A ι)
    (hj : ∀ y : LowVar A ι, pderiv j (lowJet (R := R) y)=if y=x then 1 else 0)
    (L : Low (R := R) (A := A) (ι := ι)) :
    embed (pderiv x L)=pderiv j (embed L) := by
  classical
  induction L using MvPolynomial.induction_on with
  | C r => simp
  | add f h hf hh => simp only [map_add,hf,hh]
  | mul_X f y hf =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,embed_X,hf,hj,
      pderiv_X,Pi.single_apply]
    split_ifs <;> simp

theorem actual_lphi_partial (L : Low (R := R) (A := A) (ι := ι)) (a : A) :
    lphi L a=pderiv (a,(0 : ι →₀ ℕ)) (embed L) :=
  embedded_unique_partial (.inl a) _ (phi_partial_lowJet a) L

theorem actual_p_partial (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu : ι) :
    p L a mu=pderiv (a,singleIndex mu) (embed L) :=
  embedded_unique_partial (.inr (.inl (a,mu))) _ (first_partial_lowJet a mu) L

def secondWeight (half : R) (mu nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  if mu=nu then 1 else C half

theorem second_weighted_partial_lowJet (half : R) (hhalf : 2*half=1)
    (a : A) (mu nu : ι) (x : LowVar A ι) :
    secondWeight (A := A) half mu nu * pderiv (a,secondIndex mu nu) (lowJet (R := R) x)=
      C half * ((if x=Sum.inr (Sum.inr (a,mu,nu)) then 1 else 0)+
        (if x=Sum.inr (Sum.inr (a,nu,mu)) then 1 else 0)) := by
  classical
  rw [second_partial_lowJet]
  by_cases hmn : mu=nu
  · subst nu
    simp only [secondWeight,ite_true,one_mul,or_self]
    exact (half_double half hhalf _).symm
  · have hs : (Sum.inr (Sum.inr (a,mu,nu)) : LowVar A ι)≠Sum.inr (Sum.inr (a,nu,mu)) := by
      intro h
      simp only [Sum.inr.injEq,Prod.mk.injEq] at h
      exact hmn h.2.1
    simp only [secondWeight,ite_eq_right hmn]
    by_cases hx : x=Sum.inr (Sum.inr (a,mu,nu))
    · have hy : x≠Sum.inr (Sum.inr (a,nu,mu)) := by intro h; exact hs (hx.symm.trans h)
      simp [hx,hmn]
    · by_cases hy : x=Sum.inr (Sum.inr (a,nu,mu)) <;> simp [hx,hy,hmn]

theorem q_add (half : R) (f h : Low (R := R) (A := A) (ι := ι)) (a : A) (mu nu : ι) :
    q half (f+h) a mu nu=q half f a mu nu+q half h a mu nu := by
  simp only [q,rawQ,map_add]
  ring1

theorem q_mul_X (half : R) (f : Low (R := R) (A := A) (ι := ι))
    (x : LowVar A ι) (a : A) (mu nu : ι) :
    q half (f*X x) a mu nu=q half f a mu nu*lowJet x+embed f*q half (X x) a mu nu := by
  simp only [q,rawQ,Derivation.leibniz,smul_eq_mul,map_add,map_mul,embed_X]
  ring1

theorem q_X_partial (half : R) (hhalf : 2*half=1) (a : A) (mu nu : ι) (x : LowVar A ι) :
    q half (X x) a mu nu=secondWeight (A := A) half mu nu*
      pderiv (a,secondIndex mu nu) (lowJet (R := R) x) := by
  classical
  rw [second_weighted_partial_lowJet half hhalf]
  simp only [q,rawQ,pderiv_X,Pi.single_apply]
  split_ifs <;> simp

theorem actual_q_partial (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu nu : ι) :
    q half L a mu nu=secondWeight (A := A) half mu nu*
      pderiv (a,secondIndex mu nu) (embed L) := by
  classical
  induction L using MvPolynomial.induction_on with
  | C r => simp [q,rawQ]
  | add f h hf hh =>
    rw [q_add,map_add,map_add,hf,hh,mul_add]
  | mul_X f x hf =>
    rw [q_mul_X,map_mul,embed_X,Derivation.leibniz,smul_eq_mul,hf,q_X_partial half hhalf]
    ring1

variable [Fintype ι]

def descendedMomentum (half : R) (J : Jet (R := R) (A := A) (ι := ι)) (a : A) (mu : ι) :
    Jet (R := R) (A := A) (ι := ι) :=
  pderiv (a,singleIndex mu) J - ∑ rho, total rho
    (secondWeight (A := A) half mu rho*pderiv (a,secondIndex mu rho) J)

def descendedEuler (half : R) (J : Jet (R := R) (A := A) (ι := ι)) (a : A) :
    Jet (R := R) (A := A) (ι := ι) :=
  pderiv (a,(0 : ι →₀ ℕ)) J - ∑ mu, total mu (descendedMomentum half J a mu)

theorem actual_euler_factorization (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (a : A) :
    euler half L a=descendedEuler half (embed L) a := by
  simp only [euler,momentum,descendedEuler,descendedMomentum,
    actual_lphi_partial,actual_p_partial,actual_q_partial half hhalf]

end Pullback

section ActualCayley

end ActualCayley

end

end YMEYM.CayleyEulerDescent20261014

