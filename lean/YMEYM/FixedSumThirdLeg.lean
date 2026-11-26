import YMEYM.FixedSumPrime

/-!+# A third independent momentum replaces the transverse witness

Three distinct hard indices supply a nonzero quartic specialization even
with an empty transverse coordinate set. This proves actual primeness in
four dimensions once at least four cut momenta are present.
-/

namespace YMEYM.FixedSumThirdLeg
set_option autoImplicit false
noncomputable section
open MvPolynomial YMEYM.FixedSumGroebner YMEYM.FixedSumMetricBridge
  YMEYM.FixedSumPrimeSetup YMEYM.FixedSumPrimeIrreducible YMEYM.WittLocalization

variable {K ι δ : Type*} [Field K] [CharZero K]
variable [Fintype ι] [LinearOrder ι] [Fintype δ] [LinearOrder δ]

def witness (i₀ i₂ : ι) (k : Coord δ → K) (x : Var ι δ) : Polynomial K :=
  if x.2 = Sum.inl 2 then (if x.1 = i₀ then Polynomial.X else 1)
  else if x.2 = Sum.inl 1 then
    (if x.1 = i₀ then Polynomial.X else if x.1 = i₂ then Polynomial.C (k (Sum.inl 1)) - Polynomial.X else 0)
  else if x = (i₂,Sum.inl 0) then Polynomial.X else 0

theorem witness_r (i₀ i₂ : ι) (k : Coord δ → K) (j : ι) :
    witness i₀ i₂ k (j,Sum.inl 2) = if j=i₀ then Polynomial.X else 1 := by simp [witness]

theorem witness_u (i₀ i₂ : ι) (k : Coord δ → K) (j : ι) :
    witness i₀ i₂ k (j,Sum.inl 0) = if j=i₂ then Polynomial.X else 0 := by simp [witness]

theorem witness_v (i₀ i₂ : ι) (k : Coord δ → K) (j : ι) :
    witness i₀ i₂ k (j,Sum.inl 1) =
      if j=i₀ then Polynomial.X else if j=i₂ then Polynomial.C (k (Sum.inl 1))-Polynomial.X else 0 := by simp [witness]

theorem witness_z (i₀ i₂ : ι) (k : Coord δ → K) (j : ι) (a : δ) :
    witness i₀ i₂ k (j,Sum.inr a) = 0 := by simp [witness]

theorem witness_tprod (i₀ i₂ : ι) (k : Coord δ → K) :
    aeval (witness i₀ i₂ k) (FixedSumPrimeSetup.tprod (K:=K) (ι:=ι) (δ:=δ)) = Polynomial.X := by
  simp only [FixedSumPrimeSetup.tprod,map_prod,r,aeval_X,witness_r]
  rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => Polynomial.X),if_pos (Finset.mem_univ _)]

theorem witness_tpart (i₀ i₂ j : ι) (hj : i₀≠j) (k : Coord δ → K) :
    aeval (witness i₀ i₂ k) (tpart (K:=K) (δ:=δ) j) = Polynomial.X := by
  simp only [tpart,map_prod,r,aeval_X,witness_r]
  rw [Finset.prod_ite_eq' (Finset.univ.erase j) i₀ (fun _ => Polynomial.X),
    if_pos (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]

theorem witness_Hc (i₀ i₂ : ι) (k : Coord δ → K) :
    ∃ c:K, aeval (witness i₀ i₂ k) (Hc (ι:=ι) k) = Polynomial.X + Polynomial.C c := by
  simp only [Hc,map_sub,map_sum,r,aeval_X,aeval_C,witness_r,Polynomial.algebraMap_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),if_pos rfl]
  refine ⟨((Finset.univ.erase i₀).card:K)-k (Sum.inl 2),?_⟩
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,map_sub,map_natCast]
  ring

theorem witness_Vs (i₀ i₂ : ι) (h02 : i₀≠i₂) (k : Coord δ → K) :
    aeval (witness i₀ i₂ k) (Vs (K:=K) (ι:=ι) (δ:=δ)) = Polynomial.C (k (Sum.inl 1)) := by
  simp only [Vs,map_sum,v,aeval_X,witness_v]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),if_pos rfl]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)]
  rw [Finset.sum_ite_eq' (Finset.univ.erase i₀) i₂,
      if_pos (Finset.mem_erase.mpr ⟨h02.symm,Finset.mem_univ _⟩)]
  ring

theorem witness_ell (i₀ i₁ i₂ : ι) (h01 : i₀≠i₁) (h02 : i₀≠i₂) (h12 : i₁≠i₂)
    (k : Coord δ → K) : aeval (witness i₀ i₂ k) (ell (K:=K) (δ:=δ) i₁ k) = 0 := by
  simp only [ell,map_sub,map_mul,witness_Vs i₀ i₂ h02,r,v,aeval_X,aeval_C,
    witness_r,witness_v,Polynomial.algebraMap_eq,if_neg h01.symm,if_neg h12]
  ring

theorem witness_gp (i₀ i₂ : ι) (h02 : i₀≠i₂) (k : Coord δ → K) (j : ι) :
    aeval (witness i₀ i₂ k) (gp (K:=K) (δ:=δ) j) =
      if j=i₂ then Polynomial.X*(Polynomial.C (k (Sum.inl 1))-Polynomial.X) else 0 := by
  by_cases hj:j=i₂
  · subst j; simp [gp,u,v,z,witness_u,witness_v,witness_z,h02.symm]
  · simp [gp,u,v,z,witness_u,witness_v,witness_z,hj]

theorem witness_H0er (i₀ i₁ i₂ : ι) (h02 : i₀≠i₂) (k : Coord δ → K) :
    ∃ c d:K, aeval (witness i₀ i₂ k) (H0er (K:=K) (δ:=δ) i₁ k) =
      -(Polynomial.X+Polynomial.C c)*Polynomial.C (k (Sum.inl 3)) + Polynomial.C d := by
  obtain ⟨c,hc⟩ := witness_Hc i₀ i₂ k
  have hR : aeval (witness i₀ i₂ k) (∑ i:ι,r (K:=K) (δ:=δ) i) =
      Polynomial.X+Polynomial.C c+Polynomial.C (k (Sum.inl 2)) := by
    simp only [Hc,map_sub,aeval_C,Polynomial.algebraMap_eq] at hc
    linear_combination hc
  refine ⟨c,(1/2:K)*∑ a:δ,(k (Sum.inr a))^2,?_⟩
  simp only [H0er,map_add,map_sub,map_mul,map_sum,map_pow,aeval_C,Polynomial.algebraMap_eq,
    witness_Vs i₀ i₂ h02,hR,z,aeval_X,witness_z,Finset.sum_const_zero,
    sub_self,mul_zero,zero_add,sub_zero,map_mul,map_sum,map_pow]
  ring

theorem witness_bP_coeff (i₀ i₁ i₂ : ι) (h02 : i₀≠i₂) (h12 : i₁≠i₂)
    (k : Coord δ → K) : (aeval (witness i₀ i₂ k) (bP (K:=K) (δ:=δ) i₁ k)).coeff 4 = 1 := by
  obtain ⟨c,hc⟩ := witness_Hc i₀ i₂ k
  have hmid : aeval (witness i₀ i₂ k)
      (∑ j ∈ Finset.univ.erase i₁,tpart j * Hc k * gp (K:=K) (δ:=δ) j) =
      Polynomial.X*(Polynomial.X+Polynomial.C c)*(Polynomial.X*(Polynomial.C (k (Sum.inl 1))-Polynomial.X)) := by
    rw [map_sum,Finset.sum_eq_single i₂]
    · rw [map_mul,map_mul,witness_tpart i₀ i₂ i₂ h02,hc,witness_gp i₀ i₂ h02]
      simp
    · intro j _ hj
      rw [map_mul,witness_gp i₀ i₂ h02,if_neg hj,mul_zero]
    · intro hi
      exact absurd (Finset.mem_erase.mpr ⟨h12.symm,Finset.mem_univ _⟩) hi
  have hz : aeval (witness i₀ i₂ k) (∑ a:δ,z (K:=K) i₁ a * z i₁ a) = 0 := by
    simp [z,witness_z]
  simp only [bP,map_sub,map_mul,witness_tprod,hmid,aeval_C,
    Polynomial.algebraMap_eq,hz,mul_zero,sub_zero]
  rw [Polynomial.coeff_sub]
  have hlow : (Polynomial.X * aeval (witness i₀ i₂ k) (H0er (K:=K) (δ:=δ) i₁ k)).coeff 4 = 0 := by
    obtain ⟨e,d,hd⟩ := witness_H0er i₀ i₁ i₂ h02 k
    rw [hd]
    have hp : (Polynomial.X * (-(Polynomial.X+Polynomial.C e)*Polynomial.C (k (Sum.inl 3)) + Polynomial.C d) : Polynomial K) =
        -Polynomial.C (k (Sum.inl 3))*Polynomial.X^2 +
        Polynomial.C (d-e*k (Sum.inl 3))*Polynomial.X := by
      simp only [map_sub,map_mul]
      ring
    rw [hp]
    simp [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  have hhigh : (Polynomial.X*(Polynomial.X+Polynomial.C c)*
        (Polynomial.X*(Polynomial.C (k (Sum.inl 1))-Polynomial.X)) : Polynomial K) =
      -Polynomial.X^4 + Polynomial.C (k (Sum.inl 1)-c)*Polynomial.X^3 +
        Polynomial.C (c*k (Sum.inl 1))*Polynomial.X^2 := by
    simp only [map_sub,map_mul]
    ring
  rw [hlow,hhigh]
  simp only [Polynomial.coeff_add,Polynomial.coeff_neg,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  norm_num

theorem ell_not_dvd_bP (i₀ i₁ i₂ : ι) (h01 : i₀≠i₁) (h02 : i₀≠i₂) (h12 : i₁≠i₂)
    (k : Coord δ → K) : ¬ ell (K:=K) (δ:=δ) i₁ k ∣ bP i₁ k := by
  refine not_dvd_of_aeval (witness i₀ i₂ k) (witness_ell i₀ i₁ i₂ h01 h02 h12 k) ?_
  intro hz
  have h := witness_bP_coeff i₀ i₁ i₂ h02 h12 k
  rw [hz,Polynomial.coeff_zero] at h
  exact zero_ne_one h

theorem hpp_irreducible (i₀ i₁ i₂ : ι) (h01 : i₀≠i₁) (h02 : i₀≠i₂) (h12 : i₁≠i₂)
    (k : Coord δ → K) : Irreducible (hpp (K:=K) (ι:=ι) (δ:=δ) k) := by
  rw [hpp_eq i₁ k]
  refine irreducible_of_linear _ _ _ (aP_free i₁ k) (bP_free i₁ k) (aP_ne_zero i₀ i₁ h01 k) ?_
  refine coprime_of_irreducible_factors _ _ (aP_ne_zero i₀ i₁ h01 k) fun q hq hqa hqb => ?_
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rw [aP_eq] at hqa
  rcases hqp.dvd_or_dvd hqa with h | h
  · unfold tpart at h
    obtain ⟨l,hl,hql⟩ := (Prime.dvd_finsetProd_iff hqp _).mp h
    have he : Associated q (r (K:=K) (δ:=δ) l) := hq.associated_of_dvd X_prime.irreducible hql
    exact r_not_dvd_bP l i₁ (Finset.mem_erase.mp hl).1 k ((he.dvd_iff_dvd_left).mp hqb)
  · have he : Associated q (ell (K:=K) (δ:=δ) i₁ k) :=
      hq.associated_of_dvd (ell_irreducible i₀ i₁ h01 k) h
    exact ell_not_dvd_bP i₀ i₁ i₂ h01 h02 h12 k ((he.dvd_iff_dvd_left).mp hqb)

/-- Three independent hard legs suffice, even with no transverse coordinate.
The total momentum is arbitrary, including zero. -/
theorem actual_ideal_isPrime (i₀ i₁ i₂ : ι) (h01 : i₀≠i₁) (h02 : i₀≠i₂) (h12 : i₁≠i₂)
    (k : Coord δ → K) : (FixedSumJacobian.ideal (ι:=ι) FixedSumMetricBridge.metric k).IsPrime := by
  rw [original_ideal_eq]
  exact shellIdeal_isPrime_of_prime i₀ i₁ h01 k
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpp_irreducible i₀ i₁ i₂ h01 h02 h12 k))
    (hpp_not_dvd_r i₀ i₁ h01 k)

omit [Field K] [CharZero K] [Fintype δ] [LinearOrder δ] in
theorem exists_three (ha : 3 ≤ Fintype.card ι) :
    ∃ i₀ i₁ i₂ : ι, i₀≠i₁ ∧ i₀≠i₂ ∧ i₁≠i₂ := by
  let e : Fin 3 → ι := fun x => (Fintype.equivFin ι).symm ⟨x.val,by omega⟩
  have he : Function.Injective e := by
    intro x y h
    have hv := (Fintype.equivFin ι).symm.injective h
    apply Fin.ext
    exact congrArg (fun j : Fin (Fintype.card ι) => j.val) hv
  refine ⟨e 0,e 1,e 2,?_,?_,?_⟩
  · exact fun h => (by decide : (0:Fin 3)≠1) (he h)
  · exact fun h => (by decide : (0:Fin 3)≠2) (he h)
  · exact fun h => (by decide : (1:Fin 3)≠2) (he h)

theorem actual_ideal_isPrime_of_card (ha : 4 ≤ Fintype.card ι + 1) (k : Coord δ → K) :
    (FixedSumJacobian.ideal (ι:=ι) FixedSumMetricBridge.metric k).IsPrime := by
  obtain ⟨i₀,i₁,i₂,h01,h02,h12⟩ := exists_three (by omega : 3≤Fintype.card ι)
  exact actual_ideal_isPrime i₀ i₁ i₂ h01 h02 h12 k

end
end YMEYM.FixedSumThirdLeg
