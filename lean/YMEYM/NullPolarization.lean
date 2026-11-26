import YMEYM.TwoMomentumGeometry

/-!
# Null-square tests determine a symmetric tensor up to its metric trace

Paper v1.14, Appendix D: testing a tensor with H=Q tensor Q for every null
Q suffices on the transverse traceless graviton space. The proof uses actual
null vectors e_i plus or minus sqrt(-1) e_j and constructs the metric change
from nondegeneracy. No finite matrix sample or spanning premise is assumed.
-/

namespace YMEYM.NullPolarization

noncomputable section

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def squareNorm (v : σ → K) : K := ∑ i, (v i)^2

omit [CharZero K] in
theorem squareNorm_eq_metric (v : σ → K) : squareNorm v = Matrix.toBilin' (1:Matrix σ σ K) v v := by
  simp [squareNorm,Matrix.toBilin'_apply,Matrix.one_apply,pow_two]

omit [CharZero K] in
theorem two_basis_value (H : Matrix σ σ K) (i j : σ) (c : K) :
    Matrix.toBilin' H (Pi.single i 1+c • Pi.single j 1) (Pi.single i 1+c • Pi.single j 1) =
      H i i+c*H i j+c*H j i+c^2*H j j := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Matrix.toBilin'_single]
  ring

omit [CharZero K] in
theorem two_basis_null {i j : σ} (hij : i≠j) (c : K) (hc : c^2 = -1) :
    squareNorm (Pi.single i 1+c • Pi.single j 1) = 0 := by
  rw [squareNorm_eq_metric,two_basis_value]
  simp [hij,Ne.symm hij,hc]

theorem null_tests_diagonal (H : Matrix σ σ K) (hs : ∀ i j, H i j=H j i)
    (c : K) (hc : c^2 = -1)
    (hH : ∀ v : σ → K, squareNorm v=0 → Matrix.toBilin' H v v=0)
    {i j : σ} (hij : i≠j) : H i j=0 ∧ H i i=H j j := by
  have hp := hH _ (two_basis_null hij c hc)
  have hm := hH _ (two_basis_null hij (-c) (by simpa using hc))
  rw [two_basis_value] at hp hm
  rw [hs j i,hc] at hp
  rw [hs j i,neg_sq,hc] at hm
  have hc0 : c≠0 := by intro h; simp [h] at hc
  have hx : (4*c)*H i j=0 := by linear_combination hp-hm
  have hz : H i j=0 := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hc0)
  refine ⟨hz,?_⟩
  rw [hz] at hp
  linear_combination hp

/-- All symmetric tensors annihilating null squares are scalar metric tensors.
The scalar is constructed from one diagonal entry. -/
theorem matrix_eq_scalar_metric [Nonempty σ] [IsAlgClosed K]
    (H : Matrix σ σ K) (hs : ∀ i j, H i j=H j i)
    (hH : ∀ v : σ → K, squareNorm v=0 → Matrix.toBilin' H v v=0) :
    ∃ a : K, H = a • (1:Matrix σ σ K) := by
  classical
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) two_pos
  let i₀ : σ := Classical.choice inferInstance
  refine ⟨H i₀ i₀,?_⟩
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=i₀
    · subst i
      simp
    · have hd := (null_tests_diagonal H hs c hc hH hi).2
      simpa using hd
  · have hz := (null_tests_diagonal H hs c hc hH hij).1
    simpa [Matrix.one_apply,hij] using hz

/-- Null-square testing therefore determines every traceless tensor pairing. -/
theorem traceless_pairing_zero [Nonempty σ] [IsAlgClosed K]
    (H : Matrix σ σ K) (hs : ∀ i j, H i j=H j i)
    (hH : ∀ v : σ → K, squareNorm v=0 → Matrix.toBilin' H v v=0)
    (T : σ → σ → K) (hT : Matrix.trace T=0) :
    (∑ i, ∑ j, H i j*T i j)=0 := by
  obtain ⟨a,rfl⟩ := matrix_eq_scalar_metric H hs hH
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← Finset.mul_sum]
  change a*Matrix.trace T=0
  rw [hT,mul_zero]

end

end YMEYM.NullPolarization

namespace YMEYM.NullPolarization

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem bilinear_eq_from_diagonal (B H : LinearMap.BilinForm K V)
    (hB : ∀ x y, B x y=B y x) (hH : ∀ x y, H x y=H y x)
    (a : K) (hd : ∀ x, H x x=a*B x x) (x y : V) : H x y=a*B x y := by
  have hp := hd (x+y)
  simp only [map_add,LinearMap.add_apply] at hp
  rw [hH y x,hB y x,hd x,hd y] at hp
  linear_combination (1/2:K)*hp

/-- Intrinsic form of null-square completeness for an arbitrary nondegenerate
metric. The coordinate equivalence is constructed from B, not assumed. -/
theorem form_eq_scalar_metric [FiniteDimensional K V] [IsAlgClosed K] [Invertible (2:K)]
    (B H : LinearMap.BilinForm K V)
    (hsB : ∀ x y, B x y=B y x) (hB : B.SeparatingLeft)
    (hsH : ∀ x y, H x y=H y x) (hD : 0<Module.finrank K V)
    (hH : ∀ v, B v v=0 → H v v=0) : ∃ a : K, H=a • B := by
  classical
  obtain ⟨e,he⟩ := TwoMomentumGeometry.transverse_isometry B hsB hB
  let F := H.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let M := LinearMap.BilinForm.toMatrix' F
  have hM : ∀ i j, M i j=M j i := by
    intro i j
    exact hsH (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))
  have hN : ∀ v, squareNorm v=0 → Matrix.toBilin' M v v=0 := by
    intro v hv
    rw [show M=LinearMap.BilinForm.toMatrix' F from rfl,Matrix.toBilin'_toMatrix']
    change H (e.symm v) (e.symm v)=0
    apply hH
    have hh := he (e.symm v)
    simp only [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm.trans hv
  let : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0,hD⟩⟩
  obtain ⟨a,ha⟩ := matrix_eq_scalar_metric M hM hN
  have hF : F=Matrix.toBilin' (a • (1:Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K)) := by
    rw [← ha]
    exact (Matrix.toBilin'_toMatrix' F).symm
  have hdiag : ∀ v, H v v=a*B v v := by
    intro v
    have hh := congrArg (fun F : LinearMap.BilinForm K (Fin (Module.finrank K V) → K) => F (e v) (e v)) hF
    change H (e.symm (e v)) (e.symm (e v)) = _ at hh
    simp only [LinearEquiv.symm_apply_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
    rw [← squareNorm_eq_metric] at hh
    exact hh.trans (congrArg (fun z : K => a*z) (he v))
  refine ⟨a,LinearMap.ext₂ fun x y => ?_⟩
  exact bilinear_eq_from_diagonal B H hsB hsH a hdiag x y

/-- For an actual nonzero null parent, Ward invariance and null-square tests
leave only the metric trace on its transverse space. The transverse complement
and its nondegeneracy are constructed from the parent and ambient metric. -/
theorem transverse_form_eq_scalar_metric [FiniteDimensional K V] [IsAlgClosed K] [Invertible (2:K)]
    (B H : LinearMap.BilinForm K V)
    (hsB : ∀ x y, B x y=B y x) (hB : B.SeparatingLeft)
    (hsH : ∀ x y, H x y=H y x) (k : V) (hk : k≠0) (hkk : B k k=0)
    (hD : 3≤Module.finrank K V) (hWard : ∀ v, H k v=0)
    (hNull : ∀ v, B k v=0 → B v v=0 → H v v=0) :
    ∃ a : K, ∀ x y, B k x=0 → B k y=0 → H x y=a*B x y := by
  obtain ⟨l,hkl,hll⟩ := WittCoordinates.exists_null_partner B hsB hB k hk hkk
  let T := WittCoordinates.transverse B k l
  have hT := WittCoordinates.transverse_separatingLeft B hsB hB k l hkk hll hkl
  have hd := WittCoordinates.finrank_transverse B hsB k l hkk hll hkl
  have hpos : 0<Module.finrank K T := by dsimp [T]; omega
  obtain ⟨a,ha⟩ := form_eq_scalar_metric (B.restrict T) (H.restrict T)
    (fun x y => hsB x y) hT (fun x y => hsH x y) hpos
    (fun v hv => hNull v v.property.1 hv)
  refine ⟨a,fun x y hx hy => ?_⟩
  let tx : T := ⟨WittCoordinates.transversePart B k l x,
    WittCoordinates.transversePart_mem B hsB k l hkk hll hkl x⟩
  let ty : T := ⟨WittCoordinates.transversePart B k l y,
    WittCoordinates.transversePart_mem B hsB k l hkk hll hkl y⟩
  have he := congrArg (fun F : LinearMap.BilinForm K T => F tx ty) ha
  change H tx ty=a*B tx ty at he
  have hBxk : B x k=0 := (hsB x k).trans hx
  have hHxk : H x k=0 := (hsH x k).trans (hWard x)
  simpa only [tx,ty,WittCoordinates.transversePart,hx,hy,zero_smul,sub_zero,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hWard,hkk,hBxk,hHxk,mul_zero,zero_sub,sub_self,sub_zero] using he

end

end YMEYM.NullPolarization
