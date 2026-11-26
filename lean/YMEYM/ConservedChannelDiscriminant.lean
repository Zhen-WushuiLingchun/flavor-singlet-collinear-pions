import YMEYM.ConservedChannel

/-!
# Nonzero channel discriminants on the conservation kernel

The input is a finite family of null momenta and a channel whose complement
spans the momentum space. A nonnull channel sum has a nonzero pairing with
one of its constituent momenta. The complement can compensate that momentum,
giving a conserved coefficient vector with nonzero channel discriminant.

This is an all-length kinematic lemma. It does not assert mutual separation
of distinct channels or the existence of the complete 031 ShiftWitness.
-/
set_option autoImplicit false
namespace YMEYM.ConservedChannelDiscriminant
noncomputable section

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finitely many quadratic forms with individual nonzero witnesses admit one
common nonzero witness. The proof interpolates within the same vector space. -/
theorem exists_common_bilinear_nonzero [Infinite K] {J : Type*} [Fintype J]
    (g : J → LinearMap.BilinForm K V) (hne : ∀ j, ∃ v, g j v v ≠ 0) :
    ∃ v, ∀ j, g j v v ≠ 0 := by
  classical
  suffices key : ∀ S : Finset J, ∃ v, ∀ j ∈ S, g j v v ≠ 0 by
    obtain ⟨v, hv⟩ := key Finset.univ
    exact ⟨v, fun j => hv j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := hne j
    let Q : {k // k ∈ insert j S} → Polynomial K := fun k =>
      ConservedChannel.channelPolynomial (g k) u (v-u)
    have hQ : ∀ k, Q k ≠ 0 := by
      intro k hz
      rcases Finset.mem_insert.mp k.property with hk | hk
      · have he := congrArg (fun q : Polynomial K => q.eval 1) hz
        have hh : (Q k).eval 1 = g k v v := by
          change (ConservedChannel.channelPolynomial (g k) u (v-u)).eval 1 = _
          rw [ConservedChannel.eval_channelPolynomial]
          simp
        rw [hh, Polynomial.eval_zero, hk] at he
        exact hv he
      · exact ConservedChannel.channelPolynomial_ne_zero (g k) u (v-u) (hu k hk) hz
    obtain ⟨t, ht⟩ := ConservedChannel.common_nonroot Q hQ
    refine ⟨u+t • (v-u), ?_⟩
    intro k hk
    simpa only [Q, ConservedChannel.eval_channelPolynomial] using ht ⟨k, hk⟩

def channelSum (p : I → V) (S : Finset I) : V := ∑ i ∈ S, p i

def weightedChannel (p : I → V) (S : Finset I) (a : I → K) : V :=
  ∑ i ∈ S, a i • p i

def discriminant (g : LinearMap.BilinForm K V) (u v : V) : K :=
  (g u v + g v u)^2 - 4 * g u u * g v v

def discriminantForm (g : LinearMap.BilinForm K V) (u : V) :
    LinearMap.BilinForm K V :=
  LinearMap.mk₂ K
    (fun v w => (g u v+g v u)*(g u w+g w u)-4*g u u*g v w)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem discriminantForm_self (g : LinearMap.BilinForm K V) (u v : V) :
    discriminantForm g u v v = discriminant g u v := by
  simp only [discriminantForm, LinearMap.mk₂_apply, discriminant, pow_two]

def channelMap (p : I → V) (S : Finset I) : (I → K) →ₗ[K] V where
  toFun := weightedChannel p S
  map_add' a b := by
    simp [weightedChannel, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [weightedChannel, mul_smul, Finset.smul_sum]

def squareForm (f : V →ₗ[K] K) : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K (fun v w => f v * f w)
    (by intros; simp [add_mul])
    (by intros; simp [mul_assoc])
    (by intros; simp [mul_add])
    (by intros; simp [mul_left_comm])

theorem exists_common_quadratic_linear [Infinite K]
    {J T : Type*} [Fintype J] [Fintype T]
    (g : J → LinearMap.BilinForm K V) (f : T → V →ₗ[K] K)
    (hg : ∀ j, ∃ v, g j v v ≠ 0) (hf : ∀ i, ∃ v, f i v ≠ 0) :
    ∃ v, (∀ j, g j v v ≠ 0) ∧ (∀ i, f i v ≠ 0) := by
  let Q : J ⊕ T → LinearMap.BilinForm K V := Sum.elim g (fun i => squareForm (f i))
  have hQ : ∀ x, ∃ v, Q x v v ≠ 0 := by
    rintro (j | i)
    · exact hg j
    · obtain ⟨v, hv⟩ := hf i
      exact ⟨v, mul_ne_zero hv hv⟩
  obtain ⟨v, hv⟩ := exists_common_bilinear_nonzero Q hQ
  refine ⟨v, fun j => hv (Sum.inl j), ?_⟩
  intro i hi
  have hh := hv (Sum.inr i)
  change f i v * f i v ≠ 0 at hh
  exact hh (by rw [hi, zero_mul])

/-- This is exactly the discriminant of the literal affine channel polynomial. -/
theorem discriminant_coefficients (g : LinearMap.BilinForm K V) (u v : V) :
    discriminant g u v =
      (ConservedChannel.channelPolynomial g u v).coeff 1 ^ 2 -
        4 * (ConservedChannel.channelPolynomial g u v).coeff 0 *
          (ConservedChannel.channelPolynomial g u v).coeff 2 := by
  simp [discriminant, ConservedChannel.channelPolynomial]

/-- A nonzero discriminant excludes a multiple finite root of the actual
quadratic channel, including when its quadratic coefficient vanishes. -/
theorem derivative_ne_zero_at_root (g : LinearMap.BilinForm K V) (u v : V)
    (hd : discriminant g u v ≠ 0) (r : K)
    (hr : (ConservedChannel.channelPolynomial g u v).eval r = 0) :
    (ConservedChannel.channelPolynomial g u v).derivative.eval r ≠ 0 := by
  intro hder
  have h0 : g v v*r^2+(g u v+g v u)*r+g u u = 0 := by
    simpa [ConservedChannel.channelPolynomial] using hr
  have h1 : 2*g v v*r+(g u v+g v u) = 0 := by
    simp only [ConservedChannel.channelPolynomial, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_sq, Polynomial.derivative_C_mul_X,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, add_zero] at hder
    convert hder using 1
    ring
  apply hd
  dsimp [discriminant]
  linear_combination (2*g v v*r+(g u v+g v u))*h1-4*g v v*h0

omit [Fintype I] [DecidableEq I] in
theorem exists_pairing_ne_zero (g : LinearMap.BilinForm K V) (p : I → V)
    (S : Finset I) (hreg : g (channelSum p S) (channelSum p S) ≠ 0) :
    ∃ i ∈ S, g (channelSum p S) (p i) ≠ 0 := by
  by_contra h
  push Not at h
  apply hreg
  change g (channelSum p S) (∑ i ∈ S, p i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi => h i hi)

/-- A momentum supported inside the channel can be balanced entirely outside it. -/
theorem exists_conserved_single_channel (p : I → V) (S : Finset I)
    (hspan : Submodule.span K (p '' {i | i ∉ S}) = ⊤)
    (i : I) (hi : i ∈ S) :
    ∃ a : I → K, (∑ j, a j • p j = 0) ∧ weightedChannel p S a = p i := by
  have hpi : p i ∈ Submodule.span K (p '' {j | j ∉ S}) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨l, hl, hlp⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hpi
  rw [Finsupp.mem_supported'] at hl
  have hlin : Fintype.linearCombination K p (⇑l) = p i := by
    rw [← hlp, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Finsupp.linearEquivFunOnFinite_symm_coe]
  refine ⟨Pi.single i 1 - ⇑l, ?_, ?_⟩
  · change Fintype.linearCombination K p (Pi.single i 1 - ⇑l) = 0
    rw [map_sub, hlin, Fintype.linearCombination_apply_single, one_smul, sub_self]
  · have hzero : ∀ j ∈ S, l j = 0 := by
      intro j hj
      exact hl j (by simpa using hj)
    simp only [weightedChannel, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have hz : ∑ j ∈ S, l j • p j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hzero j hj, zero_smul]
    rw [hz, sub_zero]
    simp [Pi.single_apply, hi, ite_smul]

theorem discriminant_null_direction (g : LinearMap.BilinForm K V)
    (hsym : ∀ x y, g x y = g y x) (u v : V)
    (hv : g v v = 0) : discriminant g u v = 4 * (g u v)^2 := by
  rw [discriminant, hsym v u, hv]
  ring

variable [CharZero K]

/-- Nonzero discriminant is produced from the original kinematics, not assumed. -/
theorem exists_conserved_discriminant_ne_zero (g : LinearMap.BilinForm K V)
    (hsym : ∀ x y, g x y = g y x) (p : I → V) (S : Finset I)
    (hnull : ∀ i, g (p i) (p i) = 0)
    (hreg : g (channelSum p S) (channelSum p S) ≠ 0)
    (hspan : Submodule.span K (p '' {i | i ∉ S}) = ⊤) :
    ∃ a : I → K, (∑ i, a i • p i = 0) ∧
      discriminant g (channelSum p S) (weightedChannel p S a) ≠ 0 := by
  obtain ⟨i, hi, hpair⟩ := exists_pairing_ne_zero g p S hreg
  obtain ⟨a, ha, hv⟩ := exists_conserved_single_channel p S hspan i hi
  refine ⟨a, ha, ?_⟩
  rw [hv, discriminant_null_direction g hsym _ _ (hnull i)]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hpair)

/-- All prescribed channels can have nonzero discriminant simultaneously.
Each excluded polynomial is proved nonzero from nullness, the original
channel norm, and spanning by the channel complement. -/
theorem exists_conserved_all_discriminants [Infinite K]
    {J : Type*} [Fintype J] (g : LinearMap.BilinForm K V)
    (hsym : ∀ x y, g x y = g y x) (p : I → V) (S : J → Finset I)
    (hnull : ∀ i, g (p i) (p i) = 0)
    (hreg : ∀ j, g (channelSum p (S j)) (channelSum p (S j)) ≠ 0)
    (hspan : ∀ j, Submodule.span K (p '' {i | i ∉ S j}) = ⊤) :
    ∃ a : I → K, (∑ i, a i • p i = 0) ∧
      ∀ j, discriminant g (channelSum p (S j)) (weightedChannel p (S j) a) ≠ 0 := by
  let W := ConservedShift.conservationKernel K p
  let L : J → W →ₗ[K] V := fun j => (channelMap p (S j)).comp W.subtype
  let D : J → LinearMap.BilinForm K W := fun j =>
    (discriminantForm g (channelSum p (S j))).compl₁₂ (L j) (L j)
  have hD : ∀ j, ∃ a : W, D j a a ≠ 0 := by
    intro j
    obtain ⟨a, ha, hd⟩ := exists_conserved_discriminant_ne_zero
      g hsym p (S j) hnull (hreg j) (hspan j)
    refine ⟨⟨a, ConservedShift.mem_conservationKernel.mpr ha⟩, ?_⟩
    change discriminantForm g (channelSum p (S j))
      (weightedChannel p (S j) a) (weightedChannel p (S j) a) ≠ 0
    rwa [discriminantForm_self]
  obtain ⟨a, ha⟩ := exists_common_bilinear_nonzero D hD
  refine ⟨a, ConservedShift.mem_conservationKernel.mp a.property, ?_⟩
  intro j
  have hh := ha j
  change discriminantForm g (channelSum p (S j))
    (weightedChannel p (S j) (a : I → K)) (weightedChannel p (S j) (a : I → K)) ≠ 0 at hh
  rwa [discriminantForm_self] at hh

/-- The discriminator exclusions coexist with nonzero, distinct shift
coefficients and nonzero leading channel norms. Every witness comes from
the stated original kinematics. Root collisions between different channels
and soft-point coincidences are separate obligations. -/
theorem exists_conserved_regular_discriminants [Infinite K]
    {J : Type*} [Fintype J] (g : LinearMap.BilinForm K V)
    (hsym : ∀ x y, g x y = g y x) (p : I → V) (S : J → Finset I)
    (hsum : ∑ i, p i = 0) (hdelete : ConservedShift.ComplementsSpan K p)
    (hnull : ∀ i, g (p i) (p i) = 0)
    (hreg : ∀ j, g (channelSum p (S j)) (channelSum p (S j)) ≠ 0)
    (hspan : ∀ j, Submodule.span K (p '' {i | i ∉ S j}) = ⊤) :
    ∃ a : I → K, (∑ i, a i • p i = 0) ∧ (∀ i, a i ≠ 0) ∧
      Function.Injective a ∧
      (∀ j, discriminant g (channelSum p (S j)) (weightedChannel p (S j) a) ≠ 0) ∧
      (∀ j, g (weightedChannel p (S j) a) (weightedChannel p (S j) a) ≠ 0) ∧
      ∀ z : K, ∑ i, (1-z*a i) • p i = 0 := by
  classical
  let W := ConservedShift.conservationKernel K p
  let L : J → W →ₗ[K] V := fun j => (channelMap p (S j)).comp W.subtype
  let D : J ⊕ J → LinearMap.BilinForm K W := Sum.elim
    (fun j => (discriminantForm g (channelSum p (S j))).compl₁₂ (L j) (L j))
    (fun j => g.compl₁₂ (L j) (L j))
  let π : I → (I → K) →ₗ[K] K := fun i => LinearMap.proj i
  let f : I ⊕ {q : I × I // q.1 ≠ q.2} → W →ₗ[K] K := Sum.elim
    (fun i => (π i).comp W.subtype)
    (fun q => (π q.val.1-π q.val.2).comp W.subtype)
  let oneW : W := ⟨1, ConservedShift.one_mem_conservationKernel hsum⟩
  have hD : ∀ j, ∃ a : W, D j a a ≠ 0 := by
    rintro (j | j)
    · obtain ⟨a, ha, hd⟩ := exists_conserved_discriminant_ne_zero
        g hsym p (S j) hnull (hreg j) (hspan j)
      refine ⟨⟨a, ConservedShift.mem_conservationKernel.mpr ha⟩, ?_⟩
      change discriminantForm g (channelSum p (S j))
        (weightedChannel p (S j) a) (weightedChannel p (S j) a) ≠ 0
      rwa [discriminantForm_self]
    · refine ⟨oneW, ?_⟩
      change g (weightedChannel p (S j) 1) (weightedChannel p (S j) 1) ≠ 0
      simpa [weightedChannel, channelSum] using hreg j
  have hf : ∀ i, ∃ a : W, f i a ≠ 0 := by
    rintro (i | ⟨⟨i,j⟩, hij⟩)
    · exact ⟨oneW, one_ne_zero⟩
    · obtain ⟨a, ha, hai, haj⟩ := ConservedShift.exists_mem_conservationKernel_separating
        hdelete hij
      refine ⟨⟨a, ha⟩, ?_⟩
      change a i-a j ≠ 0
      rw [hai, haj, sub_zero]
      exact one_ne_zero
  obtain ⟨a, hDa, hfa⟩ := exists_common_quadratic_linear D f hD hf
  have ha : ∑ i, (a : I → K) i • p i = 0 :=
    ConservedShift.mem_conservationKernel.mp a.property
  refine ⟨a, ha, fun i => hfa (Sum.inl i), ?_, ?_, ?_,
    ConservedShift.sum_shifted_smul_eq_zero hsum ha⟩
  · intro i j hij
    by_contra hne
    have hh := hfa (Sum.inr ⟨(i,j), hne⟩)
    change (a : I → K) i-(a : I → K) j ≠ 0 at hh
    exact hh (sub_eq_zero.mpr hij)
  · intro j
    have hh := hDa (Sum.inl j)
    change discriminantForm g (channelSum p (S j))
      (weightedChannel p (S j) (a : I → K)) (weightedChannel p (S j) (a : I → K)) ≠ 0 at hh
    rwa [discriminantForm_self] at hh
  · exact fun j => hDa (Sum.inr j)

end
end YMEYM.ConservedChannelDiscriminant
