import YMEYM.ConservedKinematicDomain

/-! All soft-point exclusions from three nonorthogonal null legs in each
channel. The excluded quadratic forms are proved nonzero on the actual
conservation kernel. Distinct-channel root separation is a separate issue. -/
set_option autoImplicit false
namespace YMEYM.ConservedSoftAvoidance
noncomputable section
open ConservedChannelDiscriminant
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A symmetric rank-two presentation cannot equal the Gram matrix of three
pairwise nonorthogonal null vectors. This is a literal 3 by 3 determinant. -/
theorem three_null_rank_obstruction (x y z a b c h r s t : K)
    (hx : 2*x*a-x^2*h=0) (hy : 2*y*b-y^2*h=0) (hz : 2*z*c-z^2*h=0)
    (hr : r=x*b+y*a-x*y*h) (hs : s=x*c+z*a-x*z*h)
    (ht : t=y*c+z*b-y*z*h) (hn : r*s*t ≠ 0) : False := by
  have det : (2*x*a-x^2*h)*(2*y*b-y^2*h)*(2*z*c-z^2*h)
      +2*(x*b+y*a-x*y*h)*(x*c+z*a-x*z*h)*(y*c+z*b-y*z*h)
      -(2*x*a-x^2*h)*(y*c+z*b-y*z*h)^2
      -(2*y*b-y^2*h)*(x*c+z*a-x*z*h)^2
      -(2*z*c-z^2*h)*(x*b+y*a-x*y*h)^2=0 := by ring
  rw [hx,hy,hz,← hr,← hs,← ht] at det
  have : r*s*t=0 := by linear_combination det/2
  exact hn this

/-- Mapping three nonorthogonal null vectors to arbitrary multiples of one
vector minus themselves cannot make their entire span totally null. -/
theorem exists_nonnull_linear_image {W : Type*} [AddCommGroup W] [Module K W]
    (g : LinearMap.BilinForm K V) (hsym : ∀ u v, g u v=g v u)
    (L : W →ₗ[K] V) (u p q r : V) (b c d : W) (x y z : K)
    (hb : L b=x • u-p) (hc : L c=y • u-q) (hd : L d=z • u-r)
    (hp : g p p=0) (hq : g q q=0) (hr : g r r=0)
    (hpq : g p q≠0) (hpr : g p r≠0) (hqr : g q r≠0) :
    ∃ a : W, g (L a) (L a) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hpair : ∀ a b : W, g (L a) (L b)=0 := by
    intro a b
    have hh:=hn (a+b)
    rw [map_add] at hh
    simp only [map_add, LinearMap.add_apply, hn a, hn b, hsym (L b) (L a)] at hh
    linear_combination hh/2
  have hbb:=hn b
  have hcc:=hn c
  have hdd:=hn d
  have hbc:=hpair b c
  have hbd:=hpair b d
  have hcd:=hpair c d
  rw [hb] at hbb
  rw [hc] at hcc
  rw [hd] at hdd
  rw [hb,hc] at hbc
  rw [hb,hd] at hbd
  rw [hc,hd] at hcd
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hp, hq, hr, hsym p u, hsym q u, hsym r u] at hbb hcc hdd hbc hbd hcd
  apply three_null_rank_obstruction x y z (g u p) (g u q) (g u r) (g u u)
    (g p q) (g p r) (g q r)
  · linear_combination -hbb
  · linear_combination -hcc
  · linear_combination -hdd
  · linear_combination hbc
  · linear_combination hbd
  · linear_combination hcd
  · exact mul_ne_zero (mul_ne_zero hpq hpr) hqr

variable {I : Type*} [Fintype I] [DecidableEq I]

def softChannelMap (p : I → V) (S : Finset I) (i : I) : (I → K) →ₗ[K] V :=
  (LinearMap.proj i).smulRight (channelSum p S)-channelMap p S

/-- A nonvanishing witness for each soft-point channel exclusion, constructed
on the conserved coefficient space itself. -/
theorem exists_conserved_soft_nonzero (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v, g u v=g v u) (p : I → V) (S : Finset I) (i : I)
    (hnull : ∀ i, g (p i) (p i)=0)
    (hspan : Submodule.span K (p '' {j | j ∉ S})=⊤)
    (htriple : ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S,
      g (p j) (p k)≠0 ∧ g (p j) (p l)≠0 ∧ g (p k) (p l)≠0) :
    ∃ a : I → K, (∑ j, a j • p j=0) ∧
      g (softChannelMap p S i a) (softChannelMap p S i a) ≠ 0 := by
  let W := ConservedShift.conservationKernel K p
  let L : W →ₗ[K] V := (softChannelMap p S i).comp W.subtype
  obtain ⟨j,hj,k,hk,l,hl,hjk,hjl,hkl⟩ := htriple
  obtain ⟨b,hb,hvb⟩ := exists_conserved_single_channel p S hspan j hj
  obtain ⟨c,hc,hvc⟩ := exists_conserved_single_channel p S hspan k hk
  obtain ⟨d,hd,hvd⟩ := exists_conserved_single_channel p S hspan l hl
  let bW : W := ⟨b, ConservedShift.mem_conservationKernel.mpr hb⟩
  let cW : W := ⟨c, ConservedShift.mem_conservationKernel.mpr hc⟩
  let dW : W := ⟨d, ConservedShift.mem_conservationKernel.mpr hd⟩
  have hbL : L bW=b i • channelSum p S-p j := by
    change b i • channelSum p S-weightedChannel p S b=_
    rw [hvb]
  have hcL : L cW=c i • channelSum p S-p k := by
    change c i • channelSum p S-weightedChannel p S c=_
    rw [hvc]
  have hdL : L dW=d i • channelSum p S-p l := by
    change d i • channelSum p S-weightedChannel p S d=_
    rw [hvd]
  obtain ⟨a,ha⟩ := exists_nonnull_linear_image g hsym L (channelSum p S)
    (p j) (p k) (p l) bW cW dW (b i) (c i) (d i)
    hbL hcL hdL (hnull j) (hnull k) (hnull l) hjk hjl hkl
  exact ⟨a, ConservedShift.mem_conservationKernel.mp a.property,ha⟩

/-- All prescribed soft channel exclusions can be satisfied together with
nonzero, pairwise distinct shift coefficients. -/
theorem exists_conserved_soft_avoiding [Infinite K]
    {J : Type*} [Fintype J] (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v, g u v=g v u) (p : I → V) (S : J → Finset I)
    (hcons : ∑ i,p i=0) (hdelete : ConservedShift.ComplementsSpan K p)
    (hnull : ∀ i,g (p i) (p i)=0)
    (hspan : ∀ j,Submodule.span K (p '' {i | i ∉ S j})=⊤)
    (htriple : ∀ t, ∃ j ∈ S t, ∃ k ∈ S t, ∃ l ∈ S t,
      g (p j) (p k)≠0 ∧ g (p j) (p l)≠0 ∧ g (p k) (p l)≠0) :
    ∃ a : I → K, (∑ i,a i • p i=0) ∧ (∀ i,a i≠0) ∧ Function.Injective a ∧
      (∀ j i,g (softChannelMap p (S j) i a) (softChannelMap p (S j) i a)≠0) ∧
      ∀ z : K,∑ i,(1-z*a i) • p i=0 := by
  classical
  let W := ConservedShift.conservationKernel K p
  let L : J × I → W →ₗ[K] V := fun ji =>
    (softChannelMap p (S ji.1) ji.2).comp W.subtype
  let Q : J × I → LinearMap.BilinForm K W := fun ji => g.compl₁₂ (L ji) (L ji)
  let π : I → (I → K) →ₗ[K] K := fun i => LinearMap.proj i
  let f : I ⊕ {q : I × I // q.1 ≠ q.2} → W →ₗ[K] K := Sum.elim
    (fun i => (π i).comp W.subtype)
    (fun q => (π q.val.1-π q.val.2).comp W.subtype)
  let oneW : W := ⟨1,ConservedShift.one_mem_conservationKernel hcons⟩
  have hQ : ∀ ji,∃ a : W,Q ji a a≠0 := by
    intro ji
    obtain ⟨a,ha,hq⟩ := exists_conserved_soft_nonzero g hsym p (S ji.1) ji.2
      hnull (hspan ji.1) (htriple ji.1)
    exact ⟨⟨a,ConservedShift.mem_conservationKernel.mpr ha⟩,hq⟩
  have hf : ∀ i,∃ a : W,f i a≠0 := by
    rintro (i | ⟨⟨i,j⟩,hij⟩)
    · exact ⟨oneW,one_ne_zero⟩
    · obtain ⟨a,ha,hai,haj⟩ := ConservedShift.exists_mem_conservationKernel_separating hdelete hij
      refine ⟨⟨a,ha⟩,?_⟩
      change a i-a j≠0
      rw [hai,haj,sub_zero]
      exact one_ne_zero
  obtain ⟨a,hQa,hfa⟩ := exists_common_quadratic_linear Q f hQ hf
  have ha : ∑ i,(a : I → K) i • p i=0 := ConservedShift.mem_conservationKernel.mp a.property
  refine ⟨a,ha,fun i => hfa (Sum.inl i),?_,fun j i => hQa (j,i),
    ConservedShift.sum_shifted_smul_eq_zero hcons ha⟩
  intro i j hij
  by_contra hne
  have hh := hfa (Sum.inr ⟨(i,j),hne⟩)
  change (a : I → K) i-(a : I → K) j≠0 at hh
  exact hh (sub_eq_zero.mpr hij)

omit [CharZero K] [Fintype I] [DecidableEq I] in
/-- The homogeneous soft-channel expression is the nonzero soft coefficient
squared times the channel norm at the actual soft point. -/
theorem softChannelMap_eq_smul (p : I → V) (S : Finset I) (i : I) (a : I → K)
    (hai : a i≠0) :
    softChannelMap p S i a = a i • (∑ j ∈ S,(1-(a i)⁻¹*a j) • p j) := by
  change a i • channelSum p S-weightedChannel p S a=_
  simp only [channelSum,weightedChannel,Finset.smul_sum,smul_smul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← sub_smul]
  congr 1
  field_simp

omit [CharZero K] [Fintype I] [DecidableEq I] in
theorem norm_at_soft_ne_zero (g : LinearMap.BilinForm K V)
    (p : I → V) (S : Finset I) (i : I) (a : I → K) (hai : a i≠0)
    (h : g (softChannelMap p S i a) (softChannelMap p S i a)≠0) :
    g (∑ j ∈ S,(1-(a i)⁻¹*a j) • p j)
      (∑ j ∈ S,(1-(a i)⁻¹*a j) • p j)≠0 := by
  intro hz
  apply h
  rw [softChannelMap_eq_smul p S i a hai]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hz,mul_zero]

/-- One and the same conserved shift satisfies discriminant, leading-term,
coefficient-separation and all soft-point exclusions. -/
theorem exists_conserved_discriminants_soft [Infinite K]
    {J : Type*} [Fintype J] (g : LinearMap.BilinForm K V)
    (hsym : ∀ u v,g u v=g v u) (p : I → V) (S : J → Finset I)
    (hcons : ∑ i,p i=0) (hdelete : ConservedShift.ComplementsSpan K p)
    (hnull : ∀ i,g (p i) (p i)=0)
    (hreg : ∀ j,g (channelSum p (S j)) (channelSum p (S j))≠0)
    (hspan : ∀ j,Submodule.span K (p '' {i | i ∉ S j})=⊤)
    (htriple : ∀ t,∃ j ∈ S t,∃ k ∈ S t,∃ l ∈ S t,
      g (p j) (p k)≠0 ∧ g (p j) (p l)≠0 ∧ g (p k) (p l)≠0) :
    ∃ a : I → K,(∑ i,a i • p i=0) ∧ (∀ i,a i≠0) ∧ Function.Injective a ∧
      (∀ j,discriminant g (channelSum p (S j)) (weightedChannel p (S j) a)≠0) ∧
      (∀ j,g (weightedChannel p (S j) a) (weightedChannel p (S j) a)≠0) ∧
      (∀ j i,g (∑ k ∈ S j,(1-(a i)⁻¹*a k) • p k)
        (∑ k ∈ S j,(1-(a i)⁻¹*a k) • p k)≠0) ∧
      ∀ z : K,∑ i,(1-z*a i) • p i=0 := by
  classical
  obtain ⟨b,hb,hb0,hbinj,hbd,hbl,_⟩ := exists_conserved_regular_discriminants
    g hsym p S hcons hdelete hnull hreg hspan
  let W := ConservedShift.conservationKernel K p
  let bW : W := ⟨b,ConservedShift.mem_conservationKernel.mpr hb⟩
  let L : J → W →ₗ[K] V := fun j => (channelMap p (S j)).comp W.subtype
  let T : J × I → W →ₗ[K] V := fun ji =>
    (softChannelMap p (S ji.1) ji.2).comp W.subtype
  let Q : (J ⊕ J) ⊕ (J × I) → LinearMap.BilinForm K W := Sum.elim
    (Sum.elim (fun j => (discriminantForm g (channelSum p (S j))).compl₁₂ (L j) (L j))
      (fun j => g.compl₁₂ (L j) (L j)))
    (fun ji => g.compl₁₂ (T ji) (T ji))
  let π : I → (I → K) →ₗ[K] K := fun i => LinearMap.proj i
  let f : I ⊕ {q : I × I // q.1≠q.2} → W →ₗ[K] K := Sum.elim
    (fun i => (π i).comp W.subtype)
    (fun q => (π q.val.1-π q.val.2).comp W.subtype)
  have hQ : ∀ j,∃ a : W,Q j a a≠0 := by
    rintro ((j | j) | ji)
    · refine ⟨bW,?_⟩
      change discriminantForm g (channelSum p (S j))
        (weightedChannel p (S j) b) (weightedChannel p (S j) b)≠0
      rw [discriminantForm_self]
      exact hbd j
    · exact ⟨bW,hbl j⟩
    · obtain ⟨a,ha,hq⟩ := exists_conserved_soft_nonzero g hsym p (S ji.1) ji.2
        hnull (hspan ji.1) (htriple ji.1)
      exact ⟨⟨a,ConservedShift.mem_conservationKernel.mpr ha⟩,hq⟩
  have hf : ∀ i,∃ a : W,f i a≠0 := by
    rintro (i | ⟨⟨i,j⟩,hij⟩)
    · exact ⟨bW,hb0 i⟩
    · exact ⟨bW,sub_ne_zero.mpr (fun h => hij (hbinj h))⟩
  obtain ⟨a,hQa,hfa⟩ := exists_common_quadratic_linear Q f hQ hf
  have ha : ∑ i,(a : I → K) i • p i=0 := ConservedShift.mem_conservationKernel.mp a.property
  have ha0 : ∀ i,(a : I → K) i≠0 := fun i => hfa (Sum.inl i)
  refine ⟨a,ha,ha0,?_,?_,fun j => hQa (Sum.inl (Sum.inr j)),?_,
    ConservedShift.sum_shifted_smul_eq_zero hcons ha⟩
  · intro i j hij
    by_contra hne
    have hh := hfa (Sum.inr ⟨(i,j),hne⟩)
    change (a : I → K) i-(a : I → K) j≠0 at hh
    exact hh (sub_eq_zero.mpr hij)
  · intro j
    have hh := hQa (Sum.inl (Sum.inl j))
    change discriminantForm g (channelSum p (S j))
      (weightedChannel p (S j) (a : I → K)) (weightedChannel p (S j) (a : I → K))≠0 at hh
    rwa [discriminantForm_self] at hh
  · intro j i
    exact norm_at_soft_ne_zero g p (S j) i a (ha0 i) (hQa (Sum.inr (j,i)))

open ConservedKinematicDomain NullShiftDomain

theorem exists_null_conserved_regular_pairing (N : ℕ) (hN : 6 ≤ N)
    {J : Type*} [Fintype J] (S : J → Finset (Fin N))
    (hmin : ∀ j, 2 ≤ (S j).card) (hmax : ∀ j, 4 ≤ N-(S j).card) :
    ∃ p : Fin N → Fin 4 → K, (∀ i, p i ≠ 0) ∧ (∑ i, p i = 0) ∧
      (∀ i, metric (p i) (p i) = 0) ∧ ConservedShift.ComplementsSpan K p ∧
      (∀ j, metric (channelSum p (S j)) (channelSum p (S j)) ≠ 0) ∧
      (∀ j, Submodule.span K (p '' {i | i ∉ S j}) = ⊤) ∧
      ∀ i j, i≠j → metric (p i) (p j)≠0 := by
  classical
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let q : Fin N → Fin 4 → K := fun i => curve (parameter i)
  have hqnull : ∀ i, metric (q i) (q i) = 0 := by
    intro i
    rw [metric_eq_B]
    exact B_curve_self _
  have hqspan : ConservedShift.ComplementsSpan K q :=
    complementsSpan_curve hN parameter_injective
  have hqoutside : ∀ j, Submodule.span K (q '' {i | i ∉ S j}) = ⊤ :=
    fun j => curve_complement_spans (S j) (hmax j)
  have hsym : ∀ u v : Fin 4 → K, metric u v = metric v u := by
    intro u v
    simp only [metric_eq_B, B_comm]
  obtain ⟨w, hwcons, hw, hwreg⟩ := exists_conserved_regular_weights
    metric hsym q S hqnull curve_pair_nonzero hqspan hmin hqoutside
  let p : Fin N → Fin 4 → K := fun i => w i • q i
  refine ⟨p, ?_, hwcons, ?_, complementsSpan_smul hqspan hw, ?_, ?_, ?_⟩
  · exact fun i => smul_ne_zero (hw i) (curve_ne_zero _)
  · intro i
    change metric (w i • q i) (w i • q i) = 0
    simp [map_smul, LinearMap.smul_apply, hqnull]
  · exact hwreg
  · exact fun j => span_smul_top q w hw _ (hqoutside j)

  · intro i j hij
    change metric (w i • q i) (w j • q j)≠0
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact mul_ne_zero (hw j) (mul_ne_zero (hw i) (curve_pair_nonzero i j hij))

/-- Every finite channel family of size at least three with four or more
legs outside admits null conserved momenta and a common shift satisfying
all soft-point and discriminant exclusions. -/
theorem exists_regular_soft_discriminant_chart (N : ℕ) (hN : 6≤N)
    {J : Type*} [Fintype J] (S : J → Finset (Fin N))
    (hmin : ∀ j,3≤(S j).card) (hmax : ∀ j,4≤N-(S j).card) :
    ∃ (p : Fin N → Fin 4 → K) (a : Fin N → K),
      (∀ i,p i≠0) ∧ (∑ i,p i=0) ∧ (∀ i,metric (p i) (p i)=0) ∧
      ConservedShift.ComplementsSpan K p ∧
      (∀ j,metric (channelSum p (S j)) (channelSum p (S j))≠0) ∧
      (∀ j,Submodule.span K (p '' {i | i ∉ S j})=⊤) ∧
      (∑ i,a i • p i=0) ∧ (∀ i,a i≠0) ∧ Function.Injective a ∧
      (∀ j,discriminant metric (channelSum p (S j)) (weightedChannel p (S j) a)≠0) ∧
      (∀ j,metric (weightedChannel p (S j) a) (weightedChannel p (S j) a)≠0) ∧
      (∀ j i,metric (∑ k ∈ S j,(1-(a i)⁻¹*a k) • p k)
        (∑ k ∈ S j,(1-(a i)⁻¹*a k) • p k)≠0) ∧
      ∀ z : K,∑ i,(1-z*a i) • p i=0 := by
  obtain ⟨p,hp,hcons,hnull,hdelete,hreg,hspan,hpair⟩ :=
    exists_null_conserved_regular_pairing (K := K) N hN S
      (fun j => le_trans (by omega) (hmin j)) hmax
  have hsym : ∀ u v : Fin 4 → K,metric u v=metric v u := by
    intro u v
    simp only [metric_eq_B,B_comm]
  have htriple : ∀ t,∃ j ∈ S t,∃ k ∈ S t,∃ l ∈ S t,
      metric (p j) (p k)≠0 ∧ metric (p j) (p l)≠0 ∧ metric (p k) (p l)≠0 := by
    intro t
    obtain ⟨j,hj,k,hk,l,hl,hjk,hjl,hkl⟩ :=
      Finset.two_lt_card.mp (show 2<(S t).card by have := hmin t;omega)
    exact ⟨j,hj,k,hk,l,hl,hpair j k hjk,hpair j l hjl,hpair k l hkl⟩
  obtain ⟨a,ha⟩ := exists_conserved_discriminants_soft metric hsym p S
    hcons hdelete hnull hreg hspan htriple
  exact ⟨p,a,hp,hcons,hnull,hdelete,hreg,hspan,ha⟩

end
end YMEYM.ConservedSoftAvoidance
