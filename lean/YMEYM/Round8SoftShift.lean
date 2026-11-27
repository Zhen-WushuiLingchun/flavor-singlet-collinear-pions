import YMEYM.Round8Batch3
import YMEYM.ConservedKinematicDomain
import YMEYM.SoftUniqueness

/-! The soft-shift algebra, the five-leg channel witnesses, and the nonempty
four-dimensional domain of the frozen Appendix B statements. -/
set_option autoImplicit false

namespace PionProjection.SoftShift

open YMEYM
open scoped BigOperators

universe u v w

section Algebra

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem bilin_smul_smul (g : LinearMap.BilinForm K V) (c d : K) (p q : V) :
    g (c • p) (d • q) = c * d * g p q := by
  simp [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]

private theorem null_norm_pair (g : LinearMap.BilinForm K V)
    (hsym : ∀ x y, g x y = g y x) {p q : V} (hp : g p p = 0) (hq : g q q = 0)
    (c d : K) : g (c • p + d • q) (c • p + d • q) = 2 * c * d * g p q := by
  simp only [map_add, LinearMap.add_apply, bilin_smul_smul, hp, hq, mul_zero, zero_add, add_zero,
    hsym q p]
  ring

theorem soft_point_eq {ι : Type*} (p : ι → V) (a : ι → K) (ℓ : ι)
    (ha : a ℓ ≠ 0) (x : ι) : sh p a (a ℓ)⁻¹ x = (a ℓ)⁻¹ • ((a ℓ - a x) • p x) := by
  rw [sh, smul_smul]
  congr 1
  field_simp

theorem shiftContract : ShiftContract.{u, v, w} := by
  intro K _ _ V _ _ ι _ g p a hsym hnull hsum ha
  have pair (z : K) (x y : ι) :
      g (sh p a z x) (sh p a z y) = (1 - a x * z) * (1 - a y * z) * g (p x) (p y) :=
    bilin_smul_smul g _ _ _ _
  have null (z : K) (x : ι) : g (sh p a z x) (sh p a z x) = 0 := by
    rw [pair, hnull, mul_zero]
  refine ⟨null, ?_, pair, ?_, ?_⟩
  · intro z
    simpa only [sh, mul_comm z] using ConservedShift.sum_shifted_smul_eq_zero hsum ha z
  · intro z x y
    have htwo : (2 : K) ≠ 0 := by norm_num
    simpa only [one_smul, mul_one, mul_inv_cancel₀ htwo, one_mul, pair z x y]
      using null_norm_pair g hsym (null z x) (null z y) 1 (2 : K)⁻¹
  · intro ℓ hℓ
    refine ⟨?_, soft_point_eq p a ℓ hℓ, ?_, ?_⟩
    · simp [sh, hℓ]
    · simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, ha, smul_zero,
        sub_zero]
    · intro z x
      rw [pair]
      field_simp
      ring

end Algebra

section Degree

open Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The weighted count on an arbitrary set of leg labels. -/
theorem eq_zero_of_soft_factors [DecidableEq ι] (a : ι → K) (φ : ι) (Δ : K[X])
    (hcard : 7 ≤ Fintype.card ι) (hne : ∀ x, a x ≠ 0) (hinj : Function.Injective a)
    (hdvd : ∀ x, (1 - C (a x) * X) ^ (if x = φ then 3 else 1) ∣ Δ)
    (hdeg : Δ.natDegree ≤ 8) : Δ = 0 := by
  let weight : ι → ℕ := fun x => if x = φ then 3 else 1
  refine SoftUniqueness.eq_zero_of_natDegree_lt_sum_weights (inv_injective.comp hinj)
    weight ?_ hdeg ?_
  · intro x
    have factor : 1 - C (a x) * X = (X - C (a x)⁻¹) * C (-a x) := by
      rw [sub_mul, ← C_mul]
      have hmul : (a x)⁻¹ * -a x = -1 := by rw [mul_neg, inv_mul_cancel₀ (hne x)]
      simp only [hmul, map_neg, C_1]
      ring
    have h := hdvd x
    rw [factor, mul_pow] at h
    exact (dvd_mul_right _ _).trans h
  · have hweight : ∑ x, weight x = Fintype.card ι + 2 := by
      have pointwise (x : ι) : weight x = 1 + if x = φ then 2 else 0 := by
        by_cases h : x = φ <;> simp [weight, h]
      simp [pointwise, Finset.sum_add_distrib, Finset.sum_ite_eq']
    omega

theorem degreeCountContract : DegreeCountContract.{u, w} := by
  intro K _
  constructor
  · intro ι _ r m Δ hr hdvd hlt
    exact SoftUniqueness.eq_zero_of_natDegree_lt_sum_weights hr m hdvd le_rfl hlt
  · intro N a φ Δ hN hne hinj hdvd hdeg
    exact eq_zero_of_soft_factors a φ Δ (by simpa using hN) hne hinj hdvd hdeg

end Degree

section Relations

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem relation_zero_of_zero_coordinate (x : Fin 5 → V)
    (hlin : ∀ t : Fin 5, LinearIndependent K (fun s : {s : Fin 5 // s ≠ t} => x s.1))
    (b : Fin 5 → K) (hb : ∑ i, b i • x i = 0) (t : Fin 5) (ht : b t = 0) :
    b = 0 := by
  have hrest : ∑ s : {s : Fin 5 // s ≠ t}, b s.1 • x s.1 = 0 := by
    rw [← Finset.sum_subtype (Finset.univ.erase t) (by simp) (fun i => b i • x i)]
    have herase := Finset.sum_erase_add Finset.univ (fun i => b i • x i) (Finset.mem_univ t)
    rwa [ht, zero_smul, add_zero, hb] at herase
  have hz := (Fintype.linearIndependent_iff.mp (hlin t)) (fun s => b s.1) hrest
  funext i
  by_cases hi : i = t
  · simpa [hi] using ht
  · exact hz ⟨i, hi⟩

theorem fiveRelationContract : FiveRelationContract.{u, v} := by
  intro K _ V _ _ x hrank hlin
  let : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  have hdep : ¬ LinearIndependent K x := by
    intro hx
    have hle := hx.fintype_card_le_finrank
    simp [hrank] at hle
  obtain ⟨b, hb, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hne (t : Fin 5) : b t ≠ 0 := by
    intro ht
    apply hi
    rw [relation_zero_of_zero_coordinate x hlin b hb t ht]
    rfl
  refine ⟨b, hne, hb, ?_⟩
  intro c hc
  let μ := c 0 / b 0
  let d := c - μ • b
  have hd : ∑ t, d t • x t = 0 := by
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hc, hb, smul_zero, sub_zero]
  have hd0 : d 0 = 0 := by
    change c 0 - (c 0 / b 0) * b 0 = 0
    rw [div_mul_cancel₀ _ (hne 0), sub_self]
  exact ⟨μ, sub_eq_zero.mp (relation_zero_of_zero_coordinate x hlin d hd 0 hd0)⟩

theorem rankAfterDeletionContract : RankAfterDeletionContract.{u, v, w} := by
  intro K _ V _ _ ι _ _ p hrank hcard hlin i j hij
  let : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  let T : Finset ι := (Finset.univ.erase i).erase j
  have hT : T.card = Fintype.card ι - 1 - 1 := by
    simp [T, Finset.card_erase_of_mem, hij.symm]
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (s := T) (n := 4) (by omega)
  have spans := (hlin S hS).span_eq_top_of_card_eq_finrank' (by simpa [hrank] using hS)
  rw [eq_top_iff, ← spans]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  have hmem : k ∈ T := hST hk
  simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
  exact Submodule.subset_span ⟨k, ⟨hmem.2, hmem.1⟩, rfl⟩

/-- The independent-family clause of `Generic`, reindexed by four distinct labels. -/
theorem independent_four_of_injective {ι α : Type*} [Fintype α]
    {p : ι → V} (hlin : ∀ s : Finset ι, s.card = 4 →
      LinearIndependent K (fun t : {x : ι // x ∈ s} => p t.1))
    (f : α → ι) (hf : Function.Injective f) (hcard : Fintype.card α = 4) :
    LinearIndependent K (fun t => p (f t)) := by
  let e : α ↪ ι := ⟨f, hf⟩
  let S : Finset ι := Finset.univ.map e
  have hS : S.card = 4 := by simpa [S] using hcard
  let fS (t : α) : {x : ι // x ∈ S} := ⟨f t, Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  have hS_inj : Function.Injective fS := fun _ _ h => hf (congrArg Subtype.val h)
  exact (hlin S hS).comp fS hS_inj

private theorem five_relation_supported {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → V)
    (hlin : ∀ s : Finset ι, s.card = 4 →
      LinearIndependent K (fun t : {x : ι // x ∈ s} => p t.1))
    (hrank : Module.finrank K V = 4) (e : Fin 5 ↪ ι) :
    ∃ b : ι → K, (∀ y, y ∉ Finset.univ.map e → b y = 0) ∧
      ∑ y, b y • p y = 0 ∧ ∀ t, b (e t) ≠ 0 := by
  have hdel (t : Fin 5) : LinearIndependent K (fun s : {s : Fin 5 // s ≠ t} => p (e s.1)) := by
    apply independent_four_of_injective hlin _ (e.injective.comp Subtype.val_injective)
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  obtain ⟨c, hc, hsum, _⟩ := fiveRelationContract K V (fun t => p (e t)) hrank hdel
  let b : ι → K := Function.extend (e : Fin 5 → ι) c (0 : ι → K)
  have hb (t : Fin 5) : b (e t) = c t := e.injective.extend_apply _ _ _
  have hs (y : ι) (hy : y ∉ Finset.univ.map e) : b y = 0 := by
    exact Function.extend_apply' c (0 : ι → K) y (by simpa using hy)
  refine ⟨b, hs, ?_, fun t => by simpa only [hb] using hc t⟩
  calc
    ∑ y, b y • p y = ∑ y ∈ Finset.univ.map e, b y • p y := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => by rw [hs y hy, zero_smul])
    _ = ∑ t, c t • p (e t) := by simp [Finset.sum_map, hb]
    _ = 0 := hsum

private def fiveLabels {ι : Type*} (i j k l m : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) : Fin 5 ↪ ι where
  toFun := ![i, j, k, l, m]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

private theorem fiveLabels_range {ι : Type*} [DecidableEq ι] (i j k l m : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    Finset.univ.map (fiveLabels i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm) =
      {i, j, k, l, m} := by
  ext y
  simp [fiveLabels, Fin.exists_fin_succ, eq_comm (a := y)]
  rfl

private theorem supported_labels {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → V)
    (hlin : ∀ s : Finset ι, s.card = 4 →
      LinearIndependent K (fun t : {x : ι // x ∈ s} => p t.1))
    (hrank : Module.finrank K V = 4) (i j k l m : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    ∃ b : ι → K, (∀ y, y ∉ ({i, j, k, l, m} : Finset ι) → b y = 0) ∧
      ∑ y, b y • p y = 0 ∧ b i ≠ 0 ∧ b j ≠ 0 := by
  let e := fiveLabels i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm
  obtain ⟨b, hs, hsum, hne⟩ := five_relation_supported p hlin hrank e
  rw [fiveLabels_range] at hs
  exact ⟨b, hs, hsum, hne 0, hne 1⟩

end Relations

private theorem two_ne_zero' (K : Type*) [Field K] [CharZero K] : (2 : K) ≠ 0 := by norm_num

theorem channelTestContract : ChannelTestContract.{u, v, w} := by
  intro K _ _ V _ _ ι _ _ g p ℓ C i j k l m hrank hsym hnull hgen hℓ hi hj hij
    hk hl hm hkl hkm hlm hkℓ hlℓ hmℓ
  obtain ⟨b, hs, hsum, hbi, hbj⟩ := supported_labels p hgen.1 hrank i j k l m hij
    (ne_of_mem_of_not_mem hi hk) (ne_of_mem_of_not_mem hi hl) (ne_of_mem_of_not_mem hi hm)
    (ne_of_mem_of_not_mem hj hk) (ne_of_mem_of_not_mem hj hl) (ne_of_mem_of_not_mem hj hm) hkl hkm hlm
  have hsupport : ∑ x ∈ C, b x • p x = b i • p i + b j • p j := by
    have hsub : ({i, j} : Finset ι) ⊆ C := by simp [Finset.insert_subset_iff, hi, hj]
    have heq := Finset.sum_subset hsub (f := fun x => b x • p x) (fun x hx hx' => by
      have hout : x ∉ ({i, j, k, l, m} : Finset ι) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx' ⊢
        exact ⟨hx'.1, hx'.2, ne_of_mem_of_not_mem hx hk, ne_of_mem_of_not_mem hx hl,
          ne_of_mem_of_not_mem hx hm⟩
      rw [hs x hout, zero_smul])
    rw [← heq]
    simp [hij]
  have hnorm : g (∑ x ∈ C, b x • p x) (∑ x ∈ C, b x • p x) =
      2 * b i * b j * g (p i) (p j) := by
    rw [hsupport, null_norm_pair g hsym (hnull i) (hnull j)]
  refine ⟨b, hs ℓ ?_, hs, hsum, hbi, hbj, hnorm, ?_⟩
  · simp [(ne_of_mem_of_not_mem hi hℓ).symm, (ne_of_mem_of_not_mem hj hℓ).symm,
      hkℓ.symm, hlℓ.symm, hmℓ.symm]
  · rw [hnorm]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero' K) hbi) hbj) (hgen.2 i j hij)

theorem halfParentTestContract : HalfParentTestContract.{u, v, w} := by
  intro K _ _ V _ _ ι _ _ g p ℓ φ I i k l m hrank hsym hnull hgen hℓφ hℓ hφ hi hk hl hm
    hkl hkm hlm hkℓ hlℓ hmℓ hkφ hlφ hmφ
  have hiφ := ne_of_mem_of_not_mem hi hφ
  obtain ⟨b, hs, hsum, hbi, hbφ⟩ := supported_labels p hgen.1 hrank i φ k l m hiφ
    (ne_of_mem_of_not_mem hi hk) (ne_of_mem_of_not_mem hi hl) (ne_of_mem_of_not_mem hi hm)
    hkφ.symm hlφ.symm hmφ.symm hkl hkm hlm
  have hsupport : ∑ x ∈ I, b x • p x = b i • p i := by
    have hsub : ({i} : Finset ι) ⊆ I := by simpa using hi
    have heq := Finset.sum_subset hsub (f := fun x => b x • p x) (fun x hx hx' => by
      have hout : x ∉ ({i, φ, k, l, m} : Finset ι) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx' ⊢
        exact ⟨hx', ne_of_mem_of_not_mem hx hφ, ne_of_mem_of_not_mem hx hk,
          ne_of_mem_of_not_mem hx hl, ne_of_mem_of_not_mem hx hm⟩
      rw [hs x hout, zero_smul])
    rw [← heq, Finset.sum_singleton]
  have hnorm : g ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ))
      ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) = b i * b φ * g (p i) (p φ) := by
    rw [hsupport, smul_smul, null_norm_pair g hsym (hnull i) (hnull φ)]
    field_simp
  refine ⟨b, hs ℓ ?_, hs, hsum, hbi, hbφ, hnorm, ?_⟩
  · simp [(ne_of_mem_of_not_mem hi hℓ).symm, hℓφ, hkℓ.symm, hlℓ.symm, hmℓ.symm]
  · rw [hnorm]
    exact mul_ne_zero (mul_ne_zero hbi hbφ) (hgen.2 i φ hiφ)

open NullShiftDomain ConservedKinematicDomain in
theorem genericExistsContract : GenericExistsContract.{u} := by
  intro K _ _ N hN
  let t : Fin N → K := parameter
  let q : Fin N → Fin 4 → K := fun i => curve (t i)
  have ht : Function.Injective t := parameter_injective
  have hspan : ConservedShift.ComplementsSpan K q := complementsSpan_curve hN ht
  obtain ⟨b, hsum, hb⟩ := exists_kernel_weights_ne_zero hN hspan
  refine ⟨fun i => b i • q i, ?_, hsum, ?_, ?_⟩
  · intro i
    rw [B_smul_left, B_smul_right, B_curve_self, mul_zero, mul_zero]
  · intro S hS
    let e := S.equivFinOfCardEq hS
    have hind : LinearIndependent K (fun i : ↥S => q i.1) := by
      apply (linearIndependent_equiv e.symm).mp
      exact linearIndependent_curve (ht.comp (Subtype.val_injective.comp e.symm.injective))
    exact hind.units_smul (fun i => Units.mk0 (b i.1) (hb i.1))
  · intro x y hxy
    rw [bilin_smul_smul]
    exact mul_ne_zero (mul_ne_zero (hb x) (hb y)) (curve_pair_nonzero x y hxy)

end PionProjection.SoftShift
