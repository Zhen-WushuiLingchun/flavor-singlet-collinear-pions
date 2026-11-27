import YMEYM.Round8SoftShift
import YMEYM.ConservedChannelDiscriminant

/-! Simultaneous regularity of ordinary and half-singlet channels on the
conservation kernel. Appendix B's five-leg tests supply the individual witnesses. -/
set_option autoImplicit false

namespace PionProjection.SoftShift

open YMEYM
open ConservedChannelDiscriminant (channelMap exists_common_quadratic_linear)
open scoped BigOperators

universe u v w

section Channels

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
private theorem norm_neg (g : LinearMap.BilinForm K V) (v : V) :
    g (-v) (-v) = g v v := by
  simp

private theorem ordinary_complement (v : ι → V) (C : Finset ι) (ℓ : ι)
    (hℓ : ℓ ∉ C) (hsoft : v ℓ = 0) (hcons : ∑ x, v x = 0) :
    (∑ x ∈ C, v x) = -(∑ x ∈ Cᶜ.erase ℓ, v x) := by
  have hp := Finset.sum_add_sum_compl C v
  rw [← Finset.sum_erase_add Cᶜ v (Finset.mem_compl.mpr hℓ), hsoft, add_zero, hcons] at hp
  exact eq_neg_of_add_eq_zero_left hp

private theorem half_complement (v : ι → V) (I : Finset ι) (ℓ φ : ι)
    (hℓφ : ℓ ≠ φ) (hℓ : ℓ ∉ I) (hφ : φ ∉ I) (hsoft : v ℓ = 0)
    (hcons : ∑ x, v x = 0) :
    ((∑ x ∈ I, v x) + (2 : K)⁻¹ • v φ) =
      -((∑ x ∈ (Iᶜ.erase ℓ).erase φ, v x) + (2 : K)⁻¹ • v φ) := by
  have hp := Finset.sum_add_sum_compl I v
  have hφ' : φ ∈ Iᶜ.erase ℓ := by simp [hℓφ.symm, hφ]
  rw [← Finset.sum_erase_add Iᶜ v (Finset.mem_compl.mpr hℓ), hsoft, add_zero,
    ← Finset.sum_erase_add _ v hφ', hcons] at hp
  have htwo : (2 : K) ≠ 0 := by norm_num
  have halve : (2 : K)⁻¹ • v φ + (2 : K)⁻¹ • v φ = v φ := by
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ htwo, one_smul]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (∑ x ∈ I, v x) + ((∑ x ∈ (Iᶜ.erase ℓ).erase φ, v x) +
      ((2 : K)⁻¹ • v φ + (2 : K)⁻¹ • v φ)) := by abel
    _ = 0 := by rw [halve]; exact hp

variable (g : LinearMap.BilinForm K V) (p : ι → V)

private theorem ordinary_quadratic_witness
    (hrank : Module.finrank K V = 4) (hN : 7 ≤ Fintype.card ι)
    (hsym : ∀ x y, g x y = g y x) (hnull : ∀ x, g (p x) (p x) = 0)
    (hgen : Generic g p) (ℓ : ι) (C : Finset ι)
    (hℓ : ℓ ∉ C) (hC : 2 ≤ C.card) (hC' : C.card + 3 ≤ Fintype.card ι) :
    ∃ b : ι → K, b ℓ = 0 ∧ (∑ x, b x • p x = 0) ∧
      g (∑ x ∈ C, b x • p x) (∑ x ∈ C, b x • p x) ≠ 0 := by
  let D := Cᶜ.erase ℓ
  have hcard : D.card = Fintype.card ι - C.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hℓ), Finset.card_compl]
  have memD {x : ι} (hx : x ∈ D) : x ≠ ℓ ∧ x ∉ C := by simpa [D] using hx
  have notMemD {x : ι} (hx : x ∈ C) : x ∉ D := fun h => (memD h).2 hx
  have hℓD : ℓ ∉ D := by simp [D]
  by_cases hD : 3 ≤ D.card
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
    obtain ⟨k, hk, l, hl, m, hm, hkl, hkm, hlm⟩ := Finset.two_lt_card.mp (show 2 < D.card by omega)
    obtain ⟨b, hbℓ, _, hsum, _, _, _, hne⟩ :=
      channelTestContract K V ι g p ℓ C i j k l m hrank hsym hnull hgen
        hℓ hi hj hij (memD hk).2 (memD hl).2 (memD hm).2 hkl hkm hlm
        (memD hk).1 (memD hl).1 (memD hm).1
    exact ⟨b, hbℓ, hsum, hne⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < D.card by omega)
    obtain ⟨k, hk, l, hl, m, hm, hkl, hkm, hlm⟩ := Finset.two_lt_card.mp (show 2 < C.card by omega)
    obtain ⟨b, hbℓ, _, hsum, _, _, _, hne⟩ :=
      channelTestContract K V ι g p ℓ D i j k l m hrank hsym hnull hgen
        hℓD hi hj hij (notMemD hk) (notMemD hl) (notMemD hm) hkl hkm hlm
        (ne_of_mem_of_not_mem hk hℓ) (ne_of_mem_of_not_mem hl hℓ) (ne_of_mem_of_not_mem hm hℓ)
    have hsoft : b ℓ • p ℓ = 0 := by rw [hbℓ, zero_smul]
    have heq := ordinary_complement (fun x => b x • p x) C ℓ hℓ hsoft hsum
    refine ⟨b, hbℓ, hsum, ?_⟩
    rwa [heq, norm_neg]

private theorem half_quadratic_witness
    (hrank : Module.finrank K V = 4) (hN : 7 ≤ Fintype.card ι)
    (hsym : ∀ x y, g x y = g y x) (hnull : ∀ x, g (p x) (p x) = 0)
    (hgen : Generic g p) (ℓ φ : ι) (I : Finset ι)
    (hℓφ : ℓ ≠ φ) (hℓ : ℓ ∉ I) (hφ : φ ∉ I)
    (hI : 1 ≤ I.card) (hI' : I.card + 3 ≤ Fintype.card ι) :
    ∃ b : ι → K, b ℓ = 0 ∧ (∑ x, b x • p x = 0) ∧
      g ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ))
        ((∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ)) ≠ 0 := by
  let J := (Iᶜ.erase ℓ).erase φ
  have hφ' : φ ∈ Iᶜ.erase ℓ := by simp [hℓφ.symm, hφ]
  have hcard : J.card = Fintype.card ι - I.card - 1 - 1 := by
    rw [Finset.card_erase_of_mem hφ', Finset.card_erase_of_mem (Finset.mem_compl.mpr hℓ),
      Finset.card_compl]
  have memJ {x : ι} (hx : x ∈ J) : x ≠ φ ∧ x ≠ ℓ ∧ x ∉ I := by simpa [J] using hx
  have notMemJ {x : ι} (hx : x ∈ I) : x ∉ J := fun h => (memJ h).2.2 hx
  have hℓJ : ℓ ∉ J := by simp [J]
  have hφJ : φ ∉ J := by simp [J]
  by_cases hJ : 3 ≤ J.card
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
    obtain ⟨k, hk, l, hl, m, hm, hkl, hkm, hlm⟩ := Finset.two_lt_card.mp (show 2 < J.card by omega)
    obtain ⟨b, hbℓ, _, hsum, _, _, _, hne⟩ :=
      halfParentTestContract K V ι g p ℓ φ I i k l m hrank hsym hnull hgen
        hℓφ hℓ hφ hi (memJ hk).2.2 (memJ hl).2.2 (memJ hm).2.2 hkl hkm hlm
        (memJ hk).2.1 (memJ hl).2.1 (memJ hm).2.1 (memJ hk).1 (memJ hl).1 (memJ hm).1
    exact ⟨b, hbℓ, hsum, hne⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    obtain ⟨k, hk, l, hl, m, hm, hkl, hkm, hlm⟩ := Finset.two_lt_card.mp (show 2 < I.card by omega)
    obtain ⟨b, hbℓ, _, hsum, _, _, _, hne⟩ :=
      halfParentTestContract K V ι g p ℓ φ J i k l m hrank hsym hnull hgen
        hℓφ hℓJ hφJ hi (notMemJ hk) (notMemJ hl) (notMemJ hm) hkl hkm hlm
        (ne_of_mem_of_not_mem hk hℓ) (ne_of_mem_of_not_mem hl hℓ) (ne_of_mem_of_not_mem hm hℓ)
        (ne_of_mem_of_not_mem hk hφ) (ne_of_mem_of_not_mem hl hφ) (ne_of_mem_of_not_mem hm hφ)
    have hsoft : b ℓ • p ℓ = 0 := by rw [hbℓ, zero_smul]
    have heq := half_complement (K := K) (fun x => b x • p x) I ℓ φ hℓφ hℓ hφ hsoft hsum
    refine ⟨b, hbℓ, hsum, ?_⟩
    rwa [heq, norm_neg]

end Channels

section Avoidance

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι]

private def softCoefficients (ℓ : ι) : (ι → K) →ₗ[K] (ι → K) where
  toFun a x := a ℓ - a x
  map_add' a b := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype ι] in
private theorem softCoefficients_apply (ℓ : ι) (a : ι → K) (x : ι) :
    softCoefficients ℓ a x = a ℓ - a x := rfl

private theorem conservation_test_point (p : ι → V) (hcons : ∑ x, p x = 0)
    (ℓ : ι) (b : ι → K) (hbℓ : b ℓ = 0) (hb : ∑ x, b x • p x = 0) :
    ∃ a : ConservedShift.conservationKernel K p, softCoefficients ℓ (a : ι → K) = b := by
  have ha : (1 - b) ∈ ConservedShift.conservationKernel K p :=
    Submodule.sub_mem _ (ConservedShift.one_mem_conservationKernel hcons)
      (ConservedShift.mem_conservationKernel.mpr hb)
  refine ⟨⟨1 - b, ha⟩, ?_⟩
  funext x
  simp [softCoefficients_apply, hbℓ]

private def halfChannelMap (p : ι → V) (I : Finset ι) (φ : ι) :
    (ι → K) →ₗ[K] V :=
  channelMap p I + (2 : K)⁻¹ • ((LinearMap.toSpanSingleton K V (p φ)).comp (LinearMap.proj φ))

omit [Fintype ι] in
private theorem halfChannelMap_apply (p : ι → V) (I : Finset ι) (φ : ι) (b : ι → K) :
    halfChannelMap p I φ b = (∑ x ∈ I, b x • p x) + (2 : K)⁻¹ • (b φ • p φ) := rfl

omit [Fintype ι] in
private theorem shifted_sum_at_soft (p : ι → V) (a : ι → K) (ℓ : ι) (ha : a ℓ ≠ 0) (C : Finset ι) :
    (∑ x ∈ C, sh p a (a ℓ)⁻¹ x) = (a ℓ)⁻¹ • channelMap p C (softCoefficients ℓ a) := by
  change (∑ x ∈ C, sh p a (a ℓ)⁻¹ x) = (a ℓ)⁻¹ • ∑ x ∈ C, (a ℓ - a x) • p x
  simp only [soft_point_eq p a ℓ ha, Finset.smul_sum]

theorem commonShiftContract : CommonShiftContract.{u, v, w} := by
  intro K _ _ V _ _ ι _ _ g p φ hrank hN hsym hnull hsum hgen
  classical
  let W := ConservedShift.conservationKernel K p
  let O := {r : ι × Finset ι // r.1 ∉ r.2 ∧ 2 ≤ r.2.card ∧ r.2.card + 3 ≤ Fintype.card ι}
  let H := {r : ι × Finset ι // r.1 ≠ φ ∧ r.1 ∉ r.2 ∧ φ ∉ r.2 ∧
    1 ≤ r.2.card ∧ r.2.card + 3 ≤ Fintype.card ι}
  let F := ι ⊕ {r : ι × ι // r.1 ≠ r.2}
  let π : ι → (ι → K) →ₗ[K] K := LinearMap.proj
  let f : F → W →ₗ[K] K := Sum.elim (fun i => (π i).comp W.subtype)
    (fun r => (π r.1.1 - π r.1.2).comp W.subtype)
  let L : O ⊕ H → W →ₗ[K] V := Sum.elim
    (fun r => (channelMap p r.1.2).comp ((softCoefficients r.1.1).comp W.subtype))
    (fun r => (halfChannelMap p r.1.2 φ).comp ((softCoefficients r.1.1).comp W.subtype))
  let Q : O ⊕ H → LinearMap.BilinForm K W := fun r => g.compl₁₂ (L r) (L r)
  let : Fintype O := by dsimp [O]; infer_instance
  let : Fintype H := by dsimp [H]; infer_instance
  let : Fintype F := by dsimp [F]; infer_instance
  have hQ : ∀ r, ∃ a : W, Q r a a ≠ 0 := by
    rintro (r | r)
    · obtain ⟨b, hbℓ, hb, hnorm⟩ :=
        ordinary_quadratic_witness g p hrank hN hsym hnull hgen r.1.1 r.1.2
          r.2.1 r.2.2.1 r.2.2.2
      obtain ⟨a, ha⟩ := conservation_test_point p hsum r.1.1 b hbℓ hb
      refine ⟨a, ?_⟩
      change g (channelMap p r.1.2 (softCoefficients r.1.1 (a : ι → K)))
        (channelMap p r.1.2 (softCoefficients r.1.1 (a : ι → K))) ≠ 0
      rw [ha]
      exact hnorm
    · obtain ⟨b, hbℓ, hb, hnorm⟩ :=
        half_quadratic_witness g p hrank hN hsym hnull hgen r.1.1 φ r.1.2
          r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
      obtain ⟨a, ha⟩ := conservation_test_point p hsum r.1.1 b hbℓ hb
      refine ⟨a, ?_⟩
      change g (halfChannelMap p r.1.2 φ (softCoefficients r.1.1 (a : ι → K)))
        (halfChannelMap p r.1.2 φ (softCoefficients r.1.1 (a : ι → K))) ≠ 0
      simpa only [ha, halfChannelMap_apply] using hnorm
  have hspan := rankAfterDeletionContract K V ι p hrank (by omega) hgen.1
  obtain ⟨a0, ha0, ha0ne, ha0inj, _⟩ := ConservedShift.exists_conserved_shift p hsum hspan
  let aW : W := ⟨a0, ConservedShift.mem_conservationKernel.mpr ha0⟩
  have hf : ∀ r, ∃ a : W, f r a ≠ 0 := by
    rintro (i | r)
    · exact ⟨aW, ha0ne i⟩
    · exact ⟨aW, sub_ne_zero.mpr (ha0inj.ne r.2)⟩
  obtain ⟨a, hnorm, hlin⟩ := exists_common_quadratic_linear Q f hQ hf
  have hane (x : ι) : (a : ι → K) x ≠ 0 := hlin (Sum.inl x)
  have hainj : Function.Injective (a : ι → K) := by
    intro i j h
    by_contra hij
    have hr : (a : ι → K) i - (a : ι → K) j ≠ 0 := hlin (Sum.inr ⟨(i, j), hij⟩)
    exact hr (sub_eq_zero.mpr h)
  refine ⟨a, ConservedShift.mem_conservationKernel.mp a.2, hane, hainj, ?_, ?_⟩
  · intro ℓ C hℓ hC hC'
    have hn := hnorm (Sum.inl ⟨(ℓ, C), hℓ, hC, hC'⟩)
    rw [shifted_sum_at_soft p (a : ι → K) ℓ (hane ℓ) C, bilin_smul_smul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hane ℓ)) (inv_ne_zero (hane ℓ))) hn
  · intro ℓ I hℓφ hℓ hφ hI hI'
    have hn := hnorm (Sum.inr ⟨(ℓ, I), hℓφ, hℓ, hφ, hI, hI'⟩)
    have hv : (∑ x ∈ I, sh p a ((a : ι → K) ℓ)⁻¹ x) +
        (2 : K)⁻¹ • sh p a ((a : ι → K) ℓ)⁻¹ φ =
        ((a : ι → K) ℓ)⁻¹ • halfChannelMap p I φ (softCoefficients ℓ (a : ι → K)) := by
      rw [shifted_sum_at_soft p (a : ι → K) ℓ (hane ℓ) I,
        soft_point_eq p (a : ι → K) ℓ (hane ℓ)]
      rw [halfChannelMap_apply, smul_add, smul_comm (2 : K)⁻¹]
      rfl
    rw [hv, bilin_smul_smul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hane ℓ)) (inv_ne_zero (hane ℓ))) hn

end Avoidance

end PionProjection.SoftShift
