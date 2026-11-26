import YMEYM.DiskInsertionQuadratic
import YMEYM.DiskCorrectionShuffle

/-! Support and ungated equations for the literal second-order BG current.
These lemmas are algebraic preparation for its inhomogeneous insertion law. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionEquation
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingShuffle DiskCorrectionShuffle
open DiskLeadingEquation DiskLeadingDuality DiskWeightedInsertion DiskWordConvolution
open DiskEndpointOperator DiskInsertionMass DiskInsertionQuadratic
open DiskShufflePrimitive CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

/-- Multiset support in the second word. -/
def WordSupport (A : List ℕ) (f : List ℕ → K) : Prop :=
  ∀ B, ¬ B.Perm A → f B = 0

theorem support_permute {A C : List ℕ} {f : List ℕ → K}
    (hf : WordSupport A f) (h : A.Perm C) : WordSupport C f := by
  intro B hb
  exact hf B (fun hp => hb (hp.trans h))

theorem support_add {A : List ℕ} {f g : List ℕ → K}
    (hf : WordSupport A f) (hg : WordSupport A g) :
    WordSupport A (fun B => f B + g B) := by
  intro B hb
  change f B + g B = 0
  rw [hf B hb,hg B hb,add_zero]

theorem support_sub {A : List ℕ} {f g : List ℕ → K}
    (hf : WordSupport A f) (hg : WordSupport A g) :
    WordSupport A (fun B => f B - g B) := by
  intro B hb
  change f B - g B = 0
  rw [hf B hb,hg B hb,sub_self]

theorem support_smul {A : List ℕ} {f : List ℕ → K}
    (c : K) (hf : WordSupport A f) : WordSupport A (fun B => c*f B) := by
  intro B hb
  change c * f B = 0
  rw [hf B hb,mul_zero]

theorem support_sum {I : Type*} (L : List I) (f : I → List ℕ → K) (A : List ℕ)
    (hf : ∀ i∈L, WordSupport A (f i)) :
    WordSupport A (fun B => (L.map fun i => f i B).sum) := by
  intro B hb
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact hf i hi B hb

theorem support_convolution {A C : List ℕ} {f g : List ℕ → K}
    (hf : WordSupport A f) (hg : WordSupport C g) :
    WordSupport (A++C) (convolution f g) := by
  intro B hb
  unfold convolution cutSum
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  change f p.1 * g p.2 = 0
  by_cases h1 : p.1.Perm A
  · have h2 : ¬ p.2.Perm C := by
      intro h2
      exact hb ((mem_cuts.mp hp) ▸ h1.append h2)
    rw [hg p.2 h2,mul_zero]
  · rw [hf p.1 h1,zero_mul]

theorem support_commutator {A C : List ℕ} {f g : List ℕ → K}
    (hf : WordSupport A f) (hg : WordSupport C g) :
    WordSupport (A++C) (DiskWordConvolution.commutator f g) :=
  support_sub (support_convolution hf hg)
    (support_permute (support_convolution hg hf) List.perm_append_comm)

theorem phi_leading_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => (phi s A B).1) := by
  intro B hb
  simp only [phi_zero_of_not_perm s hb]

theorem phi_correction_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => (phi s A B).2) := by
  intro B hb
  simp only [phi_zero_of_not_perm s hb]

theorem quad_snd_commutators (s : ℕ → ℕ → K) (A B : List ℕ) :
    (quadPart (phi s) A B).2 = ((decomp2 A).map fun a =>
      DiskWordConvolution.commutator (fun w => (phi s a.1 w).1)
        (fun w => (phi s a.2 w).2) B +
      DiskWordConvolution.commutator (fun w => (phi s a.1 w).2)
        (fun w => (phi s a.2 w).1) B).sum := by
  simp only [quadPart,snd_list_sum,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  unfold DiskWordConvolution.commutator
  rw [← decomp_commutator _ _ (phiFuel_leading_primitive s a.1.length a.1).1
      (phiFuel_correction_primitive s a.2.length a.2).1,
    ← decomp_commutator _ _ (phiFuel_correction_primitive s a.1.length a.1).1
      (phiFuel_leading_primitive s a.2.length a.2).1, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b _
  ring

theorem cub_commutators (s : ℕ → ℕ → K) (A B : List ℕ) :
    cubPart s (phi s) A B = ((decomp3 A).map fun a =>
      kdot s a.1 a.2.1 * DiskWordConvolution.commutator
        (fun w => (phi s a.1 w).1)
        (DiskWordConvolution.commutator (fun w => (phi s a.2.2 w).1)
          (fun w => (phi s a.2.1 w).1)) B +
      kdot s a.2.1 a.2.2 * DiskWordConvolution.commutator
        (DiskWordConvolution.commutator (fun w => (phi s a.2.1 w).1)
          (fun w => (phi s a.1 w).1)) (fun w => (phi s a.2.2 w).1) B).sum := by
  unfold cubPart
  congr 1
  apply List.map_congr_left
  intro a _
  rw [← cubic12_lie _ _ _ (phiFuel_leading_primitive s a.1.length a.1).1
      (phiFuel_leading_primitive s a.2.1.length a.2.1).1
      (phiFuel_leading_primitive s a.2.2.length a.2.2).1,
    ← cubic23_lie _ _ _ (phiFuel_leading_primitive s a.1.length a.1).1
      (phiFuel_leading_primitive s a.2.1.length a.2.1).1
      (phiFuel_leading_primitive s a.2.2.length a.2.2).1]
  simp only [sum_map_add,List.sum_map_mul_left]

set_option maxHeartbeats 2000000 in
theorem quart_commutators (s : ℕ → ℕ → K) (A B : List ℕ) :
    quartPart (phi s) A B = ((decomp4 A).map fun a =>
      DiskWordConvolution.commutator
        (DiskWordConvolution.commutator (fun w => (phi s a.1 w).1)
          (fun w => (phi s a.2.1 w).1))
        (DiskWordConvolution.commutator (fun w => (phi s a.2.2.2 w).1)
          (fun w => (phi s a.2.2.1 w).1)) B +
      DiskWordConvolution.commutator
        (DiskWordConvolution.commutator (fun w => (phi s a.1 w).1)
          (fun w => (phi s a.2.2.1 w).1))
        (DiskWordConvolution.commutator (fun w => (phi s a.2.1 w).1)
          (fun w => (phi s a.2.2.2 w).1)) B).sum := by
  unfold quartPart
  congr 1
  apply List.map_congr_left
  intro a _
  exact quartic_lie (fun b => (phi s a.1 b).1) (fun b => (phi s a.2.1 b).1)
    (fun b => (phi s a.2.2.1 b).1) (fun b => (phi s a.2.2.2 b).1)
    (phiFuel_leading_primitive s a.1.length a.1).1
    (phiFuel_leading_primitive s a.2.1.length a.2.1).1
    (phiFuel_leading_primitive s a.2.2.1.length a.2.2.1).1
    (phiFuel_leading_primitive s a.2.2.2.length a.2.2.2).1 B

theorem quad_correction_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => (quadPart (phi s) A B).2) := by
  have hfun := funext (quad_snd_commutators s A)
  rw [hfun]
  apply support_sum
  intro a ha
  rw [← (decomp2_spec _ _ ha).2.2]
  exact support_add
    (support_commutator (phi_leading_support s _) (phi_correction_support s _))
    (support_commutator (phi_correction_support s _) (phi_leading_support s _))

theorem cubic_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => cubPart s (phi s) A B) := by
  rw [funext (cub_commutators s A)]
  apply support_sum
  intro a ha
  obtain ⟨_,_,_,he⟩ := decomp3_spec ha
  rw [← he]
  apply support_add
  · apply support_smul
    apply support_permute (support_commutator (phi_leading_support s _)
      (support_commutator (phi_leading_support s _) (phi_leading_support s _)))
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    omega
  · apply support_smul
    apply support_permute (support_commutator
      (support_commutator (phi_leading_support s _) (phi_leading_support s _))
      (phi_leading_support s _))
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    omega

theorem quartic_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => quartPart (phi s) A B) := by
  rw [funext (quart_commutators s A)]
  apply support_sum
  intro a ha
  obtain ⟨_,_,_,_,he⟩ := decomp4_spec ha
  rw [← he]
  apply support_add
  all_goals
    apply support_permute (support_commutator
      (support_commutator (phi_leading_support s _) (phi_leading_support s _))
      (support_commutator (phi_leading_support s _) (phi_leading_support s _)))
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_append]
    omega

theorem numer_correction_support (s : ℕ → ℕ → K) (A : List ℕ) :
    WordSupport A (fun B => (numer s A B).2) :=
  support_add (support_add (quad_correction_support s A) (cubic_support s A))
    (quartic_support s A)

theorem phi_snd_recursion (s : ℕ → ℕ → K) (A B : List ℕ) (hA : 2 ≤ A.length) :
    (phi s A B).2 = (numer s A B).2 / sA s A := by
  by_cases hp : B.Perm A
  · rw [phi_val s hA hp]
  · have hz : (numer s A B).2 = 0 := numer_correction_support s A B hp
    rw [phi_zero_of_not_perm s hp,hz,zero_div]

theorem mass_correction (s : ℕ → ℕ → K) (A B : List ℕ)
    (hr : 2 ≤ A.length → sA s A ≠ 0) :
    sA s A * (phi s A B).2 = (numer s A B).2 := by
  by_cases hA : 2 ≤ A.length
  · rw [phi_snd_recursion s A B hA]
    field_simp [hr hA]
  · cases A with
    | nil => simp [sA,numer,numerAux,quadPart,cubPart,quartPart,decomp2,decomp3,decomp4]
    | cons a A =>
      have hnil : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hA;omega)
      subst A
      simp [sA,numer,numerAux,quadPart,cubPart,quartPart,decomp2,decomp3,decomp4]

end YMEYM.DiskCorrectionEquation
