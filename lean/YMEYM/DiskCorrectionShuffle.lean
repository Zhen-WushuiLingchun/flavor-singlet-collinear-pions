import YMEYM.DiskWordConvolution

set_option maxHeartbeats 2000000

/-! Lie-polynomial form of the actual second-order BG vertices. -/
namespace YMEYM.DiskCorrectionShuffle
open YMEYM.DiskShufflePrimitive YMEYM.DiskWordConvolution YMEYM.DiskLeadingShuffle
open YMEYM.CayleyRowIdentity YMEYM.CayleyShuffleSplits YMEYM.DiskPeriodBG
open YMEYM.DiskPeriodHomogeneity YMEYM.DiskKernelRows

variable {K : Type*} [Field K]

theorem primitive_add (f g : List ℕ → K) (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun w => f w + g w) := by
  constructor
  · simp [hf.1, hg.1]
  · intro u v hu hv
    change ((shuffles u v).map fun w => f w + g w).sum = 0
    rw [sum_map_add]
    change shuffleSum f u v + shuffleSum g u v = 0
    rw [hf.2 u v hu hv, hg.2 u v hu hv, add_zero]

theorem cubic12_lie (f g h : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) (w : List ℕ) :
    ((decomp3 w).map fun b =>
      f b.1 * g b.2.2 * h b.2.1 - f b.1 * g b.2.1 * h b.2.2 +
      f b.2.2 * g b.1 * h b.2.1 - f b.2.2 * g b.2.1 * h b.1).sum =
      YMEYM.DiskWordConvolution.commutator f (YMEYM.DiskWordConvolution.commutator h g) w := by
  unfold YMEYM.DiskWordConvolution.commutator
  simp only [convolution_sub_left, convolution_sub_right, convolution_assoc]
  simp only [convolution_three, hf, hg, hh]
  simp only [← sum_map_sub, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b _
  ring

theorem cubic23_lie (f g h : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) (w : List ℕ) :
    ((decomp3 w).map fun b =>
      f b.2.1 * g b.1 * h b.2.2 - f b.1 * g b.2.1 * h b.2.2 +
      f b.2.1 * g b.2.2 * h b.1 - f b.2.2 * g b.2.1 * h b.1).sum =
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator g f) h w := by
  unfold YMEYM.DiskWordConvolution.commutator
  simp only [convolution_sub_left, convolution_sub_right, convolution_assoc]
  simp only [convolution_three, hf, hg, hh]
  simp only [← sum_map_sub, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b _
  ring

theorem quartic_lie (f g h j : List ℕ → K)
    (hf : f [] = 0) (hg : g [] = 0) (hh : h [] = 0) (hj : j [] = 0) (w : List ℕ) :
    ((decomp4 w).map fun b =>
      f b.1 * g b.2.1 * h b.2.2.2 * j b.2.2.1
    - f b.1 * g b.2.1 * h b.2.2.1 * j b.2.2.2
    + f b.1 * g b.2.2.1 * h b.2.1 * j b.2.2.2
    - f b.1 * g b.2.2.2 * h b.2.1 * j b.2.2.1
    + f b.2.1 * g b.1 * h b.2.2.1 * j b.2.2.2
    - f b.2.1 * g b.1 * h b.2.2.2 * j b.2.2.1
    - f b.2.1 * g b.2.2.1 * h b.1 * j b.2.2.2
    + f b.2.1 * g b.2.2.2 * h b.1 * j b.2.2.1
    - f b.2.2.1 * g b.1 * h b.2.2.2 * j b.2.1
    + f b.2.2.1 * g b.2.1 * h b.2.2.2 * j b.1
    + f b.2.2.1 * g b.2.2.2 * h b.1 * j b.2.1
    - f b.2.2.1 * g b.2.2.2 * h b.2.1 * j b.1
    + f b.2.2.2 * g b.1 * h b.2.2.1 * j b.2.1
    - f b.2.2.2 * g b.2.1 * h b.2.2.1 * j b.1
    - f b.2.2.2 * g b.2.2.1 * h b.1 * j b.2.1
    + f b.2.2.2 * g b.2.2.1 * h b.2.1 * j b.1).sum =
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator f g) (YMEYM.DiskWordConvolution.commutator j h) w +
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator f h) (YMEYM.DiskWordConvolution.commutator g j) w := by
  unfold YMEYM.DiskWordConvolution.commutator
  simp only [convolution_sub_left, convolution_sub_right, convolution_assoc]
  simp only [convolution_four, hf, hg, hh, hj]
  simp only [← sum_map_sub, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b _
  ring

theorem quad_snd_primitive (ph : List ℕ → List ℕ → K × K)
    (h0 : ∀ A, Primitive (fun B => (ph A B).1))
    (h2 : ∀ A, Primitive (fun B => (ph A B).2)) (A : List ℕ) :
    Primitive (fun B => (quadPart ph A B).2) := by
  have h := primitive_list_sum (decomp2 A)
    (fun a w => YMEYM.DiskWordConvolution.commutator (fun b => (ph a.1 b).1) (fun b => (ph a.2 b).2) w +
      YMEYM.DiskWordConvolution.commutator (fun b => (ph a.1 b).2) (fun b => (ph a.2 b).1) w)
    (fun a _ => primitive_add _ _
      (commutator_primitive _ _ (h0 a.1) (h2 a.2))
      (commutator_primitive _ _ (h2 a.1) (h0 a.2)))
  convert h using 1
  funext B
  simp only [quadPart, snd_list_sum, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  unfold YMEYM.DiskWordConvolution.commutator
  rw [← decomp_commutator _ _ (h0 a.1).1 (h2 a.2).1,
    ← decomp_commutator _ _ (h2 a.1).1 (h0 a.2).1, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b _
  ring

theorem cub_primitive (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (h0 : ∀ A, Primitive (fun B => (ph A B).1)) (A : List ℕ) :
    Primitive (fun B => cubPart s ph A B) := by
  have h := primitive_list_sum (decomp3 A)
    (fun a w => kdot s a.1 a.2.1 *
      YMEYM.DiskWordConvolution.commutator (fun b => (ph a.1 b).1)
        (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.2.2 b).1) (fun b => (ph a.2.1 b).1)) w +
      kdot s a.2.1 a.2.2 *
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.2.1 b).1) (fun b => (ph a.1 b).1))
        (fun b => (ph a.2.2 b).1) w)
    (fun a _ => primitive_add _ _
      (primitive_smul _ _ (commutator_primitive _ _ (h0 a.1)
        (commutator_primitive _ _ (h0 a.2.2) (h0 a.2.1))))
      (primitive_smul _ _ (commutator_primitive _ _
        (commutator_primitive _ _ (h0 a.2.1) (h0 a.1)) (h0 a.2.2))))
  convert h using 1
  funext B
  unfold cubPart
  congr 1
  apply List.map_congr_left
  intro a _
  rw [← cubic12_lie _ _ _ (h0 a.1).1 (h0 a.2.1).1 (h0 a.2.2).1,
    ← cubic23_lie _ _ _ (h0 a.1).1 (h0 a.2.1).1 (h0 a.2.2).1]
  simp only [sum_map_add, List.sum_map_mul_left]

theorem quart_primitive (ph : List ℕ → List ℕ → K × K)
    (h0 : ∀ A, Primitive (fun B => (ph A B).1)) (A : List ℕ) :
    Primitive (fun B => quartPart ph A B) := by
  have h := primitive_list_sum (decomp4 A)
    (fun a w =>
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.1 b).1) (fun b => (ph a.2.1 b).1))
        (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.2.2.2 b).1) (fun b => (ph a.2.2.1 b).1)) w +
      YMEYM.DiskWordConvolution.commutator (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.1 b).1) (fun b => (ph a.2.2.1 b).1))
        (YMEYM.DiskWordConvolution.commutator (fun b => (ph a.2.1 b).1) (fun b => (ph a.2.2.2 b).1)) w)
    (fun a _ => primitive_add _ _
      (commutator_primitive _ _
        (commutator_primitive _ _ (h0 a.1) (h0 a.2.1))
        (commutator_primitive _ _ (h0 a.2.2.2) (h0 a.2.2.1)))
      (commutator_primitive _ _
        (commutator_primitive _ _ (h0 a.1) (h0 a.2.2.1))
        (commutator_primitive _ _ (h0 a.2.1) (h0 a.2.2.2))))
  convert h using 1
  funext B
  unfold quartPart
  congr 1
  apply List.map_congr_left
  intro a _
  exact quartic_lie (fun b => (ph a.1 b).1) (fun b => (ph a.2.1 b).1)
    (fun b => (ph a.2.2.1 b).1) (fun b => (ph a.2.2.2 b).1)
    (h0 a.1).1 (h0 a.2.1).1 (h0 a.2.2.1).1 (h0 a.2.2.2).1 B

theorem numerAux_snd_primitive (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (h0 : ∀ A, Primitive (fun B => (ph A B).1))
    (h2 : ∀ A, Primitive (fun B => (ph A B).2)) (A : List ℕ) :
    Primitive (fun B => (numerAux s ph A B).2) :=
  primitive_add _ _ (primitive_add _ _
    (quad_snd_primitive ph h0 h2 A) (cub_primitive s ph h0 A)) (quart_primitive ph h0 A)

theorem phiFuel_correction_primitive (s : ℕ → ℕ → K) (fuel : ℕ) (A : List ℕ) :
    Primitive (fun B => (phiFuel s fuel A B).2) := by
  induction fuel generalizing A with
  | zero =>
    constructor
    · rfl
    · intro u v _ _; simp [shuffleSum, phiFuel]
  | succ fuel ih =>
    constructor
    · by_cases hA : A = []
      · subst A; simp [phiFuel, numerAux, quadPart, cubPart, quartPart,
          decomp2, decomp3, decomp4]
      · simp [phiFuel, List.length_eq_zero_iff, hA]
    · intro u v hu hv
      by_cases hp : (u ++ v).Perm A
      · have hlen : 2 ≤ A.length := by
          have he := hp.length_eq
          have hu' := List.length_pos_iff.mpr hu
          have hv' := List.length_pos_iff.mpr hv
          simp only [List.length_append] at he
          omega
        have heq : shuffleSum (fun B => (phiFuel s (fuel + 1) A B).2) u v =
            shuffleSum (fun B => (numerAux s (phiFuel s fuel) A B).2) u v / sA s A := by
          simp only [shuffleSum, div_eq_mul_inv, ← List.sum_map_mul_right]
          congr 1
          apply List.map_congr_left
          intro B hB
          have hb := (perm_of_mem_shuffles u v B hB).trans hp
          have hgate : A.length = B.length ∧ B.Perm A := ⟨hb.length_eq.symm, hb⟩
          simp only [phiFuel, if_pos hgate, if_neg (show A.length ≠ 1 by omega), div_eq_mul_inv]
        rw [heq, (numerAux_snd_primitive s _
          (phiFuel_leading_primitive s fuel) ih A).2 u v hu hv, zero_div]
      · apply List.sum_eq_zero
        intro z hz
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz
        have hn : ¬ B.Perm A := fun h => hp ((perm_of_mem_shuffles u v B hB).symm.trans h)
        simp [phiFuel, hn]

theorem phi_correction_shuffle (s : ℕ → ℕ → K) (A u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun B => (phi s A B).2).sum = 0 :=
  (phiFuel_correction_primitive s A.length A).2 u v hu hv

theorem numer_correction_shuffle (s : ℕ → ℕ → K) (A u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun B => (numer s A B).2).sum = 0 :=
  (numerAux_snd_primitive s (phi s)
    (fun C => phiFuel_leading_primitive s C.length C)
    (fun C => phiFuel_correction_primitive s C.length C) A).2 u v hu hv

end YMEYM.DiskCorrectionShuffle
