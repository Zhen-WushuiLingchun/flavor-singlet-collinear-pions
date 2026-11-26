import YMEYM.BGSecondWordGrouping20261008

/-! The unsupported global branch is zero in both literal BG components.
This needs neither Nodup nor any nonzero mass or cut hypothesis. -/
noncomputable section
namespace YMEYM.BGSecondWordOffSupport20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorVertexCut20261008 BGSecondWordSupport20261008
open ChiralSoftRegular
variable {K : Type*} [Field K]

theorem quadratic_product_zero_of_not_perm (s : ℕ → ℕ → K)
    (A₁ A₂ C₁ C₂ : List ℕ) (hnot : ¬ (C₁ ++ C₂).Perm (A₁ ++ A₂)) :
    truncatedProduct (phi s A₁ C₁) (phi s A₂ C₂) = (0, 0) := by
  by_contra hn
  have h₁ : C₁.Perm A₁ := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp, truncatedProduct])
  have h₂ : C₂.Perm A₂ := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp, truncatedProduct])
  exact hnot (h₁.append h₂)

theorem quadTerm_zero_of_not_perm (s : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ) (hnot : ¬ (b.1 ++ b.2).Perm (a.1 ++ a.2)) :
    quadTerm (phi s) a b = (0, 0) := by
  have hswap : ¬ (b.2 ++ b.1).Perm (a.1 ++ a.2) :=
    fun hp => hnot (List.perm_append_comm.trans hp)
  rw [quadTerm, quadratic_product_zero_of_not_perm s _ _ _ _ hnot,
    quadratic_product_zero_of_not_perm s _ _ _ _ hswap]
  ext <;> simp

theorem cubic_product_zero_of_not_perm (s : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ × List ℕ)
    (hnot : ¬ (b.1 ++ b.2.1 ++ b.2.2).Perm (a.1 ++ a.2.1 ++ a.2.2))
    (C₁ C₂ C₃ : List ℕ) (hcs : [C₁,C₂,C₃].Perm [b.1,b.2.1,b.2.2]) :
    (phi s a.1 C₁).1 * (phi s a.2.1 C₂).1 * (phi s a.2.2 C₃).1 = 0 := by
  by_contra hn
  have h₁ : C₁.Perm a.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  have h₂ : C₂.Perm a.2.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  have h₃ : C₃.Perm a.2.2 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  apply hnot
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    using matched_blocks_global_support [a.1,a.2.1,a.2.2] [b.1,b.2.1,b.2.2]
      [C₁,C₂,C₃] hcs (.cons h₁ (.cons h₂ (.cons h₃ .nil)))

theorem actualCubTerm_zero_of_not_perm (s t : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ × List ℕ)
    (hnot : ¬ (b.1 ++ b.2.1 ++ b.2.2).Perm (a.1 ++ a.2.1 ++ a.2.2)) :
    actualCubTerm t (phi s) a b = 0 := by
  have h := cubic_product_zero_of_not_perm s a b hnot
  have z021 := h b.1 b.2.2 b.2.1 (by
    simpa using (show ([0,2,1] : List (Fin 3)).Perm [0,1,2] from by decide).map
      (![b.1,b.2.1,b.2.2] : Fin 3 → List ℕ))
  have z012 := h b.1 b.2.1 b.2.2 (List.Perm.refl _)
  have z201 := h b.2.2 b.1 b.2.1 (by
    simpa using (show ([2,0,1] : List (Fin 3)).Perm [0,1,2] from by decide).map
      (![b.1,b.2.1,b.2.2] : Fin 3 → List ℕ))
  have z210 := h b.2.2 b.2.1 b.1 (by
    simpa using (show ([2,1,0] : List (Fin 3)).Perm [0,1,2] from by decide).map
      (![b.1,b.2.1,b.2.2] : Fin 3 → List ℕ))
  have z102 := h b.2.1 b.1 b.2.2 (by
    simpa using (show ([1,0,2] : List (Fin 3)).Perm [0,1,2] from by decide).map
      (![b.1,b.2.1,b.2.2] : Fin 3 → List ℕ))
  have z120 := h b.2.1 b.2.2 b.1 (by
    simpa using (show ([1,2,0] : List (Fin 3)).Perm [0,1,2] from by decide).map
      (![b.1,b.2.1,b.2.2] : Fin 3 → List ℕ))
  simp only [actualCubTerm,z021,z012,z201,z210,z102,z120,sub_zero,add_zero,mul_zero]

theorem actualVertex3_zero_of_not_perm (s t : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ × List ℕ)
    (hnot : ¬ (b.1 ++ b.2.1 ++ b.2.2).Perm (a.1 ++ a.2.1 ++ a.2.2)) :
    actualVertex3 t (phi s) a b = (0, 0) := by
  rw [actualVertex3, actualCubTerm_zero_of_not_perm s t a b hnot]

theorem actualVertex4_zero_of_not_perm (s : ℕ → ℕ → K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ)
    (hnot : ¬ (b.1 ++ b.2.1 ++ b.2.2.1 ++ b.2.2.2).Perm
      (a.1 ++ a.2.1 ++ a.2.2.1 ++ a.2.2.2)) :
    actualVertex4 (phi s) a b = (0, 0) := by
  rw [actualVertex4, BGQuarticCut165.quartTerm_zero_of_not_perm s a b hnot]

/-- Both components of the original numerator have genuine global support. -/
theorem numer_zero_of_not_perm (s : ℕ → ℕ → K) (A B : List ℕ)
    (hnot : ¬ B.Perm A) : numer s A B = (0, 0) := by
  have h₂ : ((decomp2 A).map fun a =>
      ((decomp2 B).map (quadTerm (phi s) a)).sum).sum = (0, 0) := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    apply quadTerm_zero_of_not_perm
    simpa only [(decomp2_spec _ _ ha).2.2,(decomp2_spec _ _ hb).2.2] using hnot
  have h₃ : ((decomp3 A).map fun a =>
      ((decomp3 B).map (actualVertex3 s (phi s) a)).sum).sum = (0, 0) := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    apply actualVertex3_zero_of_not_perm
    simpa only [(decomp3_spec ha).2.2.2,(decomp3_spec hb).2.2.2] using hnot
  have h₄ : ((decomp4 A).map fun a =>
      ((decomp4 B).map (actualVertex4 (phi s) a)).sum).sum = (0, 0) := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    apply actualVertex4_zero_of_not_perm
    simpa only [(decomp4_spec ha).2.2.2.2,(decomp4_spec hb).2.2.2.2] using hnot
  rw [numer,numerAux_vertex_sums,h₂,h₃,h₄]
  ext <;> simp

end YMEYM.BGSecondWordOffSupport20261008
