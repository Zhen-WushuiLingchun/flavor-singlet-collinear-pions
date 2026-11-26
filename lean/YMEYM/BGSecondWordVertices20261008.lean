import YMEYM.BGSecondWordSupport20261008

/-! Every actual signed vertex whose second partition splits J is zero,
provided its first partition has the full I child. No additional word support,
second-word Nodup, regular mass or residue equality is an input. -/
noncomputable section
namespace YMEYM.BGSecondWordVertices20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorVertexCut20261008 BGSecondWordSupport20261008
open ChiralSoftRegular
variable {K : Type*} [Field K]

theorem decomp2_matching_second_cut
    (X I Z U J V : List ℕ) (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hb : b ∈ decomp2 (U ++ J ++ V)) (hcut : hasCut2 I a)
    (C₁ C₂ : List ℕ) (hcs : [C₁,C₂].Perm [b.1,b.2])
    (h₁ : C₁.Perm a.1) (h₂ : C₂.Perm a.2) : hasCut2 J b := by
  have hh := matched_blocks_second_cut X I Z U J V hA hJI
    [a.1,a.2] [b.1,b.2] [C₁,C₂]
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
      (decomp2_spec _ _ ha).2.2)
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
      (decomp2_spec _ _ hb).2.2)
    hcs (.cons h₁ (.cons h₂ .nil)) (by simpa [hasCut2] using hcut)
  simpa [hasCut2] using hh

theorem decomp3_matching_second_cut
    (X I Z U J V : List ℕ) (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hb : b ∈ decomp3 (U ++ J ++ V)) (hcut : hasCut3 I a)
    (C₁ C₂ C₃ : List ℕ) (hcs : [C₁,C₂,C₃].Perm [b.1,b.2.1,b.2.2])
    (h₁ : C₁.Perm a.1) (h₂ : C₂.Perm a.2.1) (h₃ : C₃.Perm a.2.2) :
    hasCut3 J b := by
  have hh := matched_blocks_second_cut X I Z U J V hA hJI
    [a.1,a.2.1,a.2.2] [b.1,b.2.1,b.2.2] [C₁,C₂,C₃]
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp3_spec ha).2.2.2)
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp3_spec hb).2.2.2)
    hcs (.cons h₁ (.cons h₂ (.cons h₃ .nil))) (by simpa [hasCut3] using hcut)
  simpa [hasCut3] using hh

theorem decomp4_matching_second_cut
    (X I Z U J V : List ℕ) (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hb : b ∈ decomp4 (U ++ J ++ V)) (hcut : hasCut4 I a)
    (C₁ C₂ C₃ C₄ : List ℕ)
    (hcs : [C₁,C₂,C₃,C₄].Perm [b.1,b.2.1,b.2.2.1,b.2.2.2])
    (h₁ : C₁.Perm a.1) (h₂ : C₂.Perm a.2.1)
    (h₃ : C₃.Perm a.2.2.1) (h₄ : C₄.Perm a.2.2.2) : hasCut4 J b := by
  have hh := matched_blocks_second_cut X I Z U J V hA hJI
    [a.1,a.2.1,a.2.2.1,a.2.2.2] [b.1,b.2.1,b.2.2.1,b.2.2.2] [C₁,C₂,C₃,C₄]
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp4_spec ha).2.2.2.2)
    (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp4_spec hb).2.2.2.2)
    hcs (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil))))
    (by simpa [hasCut4] using hcut)
  simpa [hasCut4] using hh

/-- Both orders of the original truncated quadratic product vanish. -/
theorem quadratic_monomial_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hb : b ∈ decomp2 (U ++ J ++ V)) (hcut : hasCut2 I a)
    (hsplit : ¬ hasCut2 J b) (C₁ C₂ : List ℕ)
    (hcs : [C₁,C₂].Perm [b.1,b.2]) :
    truncatedProduct (phi s a.1 C₁) (phi s a.2 C₂) = (0, 0) := by
  by_contra hn
  have h₁ : C₁.Perm a.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp, truncatedProduct])
  have h₂ : C₂.Perm a.2 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp, truncatedProduct])
  exact hsplit (decomp2_matching_second_cut X I Z U J V hA hJI a b ha hb hcut
    C₁ C₂ hcs h₁ h₂)

/-- This covers all six literal cubic matchings, independently of kdot. -/
theorem cubic_monomial_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hb : b ∈ decomp3 (U ++ J ++ V)) (hcut : hasCut3 I a)
    (hsplit : ¬ hasCut3 J b) (C₁ C₂ C₃ : List ℕ)
    (hcs : [C₁,C₂,C₃].Perm [b.1,b.2.1,b.2.2]) :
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
  exact hsplit (decomp3_matching_second_cut X I Z U J V hA hJI a b ha hb hcut
    C₁ C₂ C₃ hcs h₁ h₂ h₃)

/-- All sixteen actual quartic source monomials are among these matchings. -/
theorem quartic_monomial_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hb : b ∈ decomp4 (U ++ J ++ V)) (hcut : hasCut4 I a)
    (hsplit : ¬ hasCut4 J b) (C₁ C₂ C₃ C₄ : List ℕ)
    (hcs : [C₁,C₂,C₃,C₄].Perm [b.1,b.2.1,b.2.2.1,b.2.2.2]) :
    (phi s a.1 C₁).1 * (phi s a.2.1 C₂).1 *
      (phi s a.2.2.1 C₃).1 * (phi s a.2.2.2 C₄).1 = 0 := by
  by_contra hn
  have h₁ : C₁.Perm a.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  have h₂ : C₂.Perm a.2.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  have h₃ : C₃.Perm a.2.2.1 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  have h₄ : C₄.Perm a.2.2.2 := by
    by_contra hp
    exact hn (by simp [phi_zero_of_not_perm s hp])
  exact hsplit (decomp4_matching_second_cut X I Z U J V hA hJI a b ha hb hcut
    C₁ C₂ C₃ C₄ hcs h₁ h₂ h₃ h₄)

theorem quadTerm_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z))
    (hb : b ∈ decomp2 (U ++ J ++ V)) (hcut : hasCut2 I a)
    (hsplit : ¬ hasCut2 J b) : quadTerm (phi s) a b = (0, 0) := by
  have h := quadratic_monomial_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit
  rw [quadTerm, h b.1 b.2 (List.Perm.refl _), h b.2 b.1 (List.Perm.swap _ _ _)]
  ext <;> simp


/-- The eight signed cubic entries keep both original kdot prefactors. -/
theorem actualCubTerm_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hb : b ∈ decomp3 (U ++ J ++ V)) (hcut : hasCut3 I a)
    (hsplit : ¬ hasCut3 J b) (t : ℕ → ℕ → K) : actualCubTerm t (phi s) a b = 0 := by
  have h := cubic_monomial_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit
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

theorem actualVertex3_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z))
    (hb : b ∈ decomp3 (U ++ J ++ V)) (hcut : hasCut3 I a)
    (hsplit : ¬ hasCut3 J b) (t : ℕ → ℕ → K) : actualVertex3 t (phi s) a b = (0, 0) := by
  rw [actualVertex3, actualCubTerm_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit t]

/-- Exactly the sixteen frozen quartic monomials, with every original sign. -/
theorem quartTerm_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hb : b ∈ decomp4 (U ++ J ++ V)) (hcut : hasCut4 I a)
    (hsplit : ¬ hasCut4 J b) : BGQuarticCut165.quartTerm (phi s) a b = 0 := by
  have h := quartic_monomial_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit
  have z0132 := h b.1 b.2.1 b.2.2.2 b.2.2.1 (by
    simpa using (show ([0,1,3,2] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z0123 := h b.1 b.2.1 b.2.2.1 b.2.2.2 (List.Perm.refl _)
  have z0213 := h b.1 b.2.2.1 b.2.1 b.2.2.2 (by
    simpa using (show ([0,2,1,3] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z0312 := h b.1 b.2.2.2 b.2.1 b.2.2.1 (by
    simpa using (show ([0,3,1,2] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z1023 := h b.2.1 b.1 b.2.2.1 b.2.2.2 (by
    simpa using (show ([1,0,2,3] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z1032 := h b.2.1 b.1 b.2.2.2 b.2.2.1 (by
    simpa using (show ([1,0,3,2] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z1203 := h b.2.1 b.2.2.1 b.1 b.2.2.2 (by
    simpa using (show ([1,2,0,3] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z1302 := h b.2.1 b.2.2.2 b.1 b.2.2.1 (by
    simpa using (show ([1,3,0,2] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z2031 := h b.2.2.1 b.1 b.2.2.2 b.2.1 (by
    simpa using (show ([2,0,3,1] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z2130 := h b.2.2.1 b.2.1 b.2.2.2 b.1 (by
    simpa using (show ([2,1,3,0] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z2301 := h b.2.2.1 b.2.2.2 b.1 b.2.1 (by
    simpa using (show ([2,3,0,1] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z2310 := h b.2.2.1 b.2.2.2 b.2.1 b.1 (by
    simpa using (show ([2,3,1,0] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z3021 := h b.2.2.2 b.1 b.2.2.1 b.2.1 (by
    simpa using (show ([3,0,2,1] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z3120 := h b.2.2.2 b.2.1 b.2.2.1 b.1 (by
    simpa using (show ([3,1,2,0] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z3201 := h b.2.2.2 b.2.2.1 b.1 b.2.1 (by
    simpa using (show ([3,2,0,1] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  have z3210 := h b.2.2.2 b.2.2.1 b.2.1 b.1 (by
    simpa using (show ([3,2,1,0] : List (Fin 4)).Perm [0,1,2,3] from by decide).map
      (![b.1,b.2.1,b.2.2.1,b.2.2.2] : Fin 4 → List ℕ))
  simp only [BGQuarticCut165.quartTerm,z0132,z0123,z0213,z0312,z1023,z1032,z1203,z1302,z2031,z2130,z2301,z2310,z3021,z3120,z3201,z3210,sub_zero,add_zero]

theorem actualVertex4_second_split_zero
    (s : ℕ → ℕ → K) (X I Z U J V : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hJI : J.Perm I)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z))
    (hb : b ∈ decomp4 (U ++ J ++ V)) (hcut : hasCut4 I a)
    (hsplit : ¬ hasCut4 J b) : actualVertex4 (phi s) a b = (0, 0) := by
  rw [actualVertex4, quartTerm_second_split_zero s X I Z U J V hA hJI a b ha hb hcut hsplit]

end YMEYM.BGSecondWordVertices20261008
