import YMEYM.BGSecondWordOffSupport20261008

/-! Literal nonconsecutive support base: an exact internal I child is zero
if the second word contains no contiguous permutation of I. A larger encompassing
child needs the separate strict cut induction; it is not set to zero here. -/
noncomputable section
namespace YMEYM.BGSecondWordNonconsecutive20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorVertexCut20261008
variable {K : Type*} [Field K]

def HasSecondCut (I B : List ℕ) : Prop :=
  ∃ U J V, B = U ++ J ++ V ∧ J.Perm I

/-- Each literal block has its actual exterior words in the original list. -/
theorem block_context_flatten (blocks : List (List ℕ)) (C : List ℕ)
    (hC : C ∈ blocks) : ∃ U V, blocks.flatten = U ++ C ++ V := by
  induction blocks with
  | nil => simp at hC
  | cons D blocks ih =>
    simp only [List.mem_cons] at hC
    rcases hC with rfl | hC
    · exact ⟨[],blocks.flatten,by simp⟩
    · obtain ⟨U,V,he⟩ := ih hC
      exact ⟨D ++ U,V,by simp only [List.flatten_cons,he,List.append_assoc]⟩

/-- Exact internal-current support excludes every nonconsecutive cut. -/
theorem phi_internal_zero_of_no_second_cut
    (s : ℕ → ℕ → K) (I B C : List ℕ) (hno : ¬ HasSecondCut I B)
    (hc : ∃ U V, B = U ++ C ++ V) : phi s I C = (0, 0) := by
  apply phi_zero_of_not_perm s
  intro hp
  obtain ⟨U,V,he⟩ := hc
  exact hno ⟨U,C,V,he,hp⟩

theorem phi_internal_block_zero_of_no_second_cut
    (s : ℕ → ℕ → K) (I B : List ℕ) (hno : ¬ HasSecondCut I B)
    (blocks : List (List ℕ)) (hb : blocks.flatten = B)
    (C : List ℕ) (hC : C ∈ blocks) : phi s I C = (0, 0) := by
  apply phi_internal_zero_of_no_second_cut s I B C hno
  simpa only [hb] using block_context_flatten blocks C hC

/-- Both quadratic components vanish whenever a first child is exactly I. -/
theorem quadTerm_exact_internal_zero
    (s : ℕ → ℕ → K) (I B : List ℕ) (hno : ¬ HasSecondCut I B)
    (a b : List ℕ × List ℕ) (hb : b ∈ decomp2 B)
    (hfirst : a.1 = I ∨ a.2 = I) : quadTerm (phi s) a b = (0, 0) := by
  have he : [b.1,b.2].flatten = B := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
      (decomp2_spec _ _ hb).2.2
  have h₁ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.1 (by simp)
  have h₂ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2 (by simp)
  rcases hfirst with hfirst | hfirst
  all_goals
    ext <;> simp [quadTerm,hfirst,h₁,h₂,truncatedProduct]

/-- Every literal cubic monomial contains the exact-I row. -/
theorem actualVertex3_exact_internal_zero
    (s t : ℕ → ℕ → K) (I B : List ℕ) (hno : ¬ HasSecondCut I B)
    (a b : List ℕ × List ℕ × List ℕ) (hb : b ∈ decomp3 B)
    (hfirst : a.1 = I ∨ a.2.1 = I ∨ a.2.2 = I) :
    actualVertex3 t (phi s) a b = (0, 0) := by
  have he : [b.1,b.2.1,b.2.2].flatten = B := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp3_spec hb).2.2.2
  have h₁ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.1 (by simp)
  have h₂ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2.1 (by simp)
  have h₃ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2.2 (by simp)
  rcases hfirst with hfirst | hfirst | hfirst <;>
    simp [actualVertex3,actualCubTerm,hfirst,h₁,h₂,h₃]

/-- All sixteen literal quartic monomials contain the exact-I row. -/
theorem actualVertex4_exact_internal_zero
    (s : ℕ → ℕ → K) (I B : List ℕ) (hno : ¬ HasSecondCut I B)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) (hb : b ∈ decomp4 B)
    (hfirst : a.1 = I ∨ a.2.1 = I ∨ a.2.2.1 = I ∨ a.2.2.2 = I) :
    actualVertex4 (phi s) a b = (0, 0) := by
  have he : [b.1,b.2.1,b.2.2.1,b.2.2.2].flatten = B := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      using (decomp4_spec hb).2.2.2.2
  have h₁ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.1 (by simp)
  have h₂ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2.1 (by simp)
  have h₃ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2.2.1 (by simp)
  have h₄ := phi_internal_block_zero_of_no_second_cut s I B hno _ he b.2.2.2 (by simp)
  rcases hfirst with hfirst | hfirst | hfirst | hfirst <;>
    simp [actualVertex4,BGQuarticCut165.quartTerm,hfirst,h₁,h₂,h₃,h₄]

end YMEYM.BGSecondWordNonconsecutive20261008
