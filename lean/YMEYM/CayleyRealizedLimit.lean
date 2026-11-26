import YMEYM.CayleyConservingPath

/-! The literal Cayley column has the proved half-lower limit on a constructed
punctured path at every physical even multiplicity. -/
set_option autoImplicit false
namespace YMEYM.CayleyRealizedLimit
noncomputable section
open CayleyTrees CayleyGramWords CayleyConservingPath
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem numerator_limit (i j : ι) (hij : i≠j) (hL : 3 ≤ Fintype.card ι)
    (ho : Fintype.card ι % 2 = 1) :
    CayleySoftRegular.Specializes
      (numer (metric i j) (momentum Label.soft :: (hardWord.map momentum ++ [momentum Label.half])))
      ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (hardWord.map leaf)) := by
  apply CayleyPionLimit.numerator_specializes_half (CayleyGramFamily.metric i j)
    (metric i j) leaf momentum (pair_specializes i j) Label.soft Label.half hardWord parent
    (by simpa [hardWord] using hL) (by simpa [hardWord] using ho) rfl
    (fun a _ => CayleyAllDomain.leaves_null i j hij a) (CayleyAllDomain.leaves_null i j hij Label.half)
  · exact CayleyAllDomain.remaining i j Finset.univ.toList (Finset.nodup_toList _) (by simp) hL
  · exact CayleyAllDomain.proper i j Finset.univ.toList (Finset.nodup_toList _) (by simp) hL
  · exact metric_symmetric i j
  · exact momentum_null i j hij Label.soft
  · exact parent_null i j
  · exact conservation
  · exact soft_parent_nonzero i j hij hL
  · rfl

def column (i j : ι) : LaurentSeries ℚ :=
  amplitude (metric i j) ([momentum Label.soft] ++ hardWord.map momentum ++
    [momentum Label.half,momentum Label.half])

theorem column_limit (i j : ι) (hij : i≠j) (hL : 3 ≤ Fintype.card ι)
    (ho : Fintype.card ι % 2 = 1) :
    CayleySoftRegular.Specializes (column i j)
      ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (hardWord.map leaf)) := by
  have he : [momentum Label.soft] ++ (hardWord : List (Label ι)).map momentum ++
      [momentum Label.half,momentum Label.half] =
      (momentum Label.soft :: (hardWord.map momentum ++ [momentum Label.half])) ++
        [momentum Label.half] := by simp
  unfold column amplitude
  rw [he,List.dropLast_concat]
  exact numerator_limit i j hij hL ho

theorem all_sizes (L : ℕ) (hL : 3 ≤ L) (ho : L % 2 = 1) :
    ∃ i j : Fin L, i≠j ∧
      metric i j (momentum Label.soft) parent ≠ 0 ∧
      CayleySoftRegular.Specializes (column i j)
        ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (hardWord.map leaf)) := by
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨1,by omega⟩
  have hij : i≠j := by simp [i,j]
  refine ⟨i,j,hij,soft_parent_nonzero i j hij (by simpa using hL),?_⟩
  exact column_limit i j hij (by simpa using hL) (by simpa using ho)

end
end YMEYM.CayleyRealizedLimit
