import YMEYM.CayleyRealizedLimit

/-! A single conserving Gram path works for every hard-word permutation. -/
set_option autoImplicit false
namespace YMEYM.CayleyPermutationLimit
noncomputable section
open CayleyTrees CayleyGramWords CayleyConservingPath
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem numerator_limit (i j : ι) (hij : i≠j) (hL : 3 ≤ Fintype.card ι)
    (ho : Fintype.card ι % 2 = 1) (r : List (Label ι)) (hp : r.Perm hardWord) :
    CayleySoftRegular.Specializes
      (numer (metric i j) (momentum Label.soft :: (r.map momentum ++ [momentum Label.half])))
      ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (r.map leaf)) := by
  have hex : ∃ l : List ι, r = l.map Label.hard ∧ l.Perm Finset.univ.toList := by
    change Relation.Comp (fun a b => a = List.map Label.hard b) List.Perm r Finset.univ.toList
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨l,rfl,hl⟩ := hex
  have hn := hl.nodup_iff.mpr (Finset.nodup_toList (Finset.univ : Finset ι))
  have hlen : l.length = Fintype.card ι := by simpa using hl.length_eq
  apply CayleyPionLimit.numerator_specializes_half (CayleyGramFamily.metric i j)
    (metric i j) leaf momentum (pair_specializes i j) Label.soft Label.half
    (l.map Label.hard) parent (by simpa [hlen] using hL) (by simpa [hlen] using ho) rfl
    (fun a _ => CayleyAllDomain.leaves_null i j hij a) (CayleyAllDomain.leaves_null i j hij Label.half)
  · exact CayleyAllDomain.remaining i j l hn hlen hL
  · exact CayleyAllDomain.proper i j l hn hlen hL
  · exact metric_symmetric i j
  · exact momentum_null i j hij Label.soft
  · exact parent_null i j
  · rw [((hl.map Label.hard).map momentum).sum_eq]
    exact conservation
  · exact soft_parent_nonzero i j hij hL
  · rfl

theorem column_limit (i j : ι) (hij : i≠j) (hL : 3 ≤ Fintype.card ι)
    (ho : Fintype.card ι % 2 = 1) (r : List (Label ι)) (hp : r.Perm hardWord) :
    CayleySoftRegular.Specializes
      (amplitude (metric i j) ([momentum Label.soft] ++ r.map momentum ++
        [momentum Label.half,momentum Label.half]))
      ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (r.map leaf)) := by
  have he : [momentum Label.soft] ++ r.map momentum ++ [momentum Label.half,momentum Label.half] =
      (momentum Label.soft :: (r.map momentum ++ [momentum Label.half])) ++ [momentum Label.half] := by simp
  unfold amplitude
  rw [he,List.dropLast_concat]
  exact numerator_limit i j hij hL ho r hp

end
end YMEYM.CayleyPermutationLimit
