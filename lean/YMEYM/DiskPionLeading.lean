import YMEYM.DiskPionReorder
import YMEYM.DiskOrdinaryConserving

set_option autoImplicit false
namespace YMEYM.DiskPionLeading
noncomputable section
open CayleyTrees CayleyGramWords CayleyConservingPath DiskPionCommonPath DiskPionWeightedLimit

theorem hard_regular (L : ℕ) (ho : L%2=1) (i j : Fin L) :
    CayleyPairingSpecialization.OddSubwords (metric i j) id
      (path L 1 :: (DiskKernelRows.hardLabels (L+3)).map (path L)) := by
  have hn : (none :: (Finset.univ.toList : List (Fin L)).map some).Nodup := by
    simp only [List.nodup_cons]
    constructor
    · simp
    · exact (Finset.nodup_toList _).map (Option.some_injective _)
  have hh := ConservingGramRegular.hard_oddSubwords (CayleyGramFamily.metric i j)
    basePoint (some i) (some j) (none :: (Finset.univ.toList : List (Fin L)).map some) hn
    (by simp) (by simp only [Fintype.card_option,Fintype.card_fin]; omega)
  have hp := ((hardLabels_perm L).map momentum).cons (momentum Label.soft)
  have he : ((none :: (Finset.univ.toList : List (Fin L)).map some).map
      (ConservingGramMetric.letter (K:=ℚ))) =
      momentum Label.soft :: (hardWord : List (Label (Fin L))).map momentum := by
    simp [hardWord,momentum]
  rw [he] at hh
  have hx := CayleyPairingSpecialization.OddSubwords.mono (metric i j) id hh hp.subperm
  change CayleyPairingSpecialization.OddSubwords (metric i j) id
    (momentum (label L 1) :: (DiskKernelRows.hardLabels (L+3)).map (momentum ∘ label L))
  rw [label_one]
  simpa only [List.map_map] using hx

theorem conserved (L : ℕ) :
    path L 1 + ((DiskKernelRows.hardLabels (L+3)).map (path L)).sum + parent = 0 := by
  have hp := ((hardLabels_perm L).map momentum).sum_eq
  change momentum (label L 1) + ((DiskKernelRows.hardLabels (L+3)).map (momentum ∘ label L)).sum + parent = 0
  rw [label_one,← List.map_map]
  rw [hp]
  exact conservation

theorem complete_hard_root_null (L : ℕ) (i j : Fin L) :
    prop (metric i j) (path L 1 :: (DiskKernelRows.hardLabels (L+3)).map (path L)) = 0 := by
  have hc := conserved L
  have hs : path L 1 + ((DiskKernelRows.hardLabels (L+3)).map (path L)).sum = -parent :=
    eq_neg_of_add_eq_zero_left hc
  simp only [prop,total,List.sum_cons,hs,map_neg,LinearMap.neg_apply,neg_neg]
  exact parent_null i j

theorem ordinary_zero (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j) :
    DiskOrdinaryNormalized.ordinarySource (metric i j) (path L) parent (L+3) = 0 := by
  apply DiskOrdinaryConserving.ordinarySource_eq_zero (metric i j) (L+3) (by omega)
    (Nat.even_iff.mpr (by omega)) (path L) parent (metric_symmetric i j)
  · exact momentum_null i j hij _
  · intro l hl; exact momentum_null i j hij _
  · exact parent_null i j
  · exact conserved L
  · exact hard_regular L ho i j

theorem ordinary_limit (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j) :
    CayleySoftRegular.Specializes
      (DiskOrdinaryNormalized.ordinarySource (metric i j) (path L) parent (L+3))
      (((DiskKernelRows.columns (L+3)).map fun r =>
        DiskKernelRows.K1row (L+3) (sEndpoint L i j) r * lower L i j r).sum) := by
  have hh := CayleySoftRegular.specializes_mul DiskShiftFamily.specializes_two
    (CayleySoftRegular.specializes_sum (DiskKernelRows.columns (L+3)) _ _ fun r hr =>
      CayleySoftRegular.specializes_mul (DiskPionWeights.K1_limit L i j r) (Cvec_limit L hL ho i j hij r hr))
  have ha (a b : ℚ) : a * ((1/2 : ℚ)*b) = (1/2 : ℚ)*(a*b) := by ring
  simp only [ha,sum_scale] at hh
  rw [DiskOrdinaryNormalized.ordinarySource_eq_two_raw]
  unfold DiskOrdinary.diskOrdinarySource DiskOrdinary.diskOrdinary
  convert hh using 1 <;> dsimp [sPath,sEndpoint,lower] <;> ring

theorem leading_lower_zero (L : ℕ) (hL : 3≤L) (ho : L%2=1) (i j : Fin L) (hij : i≠j) :
    ((DiskKernelRows.columns (L+3)).map fun r =>
      DiskKernelRows.K1row (L+3) (sEndpoint L i j) r * lower L i j r).sum = 0 := by
  have hh := ordinary_limit L hL ho i j hij
  rw [ordinary_zero L hL ho i j hij] at hh
  exact CayleyPairingSpecialization.specializes_unique hh CayleySoftRegular.specializes_zero

theorem remove_scalar_leading (L : ℕ) (hL : 3≤L) (ho : L%2=1)
    (i j : Fin L) (hij : i≠j) (P2 : List ℕ → List ℕ → ℚ) (c : ℚ) :
    weightedLower (L+3) (sEndpoint L i j) P2 (lower L i j) =
      ((DiskKernelRows.columns (L+3)).map fun t =>
        (DiskPionReorder.effectiveWeight (L+3) (sEndpoint L i j) P2 t -
          c * DiskKernelRows.K1row (L+3) (sEndpoint L i j) t) * lower L i j t).sum := by
  rw [DiskPionReorder.collect_columns]
  have hprod (a b d : ℚ) : (a-c*b)*d = a*d+(-c)*(b*d) := by ring
  simp_rw [hprod,List.sum_map_add,List.sum_map_mul_left]
  rw [leading_lower_zero L hL ho i j hij]
  ring

end
end YMEYM.DiskPionLeading
