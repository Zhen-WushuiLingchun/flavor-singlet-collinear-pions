import YMEYM.ActualCollarPoints20261008

/-! Actual directed PT in the finite Cartesian collar. The lower words keep
literal Hamilton order, including signed external boundary differences. -/
namespace YMEYM.ActualDirectedPTCollar20261008
set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.CartesianCoordinateSplit20261007 YMEYM.HamiltonPathDensity20261005
open YMEYM.HamiltonBlockDecomposition20261007 YMEYM.OpenPTBlockLimit20261007
open YMEYM.ActualCollarPoints20261008 YMEYM.WorldsheetGaugeChain20261005
open YMEYM.CartesianOpenChainBridge20261005
open scoped Topology

variable {S : GapShape}

theorem openDen_ne_zero_of_nodup (L : List ℂ) (hL : L.Nodup) : openDen L ≠ 0 := by
  cases L with
  | nil => simp [openDen]
  | cons a L => exact chainTail_ne_zero_of_nodup a L hL

/-- Keep the first actual Hamilton label of the subtree as its one exterior node. -/
def contractedLabels (Q : HamiltonPath S) (lo hi : PointIndex S) : List (PointIndex S) :=
  intervalPrefix Q lo ++ [Q lo] ++ intervalPostfix Q hi

theorem contractedLabels_sublist (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi) :
    List.Sublist (contractedLabels Q lo hi) (List.ofFn Q) := by
  rw [ofFn_interval_decomposition Q lo hi hlohi]
  apply List.Sublist.append
  · apply List.Sublist.append
    · exact List.Sublist.refl _
    · apply List.singleton_sublist.mpr
      exact (mem_intervalBlock_iff Q lo hi hlohi (Q lo)).mpr ⟨lo, le_rfl, hlohi, rfl⟩
  · exact List.Sublist.refl _

theorem contractedLabels_nodup (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi) :
    (contractedLabels Q lo hi).Nodup :=
  (List.nodup_ofFn_ofInjective Q.injective).sublist (contractedLabels_sublist Q lo hi hlohi)

theorem contractedLabels_only_one_subtree_label
    (p : Path) (hp : p ∈ nodePaths S) (_hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (k : PointIndex S) (hk : k ∈ contractedLabels Q lo hi)
    (hV : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp) : k = Q lo := by
  rcases List.mem_append.mp hk with hk | hk
  · rcases List.mem_append.mp hk with hk | hk
    · exact False.elim (intervalPrefix_not_mem Q _ lo hi hmem k hk hV)
    · simpa only [List.mem_singleton] using hk
  · exact False.elim (intervalPostfix_not_mem Q _ lo hi hmem k hk hV)

theorem internal_word_denominator_ne_zero
    (p : Path) (hp : p ∈ nodePaths S) (_hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    openDen ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) ≠ 0 := by
  apply openDen_ne_zero_of_nodup
  apply (intervalBlock_nodup Q Q.injective lo hi hlohi).map_on
  intro k hk l hl he
  have hkV : k ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi k).mp hk
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  have hlV : l ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp := by
    obtain ⟨j, hjlo, hjhi, rfl⟩ := (mem_intervalBlock_iff Q lo hi hlohi l).mp hl
    exact (hmem j).mpr ⟨hjlo, hjhi⟩
  apply localPointIndex_injective_on_subtree S p hp k l hkV hlV
  apply (fullOrderedPoint_strictMono (subtreeShape S p) (subtree_pos_of_nodePath S p hp) tT hT).injective
  exact Complex.ofReal_injective he

theorem external_word_denominator_ne_zero
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) :
    openDen ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
      [externalCollarNode S p hp hne tE] ++
      (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE)) ≠ 0 := by
  have hlo : Q lo ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp :=
    (hmem lo).mpr ⟨le_rfl, hlohi⟩
  have hnode : externalCollarPoint S p hp hne tE (Q lo) = externalCollarNode S p hp hne tE := by
    unfold externalCollarPoint externalCollarNode
    rw [(contract_eq_node_iff S p hp hne (Q lo)).mpr hlo]
  have heq : (contractedLabels Q lo hi).map (externalCollarPoint S p hp hne tE) =
      (intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
      [externalCollarNode S p hp hne tE] ++
      (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE) := by
    simp only [contractedLabels, List.map_append, List.map_cons, List.map_nil, hnode]
  rw [← heq]
  apply openDen_ne_zero_of_nodup
  apply (contractedLabels_nodup Q lo hi hlohi).map_on
  intro k hk l hl he
  have hindex : contractPointIndex S p hp hne k = contractPointIndex S p hp hne l :=
    (fullOrderedPoint_strictMono (prune S p)
      (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne) tE hE).injective
        (Complex.ofReal_injective he)
  rcases (contract_eq_iff S p hp hne k l).mp hindex with he | ⟨hkV, hlV⟩
  · exact he
  · rw [contractedLabels_only_one_subtree_label p hp hne Q lo hi hmem k hk hkV,
      contractedLabels_only_one_subtree_label p hp hne Q lo hi hmem l hl hlV]

theorem actual_hamilton_word_eq_collision
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    List.ofFn (fun j : PointIndex S =>
      (fullOrderedPoint S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) (Q j) : ℂ)) =
    hamiltonCollisionWord Q (subtreePointSet S (shape_pos_of_nodePath S p hp) p hp)
      (collarWidth S p hp hne (radialParameters S p hp hne tE tT r))
      (movingCollarNode S p hp hne tE tT r)
      (movingCollarPoint S p hp hne tE tT r) (internalCollarPoint S p hp tT) := by
  apply congrArg List.ofFn
  funext j
  rw [← movingCollarPoint_actual S p hp hne tE tT hE hT r hr (Q j)]
  by_cases hj : Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp
  · exact (movingCollarPoint_cluster S p hp hne tE tT r (Q j) hj).trans (ite_eq_left hj).symm
  · exact (ite_eq_right hj).symm

theorem actual_hamilton_word_denominator_ne_zero
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ []) (Q : HamiltonPath S)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    openDen (List.ofFn (fun j : PointIndex S =>
      (fullOrderedPoint S (shape_pos_of_nodePath S p hp) (radialParameters S p hp hne tE tT r) (Q j) : ℂ))) ≠ 0 := by
  apply openDen_ne_zero_of_nodup
  apply List.nodup_ofFn_ofInjective
  exact Complex.ofReal_injective.comp
    ((fullOrderedPoint_strictMono S (shape_pos_of_nodePath S p hp) _
      (radialParameters_openCube S p hp hne tE tT hE hT r hr)).injective.comp Q.injective)

/-- No coordinate convergence or denominator conclusion is an interface hypothesis:
all are derived from the same actual lower open cubes. -/
theorem actual_hamilton_scaled_openPT_radial
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ subtreePointSet S (shape_pos_of_nodePath S p hp) p hp ↔ lo ≤ j ∧ j ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    Filter.Tendsto (fun r =>
      (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ) ^ (subtreeShape S p).size *
      (actualOpenPT S (shape_pos_of_nodePath S p hp) Q (radialParameters S p hp hne tE tT r) : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
        openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
          [externalCollarNode S p hp hne tE] ++
          (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE)))) := by
  let V := subtreePointSet S (shape_pos_of_nodePath S p hp) p hp
  let tr := radialParameters S p hp hne tE tT
  have hEc : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1 := fun j => ⟨(hE j).1.le, (hE j).2.le⟩
  have hTc : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1 := fun j => ⟨(hT j).1.le, (hT j).2.le⟩
  have he := (Complex.continuous_ofReal.tendsto 0).comp
    ((collarWidth_radial_tendsto_zero S p hp hne tE tT hEc hTc).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1)))
  have hc := (movingCollarNode_tendsto S p hp hne tE tT hEc hTc).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
  have hx := fun k => (movingCollarPoint_tendsto S p hp hne tE tT hEc hTc k).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
  have hscale := tendsto_hamilton_scaled_openPT Q Q.injective V lo hi hlohi hmem
    (fun k _ => Q.surjective k)
    (fun r => (collarWidth S p hp hne (tr r) : ℂ))
    (movingCollarNode S p hp hne tE tT) (externalCollarNode S p hp hne tE)
    (movingCollarPoint S p hp hne tE tT) (fun _ => internalCollarPoint S p hp tT)
    (externalCollarPoint S p hp hne tE) (internalCollarPoint S p hp tT)
    (by simpa only [Function.comp_def, Complex.ofReal_zero] using he) hc hx (fun _ => tendsto_const_nhds)
    (collarWidth_radial_eventually_ne_zero S p hp hne tE tT hE hT)
    (internal_word_denominator_ne_zero p hp hne Q lo hi hlohi hmem tT hT)
    (external_word_denominator_ne_zero p hp hne Q lo hi hlohi hmem tE hE)
  have hcard : V.card - 1 = (subtreeShape S p).size := by
    rw [subtreePointSet_card]
    simp only [subtreePointCount, CartesianSubtreeIncidence20261005.subtreeGapCount, Nat.add_sub_cancel]
  rw [hcard] at hscale
  apply hscale.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← actual_hamilton_word_eq_collision p hp hne Q tE tT hEc hTc r ⟨hr.1.le, hr.2.le⟩,
    ← actualOpenPT_complex_eq_gauge_openPT]

/-- Signed product of the two literal lower finite open words. -/
def lowerDirectedPTProduct
    (p : Path) (hp : p ∈ nodePaths S) (hne : p ≠ [])
    (Q : HamiltonPath S) (lo hi : PointIndex S) (hlohi : lo ≤ hi)
    (tE : Fin ((prune S p).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S p).size - 1) → ℝ) : ℂ :=
  openPT ((intervalBlock Q lo hi hlohi).map (internalCollarPoint S p hp tT)) *
    openPT ((intervalPrefix Q lo).map (externalCollarPoint S p hp hne tE) ++
      [externalCollarNode S p hp hne tE] ++
      (intervalPostfix Q hi).map (externalCollarPoint S p hp hne tE))

/-- An accepted actual chart face-support predicate supplies the interval;
no choice of an artificial label block is an input. -/
theorem actual_consecutive_chart_scaled_openPT_radial
    (hS : 0 < S.size) (Q : HamiltonPath S) (v : Fin (S.size - 1))
    (hconsecutive : YMEYM.SubtreeFaceSupport20261005.subtreeConsecutive S hS Q v)
    (tE : Fin ((prune S (coordinatePath S v)).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S (coordinatePath S v)).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    ∃ lo hi : PointIndex S, ∃ hlohi : lo ≤ hi,
      Filter.Tendsto (fun r =>
        (collarWidth S p hp hne (radialParameters S p hp hne tE tT r) : ℂ) ^ (subtreeShape S p).size *
        (actualOpenPT S hS Q (radialParameters S p hp hne tE tT r) : ℂ))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (lowerDirectedPTProduct p hp hne Q lo hi hlohi tE tT)) := by
  let p := coordinatePath S v
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
  obtain ⟨lo, hi, hlohi, hmem⟩ := hconsecutive
  refine ⟨lo, hi, hlohi, ?_⟩
  exact actual_hamilton_scaled_openPT_radial p hp hne Q lo hi hlohi hmem tE tT hE hT
theorem radialCoordinate_chart_coordinate (v : Fin (S.size - 1)) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    radialCoordinate S p hp hne = v := by
  apply coordinatePath_injective S
  exact radialCoordinate_path S (coordinatePath S v)
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).2

theorem radialParameters_chart_coordinate (v : Fin (S.size - 1))
    (tE : Fin ((prune S (coordinatePath S v)).size - 1) → ℝ)
    (tT : Fin ((subtreeShape S (coordinatePath S v)).size - 1) → ℝ) (r : ℝ) :
    let p := coordinatePath S v
    let hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
    let hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
    radialParameters S p hp hne tE tT r v = r := by
  let p := coordinatePath S v
  have hp := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).1
  have hne := ((nonrootPaths_mem_iff S p).mp (coordinatePath_mem S v)).2
  calc
    _ = radialParameters S p hp hne tE tT r (radialCoordinate S p hp hne) :=
      congrArg (radialParameters S p hp hne tE tT r) (radialCoordinate_chart_coordinate v).symm
    _ = r := (radialParameters_split S p hp hne tE tT r).2.1
end
end YMEYM.ActualDirectedPTCollar20261008
