import YMEYM.LowerCompatibleChannels20261008

/-! Actual remaining chart coordinates and their lower Mellin indices. -/
namespace YMEYM.LowerFacetMellin20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianGraftFamily20261007
open YMEYM.CartesianCoordinateSplit20261007
open YMEYM.ActualPeriodTransport20261007 YMEYM.ActualPeriodAssembly20261007
open YMEYM.ActualSubtreeClusters20261008 YMEYM.LowerAtlasFamily20261008
open YMEYM.LowerAtlasOrders20261008 YMEYM.LowerPairTables20261008
open YMEYM.LowerCompatibleChannels20261008
open scoped BigOperators

theorem subtreeShape_append (S : GapShape) (p q : Path) :
    subtreeShape S (p ++ q) = subtreeShape (subtreeShape S p) q := by
  induction S generalizing p with
  | leaf => cases p <;> cases q <;> rfl
  | node L R ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simpa only [List.cons_append, subtreeShape] using (by first | exact ihL p | exact ihR p)

theorem subtreeStart_append (S : GapShape) (p : Path) (hp : p ∈ nodePaths S) (q : Path) :
    subtreeStart S (p ++ q) = subtreeStart S p + subtreeStart (subtreeShape S p) q := by
  induction S generalizing p with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil => simp [subtreeStart, subtreeShape]
    | cons b p =>
      cases b
      · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
        simpa only [List.cons_append, subtreeStart, subtreeShape] using ihL p hpL
      · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
        simpa only [List.cons_append, subtreeStart, subtreeShape, Nat.add_assoc] using
          congrArg (fun n => L.size + 1 + n) (ihR p hpR)

theorem expandedLeft_add (o k h a : ℕ) : expandedLeft (o+k) h (o+a) = o+expandedLeft k h a := by
  unfold expandedLeft
  split_ifs <;> omega

theorem expandedRight_add (o k h a : ℕ) : expandedRight (o+k) h (o+a) = o+expandedRight k h a := by
  unfold expandedRight
  split_ifs <;> omega

/-- Actual pruning changes exterior endpoints by the two literal expansion maps. -/
theorem subtree_prune_bounds (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (r : Path) (hr : r ∈ nodePaths (prune S p)) :
    subtreeStart S r = expandedLeft (subtreeStart S p) (subtreeShape S p).size (subtreeStart (prune S p) r) ∧
    subtreeStart S r + (subtreeShape S r).size = expandedRight (subtreeStart S p) (subtreeShape S p).size
      (subtreeStart (prune S p) r + (subtreeShape (prune S p) r).size) := by
  induction S generalizing p r with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases p with
    | nil => simp [prune, nodePaths] at hr
    | cons b p =>
      cases r with
      | nil =>
        cases b
        · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
          have he := subtreeStart_end_le L p hpL
          have hs := prune_size L p
          simp only [prune, subtreeStart, subtreeShape, GapShape.size]
          unfold expandedLeft expandedRight
          dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at he
          split_ifs <;> omega
        · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
          have he := subtreeStart_end_le R p hpR
          have hs := prune_size R p
          simp only [prune, subtreeStart, subtreeShape, GapShape.size]
          unfold expandedLeft expandedRight
          dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at he
          split_ifs <;> omega
      | cons c r =>
        cases b <;> cases c
        · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
          have hrL : r ∈ nodePaths (prune L p) := by simpa [prune, nodePaths] using hr
          simpa only [prune, subtreeStart, subtreeShape] using ihL p hpL r hrL
        · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hp
          have hrR : r ∈ nodePaths R := by simpa [prune, nodePaths] using hr
          have he := subtreeStart_end_le L p hpL
          have hs := prune_size L p
          simp only [prune, subtreeStart, subtreeShape]
          unfold expandedLeft expandedRight
          dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at he
          split_ifs <;> omega
        · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
          have hrL : r ∈ nodePaths L := by simpa [prune, nodePaths] using hr
          have he := subtreeStart_end_le L r hrL
          simp only [prune, subtreeStart, subtreeShape]
          unfold expandedLeft expandedRight
          dsimp only [CartesianSubtreeIncidence20261005.subtreeGapCount] at he
          split_ifs <;> omega
        · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hp
          have hrR : r ∈ nodePaths (prune R p) := by simpa [prune, nodePaths] using hr
          have hb := ihR p hpR r hrR
          simp only [prune, subtreeStart, subtreeShape]
          constructor
          · rw [expandedLeft_add]
            exact congrArg (fun n => L.size+1+n) hb.1
          · rw [show L.size+1+subtreeStart (prune R p) r+(subtreeShape (prune R p) r).size =
                L.size+1+(subtreeStart (prune R p) r+(subtreeShape (prune R p) r).size) by omega,
              expandedRight_add]
            have hx := congrArg (fun n => L.size+1+n) hb.2
            omega

abbrev facetParentAtlas {e h : ℕ} (_he : 0 < e) (_hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : YMEYM.CartesianPartition20261005.AtlasShape (e+h-1) :=
  ⟨d.val.1, (YMEYM.CartesianPartition20261005.mem_shapeFamily_iff _ _).mpr
    (by rw [d.property.1]; omega)⟩

abbrev facetInternalAtlas {e h : ℕ} (_he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : YMEYM.CartesianPartition20261005.AtlasShape (h-1) :=
  ⟨subtreeShape d.val.1 d.val.2, (YMEYM.CartesianPartition20261005.mem_shapeFamily_iff _ _).mpr
    (by rw [d.property.2.2.2.1]; omega)⟩

abbrev facetExternalAtlas {e h : ℕ} (he : 0 < e) (_hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : YMEYM.CartesianPartition20261005.AtlasShape (e-1) :=
  ⟨prune d.val.1 d.val.2, (YMEYM.CartesianPartition20261005.mem_shapeFamily_iff _ _).mpr
    (by have hs : (prune d.val.1 d.val.2).size = e := (facetPrune d).1.property; omega)⟩

theorem facet_atlas_pair {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) : actualFacetAtlasEquiv he hh k d =
      (facetExternalAtlas he hh k d, facetInternalAtlas he hh k d) := by
  apply Prod.ext <;> exact Subtype.ext rfl

theorem facet_internal_cluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (j : Fin ((subtreeShape d.val.1 d.val.2).size-1)) :
    atlasCluster (facetParentAtlas he hh k d) (internalCoordinate d.val.1 d.val.2 d.property.2.1 j) =
      internalClusterLift he hh k (atlasCluster (facetInternalAtlas he hh k d) j) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · rw [atlasCluster_left]
    change subtreeStart d.val.1 (coordinatePath d.val.1 (internalCoordinate d.val.1 d.val.2 d.property.2.1 j)) =
      k.val + subtreeStart (subtreeShape d.val.1 d.val.2) (coordinatePath (subtreeShape d.val.1 d.val.2) j)
    rw [internalCoordinate_path, subtreeStart_append d.val.1 d.val.2 d.property.2.1, d.property.2.2.2.2]
  · rw [atlasCluster_right]
    change subtreeStart d.val.1 (coordinatePath d.val.1 (internalCoordinate d.val.1 d.val.2 d.property.2.1 j)) +
      (subtreeShape d.val.1 (coordinatePath d.val.1 (internalCoordinate d.val.1 d.val.2 d.property.2.1 j))).size =
      k.val + (subtreeStart (subtreeShape d.val.1 d.val.2) (coordinatePath (subtreeShape d.val.1 d.val.2) j) +
        (subtreeShape (subtreeShape d.val.1 d.val.2) (coordinatePath (subtreeShape d.val.1 d.val.2) j)).size)
    rw [internalCoordinate_path, subtreeStart_append d.val.1 d.val.2 d.property.2.1, subtreeShape_append, d.property.2.2.2.2, Nat.add_assoc]

theorem facet_external_cluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (j : Fin ((prune d.val.1 d.val.2).size-1)) :
    atlasCluster (facetParentAtlas he hh k d) (externalCoordinate d.val.1 d.val.2 j) =
      externalClusterLift he hh k (atlasCluster (facetExternalAtlas he hh k d) j) := by
  have hr := ((nonrootPaths_mem_iff (prune d.val.1 d.val.2) _).mp (coordinatePath_mem _ j)).1
  have hb := subtree_prune_bounds d.val.1 d.val.2 d.property.2.1
    (coordinatePath (prune d.val.1 d.val.2) j) hr
  rw [d.property.2.2.2.1, d.property.2.2.2.2] at hb
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · rw [atlasCluster_left]
    change subtreeStart d.val.1 (coordinatePath d.val.1 (externalCoordinate d.val.1 d.val.2 j)) = _
    rw [externalCoordinate_path]
    exact hb.1
  · rw [atlasCluster_right]
    change subtreeStart d.val.1 (coordinatePath d.val.1 (externalCoordinate d.val.1 d.val.2 j)) +
      (subtreeShape d.val.1 (coordinatePath d.val.1 (externalCoordinate d.val.1 d.val.2 j))).size = _
    rw [externalCoordinate_path]
    exact hb.2

theorem clusterExponent_atlasCluster {m : ℕ} (S : YMEYM.CartesianPartition20261005.AtlasShape m)
    (q : CommonParameter m) (v : Fin (S.val.size-1)) :
    clusterExponent q (atlasCluster S v) = commonChannelSum S q v := by
  rw [clusterExponent, atlasCluster_points]
  rfl

theorem facet_internal_mellin {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1))
    (j : Fin ((subtreeShape d.val.1 d.val.2).size-1)) :
    commonChannelSum (facetInternalAtlas he hh k d) (internalTableMap he hh k q) j =
      commonChannelSum (facetParentAtlas he hh k d) q (internalCoordinate d.val.1 d.val.2 d.property.2.1 j) := by
  rw [← clusterExponent_atlasCluster, internal_cluster_exponent, ← facet_internal_cluster, clusterExponent_atlasCluster]

theorem facet_external_mellin {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1))
    (j : Fin ((prune d.val.1 d.val.2).size-1)) :
    commonChannelSum (facetExternalAtlas he hh k d) (externalTableMap he hh k q) j =
      commonChannelSum (facetParentAtlas he hh k d) q (externalCoordinate d.val.1 d.val.2 j) -
        (if commonNode he hh k ∈ commonChannelPoints (facetExternalAtlas he hh k d) j
          then fixedSigma he hh k q else 0) := by
  rw [← clusterExponent_atlasCluster, external_cluster_exponent, ← facet_external_cluster,
    clusterExponent_atlasCluster, atlasCluster_points]

theorem facet_radial_cluster {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) :
    atlasCluster (facetParentAtlas he hh k d) (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1) =
      fixedProperCluster he hh k := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · change subtreeStart d.val.1 (coordinatePath d.val.1 (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1)) = k.val
    rw [radialCoordinate_path, d.property.2.2.2.2]
  · change subtreeStart d.val.1 (coordinatePath d.val.1 (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1)) +
      (subtreeShape d.val.1 (coordinatePath d.val.1 (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1))).size = k.val+h
    rw [radialCoordinate_path, d.property.2.2.2.1, d.property.2.2.2.2]

theorem fixedSigma_radial_channel {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    fixedSigma he hh k q = commonChannelSum (facetParentAtlas he hh k d) q
      (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1) := by
  rw [← clusterExponent_atlasCluster, facet_radial_cluster, clusterExponent, fixedProperCluster_points]
  rfl

theorem fixedSigma_actual_mellin {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    fixedSigma he hh k q = YMEYM.PhysicalKNParameters20261005.mellinExponentMap d.val.1
      (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) (tableTransport (facetParentDimension d) q)
      (radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1) := by
  rw [fixedSigma_radial_channel he hh k d q, commonChannelSum_eq_mellin]

theorem facet_internal_total {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    (∑ a, YMEYM.ActualKNPairTables20261008.internalPairParameter d.val.1 d.val.2 d.property.2.1
      (tableTransport (facetParentDimension d) q) a) = fixedSigma he hh k q := by
  rw [← facet_internal_table he hh k d q, tableTransport_sum, internalTable_sum]

theorem facet_external_total {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) :
    (∑ a, YMEYM.ActualKNPairTables20261008.externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
      (tableTransport (facetParentDimension d) q) a) = (∑ a, q a)-fixedSigma he hh k q := by
  rw [← facet_external_table he hh k d q, tableTransport_sum, externalTable_total]

theorem facet_remaining_compatible {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (v : Fin (d.val.1.size-1))
    (hv : v ≠ radialCoordinate d.val.1 d.val.2 d.property.2.1 d.property.2.2.1) :
    Compatible (fixedProperCluster he hh k) (atlasCluster (facetParentAtlas he hh k d) v) ∧
      atlasCluster (facetParentAtlas he hh k d) v ≠ fixedProperCluster he hh k := by
  rcases ratio_coordinate_partition d.val.1 d.val.2 d.property.2.1 d.property.2.2.1 v with hr | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact (hv hr).elim
  · rw [facet_external_cluster]
    exact externalClusterLift_compatible he hh k _
  · rw [facet_internal_cluster]
    exact internalClusterLift_compatible he hh k _

theorem facet_external_mellin_on_cut {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1)) (hcut : fixedSigma he hh k q = 0)
    (j : Fin ((prune d.val.1 d.val.2).size-1)) :
    commonChannelSum (facetExternalAtlas he hh k d) (externalTableMap he hh k q) j =
      commonChannelSum (facetParentAtlas he hh k d) q (externalCoordinate d.val.1 d.val.2 j) := by
  rw [facet_external_mellin, hcut]
  simp only [ite_self, sub_zero]


/-- The actual KN internal table has the parent internal-coordinate exponent. -/
theorem facet_internal_actual_mellin {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1))
    (j : Fin ((subtreeShape d.val.1 d.val.2).size-1)) :
    YMEYM.PhysicalKNParameters20261005.mellinExponentMap (subtreeShape d.val.1 d.val.2)
      (subtree_pos_of_nodePath d.val.1 d.val.2 d.property.2.1)
      (YMEYM.ActualKNPairTables20261008.internalPairParameter d.val.1 d.val.2 d.property.2.1
        (tableTransport (facetParentDimension d) q)) j =
    YMEYM.PhysicalKNParameters20261005.mellinExponentMap d.val.1
      (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) (tableTransport (facetParentDimension d) q)
      (internalCoordinate d.val.1 d.val.2 d.property.2.1 j) := by
  have hx := facet_internal_mellin he hh k d q j
  simpa only [commonChannelSum_eq_mellin, facet_internal_table he hh k d q] using hx

/-- The actual KN external table keeps exactly the containing-node correction. -/
theorem facet_external_actual_mellin {e h : ℕ} (he : 0 < e) (hh : 0 < h) (k : Fin (e + 1))
    (d : ActualFacetFamily e h k) (q : CommonParameter (e+h-1))
    (j : Fin ((prune d.val.1 d.val.2).size-1)) :
    YMEYM.PhysicalKNParameters20261005.mellinExponentMap (prune d.val.1 d.val.2)
      (prune_pos_of_nonroot d.val.1 d.val.2 (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) d.property.2.2.1)
      (YMEYM.ActualKNPairTables20261008.externalPairParameter d.val.1 d.val.2 d.property.2.1 d.property.2.2.1
        (tableTransport (facetParentDimension d) q)) j =
    YMEYM.PhysicalKNParameters20261005.mellinExponentMap d.val.1
      (shape_pos_of_nodePath d.val.1 d.val.2 d.property.2.1) (tableTransport (facetParentDimension d) q)
      (externalCoordinate d.val.1 d.val.2 j) -
        (if commonNode he hh k ∈ commonChannelPoints (facetExternalAtlas he hh k d) j then fixedSigma he hh k q else 0) := by
  have hx := facet_external_mellin he hh k d q j
  simpa only [commonChannelSum_eq_mellin, facet_external_table he hh k d q] using hx

end
end YMEYM.LowerFacetMellin20261008
