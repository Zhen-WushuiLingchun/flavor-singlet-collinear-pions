import YMEYM.ActualPeriodCoefficientPolynomials20261007

/-! Proper finite contiguous clusters of the original ordered point array.
Actual nonroot subtree paths give distinct intervals; the whole finite interval
is omitted by proof, without a channel squarefreeness assumption. -/
noncomputable section
namespace YMEYM.ActualSubtreeClusters20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianPartition20261005 YMEYM.ActualPeriodTransport20261007
open YMEYM.ActualPeriodAssembly20261007

abbrev ProperCluster (m : ℕ) :=
  {ab : CommonPair m // ab.val.1.val ≠ 0 ∨ ab.val.2.val ≠ m + 1}

def wholeFinitePair (m : ℕ) : CommonPair m :=
  ⟨(0, Fin.last (m + 1)), by change 0 < m + 1; omega⟩

theorem properCluster_iff_not_whole {m : ℕ} (ab : CommonPair m) :
    (ab.val.1.val ≠ 0 ∨ ab.val.2.val ≠ m + 1) ↔ ab ≠ wholeFinitePair m := by
  constructor
  · intro h he
    subst ab
    simp only [wholeFinitePair, Fin.val_zero, Fin.val_last, ne_self_iff_false, or_self] at h
  · intro h
    by_contra hn
    have ha : ab.val.1.val = 0 := by tauto
    have hb : ab.val.2.val = m + 1 := by tauto
    apply h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · exact ha
    · exact hb

def clusterPoints {m : ℕ} (I : ProperCluster m) : Finset (CommonPoint m) :=
  Finset.Icc I.val.val.1 I.val.val.2

theorem clusterPoints_mem {m : ℕ} (I : ProperCluster m) (a : CommonPoint m) :
    a ∈ clusterPoints I ↔ I.val.val.1.val ≤ a.val ∧ a.val ≤ I.val.val.2.val := by
  simp only [clusterPoints, Finset.mem_Icc, Fin.le_def]

theorem properCluster_zero_empty : IsEmpty (ProperCluster 0) := by
  refine ⟨fun I => ?_⟩
  have ha := I.val.val.1.isLt
  have hb := I.val.val.2.isLt
  have hab : I.val.val.1.val < I.val.val.2.val := I.val.property
  rcases I.property with h | h <;> omega

theorem subtreeGapCount_lt_of_nonroot (S : GapShape) (p : Path)
    (hp : p ∈ nonrootPaths S) : subtreeGapCount S p < S.size := by
  have hnode := ((nonrootPaths_mem_iff S p).mp hp).1
  have hne := ((nonrootPaths_mem_iff S p).mp hp).2
  cases S with
  | leaf => simp [nonrootPaths] at hp
  | node L R =>
    cases p with
    | nil => exact (hne rfl).elim
    | cons b p =>
      cases b
      · have hpL : p ∈ nodePaths L := by simpa [nodePaths] using hnode
        have he := subtreeStart_end_le L p hpL
        change subtreeGapCount L p < L.size + R.size + 1
        omega
      · have hpR : p ∈ nodePaths R := by simpa [nodePaths] using hnode
        have he := subtreeStart_end_le R p hpR
        change subtreeGapCount R p < L.size + R.size + 1
        omega

theorem subtree_bounds_injective (S : GapShape) (p q : Path)
    (hp : p ∈ nodePaths S) (hq : q ∈ nodePaths S)
    (hstart : subtreeStart S p = subtreeStart S q)
    (hcount : subtreeGapCount S p = subtreeGapCount S q) : p = q := by
  have he : ∀ r ∈ nodePaths S, Prefix p r ↔ Prefix q r := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    rw [subtreePrefix_iff_gapPosition S p hp, subtreePrefix_iff_gapPosition S q hq,
      hstart, hcount]
  have hqp : Prefix q p := (he p hp).mp ⟨[], by simp⟩
  have hpq : Prefix p q := (he q hq).mpr ⟨[], by simp⟩
  obtain ⟨A, hA⟩ := hqp
  obtain ⟨B, hB⟩ := hpq
  have la := congrArg List.length hA
  have lb := congrArg List.length hB
  simp only [List.length_append] at la lb
  have ha : A = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [ha] using hA

def atlasCluster {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :
    ProperCluster m := by
  let p := channelPath S v
  have hp := ((nonrootPaths_mem_iff S.val p).mp (coordinatePath_mem S.val v)).1
  have he := subtreeStart_end_le S.val p hp
  have hg := subtreeGapCount_pos S.val p hp
  have hs := atlasShape_size S
  let a : CommonPoint m := ⟨subtreeStart S.val p, by omega⟩
  let b : CommonPoint m := ⟨subtreeStart S.val p + subtreeGapCount S.val p, by omega⟩
  refine ⟨⟨(a, b), ?_⟩, ?_⟩
  · change subtreeStart S.val p < subtreeStart S.val p + subtreeGapCount S.val p
    omega
  · have hlt := subtreeGapCount_lt_of_nonroot S.val p (coordinatePath_mem S.val v)
    change subtreeStart S.val p ≠ 0 ∨
      subtreeStart S.val p + subtreeGapCount S.val p ≠ m + 1
    omega

theorem atlasCluster_left {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :
    (atlasCluster S v).val.val.1.val = subtreeStart S.val (channelPath S v) := rfl

theorem atlasCluster_right {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :
    (atlasCluster S v).val.val.2.val =
      subtreeStart S.val (channelPath S v) + subtreeGapCount S.val (channelPath S v) := rfl

theorem atlasCluster_points {m : ℕ} (S : AtlasShape m) (v : Fin (S.val.size - 1)) :
    clusterPoints (atlasCluster S v) = commonChannelPoints S v := by
  ext a
  rw [clusterPoints_mem, commonChannelPoints_mem_iff, atlasCluster_left, atlasCluster_right]

theorem atlasCluster_injective {m : ℕ} (S : AtlasShape m) :
    Function.Injective (atlasCluster S) := by
  intro v w he
  have hl := congrArg (fun I : ProperCluster m => I.val.val.1.val) he
  have hr := congrArg (fun I : ProperCluster m => I.val.val.2.val) he
  simp only [atlasCluster_left, atlasCluster_right] at hl hr
  have hc : subtreeGapCount S.val (channelPath S v) =
      subtreeGapCount S.val (channelPath S w) := by omega
  have hp := ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val v)).1
  have hq := ((nonrootPaths_mem_iff S.val _).mp (coordinatePath_mem S.val w)).1
  exact coordinatePath_injective S.val (subtree_bounds_injective S.val _ _ hp hq hl hc)

end YMEYM.ActualSubtreeClusters20261008
