import YMEYM.CartesianCoordinateBridge20261005
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual Cartesian chart uniqueness, ordered-point reconstruction and a
deduplicated finite atlas. All maps below read the frozen GapChart fields. -/

namespace YMEYM.CartesianPartition20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open scoped BigOperators Topology

theorem points_eq_of_consecutiveGaps {m : ℕ} (z w : Fin (m + 1) → ℝ)
    (hzero : z 0 = w 0) (hg : consecutiveGaps z = consecutiveGaps w) : z = w := by
  have he : (fun i : Fin m => z i.succ - z i.castSucc) =
      (fun i => w i.succ - w i.castSucc) := List.ofFn_injective hg
  funext i
  induction i using Fin.induction with
  | zero => exact hzero
  | succ i ih =>
    have h := congrFun he i
    rw [ih] at h
    linarith

/-- Literal insertion of the two fixed finite endpoints around the interiors. -/
def insertedPoints {m : ℕ} (u : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc u 1)

theorem insertedPoints_zero {m : ℕ} (u : Fin m → ℝ) : insertedPoints u 0 = 0 := by
  simp [insertedPoints]

theorem insertedPoints_last {m : ℕ} (u : Fin m → ℝ) :
    insertedPoints u (Fin.last (m + 1)) = 1 := by
  simp [insertedPoints, ← Fin.succ_last]

theorem insertedPoints_interior {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    insertedPoints u i.succ.castSucc = u i := by
  simp [insertedPoints, Fin.castSucc_succ]

theorem points_eq_inserted_of_endpoints {m : ℕ} (z : Fin (m + 2) → ℝ)
    (hzero : z 0 = 0) (hone : z (Fin.last (m + 1)) = 1) :
    z = insertedPoints (fun i : Fin m => z i.succ.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [insertedPoints_zero] using hzero
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.succ_last, insertedPoints_last] using hone
    · rw [← Fin.castSucc_succ, insertedPoints_interior]

theorem fullOrderedPoint_eq_inserted (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    fullOrderedPoint S hS t = insertedPoints (actualOrderedInteriorMap S hS t) := by
  exact points_eq_inserted_of_endpoints _ (fullOrderedPoint_zero S hS t)
    (fullOrderedPoint_last S hS t (normalizer_ne_zero_openCube S hS t ht))

theorem actualLastGapMap_injOn (S : GapShape) (hS : 0 < S.size) :
    Set.InjOn (actualLastGapMap S hS) {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  have htf : restoreOne (Fin.last (S.size - 1)) (actualLastGapMap S hS t) =
      fullNormalizedGap S hS t := by
    change restoreOne (Fin.last (S.size - 1)) (fun i => fullNormalizedGap S hS t i.castSucc) = _
    simpa only [deleteCoordinate, Fin.removeNth_last, Fin.init_def] using
      restoreOne_delete (Fin.last (S.size - 1)) _ (fullNormalizedGap_sum S hS t
        (normalizer_ne_zero_openCube S hS t ht))
  have huf : restoreOne (Fin.last (S.size - 1)) (actualLastGapMap S hS u) =
      fullNormalizedGap S hS u := by
    change restoreOne (Fin.last (S.size - 1)) (fun i => fullNormalizedGap S hS u i.castSucc) = _
    simpa only [deleteCoordinate, Fin.removeNth_last, Fin.init_def] using
      restoreOne_delete (Fin.last (S.size - 1)) _ (fullNormalizedGap_sum S hS u
        (normalizer_ne_zero_openCube S hS u hu))
  have hfull := htf.symm.trans ((congrArg (restoreOne (Fin.last (S.size - 1))) he).trans huf)
  apply rootChart_normalizedGaps_injOn S hS ht hu
  change (rootChart S t).normalizedGaps = (rootChart S u).normalizedGaps
  rw [← literal_fullNormalizedGap_ofFn S hS t, ← literal_fullNormalizedGap_ofFn S hS u, hfull]

theorem actualOrderedInteriorMap_injOn (S : GapShape) (hS : 0 < S.size) :
    Set.InjOn (actualOrderedInteriorMap S hS) {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  have hp : fullOrderedPoint S hS t = fullOrderedPoint S hS u := by
    rw [fullOrderedPoint_eq_inserted S hS t ht, fullOrderedPoint_eq_inserted S hS u hu, he]
  apply rootChart_normalizedGaps_injOn S hS ht hu
  change (rootChart S t).normalizedGaps = (rootChart S u).normalizedGaps
  rw [← fullOrderedPoint_consecutiveGaps S hS t, ← fullOrderedPoint_consecutiveGaps S hS u, hp]

/-- A positive root and actual strict child ratios make the root the unique
largest entry of this literal raw subtree list. -/
theorem raw_node_maximum (a : ℝ) (L R : GapChart) (ha : 0 < a)
    (hL : L.strictChild) (hR : R.strictChild) :
    a ∈ (GapChart.node a L R).rawGaps ∧
      (∀ x ∈ (GapChart.node a L R).rawGaps, x ≤ a) ∧
      a ∉ L.rawGaps.map (a * ·) ∧ a ∉ R.rawGaps.map (a * ·) := by
  have hleft : ∀ x ∈ L.rawGaps.map (a * ·), x < a := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (mul_lt_mul_of_pos_left (strictChild_rawGaps_bounds L hL y hy).2 ha).trans_eq
      (mul_one a)
  have hright : ∀ x ∈ R.rawGaps.map (a * ·), x < a := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (mul_lt_mul_of_pos_left (strictChild_rawGaps_bounds R hR y hy).2 ha).trans_eq
      (mul_one a)
  refine ⟨by simp [GapChart.rawGaps], ?_, ?_, ?_⟩
  · intro x hx
    simp only [GapChart.rawGaps, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (hleft x hx).le
    · exact le_rfl
    · exact (hright x hx).le
  · intro h
    exact (lt_irrefl a) (hleft a h)
  · intro h
    exact (lt_irrefl a) (hright a h)

theorem raw_node_split_unique (a b : ℝ) (L R U V : GapChart)
    (ha : 0 < a) (hb : 0 < b)
    (hL : L.strictChild) (hR : R.strictChild)
    (hU : U.strictChild) (hV : V.strictChild)
    (he : (GapChart.node a L R).rawGaps = (GapChart.node b U V).rawGaps) :
    a = b ∧ L.rawGaps = U.rawGaps ∧ R.rawGaps = V.rawGaps := by
  have hA := raw_node_maximum a L R ha hL hR
  have hB := raw_node_maximum b U V hb hU hV
  have hab : a = b := le_antisymm
    (hB.2.1 a (he ▸ hA.1)) (hA.2.1 b (he.symm ▸ hB.1))
  subst b
  have hsplit := (List.append_cons_inj_of_notMem hA.2.2.1 hA.2.2.2).mp he
  have hi : Function.Injective (fun x : ℝ => a * x) := fun _ _ h => mul_left_cancel₀ ha.ne' h
  exact ⟨rfl, List.map_injective_iff.mpr hi hsplit.1,
    List.map_injective_iff.mpr hi hsplit.2.2⟩

theorem strictChild_rawGaps_injective (T U : GapChart)
    (hT : T.strictChild) (hU : U.strictChild) (he : T.rawGaps = U.rawGaps) : T = U := by
  induction T generalizing U with
  | leaf =>
    cases U with
    | leaf => rfl
    | node b U V => simp [GapChart.rawGaps] at he
  | node a L R ihL ihR =>
    cases U with
    | leaf => simp [GapChart.rawGaps] at he
    | node b U V =>
      obtain ⟨hab, hleft, hright⟩ := raw_node_split_unique a b L R U V
        hT.1 hU.1 hT.2.2.1 hT.2.2.2 hU.2.2.1 hU.2.2.2 he
      rw [hab, ihL U hT.2.2.1 hU.2.2.1 hleft, ihR V hT.2.2.2 hU.2.2.2 hright]

theorem rootAdmissible_rawGaps_injective (T U : GapChart)
    (hT : T.rootAdmissible) (hU : U.rootAdmissible) (he : T.rawGaps = U.rawGaps) : T = U := by
  cases T with
  | leaf => exact hT.elim
  | node a L R =>
    cases U with
    | leaf => exact hU.elim
    | node b U V =>
      obtain ⟨rfl, hL, hR⟩ := hT
      obtain ⟨rfl, hU, hV⟩ := hU
      obtain ⟨_, hleft, hright⟩ := raw_node_split_unique 1 1 L R U V
        zero_lt_one zero_lt_one hL hR hU hV he
      rw [strictChild_rawGaps_injective L U hL hU hleft,
        strictChild_rawGaps_injective R V hR hV hright]

theorem rootAdmissible_normalized_maximum (T : GapChart) (hT : T.rootAdmissible) :
    0 < T.rawGaps.sum ∧ 1 / T.rawGaps.sum ∈ T.normalizedGaps ∧
      ∀ x ∈ T.normalizedGaps, x ≤ 1 / T.rawGaps.sum := by
  obtain ⟨hmem, hbounds⟩ := rootAdmissible_rawGaps_bounds T hT
  have hne : T.rawGaps ≠ [] := by intro h; simp [h] at hmem
  have hsum := List.sum_pos T.rawGaps (fun x hx => (hbounds x hx).1) hne
  refine ⟨hsum, List.mem_map.mpr ⟨1, hmem, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (div_le_div_iff_of_pos_right hsum).mpr (hbounds y hy).2

/-- Recover the true maximum scale from the largest normalized gap, then
recursively recover every split. No equality of shapes is assumed. -/
theorem rootAdmissible_normalizedGaps_injective (T U : GapChart)
    (hT : T.rootAdmissible) (hU : U.rootAdmissible)
    (he : T.normalizedGaps = U.normalizedGaps) : T = U := by
  have hA := rootAdmissible_normalized_maximum T hT
  have hB := rootAdmissible_normalized_maximum U hU
  have hinv : 1 / T.rawGaps.sum = 1 / U.rawGaps.sum := le_antisymm
    (hB.2.2 _ (he ▸ hA.2.1)) (hA.2.2 _ (he.symm ▸ hB.2.1))
  have hsum : T.rawGaps.sum = U.rawGaps.sum := by
    simpa only [one_div, inv_inj] using hinv
  apply rootAdmissible_rawGaps_injective T U hT hU
  change T.rawGaps.map (· / T.rawGaps.sum) = U.rawGaps.map (· / U.rawGaps.sum) at he
  rw [← hsum] at he
  exact List.map_injective_iff.mpr (fun x y h => (div_left_inj' hA.1.ne').mp h) he

theorem rootChart_shape_of_normalizedGaps_eq (S R : GapShape)
    (hS : 0 < S.size) (hR : 0 < R.size)
    (t : Fin (S.size - 1) → ℝ) (u : Fin (R.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (hu : ∀ i, 0 < u i ∧ u i < 1)
    (he : (rootChart S t).normalizedGaps = (rootChart R u).normalizedGaps) : S = R := by
  have h := congrArg GapChart.shape (rootAdmissible_normalizedGaps_injective _ _
    (rootChart_rootAdmissible S hS t ht) (rootChart_rootAdmissible R hR u hu) he)
  simpa only [rootChart_shape] using h

/-- Finset deduplication is explicit; the old finite shape list need not
have a separately supplied Nodup proof. -/
def shapeFamily (m : ℕ) : Finset GapShape := (shapesOfGapCount (m + 1)).toFinset

theorem mem_shapeFamily_iff (m : ℕ) (S : GapShape) :
    S ∈ shapeFamily m ↔ S.size = m + 1 := by
  simp only [shapeFamily, List.mem_toFinset]
  constructor
  · intro h
    exact of_decide_eq_true ((List.mem_filter.mp h).2)
  · intro h
    simpa only [h] using shape_mem_shapesOfGapCount S

abbrev AtlasShape (m : ℕ) := ↥(shapeFamily m)

instance atlasShapeFintype (m : ℕ) : Fintype (AtlasShape m) := (shapeFamily m).fintypeCoeSort

theorem atlasShape_size {m : ℕ} (S : AtlasShape m) : S.val.size = m + 1 :=
  (mem_shapeFamily_iff m S.val).mp S.property

theorem atlasShape_positive {m : ℕ} (S : AtlasShape m) : 0 < S.val.size := by
  rw [atlasShape_size S]
  omega

theorem atlasDimension {m : ℕ} (S : AtlasShape m) : S.val.size - 1 = m := by
  rw [atlasShape_size S]
  omega

/-- Only a cardinality cast, preserving the literal inorder of the ratios. -/
def parameterTransport {a b : ℕ} (h : a = b) (t : Fin b → ℝ) : Fin a → ℝ :=
  fun i => t (Fin.cast h i)

theorem parameterTransport_inverse {a b : ℕ} (h : a = b) (t : Fin a → ℝ) :
    parameterTransport h (parameterTransport h.symm t) = t := by
  cases h
  rfl

theorem parameterTransport_injective {a b : ℕ} (h : a = b) :
    Function.Injective (parameterTransport h) := by
  cases h
  exact fun _ _ he => he

theorem parameterTransport_openCube {a b : ℕ} (h : a = b) (t : Fin b → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) : ∀ i, 0 < parameterTransport h t i ∧
      parameterTransport h t i < 1 := by
  intro i
  exact ht (Fin.cast h i)

def pointTransport {a b : ℕ} (h : a = b) (z : Fin (a + 2) → ℝ) : Fin (b + 2) → ℝ :=
  fun i => z (Fin.cast (congrArg (fun n => n + 2) h.symm) i)

theorem pointTransport_consecutiveGaps {a b : ℕ} (h : a = b) (z : Fin (a + 2) → ℝ) :
    consecutiveGaps (pointTransport h z) = consecutiveGaps z := by
  cases h
  rfl

theorem pointTransport_zero {a b : ℕ} (h : a = b) (z : Fin (a + 2) → ℝ) :
    pointTransport h z 0 = z 0 := by
  cases h
  rfl

theorem pointTransport_last {a b : ℕ} (h : a = b) (z : Fin (a + 2) → ℝ) :
    pointTransport h z (Fin.last (b + 1)) = z (Fin.last (a + 1)) := by
  cases h
  rfl

theorem pointTransport_strictMono {a b : ℕ} (h : a = b) (z : Fin (a + 2) → ℝ)
    (hz : StrictMono z) : StrictMono (pointTransport h z) := by
  cases h
  exact hz

/-- Same actual predecessor point field, with common Fin dimensions for
all shapes of this multiplicity. -/
def atlasFullPoint {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  pointTransport (atlasDimension S)
    (fullOrderedPoint S.val (atlasShape_positive S) (parameterTransport (atlasDimension S) t))

def atlasInterior {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i => atlasFullPoint S t i.succ.castSucc

theorem atlasFullPoint_consecutiveGaps {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) :
    consecutiveGaps (atlasFullPoint S t) =
      (rootChart S.val (parameterTransport (atlasDimension S) t)).normalizedGaps := by
  rw [atlasFullPoint, pointTransport_consecutiveGaps, fullOrderedPoint_consecutiveGaps]

theorem atlasFullPoint_zero {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) :
    atlasFullPoint S t 0 = 0 := by
  rw [atlasFullPoint, pointTransport_zero, fullOrderedPoint_zero]

theorem atlasFullPoint_last {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) : atlasFullPoint S t (Fin.last (m + 1)) = 1 := by
  rw [atlasFullPoint, pointTransport_last]
  exact fullOrderedPoint_last S.val (atlasShape_positive S) _
    (normalizer_ne_zero_openCube S.val (atlasShape_positive S) _
      (parameterTransport_openCube _ t ht))

theorem atlasFullPoint_strictMono {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) : StrictMono (atlasFullPoint S t) := by
  exact pointTransport_strictMono _ _ (fullOrderedPoint_strictMono _ _ _
    (parameterTransport_openCube _ t ht))

theorem atlasFullPoint_eq_inserted {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) : atlasFullPoint S t = insertedPoints (atlasInterior S t) :=
  points_eq_inserted_of_endpoints _ (atlasFullPoint_zero S t) (atlasFullPoint_last S t ht)

theorem atlasInterior_literal {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ) (i : Fin m) :
    atlasInterior S t i = actualOrderedInteriorMap S.val (atlasShape_positive S)
      (parameterTransport (atlasDimension S) t) (Fin.cast (atlasDimension S).symm i) := by
  apply congrArg (fullOrderedPoint S.val (atlasShape_positive S)
    (parameterTransport (atlasDimension S) t))
  apply Fin.ext
  rfl

theorem atlasFullPoint_shape_unique {m : ℕ} (S R : AtlasShape m) (t u : Fin m → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (hu : ∀ i, 0 < u i ∧ u i < 1)
    (he : atlasFullPoint S t = atlasFullPoint R u) : S = R := by
  apply Subtype.ext
  apply rootChart_shape_of_normalizedGaps_eq _ _ (atlasShape_positive S) (atlasShape_positive R)
    _ _ (parameterTransport_openCube _ t ht) (parameterTransport_openCube _ u hu)
  rw [← atlasFullPoint_consecutiveGaps S t, ← atlasFullPoint_consecutiveGaps R u, he]

theorem atlasFullPoint_injOn {m : ℕ} (S : AtlasShape m) :
    Set.InjOn (atlasFullPoint S) {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  apply parameterTransport_injective (atlasDimension S)
  apply rootChart_normalizedGaps_injOn _ (atlasShape_positive S)
    (parameterTransport_openCube _ t ht) (parameterTransport_openCube _ u hu)
  change (rootChart S.val (parameterTransport (atlasDimension S) t)).normalizedGaps =
    (rootChart S.val (parameterTransport (atlasDimension S) u)).normalizedGaps
  rw [← atlasFullPoint_consecutiveGaps S t, ← atlasFullPoint_consecutiveGaps S u, he]

theorem atlasInterior_injOn {m : ℕ} (S : AtlasShape m) :
    Set.InjOn (atlasInterior S) {t | ∀ i, 0 < t i ∧ t i < 1} := by
  intro t ht u hu he
  apply atlasFullPoint_injOn S ht hu
  rw [atlasFullPoint_eq_inserted S t ht, atlasFullPoint_eq_inserted S u hu, he]

def chartImage {m : ℕ} (S : AtlasShape m) : Set (Fin m → ℝ) :=
  atlasInterior S '' {t | ∀ i, 0 < t i ∧ t i < 1}

theorem chartImage_disjoint {m : ℕ} (S R : AtlasShape m) (hne : S ≠ R) :
    Disjoint (chartImage S) (chartImage R) := by
  apply Set.disjoint_left.mpr
  intro x hxS hxR
  obtain ⟨t, ht, htEq⟩ := hxS
  obtain ⟨u, hu, huEq⟩ := hxR
  apply hne
  apply atlasFullPoint_shape_unique S R t u ht hu
  rw [atlasFullPoint_eq_inserted S t ht, atlasFullPoint_eq_inserted R u hu,
    htEq, huEq]

theorem chartImage_pairwiseDisjoint (m : ℕ) : Pairwise
    (fun S R : AtlasShape m => Disjoint (chartImage S) (chartImage R)) :=
  fun S R hne => chartImage_disjoint S R hne

theorem actual_point_atlas_cover {m : ℕ} (z : Fin (m + 2) → ℝ)
    (hz : StrictMono z) (hzero : z 0 = 0) (hone : z (Fin.last (m + 1)) = 1)
    (hseam : (consecutiveGaps z).Nodup) :
    ∃ S : AtlasShape m, ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i < 1) ∧ atlasFullPoint S t = z := by
  obtain ⟨S, hS, t, ht, he⟩ := finite_cube_cover_of_ordered_points z hz hzero hone hseam
  let A : AtlasShape m := ⟨S, by simpa only [shapeFamily, List.mem_toFinset] using hS⟩
  let u := parameterTransport (atlasDimension A).symm t
  have hu := parameterTransport_openCube (atlasDimension A).symm t ht
  refine ⟨A, u, hu, points_eq_of_consecutiveGaps _ z ?_ ?_⟩
  · rw [atlasFullPoint_zero, hzero]
  · rw [atlasFullPoint_consecutiveGaps]
    change (rootChart S (parameterTransport (atlasDimension A)
      (parameterTransport (atlasDimension A).symm t))).normalizedGaps = consecutiveGaps z
    rw [parameterTransport_inverse]
    exact he

abbrev AtlasCube (m : ℕ) := {t : Fin m → ℝ // ∀ i, 0 < t i ∧ t i < 1}

def atlasPointEvaluation {m : ℕ} (p : AtlasShape m × AtlasCube m) : Fin (m + 2) → ℝ :=
  atlasFullPoint p.1 p.2.val

theorem atlasPointEvaluation_injective (m : ℕ) :
    Function.Injective (atlasPointEvaluation (m := m)) := by
  rintro ⟨S, t⟩ ⟨R, u⟩ he
  have hs : S = R := atlasFullPoint_shape_unique S R t.val u.val t.property u.property he
  subst R
  have ht : t = u := Subtype.ext (atlasFullPoint_injOn S t.property u.property he)
  rw [ht]

theorem actual_point_atlas_unique {m : ℕ} (z : Fin (m + 2) → ℝ)
    (hz : StrictMono z) (hzero : z 0 = 0) (hone : z (Fin.last (m + 1)) = 1)
    (hseam : (consecutiveGaps z).Nodup) :
    ∃! p : AtlasShape m × AtlasCube m, atlasPointEvaluation p = z := by
  obtain ⟨S, t, ht, he⟩ := actual_point_atlas_cover z hz hzero hone hseam
  refine ⟨⟨S, ⟨t, ht⟩⟩, he, ?_⟩
  intro q hq
  exact atlasPointEvaluation_injective m (hq.trans he.symm)

def gapAt {m : ℕ} (u : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  insertedPoints u i.succ - insertedPoints u i.castSucc

theorem insertedPoints_affine {m : ℕ} (c : ℝ) (u v w : Fin m → ℝ)
    (i : Fin (m + 2)) :
    insertedPoints (c • (u - v) + w) i =
      c * (insertedPoints u i - insertedPoints v i) + insertedPoints w i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [insertedPoints_zero, sub_self, mul_zero, add_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.succ_last, insertedPoints_last, sub_self, mul_zero, zero_add]
    · rw [← Fin.castSucc_succ]
      simp only [insertedPoints_interior, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]

theorem gapAt_affine {m : ℕ} (c : ℝ) (u v w : Fin m → ℝ) (i : Fin (m + 1)) :
    gapAt (c • (u - v) + w) i = c * (gapAt u i - gapAt v i) + gapAt w i := by
  simp only [gapAt, insertedPoints_affine]
  ring

/-- Actual equal-gap sets are affine subspaces of the original interior
point coordinates, including the gaps to both fixed endpoints. -/
def gapTieSpace {m : ℕ} (i j : Fin (m + 1)) : AffineSubspace ℝ (Fin m → ℝ) where
  carrier := {u | gapAt u i = gapAt u j}
  smul_vsub_vadd_mem' := by
    intro c u v w hu hv hw
    change gapAt (c • (u - v) + w) i = gapAt (c • (u - v) + w) j
    rw [gapAt_affine, gapAt_affine, hu, hv, hw]

def quadraticPoints (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  (i.val : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2

def quadraticInterior (m : ℕ) (i : Fin m) : ℝ := quadraticPoints m i.succ.castSucc

theorem quadraticPoints_zero (m : ℕ) : quadraticPoints m 0 = 0 := by
  simp [quadraticPoints]

theorem quadraticPoints_last (m : ℕ) : quadraticPoints m (Fin.last (m + 1)) = 1 := by
  have hM : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  simp only [quadraticPoints, Fin.val_last, div_self (pow_ne_zero 2 hM)]

theorem quadraticPoints_inserted (m : ℕ) : insertedPoints (quadraticInterior m) = quadraticPoints m :=
  (points_eq_inserted_of_endpoints _ (quadraticPoints_zero m) (quadraticPoints_last m)).symm

theorem quadraticPoints_gap {m : ℕ} (i : Fin (m + 1)) :
    gapAt (quadraticInterior m) i = (2 * (i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [gapAt, quadraticPoints_inserted, quadraticPoints, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem quadraticPoints_distinct_gaps {m : ℕ} (i j : Fin (m + 1)) (hne : i ≠ j) :
    gapAt (quadraticInterior m) i ≠ gapAt (quadraticInterior m) j := by
  intro he
  rw [quadraticPoints_gap, quadraticPoints_gap] at he
  have hM : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hnum := (div_left_inj' (pow_ne_zero 2 hM)).mp he
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  apply hne
  apply Fin.ext
  exact_mod_cast hval

theorem gapTieSpace_ne_top {m : ℕ} (i j : Fin (m + 1)) (hne : i ≠ j) :
    gapTieSpace i j ≠ ⊤ := by
  intro he
  have hmem : quadraticInterior m ∈ gapTieSpace i j := by
    rw [he]
    trivial
  exact quadraticPoints_distinct_gaps i j hne hmem

theorem gapTieSpace_volume_zero {m : ℕ} (i j : Fin (m + 1)) (hne : i ≠ j) :
    MeasureTheory.volume (gapTieSpace i j : Set (Fin m → ℝ)) = 0 :=
  MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ (gapTieSpace_ne_top i j hne)

/-- The seam is exactly failure of Nodup for the actual ordered chart's
literal consecutive gaps; it is not an abstract exceptional-set input. -/
def gapTieSeam (m : ℕ) : Set (Fin m → ℝ) :=
  {u | ¬(consecutiveGaps (insertedPoints u)).Nodup}

theorem gapTieSeam_eq_union (m : ℕ) : gapTieSeam m =
    ⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : i ≠ j),
      (gapTieSpace i j : Set (Fin m → ℝ)) := by
  ext u
  simp only [gapTieSeam, Set.mem_ofPred_eq, consecutiveGaps, List.nodup_ofFn,
    Set.mem_iUnion]
  change (¬Function.Injective (gapAt u)) ↔ ∃ i j, ∃ _ : i ≠ j, gapAt u i = gapAt u j
  constructor
  · intro h
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp h
    exact ⟨i, j, hne, he⟩
  · rintro ⟨i, j, hne, he⟩ hinj
    exact hne (hinj he)

theorem gapTieSeam_volume_zero (m : ℕ) : MeasureTheory.volume (gapTieSeam m) = 0 := by
  rw [gapTieSeam_eq_union]
  exact MeasureTheory.measure_iUnion_null (fun i => MeasureTheory.measure_iUnion_null
    (fun j => MeasureTheory.measure_iUnion_null (fun hne => gapTieSpace_volume_zero i j hne)))

theorem consecutiveGaps_nodup_ae (m : ℕ) :
    ∀ᵐ u : Fin m → ℝ, (consecutiveGaps (insertedPoints u)).Nodup := by
  rw [MeasureTheory.ae_iff]
  exact gapTieSeam_volume_zero m

theorem actual_ordered_atlas_unique_ae (m : ℕ) :
    ∀ᵐ u : Fin m → ℝ, StrictMono (insertedPoints u) →
      ∃! p : AtlasShape m × AtlasCube m, atlasPointEvaluation p = insertedPoints u := by
  filter_upwards [consecutiveGaps_nodup_ae m] with u hu
  intro hz
  exact actual_point_atlas_unique _ hz (insertedPoints_zero u) (insertedPoints_last u) hu

def orderedInteriorDomain (m : ℕ) : Set (Fin m → ℝ) :=
  {u | StrictMono (insertedPoints u)}

def atlasUnion (m : ℕ) : Set (Fin m → ℝ) := ⋃ S : AtlasShape m, chartImage S

theorem chartImage_subset_orderedDomain {m : ℕ} (S : AtlasShape m) :
    chartImage S ⊆ orderedInteriorDomain m := by
  rintro u ⟨t, ht, rfl⟩
  change StrictMono (insertedPoints (atlasInterior S t))
  rw [← atlasFullPoint_eq_inserted S t ht]
  exact atlasFullPoint_strictMono S t ht

theorem atlasUnion_subset_orderedDomain (m : ℕ) : atlasUnion m ⊆ orderedInteriorDomain m := by
  intro u hu
  obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hu
  exact chartImage_subset_orderedDomain S hS

theorem actual_interior_atlas_cover {m : ℕ} (u : Fin m → ℝ)
    (hu : u ∈ orderedInteriorDomain m)
    (hnd : (consecutiveGaps (insertedPoints u)).Nodup) : u ∈ atlasUnion m := by
  obtain ⟨S, t, ht, he⟩ := actual_point_atlas_cover (insertedPoints u) hu
    (insertedPoints_zero u) (insertedPoints_last u) hnd
  apply Set.mem_iUnion.mpr
  refine ⟨S, t, ht, ?_⟩
  funext i
  change atlasFullPoint S t i.succ.castSucc = u i
  rw [he, insertedPoints_interior]

theorem orderedDomain_uncovered_subset_seam (m : ℕ) :
    orderedInteriorDomain m \ atlasUnion m ⊆ gapTieSeam m := by
  intro u hu
  by_contra hn
  change ¬¬(consecutiveGaps (insertedPoints u)).Nodup at hn
  exact hu.2 (actual_interior_atlas_cover u hu.1 (not_not.mp hn))

theorem orderedDomain_uncovered_volume_zero (m : ℕ) :
    MeasureTheory.volume (orderedInteriorDomain m \ atlasUnion m) = 0 :=
  MeasureTheory.measure_mono_null (orderedDomain_uncovered_subset_seam m) (gapTieSeam_volume_zero m)

theorem actual_interior_atlas_cover_ae (m : ℕ) :
    ∀ᵐ u : Fin m → ℝ, u ∈ atlasUnion m ↔ u ∈ orderedInteriorDomain m := by
  filter_upwards [consecutiveGaps_nodup_ae m] with u hu
  exact ⟨fun hd => atlasUnion_subset_orderedDomain m hd,
    fun hd => actual_interior_atlas_cover u hd hu⟩

theorem empty_interior_inserted_strictMono (u : Fin 0 → ℝ) : StrictMono (insertedPoints u) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  change (0 : ℝ) < Fin.snoc (α := fun _ : Fin 1 => ℝ) u (1 : ℝ) (Fin.last 0)
  rw [Fin.snoc_last]
  norm_num

theorem empty_interior_atlas_unique (u : Fin 0 → ℝ) :
    ∃! p : AtlasShape 0 × AtlasCube 0, atlasPointEvaluation p = insertedPoints u := by
  apply actual_point_atlas_unique _ (empty_interior_inserted_strictMono u)
    (insertedPoints_zero u) (insertedPoints_last u)
  change (List.ofFn (gapAt u)).Nodup
  exact List.nodup_ofFn.mpr (fun i j _ => Fin.ext (by omega))

end
end YMEYM.CartesianPartition20261005
