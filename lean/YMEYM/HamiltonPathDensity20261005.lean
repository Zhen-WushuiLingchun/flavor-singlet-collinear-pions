import YMEYM.CartesianSubtreeIncidence20261005

/-! A literal finite open Parke--Taylor chain, with its orientation signs,
actual ratio multiplicities, and the normalized Cartesian density. -/

namespace YMEYM.HamiltonPathDensity20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.CartesianSubtreeIncidence20261005
open scoped BigOperators

def internalEdgePositions {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) : Finset (Fin n) :=
  Finset.univ.filter (fun e => Q e.castSucc ∈ V ∧ Q e.succ ∈ V)

theorem internalEdgePositions_card_le {A : Type*} [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A) :
    (internalEdgePositions Q V).card ≤ V.card - 1 := by
  classical
  let P : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => Q i ∈ V)
  by_cases hp : P.Nonempty
  · let first := P.min' hp
    have hfirst : first ∈ P := P.min'_mem hp
    have hvfirst : Q first ∈ V := (Finset.mem_filter.mp hfirst).2
    have hsubset : (internalEdgePositions Q V).image (fun e => Q e.succ) ⊆ V.erase (Q first) := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      have hedges := (Finset.mem_filter.mp he).2
      apply Finset.mem_erase.mpr
      refine ⟨?_, hedges.2⟩
      intro heq
      have hidx : e.succ = first := hQ heq
      have htail : e.castSucc ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hedges.1
      have hle : first ≤ e.castSucc := P.min'_le _ htail
      have hval := congrArg Fin.val hidx
      have hleval : first.val ≤ e.val := hle
      simp only [Fin.val_succ] at hval
      omega
    have hinj : Function.Injective (fun e : Fin n => Q e.succ) := by
      intro e f hef
      exact Fin.succ_injective _ (hQ hef)
    calc
      (internalEdgePositions Q V).card =
          ((internalEdgePositions Q V).image (fun e => Q e.succ)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (V.erase (Q first)).card := Finset.card_le_card hsubset
      _ = V.card - 1 := Finset.card_erase_of_mem hvfirst
  · have hempty : internalEdgePositions Q V = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have htail : e.castSucc ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp he).2.1
      exact hp ⟨_, htail⟩
    simp only [hempty, Finset.card_empty]
    exact Nat.zero_le _

abbrev EdgeIndex (S : GapShape) := Fin (S.size - 1 + 1)
abbrev HamiltonPath (S : GapShape) := Equiv.Perm (PointIndex S)

def edgeLeft (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) : PointIndex S :=
  Q e.castSucc

def edgeRight (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) : PointIndex S :=
  Q e.succ

def edgeLow (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) : PointIndex S :=
  min (edgeLeft S Q e) (edgeRight S Q e)

def edgeHigh (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) : PointIndex S :=
  max (edgeLeft S Q e) (edgeRight S Q e)

theorem edgeLeft_ne_right (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) :
    edgeLeft S Q e ≠ edgeRight S Q e := by
  intro he
  have h := congrArg Fin.val (Q.injective he)
  simp only [Fin.val_castSucc, Fin.val_succ] at h
  omega

theorem edgeLow_lt_high (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) :
    edgeLow S Q e < edgeHigh S Q e := by
  dsimp only [edgeLow, edgeHigh]
  exact min_lt_max.mpr (edgeLeft_ne_right S Q e)

def edgeSign (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) : ℝ :=
  if edgeLeft S Q e < edgeRight S Q e then -1 else 1

def pathSign (S : GapShape) (Q : HamiltonPath S) : ℝ := ∏ e, edgeSign S Q e

theorem edgeSign_inv (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) :
    (edgeSign S Q e)⁻¹ = edgeSign S Q e := by
  unfold edgeSign
  split <;> norm_num

theorem edgeSign_abs (S : GapShape) (Q : HamiltonPath S) (e : EdgeIndex S) :
    |edgeSign S Q e| = 1 := by
  unfold edgeSign
  split <;> norm_num

theorem pathSign_abs (S : GapShape) (Q : HamiltonPath S) : |pathSign S Q| = 1 := by
  rw [pathSign, Finset.abs_prod]
  simp only [edgeSign_abs, Finset.prod_const_one]

def edgeAncestor (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S) (e : EdgeIndex S) : Path :=
  pairAncestor S hS (edgeLow S Q e) (edgeHigh S Q e) (edgeLow_lt_high S Q e)

def edgeCoordinates (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (e : EdgeIndex S) : Finset (Fin (S.size - 1)) := pathCoordinateSet S (edgeAncestor S hS Q e)

def edgeUnitPolynomial (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (e : EdgeIndex S) : MvPolynomial (Fin (S.size - 1)) ℕ :=
  pairUnitPolynomial S hS (edgeLow S Q e) (edgeHigh S Q e) (edgeLow_lt_high S Q e)

def edgeMultiplicity (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (v : Fin (S.size - 1)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => v ∈ edgeCoordinates S hS Q e)).card

theorem edgeCoordinates_mem_iff_internal (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (e : EdgeIndex S) (v : Fin (S.size - 1)) :
    v ∈ edgeCoordinates S hS Q e ↔
      edgeLeft S Q e ∈ subtreePointSet S hS (coordinatePath S v)
        ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1 ∧
      edgeRight S Q e ∈ subtreePointSet S hS (coordinatePath S v)
        ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1 := by
  dsimp only [edgeCoordinates, edgeAncestor]
  rw [pairCoordinate_mem_iff_subtreePoints]
  by_cases he : edgeLeft S Q e ≤ edgeRight S Q e
  · simp only [edgeLow, edgeHigh, min_eq_left he, max_eq_right he]
  · have hle := le_of_not_ge he
    simp only [edgeLow, edgeHigh, min_eq_right hle, max_eq_left hle, and_comm]

theorem edgeMultiplicity_eq_internalCount (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    edgeMultiplicity S hS Q v =
      (internalEdgePositions (fun i : PointIndex S => Q i)
        (subtreePointSet S hS (coordinatePath S v)
          ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1)).card := by
  classical
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, internalEdgePositions,
    edgeCoordinates_mem_iff_internal, edgeLeft, edgeRight]

theorem edgeMultiplicity_le_gapCount (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    edgeMultiplicity S hS Q v ≤ (subtreeShape S (coordinatePath S v)).size := by
  rw [edgeMultiplicity_eq_internalCount]
  have h := internalEdgePositions_card_le (fun i : PointIndex S => Q i) Q.injective
    (subtreePointSet S hS (coordinatePath S v)
      ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1)
  simpa only [subtreePointSet_card, subtreePointCount,
    CartesianSubtreeIncidence20261005.subtreeGapCount, Nat.add_sub_cancel] using h

def numeratorExponent (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (v : Fin (S.size - 1)) : ℕ :=
  (subtreeShape S (coordinatePath S v)).size - edgeMultiplicity S hS Q v

theorem numeratorExponent_add_multiplicity (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (v : Fin (S.size - 1)) :
    numeratorExponent S hS Q v + edgeMultiplicity S hS Q v =
      (subtreeShape S (coordinatePath S v)).size :=
  Nat.sub_add_cancel (edgeMultiplicity_le_gapCount S hS Q v)

theorem edgeMonomials_product (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    (∏ e, ∏ v ∈ edgeCoordinates S hS Q e, t v) = ∏ v, t v ^ edgeMultiplicity S hS Q v := by
  classical
  have he : (∏ e, ∏ v ∈ edgeCoordinates S hS Q e, t v) =
      ∏ e, ∏ v, if v ∈ edgeCoordinates S hS Q e then t v else 1 := by
    apply Finset.prod_congr rfl
    intro e _
    exact (Finset.prod_ite_mem_eq _ _).symm
  rw [he, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

def actualOpenPT (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (t : Fin (S.size - 1) → ℝ) : ℝ :=
  ∏ e, (fullOrderedPoint S hS t (edgeLeft S Q e) -
    fullOrderedPoint S hS t (edgeRight S Q e))⁻¹

theorem actual_directed_edge_factor (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (e : EdgeIndex S) (t : Fin (S.size - 1) → ℝ) :
    fullOrderedPoint S hS t (edgeLeft S Q e) - fullOrderedPoint S hS t (edgeRight S Q e) =
      edgeSign S Q e * (((∏ v ∈ edgeCoordinates S hS Q e, t v) / normalizer S t) *
        MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e)) := by
  have h := fullOrderedPoint_difference_monomial S hS t (edgeLow S Q e) (edgeHigh S Q e)
    (edgeLow_lt_high S Q e)
  by_cases he : edgeLeft S Q e < edgeRight S Q e
  · simp only [edgeLow, edgeHigh, min_eq_left he.le, max_eq_right he.le] at h
    dsimp only [edgeSign, edgeCoordinates, edgeAncestor, edgeUnitPolynomial]
    rw [ite_eq_left he]
    simp only [edgeLow, edgeHigh, min_eq_left he.le, max_eq_right he.le]
    linarith
  · have hle : edgeRight S Q e ≤ edgeLeft S Q e := le_of_not_gt he
    simp only [edgeLow, edgeHigh, min_eq_right hle, max_eq_left hle] at h
    dsimp only [edgeSign, edgeCoordinates, edgeAncestor, edgeUnitPolynomial]
    rw [ite_eq_right he]
    simp only [edgeLow, edgeHigh, min_eq_right hle, max_eq_left hle, one_mul]
    exact h

theorem actual_directed_edge_inv (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (e : EdgeIndex S) (t : Fin (S.size - 1) → ℝ) :
    (fullOrderedPoint S hS t (edgeLeft S Q e) - fullOrderedPoint S hS t (edgeRight S Q e))⁻¹ =
      edgeSign S Q e * (normalizer S t /
        ((∏ v ∈ edgeCoordinates S hS Q e, t v) *
          MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e))) := by
  rw [actual_directed_edge_factor, mul_inv, edgeSign_inv]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem actualOpenPT_factor (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    actualOpenPT S hS Q t = pathSign S Q * normalizer S t ^ S.size /
      ((∏ v, t v ^ edgeMultiplicity S hS Q v) *
        ∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e)) := by
  simp only [actualOpenPT, actual_directed_edge_inv, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pathSign, edgeMonomials_product]
  rw [congrArg (fun n => normalizer S t ^ n) (gapCountSucc S hS)]
  ring

def regularDensityNumerator (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (t : Fin (S.size - 1) → ℝ) : ℝ :=
  pathSign S Q * (∏ v, t v ^ numeratorExponent S hS Q v) /
    ∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e)

def actualJacobian (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ) : ℝ :=
  |Matrix.det (fun (i j : Fin (S.size - 1)) =>
    fderiv ℝ (actualOrderedInteriorMap S hS) t (Pi.single j 1) i)|

def chartOrientation (S : GapShape) (hS : 0 < S.size) : ℝ :=
  ((cutMatrix (R := ℤ) (shapeRoot S hS) (Fin.last (S.size - 1))).det : ℝ)

theorem chartOrientation_abs (S : GapShape) (hS : 0 < S.size) :
    |chartOrientation S hS| = 1 := by
  rw [chartOrientation, ← cutMatrix_signed_det]
  exact cutMatrix_abs_det _ _

theorem edgeUnitPolynomial_pos (S : GapShape) (hS : 0 < S.size) (Q : HamiltonPath S)
    (e : EdgeIndex S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    0 < MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e) :=
  lt_of_lt_of_le zero_lt_one (pairUnitPolynomial_bounds S hS _ _ (edgeLow_lt_high S Q e) t ht).1

theorem jacobianPowers_times_radials (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) :
    (∏ v, t v ^ ((subtreeShape S (coordinatePath S v)).size - 1)) * (∏ v, t v) =
      (∏ v, t v ^ edgeMultiplicity S hS Q v) *
        (∏ v, t v ^ numeratorExponent S hS Q v) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have hp := subtreeGapCount_pos S (coordinatePath S v)
    ((nonrootPaths_mem_iff S _).mp (coordinatePath_mem S v)).1
  change 0 < (subtreeShape S (coordinatePath S v)).size at hp
  rw [← pow_succ, Nat.sub_add_cancel (by omega),
    ← numeratorExponent_add_multiplicity S hS Q v, pow_add]
  ring

theorem actual_density_normalized (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (actualJacobian S hS t * actualOpenPT S hS Q t) * (∏ v, t v) =
      regularDensityNumerator S hS Q t := by
  have hD : normalizer S t ≠ 0 := normalizer_ne_zero_openCube S hS t ht
  have hB : (∏ v, t v ^ edgeMultiplicity S hS Q v) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (ht v).1.ne')
  have hU : (∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t
      (edgeUnitPolynomial S hS Q e)) ≠ 0 := by
    exact (Finset.prod_pos (fun e _ => edgeUnitPolynomial_pos S hS Q e t
      (fun i => ⟨(ht i).1.le, (ht i).2.le⟩))).ne'
  have hrel := jacobianPowers_times_radials S hS Q t
  rw [actualJacobian, actualOrderedInteriorMap_abs_det S hS t ht, actualOpenPT_factor]
  change ((normalizer S t)⁻¹ ^ S.size *
    (∏ v, t v ^ ((subtreeShape S (coordinatePath S v)).size - 1)) *
    (pathSign S Q * normalizer S t ^ S.size /
      ((∏ v, t v ^ edgeMultiplicity S hS Q v) *
        ∏ e, MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (edgeUnitPolynomial S hS Q e)))) *
    (∏ v, t v) = _
  dsimp only [regularDensityNumerator]
  rw [inv_pow]
  field_simp
  linear_combination pathSign S Q * hrel

theorem actual_density_mellin (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualJacobian S hS t * actualOpenPT S hS Q t =
      (∏ v, (t v)⁻¹) * regularDensityNumerator S hS Q t := by
  have hT : (∏ v, t v) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => (ht v).1.ne')
  have h := actual_density_normalized S hS Q t ht
  rw [Finset.prod_inv_distrib]
  calc
    actualJacobian S hS t * actualOpenPT S hS Q t =
        regularDensityNumerator S hS Q t / (∏ v, t v) := (eq_div_iff hT).mpr h
    _ = _ := by ring

theorem actual_signed_density_normalized (S : GapShape) (hS : 0 < S.size)
    (Q : HamiltonPath S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (Matrix.det (fun (i j : Fin (S.size - 1)) =>
      fderiv ℝ (actualOrderedInteriorMap S hS) t (Pi.single j 1) i) *
      actualOpenPT S hS Q t) * (∏ v, t v) =
      chartOrientation S hS * regularDensityNumerator S hS Q t := by
  have he : Matrix.det (fun (i j : Fin (S.size - 1)) =>
      fderiv ℝ (actualOrderedInteriorMap S hS) t (Pi.single j 1) i) =
      chartOrientation S hS * actualJacobian S hS t := by
    rw [actualOrderedInteriorMap_signed_det S hS t ht, actualJacobian,
      actualOrderedInteriorMap_abs_det S hS t ht]
    rfl
  rw [he]
  calc
    (chartOrientation S hS * actualJacobian S hS t * actualOpenPT S hS Q t) * (∏ v, t v) =
      chartOrientation S hS * ((actualJacobian S hS t * actualOpenPT S hS Q t) * (∏ v, t v)) := by ring
    _ = _ := by rw [actual_density_normalized S hS Q t ht]

theorem identityPath_sign (S : GapShape) (hS : 0 < S.size) :
    pathSign S (Equiv.refl _) = (-1 : ℝ) ^ S.size := by
  have he : ∀ e : EdgeIndex S, edgeSign S (Equiv.refl _) e = -1 := by
    intro e
    simp [edgeSign, edgeLeft, edgeRight, Fin.lt_def]
  simp only [pathSign, he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact congrArg (fun n => (-1 : ℝ) ^ n) (gapCountSucc S hS)

/-- The minimal nonroot leaf-child gap retains a genuine simple pole:
Jacobian exponent is 0, PT multiplicity is 1, regular numerator exponent 0. -/
theorem one_ratio_leaf_child_control :
    let S := GapShape.node (GapShape.node .leaf .leaf) .leaf
    let hS : 0 < S.size := by decide
    let Q : HamiltonPath S := Equiv.refl _
    let v : Fin (S.size - 1) := ⟨0, by decide⟩
    (subtreeShape S (coordinatePath S v)).size = 1 ∧
      edgeMultiplicity S hS Q v = 1 ∧ numeratorExponent S hS Q v = 0 := by
  dsimp only
  let S := GapShape.node (GapShape.node .leaf .leaf) .leaf
  let v : Fin (S.size - 1) := ⟨0, by decide⟩
  have hg : (subtreeShape S (coordinatePath S v)).size = 1 := by
    rfl
  have hnu : edgeMultiplicity S (by decide) (Equiv.refl _) v = 1 := by
    rw [edgeMultiplicity_eq_internalCount]
    change (internalEdgePositions (fun i : Fin 3 => i) (Finset.Icc (0 : Fin 3) 1)).card = 1
    decide
  refine ⟨hg, hnu, ?_⟩
  rw [numeratorExponent, hnu, hg]

end
end YMEYM.HamiltonPathDensity20261005
