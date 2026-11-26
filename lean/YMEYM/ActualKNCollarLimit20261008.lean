import YMEYM.ActualKNPairTables20261008

/-! Actual finite KN collar limit, including the positive collar unit to the
original complex subtree exponent. No physical cut or finite-total-zero input. -/
namespace YMEYM.ActualKNCollarLimit20261008
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.CartesianGapSectors20261005 YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005 YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPairUnits20261005 YMEYM.CartesianSubtreeIncidence20261005
open YMEYM.CartesianGraft20261005 YMEYM.CartesianCollar20261007
open YMEYM.CartesianCoordinateSplit20261007 YMEYM.ActualCollarPoints20261008
open YMEYM.CartesianDensityControls20261005 YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005 YMEYM.ActualKNPairTables20261008
open YMEYM.WorldsheetKNCollision20261005
open scoped BigOperators Topology
open Filter

def pairDistance (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (a : PairIndex S) : ℝ := fullOrderedPoint S hS t a.val.2 - fullOrderedPoint S hS t a.val.1

theorem pairDistance_pos (S : GapShape) (hS : 0 < S.size) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (a : PairIndex S) : 0 < pairDistance S hS t a :=
  sub_pos.mpr (fullOrderedPoint_strictMono S hS t ht a.property)

theorem actualFiniteKN_pairProduct (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) :
    actualFiniteKN S hS q t = ∏ a : PairIndex S, (pairDistance S hS t a : ℂ) ^ pairCoupling S q a := by
  unfold actualFiniteKN
  simpa only [pairDistance, pairCoupling_enumeration] using
    (pairEnumeration S).prod_comp (fun a => (pairDistance S hS t a : ℂ) ^ pairCoupling S q a)

theorem actualFiniteKN_distanceProduct (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S hS q t =
      ∏ a : PairIndex S, distancePower (pairDistance S hS t a) (pairCoupling S q a) := by
  rw [actualFiniteKN_pairProduct]
  apply Finset.prod_congr rfl
  intro a _
  rw [distancePower, abs_of_pos (pairDistance_pos S hS t ht a)]

/-- Actual moving noninternal pair product, including crossing and hard-hard pairs. -/
def externalKNProduct (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : PairParameter S) (t : Fin (S.size - 1) → ℝ) : ℂ :=
  ∏ a : ExternalPair S p hp,
    distancePower (pairDistance S (shape_pos_of_nodePath S p hp) t a.val) (pairCoupling S q a.val)

theorem actualFiniteKN_splitProduct (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (q : PairParameter S) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S (shape_pos_of_nodePath S p hp) q t =
      (∏ a : PairIndex (subtreeShape S p),
        distancePower (pairDistance S (shape_pos_of_nodePath S p hp) t (liftInternalPair S p hp a))
          (pairCoupling S q (liftInternalPair S p hp a))) * externalKNProduct S p hp q t := by
  classical
  rw [actualFiniteKN_distanceProduct S _ q t ht]
  rw [← Fintype.prod_subtype_mul_prod_subtype (internalPairPredicate S p hp)]
  congr 1
  exact ((internalPairEquiv S p hp).prod_comp
    (fun a => distancePower (pairDistance S (shape_pos_of_nodePath S p hp) t a.val)
      (pairCoupling S q a.val))).symm

theorem internalPair_distance_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (a : PairIndex (subtreeShape S p)) :
    pairDistance S (shape_pos_of_nodePath S p hp) t (liftInternalPair S p hp a) =
      collarWidth S p hp hne t * pairDistance (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalParameters S p t) a :=
  actual_internal_distance_factor S p hp hne t ht a.val.1 a.val.2

/-- Exact product factorization proved from actual internal distances and finite pair splitting. -/
theorem actualFiniteKN_collar_factor (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S (shape_pos_of_nodePath S p hp) q t =
      (collarWidth S p hp hne t : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
      actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalPairParameter S p hp q) (internalParameters S p t) * externalKNProduct S p hp q t := by
  classical
  rw [actualFiniteKN_splitProduct S p hp q t ht]
  rw [← internalPairParameter_sum_mellin S p hp hne q, ← pairCoupling_sum]
  simp_rw [internalPair_distance_factor S p hp hne t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)]
  simp_rw [← internalPairParameter_byPair S p hp q]
  have hw := collarWidth_pos_transverse S p hp hne t ht
  have h := prod_distancePower_scaled (Finset.univ : Finset (PairIndex (subtreeShape S p)))
    (pairDistance (subtreeShape S p) (subtree_pos_of_nodePath S p hp) (internalParameters S p t))
    (pairCoupling (subtreeShape S p) (internalPairParameter S p hp q)) 1 (collarWidth S p hp hne t) hw
  simp only [one_mul] at h
  rw [h, ← actualFiniteKN_distanceProduct _ _ _ _ (internalParameters_openCube S p hp t ht)]

theorem actualFiniteKN_radial_quotient (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    actualFiniteKN S (shape_pos_of_nodePath S p hp) q (radialParameters S p hp hne tE tT r) /
      (r : ℂ) ^ (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) =
      (collisionLambda S p (radialParameters S p hp hne tE tT r) : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
      actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalPairParameter S p hp q) tT *
      externalKNProduct S p hp q (radialParameters S p hp hne tE tT r) := by
  let tr := radialParameters S p hp hne tE tT
  have ht := radialParameters_openCube S p hp hne tE tT hE hT r hr
  have hl := collisionLambda_pos_openCube S p hp (tr r) ht
  rw [actualFiniteKN_collar_factor S p hp hne q _ ht, collarWidth,
    (radialParameters_split S p hp hne tE tT r).2.1,
    (radialParameters_split S p hp hne tE tT r).2.2,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.1.le hl.le]
  have hn : (r : ℂ) ^ (mellinExponentMap S (shape_pos_of_nodePath S p hp) q
      (radialCoordinate S p hp hne)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hr.1.ne'))
  field_simp
  dsimp only [tr]
  ring

/-- All surviving actual parent pair distances converge, including moving exterior points. -/
theorem externalPair_distance_tendsto (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ [])
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 ≤ tE j ∧ tE j ≤ 1) (hT : ∀ j, 0 ≤ tT j ∧ tT j ≤ 1)
    (a : ExternalPair S p hp) :
    Tendsto (fun r => pairDistance S (shape_pos_of_nodePath S p hp)
      (radialParameters S p hp hne tE tT r) a.val)
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (pairDistance (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        tE (contractPair S p hp hne a))) := by
  have hh := (actual_fullOrderedPoint_radial_tendsto S p hp hne tE tT hE hT a.val.val.2).sub
    (actual_fullOrderedPoint_radial_tendsto S p hp hne tE tT hE hT a.val.val.1)
  have h := Complex.continuous_re.continuousAt.tendsto.comp hh
  simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re, externalCollarPoint,
    pairDistance, contractPair] using h

theorem externalKNProduct_tendsto (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    Tendsto (fun r => externalKNProduct S p hp q (radialParameters S p hp hne tE tT r))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (actualFiniteKN (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
        (externalPairParameter S p hp hne q) tE)) := by
  classical
  let hEp := prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne
  have heach (a : ExternalPair S p hp) :
      Tendsto (fun r => distancePower (pairDistance S (shape_pos_of_nodePath S p hp)
        (radialParameters S p hp hne tE tT r) a.val) (pairCoupling S q a.val))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0)
        (𝓝 (distancePower (pairDistance (prune S p) hEp tE (contractPair S p hp hne a))
          (pairCoupling S q a.val))) := by
    have hd := externalPair_distance_tendsto S p hp hne tE tT
      (fun j => ⟨(hE j).1.le, (hE j).2.le⟩) (fun j => ⟨(hT j).1.le, (hT j).2.le⟩) a
    have hc := continuousAt_distancePower (fun x : ℝ => x) (fun _ => pairCoupling S q a.val)
      (pairDistance (prune S p) hEp tE (contractPair S p hp hne a)) continuousAt_id continuousAt_const
      (pairDistance_pos _ hEp tE hE _).ne'
    exact hc.tendsto.comp hd
  have h := tendsto_finsetProd (Finset.univ : Finset (ExternalPair S p hp)) (fun a _ => heach a)
  have hprod : (∏ a : ExternalPair S p hp,
      distancePower (pairDistance (prune S p) hEp tE (contractPair S p hp hne a))
        (pairCoupling S q a.val)) =
      actualFiniteKN (prune S p) hEp (externalPairParameter S p hp hne q) tE := by
    simp only [distancePower, abs_of_pos (pairDistance_pos _ hEp tE hE _)]
    rw [external_cpow_product S p hp hne q _
      (fun b => Complex.ofReal_ne_zero.mpr (pairDistance_pos _ hEp tE hE b).ne'),
      actualFiniteKN_pairProduct]
    simp only [externalPairParameter_byPair]
  simpa only [externalKNProduct, hprod] using h

/-- The principal r^sigma-peeled limit of the literal actual parent finite KN. -/
theorem tendsto_actualFiniteKN_radial_quotient (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1) :
    Tendsto (fun r => actualFiniteKN S (shape_pos_of_nodePath S p hp) q
      (radialParameters S p hp hne tE tT r) /
      (r : ℂ) ^ (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 ((collisionLambda S p (radialParameters S p hp hne tE tT 0) : ℂ) ^
        (mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)) *
        actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
          (internalPairParameter S p hp q) tT *
        actualFiniteKN (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
          (externalPairParameter S p hp hne q) tE)) := by
  let tr := radialParameters S p hp hne tE tT
  let sig := mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne)
  have hl : ContinuousAt (fun r => collisionLambda S p (tr r)) 0 :=
    collisionLambda_radial_continuousAt_zero S p hp hne tE tT
      (fun j => ⟨(hE j).1.le, (hE j).2.le⟩) (fun j => ⟨(hT j).1.le, (hT j).2.le⟩)
  have hl0 : 0 < collisionLambda S p (tr 0) :=
    collisionLambda_pos_lower_product S p hp hne (tr 0)
      (radialParameters_split S p hp hne tE tT 0).2.1
      (by change ∀ j, 0 < externalParameters S p (radialParameters S p hp hne tE tT 0) j ∧
                        externalParameters S p (radialParameters S p hp hne tE tT 0) j < 1
          rw [(radialParameters_split S p hp hne tE tT 0).1]
          exact hE)
      (by change ∀ j, 0 < internalParameters S p (radialParameters S p hp hne tE tT 0) j ∧
                        internalParameters S p (radialParameters S p hp hne tE tT 0) j < 1
          rw [(radialParameters_split S p hp hne tE tT 0).2.2]
          exact hT)
  have hc : ContinuousAt (fun r => (collisionLambda S p (tr r) : ℂ) ^ sig) 0 :=
    (Complex.continuousAt_ofReal_cpow _ sig (Or.inr hl0.ne')).comp_of_eq
      (hl.prodMk continuousAt_const) rfl
  have hh := ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))).mul
    (tendsto_const_nhds (x := actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
      (internalPairParameter S p hp q) tT))).mul
    (externalKNProduct_tendsto S p hp hne q tE tT hE hT)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (actualFiniteKN_radial_quotient S p hp hne q tE tT hE hT r hr).symm

/-- At sigma_I=0 the collar unit cancels and the actual lower finite KN product remains. -/
theorem tendsto_actualFiniteKN_sigma_zero (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S)
    (tE : Fin ((prune S p).size - 1) → ℝ) (tT : Fin ((subtreeShape S p).size - 1) → ℝ)
    (hE : ∀ j, 0 < tE j ∧ tE j < 1) (hT : ∀ j, 0 < tT j ∧ tT j < 1)
    (hsig : mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) = 0) :
    Tendsto (fun r => actualFiniteKN S (shape_pos_of_nodePath S p hp) q
      (radialParameters S p hp hne tE tT r)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
      (𝓝 (actualFiniteKN (subtreeShape S p) (subtree_pos_of_nodePath S p hp)
        (internalPairParameter S p hp q) tT *
        actualFiniteKN (prune S p) (prune_pos_of_nonroot S p (shape_pos_of_nodePath S p hp) hne)
          (externalPairParameter S p hp hne q) tE)) := by
  simpa only [hsig, Complex.cpow_zero, div_one, one_mul] using
    tendsto_actualFiniteKN_radial_quotient S p hp hne q tE tT hE hT

/-- Normalizer absorption changes only the endpoint pair, whose actual distance is 1. -/
theorem actualFiniteKN_normalizerAbsorption (S : GapShape) (hS : 0 < S.size) (q : PairParameter S)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    actualFiniteKN S hS (normalizerAbsorption S q) t = actualFiniteKN S hS q t := by
  classical
  unfold actualFiniteKN
  apply Finset.prod_congr rfl
  intro a _
  by_cases ha : a = extremeCoordinate S
  · subst a
    simp only [extremeCoordinate, Equiv.apply_symm_apply, extremePair,
      fullOrderedPoint_last S hS t (normalizer_ne_zero_openCube S hS t ht)]
    change ((1 - fullOrderedPoint S hS t (0 : PointIndex S) : ℝ) : ℂ) ^ _ = _
    simp [fullOrderedPoint_zero]
  · rw [normalizerAbsorption_apply]
    simp only [ha, ite_false, sub_zero]

/-- Explicit nonvacuity of the actual right radial limit filter. -/
theorem actualKN_radial_filter_neBot : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := radial_filter_neBot

/-- The original proper-subtree Mellin exponent is unchanged by normalizer absorption. -/
theorem radial_mellinExponent_absorption (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (hne : p ≠ []) (q : PairParameter S) :
    mellinExponentMap S (shape_pos_of_nodePath S p hp) (normalizerAbsorption S q)
      (radialCoordinate S p hp hne) =
    mellinExponentMap S (shape_pos_of_nodePath S p hp) q (radialCoordinate S p hp hne) :=
  congrFun (mellinExponentMap_absorption S (shape_pos_of_nodePath S p hp) q) _
end
end YMEYM.ActualKNCollarLimit20261008