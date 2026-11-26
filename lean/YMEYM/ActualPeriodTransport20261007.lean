import YMEYM.CartesianOpenChainBridge20261005
import YMEYM.CubeMeasureBridge20261005

/-! The original ordered chamber period, defined before its chart assembly.
The Fin casts preserve the literal inorder, every directed edge, and every
sorted finite pair. No integral or density equality is a hypothesis. -/
noncomputable section
namespace YMEYM.ActualPeriodTransport20261007
open MeasureTheory Set
open scoped BigOperators
open YMEYM.CartesianGapSectors20261005
open YMEYM.CartesianIntervalUnits20261005
open YMEYM.CartesianJacobian20261005
open YMEYM.CartesianCoordinateBridge20261005
open YMEYM.CartesianPartition20261005
open YMEYM.CartesianMeasure20261005
open YMEYM.CartesianPairUnits20261005
open YMEYM.HamiltonPathDensity20261005
open YMEYM.CartesianDensityControls20261005
open YMEYM.ActualPairKobaNielsen20261005
open YMEYM.PhysicalKNParameters20261005
open YMEYM.PhysicalKNDensity20261005
open YMEYM.FiniteCornerMellin20261005
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev CommonPoint (m : ℕ) := Fin (m + 2)
abbrev CommonPair (m : ℕ) := {ab : CommonPoint m × CommonPoint m // ab.1 < ab.2}
abbrev CommonParameter (m : ℕ) := CommonPair m → ℂ

def arrayOpenPT {m : ℕ} (Q : Equiv.Perm (CommonPoint m))
    (z : CommonPoint m → ℝ) : ℂ :=
  ∏ e : Fin (m + 1), ((z (Q e.castSucc) - z (Q e.succ) : ℝ) : ℂ)⁻¹

def arrayKN {m : ℕ} (q : CommonParameter m) (z : CommonPoint m → ℝ) : ℂ :=
  ∏ ab : CommonPair m, ((z ab.val.2 - z ab.val.1 : ℝ) : ℂ) ^ q ab

def originalIntegrand {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (u : Fin m → ℝ) : ℂ :=
  arrayOpenPT Q (insertedPoints u) * arrayKN q (insertedPoints u)

def actualPeriod {m : ℕ} (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) : ℂ :=
  ∫ u in orderedInteriorDomain m, originalIntegrand q Q u

def pointEquiv {S : GapShape} {m : ℕ} (h : S.size - 1 = m) :
    PointIndex S ≃ CommonPoint m := finCongr (congrArg (fun n => n + 2) h)

theorem pointEquiv_val {S : GapShape} {m : ℕ} (h : S.size - 1 = m)
    (a : PointIndex S) : (pointEquiv h a).val = a.val := rfl

def pairEquiv {S : GapShape} {m : ℕ} (h : S.size - 1 = m) :
    PairIndex S ≃ CommonPair m where
  toFun ab := ⟨(pointEquiv h ab.val.1, pointEquiv h ab.val.2), ab.property⟩
  invFun ab := ⟨((pointEquiv h).symm ab.val.1, (pointEquiv h).symm ab.val.2), ab.property⟩
  left_inv ab := by cases h; rfl
  right_inv ab := by cases h; rfl

theorem pairEquiv_fst {S : GapShape} {m : ℕ} (h : S.size - 1 = m) (ab : PairIndex S) :
    (pairEquiv h ab).val.1 = pointEquiv h ab.val.1 := rfl

theorem pairEquiv_snd {S : GapShape} {m : ℕ} (h : S.size - 1 = m) (ab : PairIndex S) :
    (pairEquiv h ab).val.2 = pointEquiv h ab.val.2 := rfl

def tableTransport {S : GapShape} {m : ℕ} (h : S.size - 1 = m) :
    CommonParameter m →L[ℂ] PairParameter S :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj (pairEquiv h (pairEnumeration S a)))

theorem tableTransport_apply {S : GapShape} {m : ℕ} (h : S.size - 1 = m)
    (q : CommonParameter m) (a : Fin (Fintype.card (PairIndex S))) :
    tableTransport h q a = q (pairEquiv h (pairEnumeration S a)) := rfl

def chartParameterMap {m : ℕ} (S : AtlasShape m) :
    CommonParameter m →L[ℂ] PairParameter S.val :=
  (normalizerAbsorption S.val).comp (tableTransport (atlasDimension S))

def chartExponentMap {m : ℕ} (S : AtlasShape m) :
    CommonParameter m →L[ℂ] (Fin (S.val.size - 1) → ℂ) :=
  (mellinExponentMap S.val (atlasShape_positive S)).comp (tableTransport (atlasDimension S))

theorem chartExponentMap_same_parameter {m : ℕ} (S : AtlasShape m) :
    (mellinExponentMap S.val (atlasShape_positive S)).comp (chartParameterMap S) =
      chartExponentMap S := by
  rw [chartParameterMap, ← ContinuousLinearMap.comp_assoc, mellinExponentMap_comp_absorption]
  rfl

def orderTransport {S : GapShape} {m : ℕ} (h : S.size - 1 = m)
    (Q : Equiv.Perm (CommonPoint m)) : HamiltonPath S :=
  ((pointEquiv h).trans Q).trans (pointEquiv h).symm

theorem pointTransport_eq_equiv {S : GapShape} {m : ℕ} (h : S.size - 1 = m)
    (z : PointIndex S → ℝ) (a : CommonPoint m) :
    pointTransport h z a = z ((pointEquiv h).symm a) := rfl

theorem arrayKN_transport {S : GapShape} {m : ℕ} (h : S.size - 1 = m)
    (q : CommonParameter m) (z : PointIndex S → ℝ) :
    arrayKN q (pointTransport h z) =
      ∏ a, ((z (pairEnumeration S a).val.2 - z (pairEnumeration S a).val.1 : ℝ) : ℂ) ^
        tableTransport h q a := by
  cases h
  simpa [arrayKN, pointTransport, pointEquiv, pairEquiv, tableTransport_apply] using
    ((pairEnumeration S).prod_comp (fun ab : PairIndex S =>
      ((z ab.val.2 - z ab.val.1 : ℝ) : ℂ) ^ q ab)).symm

theorem arrayOpenPT_transport (S : GapShape) (hS : 0 < S.size) {m : ℕ}
    (h : S.size - 1 = m) (Q : Equiv.Perm (CommonPoint m))
    (t : Fin (S.size - 1) → ℝ) :
    arrayOpenPT Q (pointTransport h (fullOrderedPoint S hS t)) =
      (actualOpenPT S hS (orderTransport h Q) t : ℂ) := by
  cases h
  simp [arrayOpenPT, actualOpenPT, edgeLeft, edgeRight, pointTransport,
    orderTransport, pointEquiv, finCongr_refl, Equiv.refl_trans, Equiv.trans_refl,
    Equiv.refl_symm, Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub]

theorem atlasJacobian_eq_actual {m : ℕ} (S : AtlasShape m) (t : Fin m → ℝ)
    (ht : t ∈ YMEYM.CartesianMeasure20261005.openCube m) :
    atlasJacobian S t = actualJacobian S.val (atlasShape_positive S)
      (parameterTransport (atlasDimension S) t) := by
  exact (actualOrderedInteriorMap_abs_det S.val (atlasShape_positive S) _
    (parameterTransport_openCube _ t ht)).symm

theorem atlasKN_eq_actual {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (t : Fin m → ℝ) (ht : t ∈ YMEYM.CartesianMeasure20261005.openCube m) :
    arrayKN q (insertedPoints (atlasInterior S t)) =
      actualFiniteKN S.val (atlasShape_positive S) (tableTransport (atlasDimension S) q)
        (parameterTransport (atlasDimension S) t) := by
  rw [← atlasFullPoint_eq_inserted S t ht]
  exact arrayKN_transport (atlasDimension S) q _

theorem atlasPT_eq_actual {m : ℕ} (S : AtlasShape m) (Q : Equiv.Perm (CommonPoint m))
    (t : Fin m → ℝ) (ht : t ∈ YMEYM.CartesianMeasure20261005.openCube m) :
    arrayOpenPT Q (insertedPoints (atlasInterior S t)) =
      (actualOpenPT S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
        (parameterTransport (atlasDimension S) t) : ℂ) := by
  rw [← atlasFullPoint_eq_inserted S t ht]
  exact arrayOpenPT_transport S.val (atlasShape_positive S) (atlasDimension S) Q _

theorem integral_parameterTransport {a b : ℕ} (h : a = b)
    (g : (Fin a → ℝ) → ℂ) :
    (∫ t : Fin b → ℝ, g (parameterTransport h t) ∂cubeMeasure) =
      ∫ t : Fin a → ℝ, g t ∂cubeMeasure := by
  cases h
  rfl

theorem integrable_parameterTransport_iff {a b : ℕ} (h : a = b)
    (g : (Fin a → ℝ) → ℂ) :
    Integrable (fun t : Fin b → ℝ => g (parameterTransport h t)) cubeMeasure ↔
      Integrable g cubeMeasure := by
  cases h
  rfl

theorem atlas_density {m : ℕ} (S : AtlasShape m) (q : CommonParameter m)
    (Q : Equiv.Perm (CommonPoint m)) (t : Fin m → ℝ)
    (ht : t ∈ YMEYM.CartesianMeasure20261005.openCube m) :
    (atlasJacobian S t : ℂ) * originalIntegrand q Q (atlasInterior S t) =
      powerWeight (fun v => mellinExponentMap S.val (atlasShape_positive S)
        (tableTransport (atlasDimension S) q) v - 1) (parameterTransport (atlasDimension S) t) *
      chartNumerator S.val (atlasShape_positive S) (orderTransport (atlasDimension S) Q)
        (normalizerAbsorption S.val (tableTransport (atlasDimension S) q))
        (parameterTransport (atlasDimension S) t) := by
  rw [originalIntegrand, atlasKN_eq_actual S q t ht, atlasPT_eq_actual S Q t ht,
    atlasJacobian_eq_actual S t ht, ← mul_assoc, ← Complex.ofReal_mul]
  exact actual_density_general_table S.val (atlasShape_positive S) _ _ _
    (parameterTransport_openCube _ t ht)

end YMEYM.ActualPeriodTransport20261007
end

