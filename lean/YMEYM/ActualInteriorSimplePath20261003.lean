import YMEYM.InteriorEdgeSimplePath20261003
import YMEYM.ActualGramRealization20261003
import YMEYM.ActualVectorCutLocal

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-interior-simple-path-20261003/ActualInteriorSimplePath20261003.lean`.
Original SHA-256 `ad92e328ca027f8c5195b49089f1ddab83297fec50a62dfef23d713272498071`. -/

set_option autoImplicit false

namespace YMEYM.ActualInteriorSimplePath20261003

open YMEYM.TensorGenerators275 YMEYM.FiniteEdgeGram20261003 YMEYM.ActualFiniteGramMass20261003 YMEYM.InteriorEdgeSimplePath20261003 YMEYM.FixedMetricSeriesGram208 YMEYM.ChiralSoftRegular YMEYM.ActualVectorCutLocal YMEYM.TensorSpecialization281 LocalSpec

open scoped BigOperators

noncomputable section

variable {h L : ℕ} {K : Type*} [Field K] [CharZero K]

theorem laurent_charZero : CharZero (LaurentSeries K) :=
  (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance

attribute [local instance] laurent_charZero

def scalar : K →+* LaurentSeries K := inclusion.comp PowerSeries.C

def parameter : LaurentSeries K := inclusion PowerSeries.X

@[simp] theorem scalar_two : scalar (2 : K) = (2 : LaurentSeries K) := by
  rw [show (2 : K) = 1 + 1 by ring, map_add, map_one]
  ring

def edgePath (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h) : Edge h → LaurentSeries K :=
  affineEdges scalar parameter x (direction hL hJ)

def actualPath (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h) :=
  ActualGramRealization20261003.momenta (edgePath x hL hJ)

theorem gram_affine (x d : Edge h → K) (i j : Fin h) :
    ActualGramRealization20261003.gram (affineEdges scalar parameter x d) i j =
      scalar (ActualGramRealization20261003.gram x i j) +
        parameter * scalar (ActualGramRealization20261003.gram d i j) := by
  by_cases hij : i < j
  · simp [ActualGramRealization20261003.gram, hij, affineEdges, map_div₀]
    ring
  · by_cases hji : j < i
    · simp [ActualGramRealization20261003.gram, hij, hji, affineEdges, map_div₀]
      ring
    · simp [ActualGramRealization20261003.gram, hij, hji]

def legSeries (x d : Edge h → K) (i : Fin h) : Sum (Fin h) (Fin h) → PowerSeries K
  | Sum.inl a => PowerSeries.C (if a = i then 1 else 0)
  | Sum.inr a => PowerSeries.C (ActualGramRealization20261003.gram x i a / 2) +
      PowerSeries.X * PowerSeries.C (ActualGramRealization20261003.gram d i a / 2)

def momentumSeries (x d : Edge h → K) (n : ℕ) : Sum (Fin h) (Fin h) → PowerSeries K :=
  if hn : 1 ≤ n ∧ n ≤ h then legSeries x d ⟨n-1, by omega⟩ else 0

theorem legSeries_inclusion (x d : Edge h → K) (i : Fin h) :
    (fun a => inclusion (legSeries x d i a)) =
      ActualGramRealization20261003.leg (affineEdges scalar parameter x d) i := by
  funext a
  cases a with
  | inl a => by_cases ha : a = i <;> simp [legSeries, ActualGramRealization20261003.leg, ha]
  | inr a =>
    simp only [legSeries, map_add, map_mul, ActualGramRealization20261003.leg]
    change scalar (ActualGramRealization20261003.gram x i a / 2) +
        parameter * scalar (ActualGramRealization20261003.gram d i a / 2) =
      ActualGramRealization20261003.gram (affineEdges scalar parameter x d) i a / 2
    rw [gram_affine]
    simp only [map_div₀, scalar_two]
    ring

omit [CharZero K] in
theorem legSeries_endpoint (x d : Edge h → K) (i : Fin h) :
    (fun a => PowerSeries.constantCoeff (legSeries x d i a)) =
      ActualGramRealization20261003.leg x i := by
  funext a
  cases a <;> simp [legSeries, ActualGramRealization20261003.leg]

theorem momentumSeries_inclusion (x d : Edge h → K) (n : ℕ) :
    (fun a => inclusion (momentumSeries x d n a)) =
      ActualGramRealization20261003.momenta (affineEdges scalar parameter x d) n := by
  by_cases hn : 1 ≤ n ∧ n ≤ h
  · simp only [momentumSeries, ActualGramRealization20261003.momenta, dite_eq_left hn]
    exact legSeries_inclusion x d _
  · funext a
    simp [momentumSeries, ActualGramRealization20261003.momenta, hn]

omit [CharZero K] in
theorem momentumSeries_endpoint (x d : Edge h → K) (n : ℕ) :
    (fun a => PowerSeries.constantCoeff (momentumSeries x d n a)) =
      ActualGramRealization20261003.momenta x n := by
  by_cases hn : 1 ≤ n ∧ n ≤ h
  · simp only [momentumSeries, ActualGramRealization20261003.momenta, dite_eq_left hn]
    exact legSeries_endpoint x d _
  · funext a
    simp [momentumSeries, ActualGramRealization20261003.momenta, hn]

theorem actualPath_rel (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h) (n : ℕ) :
    powerSeriesSpec.RelV (actualPath x hL hJ n) (ActualGramRealization20261003.momenta x n) := by
  intro a
  exact ⟨momentumSeries x (direction hL hJ) n a,
    congrFun (momentumSeries_inclusion x (direction hL hJ) n) a,
    congrFun (momentumSeries_endpoint x (direction hL hJ) n) a⟩

omit [CharZero K] in
theorem fixedMetric_rel : powerSeriesSpec.RelM
    (fixedMetric (K := LaurentSeries K) (ι := Fin h)) (fixedMetric (K := K)) := by
  change ∀ a b, ∃ B : PowerSeries K,
    inclusion B = (fixedMetric (K := LaurentSeries K) (ι := Fin h)) a b ∧
      PowerSeries.constantCoeff B = (fixedMetric (K := K) (ι := Fin h)) a b
  intro a b
  refine ⟨PowerSeries.C ((fixedMetric (K := K) (ι := Fin h)) a b), ?_, by simp⟩
  cases a <;> cases b <;> simp [fixedMetric]

theorem actualPath_null (x : Edge h → K) (hL : 2 ≤ L) (hJ : L+2 ≤ h) (i : Fin h) :
    dot fixedMetric (actualPath x hL hJ (i.val+1)) (actualPath x hL hJ (i.val+1)) = 0 :=
  ActualGramRealization20261003.momenta_null (edgePath x hL hJ) i

end

end YMEYM.ActualInteriorSimplePath20261003

