import YMEYM.CayleyTrees
import YMEYM.QTDSWordDerivation121
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.List.OfFn

/-!
An actual ordered Cayley perturbiner and its local-coordinate image.
The finite alphabet labels external positions, not momentum values. The
coefficient of every word is the existing `CayleyTrees.curr`, with its
existing propagator and vertex normalization. The two copies of this odd
series represent the two possible polarities on an alternating word.

The all-order theorems below identify the local-coordinate image, NOT a
quartic solution. The degree-three theorem is a generic ordered-coordinate
coefficient identity. The actual quartic recursion remains unproved here.
-/

set_option autoImplicit false

namespace YMEYM.QTDSCurrentMap129

open YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSFormalSeries120
open YMEYM.QTDSWordDerivation121

variable {R : Type*} [Ring R]

/-- Ordered finite geometric expansion, retaining its exact remainder. -/
theorem localMap_geometric_remainder (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) (N : ℕ) :
    (seriesLocalMap X Y hX hY).B =
      (∑ r ∈ Finset.range N, Y * (-X * Y) ^ r) +
        (seriesLocalMap X Y hX hY).B * (-X * Y) ^ N := by
  let m := seriesLocalMap X Y hX hY
  have hi : m.B * (1 + X * Y) = Y := by
    simpa only [m, unitOneAddXY_val, seriesLocalMap] using m.inverse_Y
  have hs : m.B = Y + m.B * (-X * Y) := by
    calc
      m.B = m.B * (1 + X * Y) + m.B * (-X * Y) := by noncomm_ring
      _ = Y + m.B * (-X * Y) := by rw [hi]
  change m.B = _ + m.B * _
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      m.B = (∑ r ∈ Finset.range N, Y * (-X * Y) ^ r) +
          m.B * (-X * Y) ^ N := ih
      _ = (∑ r ∈ Finset.range N, Y * (-X * Y) ^ r) +
          (Y + m.B * (-X * Y)) * (-X * Y) ^ N := by
            conv_rhs => arg 2; arg 1; rw [← hs]
      _ = _ := by rw [Finset.sum_range_succ, pow_succ']; noncomm_ring

/-- No convergence or generic-continuation step: each coefficient is a
finite sum, since the exact remainder has order greater than its degree. -/
theorem localMap_coeff_geometric (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) (n : ℕ) :
    PowerSeries.coeff n (seriesLocalMap X Y hX hY).B =
      ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff n (Y * (-X * Y) ^ r) := by
  have hz : PowerSeries.constantCoeff (-X * Y) = 0 := by simp [hX]
  have ho := PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) hz
  have hr : PowerSeries.coeff n
      ((seriesLocalMap X Y hX hY).B * (-X * Y) ^ (n + 1)) = 0 := by
    apply PowerSeries.coeff_mul_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) ho
  have h := congrArg (PowerSeries.coeff (R := R) n)
    (localMap_geometric_remainder X Y hX hY (n + 1))
  simpa only [map_add, map_sum, hr, add_zero] using h

/-- The local-coordinate image is uniquely determined by its ordered
reconstruction equation. This is not uniqueness of a classical EOM. -/
theorem localMap_reconstruction_unique (X Y H : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0)
    (hH : H * (1 + X * Y) = Y) :
    H = (seriesLocalMap X Y hX hY).B := by
  let m := seriesLocalMap X Y hX hY
  have hi : (1 + X * Y) * m.RX = 1 := m.one_add_XY_mul_RX
  calc
    H = H * ((1 + X * Y) * m.RX) := by rw [hi]; simp
    _ = Y * m.RX := by rw [← mul_assoc, hH]
    _ = m.B := rfl

/-- Three positive-degree factors have only the ordered `(1,1,1)`
contribution at degree three. -/
theorem coeff_three_triple (f g h : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0)
    (hh : PowerSeries.constantCoeff h = 0) :
    PowerSeries.coeff 3 (f * g * h) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g * PowerSeries.coeff 1 h := by
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := rfl
  have h2 : PowerSeries.coeff 2 (g * h) =
      PowerSeries.coeff 1 g * PowerSeries.coeff 1 h := by
    rw [PowerSeries.coeff_mul, ha2]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, hh]
  have h1 : PowerSeries.coeff 1 (g * h) = 0 := by
    rw [coeff_one_mul_ordered]
    simp [hg, hh]
  rw [mul_assoc, PowerSeries.coeff_mul, ha3]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg, h1, h2, mul_assoc]

/-- The first nonlinear coefficient of the local substitution, still with
the original noncommutative factor order. -/
theorem localMap_coeff_three (X Y : PowerSeries R)
    (hX : PowerSeries.constantCoeff X = 0)
    (hY : PowerSeries.constantCoeff Y = 0) :
    PowerSeries.coeff 3 (seriesLocalMap X Y hX hY).B =
      PowerSeries.coeff 3 Y -
        PowerSeries.coeff 1 Y * PowerSeries.coeff 1 X * PowerSeries.coeff 1 Y := by
  let m := seriesLocalMap X Y hX hY
  have hi : m.B * (1 + X * Y) = Y := by
    simpa only [m, unitOneAddXY_val, seriesLocalMap] using m.inverse_Y
  have h := congrArg (PowerSeries.coeff (R := R) 3) hi
  rw [mul_add, mul_one, ← mul_assoc, map_add,
    coeff_three_triple m.B X Y (constant_B X Y hX hY) hX hY,
    coeff_one_B X Y hX hY] at h
  exact eq_sub_of_add_eq h

variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]

/-- A position word; different positions are retained even at equal momenta. -/
def wordOfFn {n : ℕ} (f : Fin n → ι) : FreeMonoid ι :=
  FreeMonoid.ofList (List.ofFn f)

omit [Fintype ι] [DecidableEq ι] in
theorem wordOfFn_injective (n : ℕ) :
    Function.Injective (wordOfFn : (Fin n → ι) → FreeMonoid ι) := by
  intro f g h
  exact List.ofFn_injective (congrArg FreeMonoid.toList h)

/-- Homogeneous degree `n` part of the ACTUAL Cayley current series. -/
noncomputable def currentPoly (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (n : ℕ) :
    WordPoly K ι :=
  ∑ f : Fin n → ι, MonoidAlgebra.single (wordOfFn f)
    (CayleyTrees.curr G ((List.ofFn f).map k))

theorem coeff_currentPoly_ofFn (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    {n : ℕ} (f : Fin n → ι) :
    (currentPoly G k n).coeff (wordOfFn f) =
      CayleyTrees.curr G ((List.ofFn f).map k) := by
  classical
  simp [currentPoly, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finsupp.single_apply, (wordOfFn_injective n).eq_iff]

/-- The central formal degree and the noncommutative word length agree.
This missing grading condition is now proved for actual `curr` coefficients. -/
theorem coeff_currentPoly (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    (n : ℕ) (w : List ι) :
    (currentPoly G k n).coeff (FreeMonoid.ofList w) =
      if w.length = n then CayleyTrees.curr G (w.map k) else 0 := by
  classical
  by_cases hn : w.length = n
  · subst n
    simpa only [wordOfFn, List.ofFn_get, ite_true] using
      coeff_currentPoly_ofFn G k w.get
  · rw [if_neg hn]
    simp only [currentPoly, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro f _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h
    have hl := congrArg (fun u : FreeMonoid ι => u.toList.length) h
    exact hn (by simpa [wordOfFn] using hl.symm)

/-- All word coefficients, assembled with the pre-existing recursive generator. -/
noncomputable def currentSeries (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) :
    WordSeries K ι := PowerSeries.mk (currentPoly G k)

theorem coeff_currentSeries (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    (n : ℕ) (w : List ι) :
    (PowerSeries.coeff n (currentSeries G k)).coeff (FreeMonoid.ofList w) =
      if w.length = n then CayleyTrees.curr G (w.map k) else 0 := by
  simpa only [currentSeries, PowerSeries.coeff_mk] using coeff_currentPoly G k n w

theorem constant_currentSeries (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) :
    PowerSeries.constantCoeff (currentSeries G k) = 0 := by
  ext w
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [← FreeMonoid.ofList_toList w, coeff_currentSeries]
  split_ifs with h
  · have he : w.toList = [] := List.eq_nil_of_length_eq_zero h
    simp [he, CayleyTrees.curr, CayleyTrees.currFuel]
  · rfl

/-- The actual coordinate map, with both alternating polarities supplied by
the same Cayley scalar current. It assumes no quartic tree identity. -/
noncomputable def currentMap (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) :
    LocalMap (WordSeries K ι) :=
  seriesLocalMap (currentSeries G k) (currentSeries G k)
    (constant_currentSeries G k) (constant_currentSeries G k)

/-- Candidate negative-polarity current: an extracted coefficient, rather
than a new name for a hypothesized quartic solution. -/
noncomputable def mappedCurrent (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    (w : List ι) : K :=
  (PowerSeries.coeff w.length (currentMap G k).B).coeff (FreeMonoid.ofList w)

theorem positive_current_coefficient (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    (w : List ι) :
    (PowerSeries.coeff w.length (currentMap G k).X).coeff (FreeMonoid.ofList w) =
      CayleyTrees.curr G (w.map k) := by
  exact (coeff_currentSeries G k w.length w).trans (if_pos rfl)

/-- An all-length finite ordered coefficient formula for the actual image.
Each multiplication is concatenation in `K[FreeMonoid ι]`; 121 supplies its
explicit ordered coefficient convolution. -/
theorem mappedCurrent_geometric (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V)
    (w : List ι) :
    mappedCurrent G k w =
      ∑ r ∈ Finset.range (w.length + 1),
        (PowerSeries.coeff w.length
          (currentSeries G k * (-currentSeries G k * currentSeries G k) ^ r)).coeff
            (FreeMonoid.ofList w) := by
  unfold mappedCurrent currentMap
  rw [localMap_coeff_geometric]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

theorem currentMap_reconstruction (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) :
    (currentMap G k).B * (1 + currentSeries G k * currentSeries G k) =
      currentSeries G k := by
  have h := (currentMap G k).inverse_Y
  rw [(currentMap G k).unit_eq] at h
  exact h

theorem mappedCurrent_singleton (G : V →ₗ[K] V →ₗ[K] K) (k : ι → V) (a : ι) :
    mappedCurrent G k [a] = 1 := by
  unfold mappedCurrent currentMap
  rw [show [a].length = 1 from rfl, coeff_one_B, coeff_currentSeries]
  simp [CayleyTrees.curr_singleton]

end YMEYM.QTDSCurrentMap129
