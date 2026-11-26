import YMEYM.TruncatedPhase095

/-! Finite algebra for an even numerator with two phase orientations.  The
four coefficient equations below are scalar equations, not a Ward hypothesis. -/
set_option autoImplicit false

namespace YMEYM.WardPhaseAlgebra110

open TruncatedPhase095
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def c4 (K : Type*) [Field K] [CharZero K] : K →+* R4 K :=
  (Ideal.Quotient.mk (I4 K)).comp Polynomial.C

theorem c4_eq (w : K) : c4 K w = const4 K w := rfl

/-- A single phase term has exactly four surviving coefficients modulo `z⁴`.
The order-two numerator enters with the manuscript's factor `-1/6`. -/
theorem phase_term (p u v : K) :
    q4 K p * (const4 K u - z4 K ^ 2 * const4 K (v / 6)) =
      const4 K u + z4 K * const4 K (p * u) +
      z4 K ^ 2 * const4 K (p ^ 2 * u / 2 - v / 6) +
      z4 K ^ 3 * const4 K (p ^ 3 * u / 6 - p * v / 6) := by
  let c := c4 K
  have hc (w : K) : c w = const4 K w := c4_eq w
  have htwo : p ^ 2 * u / 2 - v / 6 = (p ^ 2 / 2) * u - v / 6 := by ring
  have hthree : p ^ 3 * u / 6 - p * v / 6 =
      (p ^ 3 / 6) * u - p * (v / 6) := by ring
  rw [q4_expansion]
  simp only [← hc, htwo, hthree, map_sub, map_mul]
  have hz : z4 K ^ 4 = 0 := z4_pow_four K
  calc
    _ = (c u + z4 K * (c p * c u) +
        z4 K ^ 2 * (c (p ^ 2 / 2) * c u - c (v / 6)) +
        z4 K ^ 3 * (c (p ^ 3 / 6) * c u - c p * c (v / 6))) +
        z4 K ^ 4 * (-(c (p ^ 2 / 2) * c (v / 6)) -
          z4 K * c (p ^ 3 / 6) * c (v / 6)) := by ring
    _ = _ := by rw [hz]; ring

/-- The list may have repeated labels: summation is by positions. -/
theorem phase_sum_expansion {J : Type*} (L : List J)
    (p u v : J → K) :
    (L.map fun j => q4 K (p j) *
      (const4 K (u j) - z4 K ^ 2 * const4 K (v j / 6))).sum =
      const4 K ((L.map u).sum) +
      z4 K * const4 K ((L.map fun j => p j * u j).sum) +
      z4 K ^ 2 * const4 K
        ((L.map fun j => p j ^ 2 * u j / 2 - v j / 6).sum) +
      z4 K ^ 3 * const4 K
        ((L.map fun j => p j ^ 3 * u j / 6 - p j * v j / 6).sum) := by
  induction L with
  | nil => simp [const4]
  | cons j js ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [phase_term, ih]
      simp only [show ∀ a b : K, const4 K (a + b) =
          const4 K a + const4 K b from fun a b => by
            change (c4 K) (a + b) = (c4 K) a + (c4 K) b
            exact map_add (c4 K) a b]
      ring

/-- The four scalar equations imply the positive truncated phase relation.
This lemma does not take the target relation as an input. -/
theorem phase_sum_zero {J : Type*} (L : List J) (p u v : J → K)
    (h0 : (L.map u).sum = 0)
    (h1 : (L.map fun j => p j * u j).sum = 0)
    (h2 : (L.map fun j => p j ^ 2 * u j / 2 - v j / 6).sum = 0)
    (h3 : (L.map fun j => p j ^ 3 * u j / 6 - p j * v j / 6).sum = 0) :
    (L.map fun j => q4 K (p j) *
      (const4 K (u j) - z4 K ^ 2 * const4 K (v j / 6))).sum = 0 := by
  rw [phase_sum_expansion, h0, h1, h2, h3]
  simp [const4]

omit [CharZero K] in
theorem sum_map_neg {J : Type*} (L : List J) (g : J → K) :
    (L.map fun j => -g j).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Evenness of the actual numerator makes the opposite phase orientation
follow from the *same four scalar equations*. No complex conjugation is used. -/
theorem phase_sum_zero_negative {J : Type*} (L : List J) (p u v : J → K)
    (h0 : (L.map u).sum = 0)
    (h1 : (L.map fun j => p j * u j).sum = 0)
    (h2 : (L.map fun j => p j ^ 2 * u j / 2 - v j / 6).sum = 0)
    (h3 : (L.map fun j => p j ^ 3 * u j / 6 - p j * v j / 6).sum = 0) :
    (L.map fun j => q4 K (-(p j)) *
      (const4 K (u j) - z4 K ^ 2 * const4 K (v j / 6))).sum = 0 := by
  apply phase_sum_zero L (fun j => -(p j)) u v h0
  · calc
      (L.map fun j => -(p j) * u j).sum =
          (L.map fun j => -(p j * u j)).sum := by
            congr 1; apply List.map_congr_left; intro j _; ring
      _ = -((L.map fun j => p j * u j).sum) := sum_map_neg L _
      _ = 0 := by rw [h1]; simp
  · convert h2 using 1
    congr 1; apply List.map_congr_left; intro j _; ring
  · calc
      (L.map fun j => (-(p j)) ^ 3 * u j / 6 - (-(p j)) * v j / 6).sum =
          (L.map fun j => -(p j ^ 3 * u j / 6 - p j * v j / 6)).sum := by
            congr 1; apply List.map_congr_left; intro j _; ring
      _ = -((L.map fun j => p j ^ 3 * u j / 6 - p j * v j / 6).sum) :=
          sum_map_neg L _
      _ = 0 := by rw [h3]; simp

end
end YMEYM.WardPhaseAlgebra110
