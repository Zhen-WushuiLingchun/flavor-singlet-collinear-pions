import YMEYM.CayleyReroot
import YMEYM.CayleyCollinearInterpolation

/-!
# The zero-root endpoint of the collinear family, via rerooting

`CayleyCollinearInterpolation.family G Q l M r 1` is the actual amplitude whose amputated root is
the zero-momentum leg `soft Q 0 = 0` and whose last retained leg is the full parent `P = X·Q`.
Rerooting the conserved word (`numer_reroot`) moves the amputated root to the first hard leg `l`;
the rotated word `(M ++ [r]).map lift ++ [P] ++ [0]` then has its zero letter at an odd one-based
position, so the *non-root* single-soft law `CayleySingleSoft.numer_soft_even` gives `0`
(`family_one`). Substituting into the repaired `equal_split_reduction` yields the equal-split
double-soft statement `family G Q l M r (1/2) = inclusion (X² E)` (`equal_split_zero`).

The only new hypothesis is `Reg` of the rotated word — a condition on the actual propagator
denominators of its proper odd sub-intervals — not any assumed amplitude zero.
-/

set_option autoImplicit false

namespace YMEYM.CayleyReroot

open YMEYM.CayleyTrees YMEYM.ChiralSoftRegular YMEYM.CayleyCollinearInterpolation

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The word of `family G Q l M r 1`: all hard legs, then the full parent, root `0` amputated. -/
theorem family_one_eq_numer (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    family G Q l M r 1 =
      numer (metric G) (lift l :: ((M ++ [r]).map lift ++ [lift (parent Q)])) := by
  rw [family_numer]
  congr 1
  simp only [word, hardWord, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.cons_append]
  rfl

/-- **Zero-root endpoint** (`E1`): with the hard legs and the parent null, total conservation, and
regularity of the rotated word (root `l` amputated), the actual amplitude with the zero leg as
amputated root vanishes. -/
theorem family_one (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (heven : (hardWord l M r).length % 2 = 0)
    (hcons : total ((hardWord l M r).map lift) + lift (parent Q) = 0)
    (hnull : ∀ v ∈ (hardWord l M r).map lift, metric G v v = 0)
    (hP : metric G (lift (parent Q)) (lift (parent Q)) = 0)
    (hreg' : CayleySingleSoft.Reg (metric G)
      (((M ++ [r]).map lift ++ [lift (parent Q)]) ++ 0 :: [])) :
    family G Q l M r 1 = 0 := by
  rw [family_one_eq_numer]
  set w : List (ι → LaurentSeries K) := (M ++ [r]).map lift ++ [lift (parent Q)] with hw
  have hwlen : w.length % 2 = 0 := by
    simp only [hw, List.length_append, List.length_map, List.length_cons, List.length_nil]
    simp only [hardWord, List.length_cons, List.length_append, List.length_nil] at heven
    omega
  have hsum : lift l + w.sum = 0 := by
    rw [← hcons]
    simp only [hw, total, hardWord, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
      List.sum_append, List.sum_nil]
    abel
  rw [numer_reroot_zero _ (lift l) w hwlen hsum]
  apply CayleySingleSoft.numer_soft_even (B := metric G) w [] _ hreg'
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · exact hwlen
  · intro v hv
    simp only [List.append_nil, hw, List.mem_append, List.mem_singleton, List.mem_map] at hv
    rcases hv with ⟨h, hh, rfl⟩ | rfl
    · exact hnull (lift h) (List.mem_map.mpr ⟨h, by simp [hardWord, hh], rfl⟩)
    · exact hP

/-- **Equal-split double-soft zero**: the repaired interpolation `equal_split_reduction` with the
root-zero endpoint removed by `family_one`. All hypotheses are momentum/denominator conditions
(the `IntervalUnits`/`Reg` data of the actual channels); no amplitude value is assumed. -/
theorem equal_split_zero [CharZero K] (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hM : 2 ≤ M.length) (heven : (hardWord l M r).length % 2 = 0)
    (hcons : total ((hardWord l M r).map lift) + lift (parent Q) = 0)
    (hnull : ∀ v ∈ (hardWord l M r).map lift, metric G v v = 0)
    (hP : metric G (lift (parent Q)) (lift (parent Q)) = 0)
    (hDL : prop (metric G) ((l :: M).map lift) ≠ 0)
    (hDR : prop (metric G) ((M ++ [r]).map lift) ≠ 0)
    (hch : SafeRootChannels G l M r)
    (hreg : CayleySingleSoft.Reg (metric G) (((hardWord l M r).map lift) ++ [0]))
    (hreg' : CayleySingleSoft.Reg (metric G)
      (((M ++ [r]).map lift ++ [lift (parent Q)]) ++ 0 :: [])) :
    ∃ E : PowerSeries K, family G Q l M r (1/2) = inclusion (PowerSeries.X ^ 2 * E) := by
  obtain ⟨E, hE⟩ := equal_split_reduction G Q l M r hM heven hcons hnull hP hDL hDR hch hreg
  refine ⟨E, ?_⟩
  rw [family_one G Q l M r heven hcons hnull hP hreg', mul_zero, sub_zero] at hE
  exact hE

end YMEYM.CayleyReroot
