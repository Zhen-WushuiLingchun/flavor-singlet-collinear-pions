import YMEYM.ActualPeriodGeneralCut176
import YMEYM.SuffixColumnSum178

set_option autoImplicit false
namespace YMEYM.ActualCutColumnSum181
noncomputable section
open DiskPeriodBG BGRightCut140 ActualPeriodGeneralCut176
open DiskKernelRows DiskActualPeriodSpecialization ChiralSoftRegular
variable {K : Type*} [Field K]

/-- Adding the exterior anchor preserves the literal supported suffix and
adds that anchor to the exterior BG factor. -/
theorem cutNumer_cons (s : ℕ → ℕ → K) (I J Y B : List ℕ) (x a q : ℕ)
    (hlen : I.length ≤ B.length) :
    cutNumer s I J Y (x :: B) a q =
      if (B.drop (B.length - I.length)).Perm I then
        truncatedProduct
          (numer s (B.drop (B.length - I.length) ++ [a]) J)
          (numer (collapsedTable s (I ++ [a]) q)
            ((x :: B.take (B.length - I.length)) ++ [q]) (q :: Y))
      else (0, 0) := by
  have he : (x :: B).length - I.length = (B.length - I.length) + 1 := by
    simp only [List.length_cons]
    omega
  simp only [cutNumer, he, List.drop_succ_cons, List.take_succ_cons]

/-- The original permutation-column sum, with the actual BG cut factors,
splits into exterior columns and a right-numerator weighted period slice. -/
theorem weighted_cut_sum (s : ℕ → ℕ → K) (H I J Y : List ℕ) (x a q : ℕ)
    (hH : H.Nodup) (hI : I.Subperm H) (w : List ℕ → K) :
    ((H.permutations').map fun B =>
      w B * (cutNumer s I J Y (x :: B) a q).1).sum =
    (((H.diff I).permutations').map fun X =>
      (((I.permutations').map fun R =>
        w (X ++ R) * (numer s (R ++ [a]) J).1).sum) *
      (numer (collapsedTable s (I ++ [a]) q)
        ((x :: X) ++ [q]) (q :: Y)).1).sum := by
  let f : List ℕ → List ℕ → K := fun X R =>
    w (X ++ R) * (numer s (R ++ [a]) J).1 *
      (numer (collapsedTable s (I ++ [a]) q)
        ((x :: X) ++ [q]) (q :: Y)).1
  have he : ((H.permutations').map fun B =>
      w B * (cutNumer s I J Y (x :: B) a q).1).sum =
      ((H.permutations').map fun B =>
        if (B.drop (B.length - I.length)).Perm I then
          f (B.take (B.length - I.length)) (B.drop (B.length - I.length))
        else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro B hB
    have hp := List.mem_permutations'.mp hB
    have hlen : I.length ≤ B.length := by
      have hi := hI.length_le
      have hb := hp.length_eq
      omega
    rw [cutNumer_cons s I J Y B x a q hlen]
    by_cases hs : (B.drop (B.length - I.length)).Perm I
    · simp only [ite_eq_left hs, truncatedProduct, f, List.take_append_drop]
      ring
    · simp only [ite_eq_right hs, mul_zero]
  rw [he, SuffixColumnSum178.suffix_column_sum H I hH hI f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X _
  dsimp only [f]
  rw [List.sum_map_mul_right]

/-- The actual period cut equation on the literal exterior permutation
basis, ready for the actual leading-matrix inverse. -/
theorem actual_period_cut_grouped [CharZero K]
    (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I J Y : List ℕ) (q : ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n)) (h1I : 1 ∉ I)
    (hY : Y ≠ []) (hJ : J.Perm (I ++ [n - 1]))
    (hC : (J ++ Y).Perm (1 :: β ++ [n - 1]))
    (hq : q ∉ 1 :: β ++ [n - 1])
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) (I ++ [n - 1]) = inclusion (PowerSeries.X * U))
    (hroot : sA (laurentTable s) (1 :: β ++ [n - 1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n - 1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n - 1]).length →
      ¬ T.Perm (I ++ [n - 1]) → sA (endpointTable s) T ≠ 0) :
    (cutNumer (endpointTable s) I J Y (1 :: β) (n - 1) q).2 =
    ((((hardLabels n).diff I).permutations').map fun X =>
      (((I.permutations').map fun R =>
        actualPeriod K n (endpointTable s) β (X ++ R) *
          (numer (endpointTable s) (R ++ [n - 1]) J).1).sum) *
      (numer (collapsedTable (endpointTable s) (I ++ [n - 1]) q)
        ((1 :: X) ++ [q]) (q :: Y)).1).sum := by
  rw [actual_period_cut_reconstruction s n hn β I J Y q hβ hI h1I hY
    hJ hC hq U hU hcut hroot hother]
  exact weighted_cut_sum (endpointTable s) (hardLabels n) I J Y 1 (n - 1) q
    List.nodup_range' hsub (actualPeriod K n (endpointTable s) β)

end
end YMEYM.ActualCutColumnSum181
