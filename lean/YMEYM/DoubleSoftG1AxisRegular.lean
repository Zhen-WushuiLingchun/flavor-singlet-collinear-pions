import YMEYM.DoubleSoftContract

/-! Positional regularity of the two auxiliary one-soft words in G1. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTrees ChiralSoftRegular
open CayleyCollinearInterpolation CayleyCollinearDomain

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- At the last slot, only the two longest pure hard intervals need Laurent hypotheses. -/
theorem regBack (G : Matrix ι ι K) (P : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (D : PositionalDomain G P l M r) (hEven : M.length % 2 = 0)
    (hLeft : prop (metric G) ((l :: M).map lift) ≠ 0)
    (hRight : prop (metric G) ((M ++ [r]).map lift) ≠ 0) :
    CayleySingleSoft.Reg (metric G) ((hardWord l M r ++ [0]).map lift) := by
  intro u hu ho h3 hProper
  obtain ⟨s, hEnd, hCut⟩ := (isInfix_iff_drop_take _ _).mp hu
  simp only [List.length_map, List.length_append, hardWord_length,
    List.length_singleton] at hEnd hProper
  rw [← List.map_drop, ← List.map_take] at hCut
  by_cases hException : (s = 0 ∧ u.length + 1 = M.length + 2) ∨
      (s = 1 ∧ u.length + 1 = M.length + 2)
  · rcases hException with ⟨rfl, hLen⟩ | ⟨rfl, hLen⟩
    · rw [hCut, List.drop_zero, show u.length = M.length + 1 by omega,
        hardWord_take_left]
      exact hLeft
    · rw [hCut, show u.length = M.length + 1 by omega, hardWord_drop_take_right]
      exact hRight
  · rw [hCut]
    apply prop_ne_zero_of_endpoint
    exact D.interval' s u.length ho h3 (by omega) (by omega)
      (fun h => hException (Or.inl h)) (fun h => hException (Or.inr h))

/-- A prefix containing the initial zero uses its hard complement with a zero appended. -/
theorem regFront (G : Matrix ι ι K) (P : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (D : PositionalDomain G P l M r) (hEven : M.length % 2 = 0)
    (hEndpoint : ((hardWord l M r).map atZero).sum = 0)
    (hLeft : prop (metric G) ((l :: M).map lift) ≠ 0)
    (hRight : prop (metric G) ((M ++ [r]).map lift) ≠ 0) :
    CayleySingleSoft.Reg (metric G) (0 :: (hardWord l M r).map lift) := by
  let H := hardWord l M r
  have hLen : H.length = M.length + 2 := hardWord_length l M r
  intro u hu ho h3 hProper
  change u <:+: 0 :: H.map lift at hu
  change u.length < (0 :: H.map lift).length at hProper
  have hBound : u.length + 1 ≤ H.length := by
    simp only [List.length_cons, List.length_map] at hProper
    omega
  rcases List.infix_cons_iff.mp hu with hPrefix | hHard
  · let s := u.length - 1
    let d := H.length + 2 - u.length
    have hs : s + 1 = u.length := by dsimp [s]; omega
    have hd : s + d = H.length + 1 := by dsimp [d]; omega
    have hsH : s ≤ H.length := by omega
    have hdOdd : d % 2 = 1 := by dsimp [d]; omega
    have hCut : u = ((0 : ι → PowerSeries K) :: H.take s).map lift := by
      have h := List.prefix_iff_eq_take.mp hPrefix
      rw [← hs, List.take_succ_cons] at h
      simpa only [List.map_cons, lift_zero, List.map_take] using h
    have hComp := D.interval' s d hdOdd (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hFull : (((hardWord l M r ++ [0]).drop s).take d) = H.drop s ++ [0] := by
      change (((H ++ [0]).drop s).take d) = _
      rw [List.drop_append_of_le_length hsH]
      apply List.take_of_length_le
      simp only [List.length_append, List.length_drop, List.length_singleton]
      omega
    rw [hFull] at hComp
    have hSum : ((H.take s).map atZero).sum + ((H.drop s).map atZero).sum = 0 := by
      simpa only [List.map_take, List.map_drop] using
        (CayleyReroot.sum_take_add_sum_drop (H.map atZero) s).trans hEndpoint
    have hNeg := eq_neg_of_add_eq_zero_left hSum
    rw [hCut]
    apply prop_ne_zero_of_endpoint
    simp only [prop, total, List.map_cons, List.sum_cons, atZero_zero, zero_add, hNeg,
      map_neg, LinearMap.neg_apply, neg_neg]
    simpa only [prop, total, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, atZero_zero, add_zero] using hComp
  · have hInfix : u <:+: (H ++ [0]).map lift := by
      rw [List.map_append]
      exact hHard.trans List.infix_append_left
    apply regBack G P l M r D hEven hLeft hRight u hInfix ho h3
    change u.length < ((H ++ [0]).map lift).length
    simp only [List.length_map, List.length_append, List.length_singleton]
    omega

/-- The endpoint interval tests are unchanged under hard recoil with fixed constant terms. -/
theorem positionalTransport (G : Matrix ι ι K) (P Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (l' : ι → PowerSeries K) (M' : List (ι → PowerSeries K)) (r' : ι → PowerSeries K)
    (D : PositionalDomain G P l M r)
    (hl : atZero l' = atZero l) (hM : M'.map atZero = M.map atZero)
    (hr : atZero r' = atZero r)
    (hLeft : Matrix.toBilin' G (atZero l') Q ≠ 0)
    (hRight : Matrix.toBilin' G (atZero r') Q ≠ 0) :
    PositionalDomain G Q l' M' r' := by
  have hLen : (hardWord l' M' r').length = (hardWord l M r).length := by
    have h := congrArg List.length hM
    simp only [List.length_map] at h
    simp only [hardWord_length, h]
  have hWords : (word l' M' r').map endpoint = (word l M r).map endpoint := by
    rw [word_map_endpoint, word_map_endpoint]
    simp [hardWord, hl, hM, hr]
  refine ⟨?_, hLeft, hRight⟩
  intro s d ho h3 hd hEnd hL hR
  have h := D.interval s d ho h3
    (by simpa only [hLen] using hd) (by simpa only [hLen] using hEnd)
    (by simpa only [hLen] using hL) (by simpa only [hLen] using hR)
  simp only [List.map_take, List.map_drop] at h ⊢
  simpa only [hWords] using h

/-- The last hard pair is nonorthogonal by regularity of its block with the final zero. -/
theorem last_pair (G : Matrix ι ι K) (P : ι → K) (l : ι → PowerSeries K)
    (T : List (ι → PowerSeries K)) (x r : ι → PowerSeries K)
    (D : PositionalDomain G P l (T ++ [x]) r) (hM : 2 ≤ (T ++ [x]).length)
    (hSym : ∀ i j, G i j = G j i)
    (hx : seriesMetric G x x = 0) (hr : seriesMetric G r r = 0) :
    Matrix.toBilin' G (atZero x) (atZero r) ≠ 0 := by
  simp only [List.length_append, List.length_singleton] at hM
  have h := D.interval' (T.length + 1) 3 (by decide) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by omega) (by omega)
  have hWord : hardWord l (T ++ [x]) r ++ [0] = (l :: T) ++ [x, r, 0] := by
    simp [hardWord, List.append_assoc]
  have hDrop : ((hardWord l (T ++ [x]) r ++ [0]).drop (T.length + 1)) = [x, r, 0] := by
    rw [hWord]
    exact List.drop_left' (by simp)
  rw [hDrop] at h
  have hx₀ := congrArg PowerSeries.constantCoeff hx
  have hr₀ := congrArg PowerSeries.constantCoeff hr
  simp only [metric_zero, map_zero] at hx₀ hr₀
  have hComm := congrArg PowerSeries.constantCoeff (seriesMetric_comm G hSym x r)
  simp only [metric_zero] at hComm
  intro hCross
  have hRev : Matrix.toBilin' G (atZero r) (atZero x) = 0 := hComm.symm.trans hCross
  apply h
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, prop, total,
    List.sum_cons, List.sum_nil, atZero_zero, add_zero, map_add, LinearMap.add_apply,
    hx₀, hr₀, hCross, hRev]

end
end PionProjection.DoubleSoft.G1
