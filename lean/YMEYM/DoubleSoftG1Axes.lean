import YMEYM.DoubleSoftG1Roots

/-! Exact vanishing at each single-soft axis with its own recoiling hard word. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTrees CayleySingleSoft ChiralSoftRegular CayleyCollinearInterpolation
open CayleyCollinearDomain

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
local notation "Vₛ" => ι → PowerSeries K

theorem lifted_null (G : Matrix ι ι K) (x : Vₛ) (hx : seriesMetric G x x = 0) :
    metric G (lift x) (lift x) = 0 := by
  rw [metric_lift, hx, map_zero]

theorem psi_axisU (G : Matrix ι ι K) (p : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ)
    (hM : 2 ≤ M.length) (heven : M.length % 2 = 0)
    (hc : (hardWord l M r).sum + parent p = 0)
    (hn : ∀ x ∈ hardWord l M r, seriesMetric G x x = 0)
    (hR : metric G (lift r + lift (parent p)) (lift r + lift (parent p)) ≠ 0)
    (hL : metric G (lift l + lift (parent p)) (lift l + lift (parent p)) ≠ 0)
    (hreg : Reg (metric G) (0 :: (hardWord l M r).map lift)) :
    psi G l M r (parent p) = 0 := by
  let H := (hardWord l M r).map lift
  let a := lift (parent p)
  let B := metric G
  have hp : H.length % 2 = 0 := by
    simp only [H, List.length_map, hardWord_length]
    omega
  have hn' : ∀ x ∈ H, B x x = 0 := null_lift G _ hn
  have hc' : H.sum + a = 0 := conservation_lift _ _ hc
  have hne : -(0 + H.sum) = a := by
    rw [zero_add, eq_neg_of_add_eq_zero_left hc', neg_neg]
  have hn₀ : numer B (0 :: H) = 0 := by
    exact numer_soft_even (B := B) [] H (by simpa only [List.nil_append] using hn') hreg
      (by simp only [List.nil_append, List.length_cons]; omega) rfl
  have hnum : numer B (H ++ [a]) = 0 := by
    rw [← hne, ← CayleyReroot.numer_reroot B 0 H hp]
    exact hn₀
  have hsum : lift (l + parent p) + (M.map lift).sum + lift r = 0 := by
    calc
      _ = H.sum + a := by
        simp only [H, a, hardWord, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
          List.sum_append, List.sum_nil, add_zero, lift_add]
        abel
      _ = 0 := hc'
  have hrr : numer B (((l + parent p) :: M).map lift) = numer B ((M ++ [r]).map lift) := by
    simp only [List.map_cons, List.map_append, List.map_nil]
    rw [CayleyReroot.numer_reroot B _ _ (by simpa only [List.length_map] using heven),
      show -(lift (l + parent p) + (M.map lift).sum) = lift r by
        rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]]
  have h1 : squareWeight B (lift r) a 0 0 = 0 := by
    simp only [squareWeight, add_zero, B, lifted_null G r (hn r (by simp [hardWord])), zero_div]
  have h2 : squareWeight B (lift l) a 0 a = 1 := by
    simpa only [squareWeight, add_zero] using div_self hL
  have hs := lifted_square_split G l M r (parent p) 0 hM heven (by simpa using hc)
    (by simpa only [lift_zero, add_zero] using hR) (by simpa only [lift_zero, add_zero] using hL)
  rw [List.map_append, List.map_singleton] at hs
  change numer B (H ++ [a]) = squareWeight B (lift r) a (lift 0) (lift 0) * _ +
    squareWeight B (lift l) a (lift 0) a * _ + remainder B (H ++ [a]) at hs
  rw [hnum, lift_zero, h1, h2, zero_mul, one_mul, zero_add] at hs
  unfold psi
  rw [hrr, List.map_append, List.map_singleton]
  exact (add_comm _ _).trans hs.symm

theorem psi_axisV (G : Matrix ι ι K) (q : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ)
    (hM : 2 ≤ M.length) (heven : M.length % 2 = 0)
    (hc : (hardWord l M r).sum + parent q = 0)
    (hn : ∀ x ∈ hardWord l M r, seriesMetric G x x = 0)
    (hR : metric G (lift r + lift (parent q)) (lift r + lift (parent q)) ≠ 0)
    (hL : metric G (lift l + lift (parent q)) (lift l + lift (parent q)) ≠ 0)
    (hreg : Reg (metric G) ((hardWord l M r).map lift ++ [0])) :
    psi G l M r 0 = 0 := by
  let H := (hardWord l M r).map lift
  let b := lift (parent q)
  let B := metric G
  have hp : H.length % 2 = 0 := by
    simp only [H, List.length_map, hardWord_length]
    omega
  have hn' : ∀ x ∈ H, B x x = 0 := null_lift G _ hn
  have hnum : numer B (H ++ [0]) = 0 := by
    exact numer_soft_even (B := B) H [] (by simpa only [List.append_nil] using hn') hreg
      (by simp only [List.length_append, List.length_singleton]; omega) hp
  have h1 : squareWeight B (lift r) 0 b b = 1 := by
    simpa only [squareWeight, add_zero] using div_self hR
  have h2 : squareWeight B (lift l) 0 b 0 = 0 := by
    simp only [squareWeight, add_zero, B, lifted_null G l (hn l (by simp [hardWord])), zero_div]
  have hs := lifted_square_split G l M r 0 (parent q) hM heven (by simpa using hc)
    (by simpa only [lift_zero, add_zero] using hR) (by simpa only [lift_zero, add_zero] using hL)
  rw [List.map_append, List.map_singleton] at hs
  change numer B (H ++ [lift 0]) = squareWeight B (lift r) (lift 0) b b * _ +
    squareWeight B (lift l) (lift 0) b (lift 0) * _ + remainder B (H ++ [lift 0]) at hs
  rw [lift_zero, hnum, h1, h2, one_mul, zero_mul, add_zero] at hs
  simp only [psi, add_zero, List.map_append, List.map_singleton, lift_zero]
  exact (add_comm _ _).trans hs.symm

end
end PionProjection.DoubleSoft.G1
