import YMEYM.DoubleSoftG1Word
import YMEYM.DoubleSoftG1Algebra

/-! The two exceptional Cayley root terms before the soft directions are put on shell. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTrees CayleySingleSoft ChiralSoftRegular CayleyCollinearInterpolation

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V)

def squareWeight (k a b x : V) : K := B (k + x) (k + x) / B (k + a + b) (k + a + b)

private theorem exceptional_props (l r a b : V) (M : List V)
    (hc : total ((l :: M) ++ [r]) + a + b = 0) :
    prop B (l :: M) = B (r+a+b) (r+a+b) ∧
    prop B (M ++ [r]) = B (l+a+b) (l+a+b) := by
  have h₁ : total (l :: M) + r + (a+b) = 0 := by
    simpa only [total, List.sum_append, List.sum_singleton, add_assoc] using hc
  have h₂ : total (M ++ [r]) + l + (a+b) = 0 := by
    calc
      _ = total ((l :: M) ++ [r]) + a + b := by
        simp only [total, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        abel
      _ = 0 := hc
  exact ⟨by simpa only [add_assoc] using CayleyRootPole.left_prop B (l :: M) r (a+b) h₁,
    by simpa only [add_assoc] using CayleyRootPole.left_prop B (M ++ [r]) l (a+b) h₂⟩

theorem square_split (l r a b : V) (M : List V)
    (hM : 2 ≤ M.length) (heven : M.length % 2 = 0)
    (hc : total ((l :: M) ++ [r]) + a + b = 0)
    (hR : B (r+a+b) (r+a+b) ≠ 0) (hL : B (l+a+b) (l+a+b) ≠ 0) :
    numer B ((l :: (M ++ [r])) ++ [a]) =
      squareWeight B r a b b * numer B (l :: M) +
      squareWeight B l a b a * numer B (M ++ [r]) +
      remainder B ((l :: (M ++ [r])) ++ [a]) := by
  obtain ⟨hpr, hpl⟩ := exceptional_props B l r a b M hc
  have hls : (l :: M).length ≠ 1 := by simp only [List.length_cons]; omega
  have hrs : (M ++ [r]).length ≠ 1 := by rw [List.length_append, List.length_singleton]; omega
  have hsum : total (l :: M) + a = -(r+b) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [total, List.sum_append, List.sum_singleton, add_assoc, add_left_comm r a b] using hc
  have vrt : vertex B [l :: M,[r],[a]] = -B (r+b) (r+b) := by
    rw [CayleyRootPole.quartic_vertex, show total [a] = a by simp [total], hsum]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have vlt : vertex B [[l], M ++ [r], [a]] = -B (l+a) (l+a) := by
    simp only [CayleyRootPole.quartic_vertex, total, List.sum_singleton]
  have eR : term B [l :: M, [r], [a]] = squareWeight B r a b b * numer B (l :: M) := by
    rw [term,vrt]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      curr_singleton, mul_one]
    rw [curr_of_length_ne_one B hls, hpr, squareWeight]
    field_simp [hR]
  have eL : term B [[l], M ++ [r], [a]] = squareWeight B l a b a * numer B (M ++ [r]) := by
    rw [term,vlt]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      curr_singleton, mul_one, one_mul]
    rw [curr_of_length_ne_one B hrs, hpl, squareWeight]
    field_simp [hL]
  rw [root_decomposition B l r a M hM heven, eR, eL]

private theorem null_square (symm : ∀ x y : V, B x y = B y x) (k x : V)
    (hk : B k k = 0) (hx : B x x = 0) : B (k+x) (k+x) = 2 * B k x := by
  simp only [map_add, LinearMap.add_apply, hk, hx, zero_add, add_zero]
  rw [symm x k]
  ring

theorem null_square_pair (symm : ∀ x y : V, B x y = B y x) (k a b : V)
    (hk : B k k = 0) (ha : B a a = 0) (hb : B b b = 0) :
    B (k+a+b) (k+a+b) = 2 * softDen B k a b := by
  have hs₁ := symm a k
  have hs₂ := symm b k
  have hs₃ := symm b a
  simp only [softDen, map_add, LinearMap.add_apply, hk, ha, hb, hs₁, hs₂, hs₃]
  ring

theorem null_squareWeightL (symm : ∀ x y : V, B x y = B y x) (k a b : V)
    (hk : B k k = 0) (ha : B a a = 0) (hb : B b b = 0) (h2 : (2 : K) ≠ 0) :
    squareWeight B k a b b = weightL B k a b := by
  rw [squareWeight, null_square B symm k b hk hb, null_square_pair B symm k a b hk ha hb,
    weightL, mul_div_mul_left _ _ h2]

theorem null_squareWeightR (symm : ∀ x y : V, B x y = B y x) (k a b : V)
    (hk : B k k = 0) (ha : B a a = 0) (hb : B b b = 0) (h2 : (2 : K) ≠ 0) :
    squareWeight B k a b a = weightR B k a b := by
  rw [squareWeight, null_square B symm k a hk ha, null_square_pair B symm k a b hk ha hb,
    weightR, mul_div_mul_left _ _ h2]

end Field

section Series

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
local notation "Vₛ" => ι → PowerSeries K

theorem actual_eq_numer (G : Matrix ι ι K) (p q : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ) :
    actual G p q l M r = numer (metric G) ((hardWord l M r ++ [parent p]).map lift) := by
  rw [actual, amplitude, show [parent p, parent q] = [parent p] ++ [parent q] from rfl,
    ← List.append_assoc, List.map_append, List.map_singleton, List.dropLast_concat]

theorem lifted_conservation (l : Vₛ) (M : List Vₛ) (r a b : Vₛ)
    (hc : (hardWord l M r).sum + a + b = 0) :
    total ((lift l :: M.map lift) ++ [lift r]) + lift a + lift b = 0 := by
  have h := conservation_lift (hardWord l M r) (a+b) (by simpa only [add_assoc] using hc)
  simpa only [hardWord, List.map_cons, List.map_append, List.map_nil, List.map_singleton,
    List.cons_append, lift_add, add_assoc] using h

theorem hard_except_props (G : Matrix ι ι K) (l : Vₛ) (M : List Vₛ) (r a b : Vₛ)
    (hc : (hardWord l M r).sum + a + b = 0) :
    prop (metric G) ((l :: M).map lift) = metric G (lift r+lift a+lift b) (lift r+lift a+lift b) ∧
    prop (metric G) ((M ++ [r]).map lift) = metric G (lift l+lift a+lift b) (lift l+lift a+lift b) := by
  simpa only [List.map_cons, List.map_append, List.map_nil, List.map_singleton] using
    exceptional_props (metric G) (lift l) (lift r) (lift a) (lift b) (M.map lift)
      (lifted_conservation l M r a b hc)

theorem lifted_square_split (G : Matrix ι ι K) (l : Vₛ) (M : List Vₛ) (r a b : Vₛ)
    (hM : 2 ≤ M.length) (heven : M.length % 2 = 0)
    (hc : (hardWord l M r).sum + a + b = 0)
    (hR : metric G (lift r+lift a+lift b) (lift r+lift a+lift b) ≠ 0)
    (hL : metric G (lift l+lift a+lift b) (lift l+lift a+lift b) ≠ 0) :
    numer (metric G) ((hardWord l M r ++ [a]).map lift) =
      squareWeight (metric G) (lift r) (lift a) (lift b) (lift b) * numer (metric G) ((l :: M).map lift) +
      squareWeight (metric G) (lift l) (lift a) (lift b) (lift a) * numer (metric G) ((M ++ [r]).map lift) +
      remainder (metric G) ((hardWord l M r ++ [a]).map lift) := by
  simpa only [hardWord, List.map_cons, List.map_append, List.map_nil, List.map_singleton] using
    square_split (metric G) (lift l) (lift r) (lift a) (lift b) (M.map lift)
      (by simpa using hM) (by simpa using heven) (lifted_conservation l M r a b hc) hR hL

end Series
end
end PionProjection.DoubleSoft.G1
