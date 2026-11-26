import YMEYM.DoubleSoftOperators

namespace PionProjection.DoubleSoft
open YMEYM.CayleyTrees
universe u v
noncomputable section

private def edges {α : Type*} (b : List α) := (b.length - 1) / 2

private lemma count_edges {α : Type*} (p : List (List α))
    (h : ∀ w ∈ p, w.length % 2 = 1) :
    p.flatten.length = 2 * (p.map edges).sum + p.length := by
  induction p with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih fun w hw => h w (by simp [hw])
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons, edges] at *
    omega

private lemma prod_scale {K V : Type*} [Field K] (c : K) (f : List V → K)
    (p : List (List V)) :
    (p.map (fun w => c ^ edges w * f w)).prod =
      c ^ (p.map edges).sum * (p.map f).prod := by
  induction p with
  | nil => simp
  | cons b bs ih => simp [ih, pow_add]; ring

private lemma scale_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (c : K) (f : List V → K) (w : List V) :
    ((oddSplits w).map fun p => vertexF B c p *
      (p.map (fun b => c ^ edges b * f b)).prod).sum =
      c ^ edges w * ((oddSplits w).map fun p => vertex B p * (p.map f).prod).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hw, _, hodd, _, hb⟩ := mem_oddSplits_iff.mp hp
  have hcount := count_edges p hb
  rw [hw] at hcount
  have he : edges w = (p.length - 1) / 2 + (p.map edges).sum := by
    change (w.length - 1) / 2 = (p.length - 1) / 2 + (p.map edges).sum
    omega
  rw [prod_scale, he, pow_add]
  simp only [vertexF, vertex, neg_eq_neg_one_mul c, mul_pow]
  ring

private lemma scale_current {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (c : K) (n : ℕ) (w : List V) :
    currFuelF B c n w = c ^ edges w * currFuel B n w := by
  induction n generalizing w with
  | zero => simp [currFuelF, currFuel]
  | succ n ih =>
    simp only [currFuelF, currFuel]
    split_ifs with h
    · simp [edges, h]
    · rw [show currFuelF B c n = (fun b => c ^ edges b * currFuel B n b) from funext ih]
      rw [scale_sum]
      ring

theorem ref13Normalization : Ref13NormalizationContract.{u,v} := by
  intro K _ V _ _ B c w
  unfold numerF numer numerFuel
  rw [show currFuelF B c w.length = (fun b => c ^ edges b * currFuel B w.length b) from
    funext (scale_current B c w.length)]
  exact scale_sum B c _ w

private lemma weight_expansion {K : Type*} [Field K] (w S t m : K)
    (hS : S ≠ 0) (hden : S + t * m ≠ 0) :
    w / (S + t*m) = w/S - t*m*(w/S^2) + t^2*m^2*(w/(S^2*(S+t*m))) := by
  field_simp [hS,hden]
  ring

theorem ref13Operator : Ref13OperatorContract.{u,v} := by
  intro F _ V _ _ B kL kR p q t h2 ht hL hR hdL hdR
  have den (k : V) : softDen B k (t • p) (t • q) =
      t * (B k (p + q) + t * B p q) := by
    simp [softDen, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [(a1 F V B kL kR kL (t • p) (t • q)).1 h2
    (by rw [den]; exact mul_ne_zero ht hdL) (by rw [den]; exact mul_ne_zero ht hdR)]
  simp only [weightL, weightR, den, map_smul, smul_eq_mul, mul_div_mul_left _ _ ht]
  rw [weight_expansion _ _ t _ hL hdL, weight_expansion _ _ t _ hR hdR]
  have hconst :
      1 - B kL q / B kL (p + q) - B kR p / B kR (p + q) =
      (B kL (p-q) / B kL (p+q) + B kR (q-p) / B kR (p+q)) / 2 := by
    field_simp [hL,hR,h2]
    simp only [map_add,map_sub]
    ring
  linear_combination hconst

end
end PionProjection.DoubleSoft
