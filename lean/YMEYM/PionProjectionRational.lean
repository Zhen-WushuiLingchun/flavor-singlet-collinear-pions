import YMEYM.PionProjection

/-! Arithmetic of the frozen regular-value relation and its Cayley recursion. -/

set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM CayleyTrees

section RegularArithmetic

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable {ev : R →+* K}

theorem regularAt_of_base (a : R) : RegularAt ev (algebraMap R (FractionRing R) a) (ev a) := by
  refine ⟨a, 1, by simp, by simp, by simp⟩

theorem regularAt_zero : RegularAt ev (0 : FractionRing R) (0 : K) := by
  simpa using (regularAt_of_base (ev := ev) (0 : R))

theorem regularAt_one : RegularAt ev (1 : FractionRing R) (1 : K) := by
  simpa using (regularAt_of_base (ev := ev) (1 : R))

theorem RegularAt.add {x y : FractionRing R} {a b : K} (hx : RegularAt ev x a)
    (hy : RegularAt ev y b) : RegularAt ev (x + y) (a + b) := by
  obtain ⟨A, D, hD, hFx, hKa⟩ := hx
  obtain ⟨B, E, hE, hFy, hKb⟩ := hy
  refine ⟨A * E + D * B, D * E, by rw [map_mul]; exact mul_ne_zero hD hE, ?_, ?_⟩
  · simp only [map_add, map_mul]
    calc
      _ = (algebraMap R (FractionRing R) D * x) * algebraMap R (FractionRing R) E +
          algebraMap R (FractionRing R) D * (algebraMap R (FractionRing R) E * y) := by ring
      _ = _ := by rw [hFx, hFy]
  · simp only [map_add, map_mul]
    calc
      _ = (ev D * a) * ev E + ev D * (ev E * b) := by ring
      _ = _ := by rw [hKa, hKb]

theorem RegularAt.mul {x y : FractionRing R} {a b : K} (hx : RegularAt ev x a)
    (hy : RegularAt ev y b) : RegularAt ev (x * y) (a * b) := by
  obtain ⟨A, D, hD, hFx, hKa⟩ := hx
  obtain ⟨B, E, hE, hFy, hKb⟩ := hy
  refine ⟨A * B, D * E, by rw [map_mul]; exact mul_ne_zero hD hE, ?_, ?_⟩
  · rw [map_mul, map_mul, mul_mul_mul_comm, hFx, hFy]
  · rw [map_mul, map_mul, mul_mul_mul_comm, hKa, hKb]

theorem RegularAt.neg {x : FractionRing R} {a : K} (h : RegularAt ev x a) :
    RegularAt ev (-x) (-a) := by
  obtain ⟨A, D, hD, hF, hK⟩ := h
  refine ⟨-A, D, hD, ?_, ?_⟩
  · rw [mul_neg, hF, map_neg]
  · rw [mul_neg, hK, map_neg]

theorem RegularAt.inv {x : FractionRing R} {a : K} (h : RegularAt ev x a) (ha : a ≠ 0) :
    RegularAt ev x⁻¹ a⁻¹ := by
  obtain ⟨A, D, hD, hF, hK⟩ := h
  have hA : ev A ≠ 0 := by rw [← hK]; exact mul_ne_zero hD ha
  have hA₀ : A ≠ 0 := by
    intro he
    apply hA
    simp [he]
  have hx : x ≠ 0 := by
    intro hzero
    apply hA₀
    apply IsFractionRing.injective R (FractionRing R)
    simpa [hzero] using hF.symm
  refine ⟨D, A, hA, ?_, ?_⟩
  · rw [← hF, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  · rw [← hK, mul_assoc, mul_inv_cancel₀ ha, mul_one]

theorem RegularAt.div {x y : FractionRing R} {a b : K} (hx : RegularAt ev x a)
    (hy : RegularAt ev y b) (hb : b ≠ 0) : RegularAt ev (x / y) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

theorem RegularAt.pow {x : FractionRing R} {a : K} (hx : RegularAt ev x a) (m : ℕ) :
    RegularAt ev (x^m) (a^m) := by
  induction m with
  | zero => simpa only [pow_zero] using regularAt_one
  | succ m ih => simpa only [pow_succ] using ih.mul hx

theorem regularAt_list_sum {α : Type*} (w : List α) (x : α → FractionRing R) (a : α → K)
    (h : ∀ i ∈ w, RegularAt ev (x i) (a i)) : RegularAt ev (w.map x).sum (w.map a).sum := by
  induction w with
  | nil => exact regularAt_zero
  | cons i w ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem regularAt_list_prod {α : Type*} (w : List α) (x : α → FractionRing R) (a : α → K)
    (h : ∀ i ∈ w, RegularAt ev (x i) (a i)) : RegularAt ev (w.map x).prod (w.map a).prod := by
  induction w with
  | nil => exact regularAt_one
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))

end RegularArithmetic

section CayleyValues

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable {U V : Type*} [AddCommGroup U] [Module (FractionRing R) U] [AddCommGroup V] [Module K V]
variable {α : Type*}
variable (ev : R →+* K) (G : LinearMap.BilinForm (FractionRing R) U) (B : LinearMap.BilinForm K V)
variable (qg : α → U) (x : α → V)
variable (hpair : ∀ i j, RegularAt ev (G (qg i) (qg j)) (B (x i) (x j)))

include hpair

private theorem pairing_sum_regular (a b : List α) :
    RegularAt ev (G (a.map qg).sum (b.map qg).sum) (B (a.map x).sum (b.map x).sum) := by
  induction a with
  | nil => simpa using (regularAt_zero (ev := ev))
  | cons i a ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    apply RegularAt.add _ ih
    clear ih
    induction b with
    | nil => simpa using (regularAt_zero (ev := ev))
    | cons j b ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using (hpair i j).add ih

private theorem vertex_regular (p : List (List α)) :
    RegularAt ev (vertex G (p.map (List.map qg))) (vertex B (p.map (List.map x))) := by
  simp only [vertex, List.length_map, oddSum, alt_map, ← List.map_flatten]
  exact ((regularAt_one (ev := ev)).neg.pow _).mul (pairing_sum_regular ev G B qg x hpair _ _)

/-- Only contiguous proper odd channels of the root word are inverted. -/
theorem cayleyNumer_regular (w : List α)
    (hreg : ∀ c : List α, c <:+: w → 3 ≤ c.length → c.length + 2 ≤ w.length →
      c.length % 2 = 1 → prop B (c.map x) ≠ 0) :
    RegularAt ev (numer G (w.map qg)) (numer B (w.map x)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [numer_eq, numer_eq, oddSplits_map, oddSplits_map, List.map_map, List.map_map]
    apply regularAt_list_sum
    intro bs hbs
    simp only [Function.comp_apply]
    apply RegularAt.mul (vertex_regular ev G B qg x hpair bs)
    simp only [List.map_map]
    apply regularAt_list_prod
    intro c hc
    simp only [Function.comp_apply]
    have hproper := length_add_two_le_of_mem_oddSplits hbs hc
    have hodd := Nat.odd_iff.mp (odd_length_of_mem_oddSplits hbs hc)
    have hinfix : c <:+: w := by
      rw [← flatten_of_mem_oddSplits hbs]
      exact List.infix_of_mem_flatten hc
    by_cases h1 : c.length = 1
    · rw [curr_eq, curr_eq, ite_eq_left (by simpa using h1), ite_eq_left (by simpa using h1)]
      exact regularAt_one
    · have hsub := ih c.length (by omega) c
        (fun a ha ha₃ ha₂ hao => hreg a (ha.trans hinfix) ha₃ (by omega) hao) rfl
      rw [curr_of_length_ne_one _ (by simpa using h1), curr_of_length_ne_one _ (by simpa using h1)]
      exact hsub.neg.div (pairing_sum_regular ev G B qg x hpair c c)
        (hreg c hinfix (by omega) hproper hodd)

end CayleyValues

end
end PionProjection
