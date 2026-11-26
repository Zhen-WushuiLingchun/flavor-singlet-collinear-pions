import YMEYM.TensorWardYM282Sums

/-!
# Component 282 (2/3): the gauge parameter, the Lorenz condition and the covariance of the currents

All objects are those of component 275 (`current`, `numer`, `mom`, `dot`), imported by name.

* `omegaFuel`, `omega`, `omegaNum` — the gauge parameter `Ω` of the packet (item 2), a fuelled recursion
  mirroring `currentFuel`: `Ω_[i] = 1` if `i = j`, else `0`; `Ω_u = ΩNum_u / (K_u·K_u)` for `2 ≤ |u|`
  (totalised division), `ΩNum_u = Σ_{u = xy} ((K_y·J_x) Ω_y − Ω_x (K_x·J_y))`, built on the currents with the
  **original** polarizations.  `gaugeCorr u = Σ_{u = xy} (Ω_y J_x − Ω_x J_y)`, `gaugeVar u = Ω_u K_u − gaugeCorr u`.
* (A) the Lorenz condition `K_w · numer w = 0` and `K_w · J_w = 0` (`dot_mom_numer_eq_zero`,
  `dot_mom_current_eq_zero`).
* (C) the covariance identity for the current with `e_j := k_j`, numerator form without division by
  `K_w · K_w` (`numer_update_eq`) and current form (`current_update_eq`).  Neither needs transversality.

Regularity hypotheses are stated in the readable form "`dot G (mom p v) (mom p v) ≠ 0` for every contiguous
sub-word `v <:+: w` with `2 ≤ |v|`" (proper sub-words for numerator statements); every such denominator is
evaluated by the recursion.
-/

set_option autoImplicit false

namespace YMEYM.TensorWardYM282

open YMEYM.TensorGenerators275

variable {K σ : Type*} [Field K] [Fintype σ]

/-! ## The gauge parameter -/

/-- Fuelled recursion for `Ω` (mirrors `currentFuel`); fuel `|u|` always suffices (`omegaFuel_eq_omega`). -/
def omegaFuel (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) : ℕ → List ℕ → K
  | 0, _ => 0
  | n + 1, u =>
    if u.length = 1 then (if u.headD 0 = j then 1 else 0)
    else (dot G (mom p u) (mom p u))⁻¹ * omegaNumWith G p (current G p e) (omegaFuel G p e j n) u

/-- The gauge parameter `Ω_u` of the Ward substitution `e_j := k_j` (packet item 2). -/
def omega (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (u : List ℕ) : K :=
  omegaFuel G p e j u.length u

/-- `ΩNum_u = Σ_{u = xy} ((K_y · J_x) Ω_y − Ω_x (K_x · J_y))` with the original currents `J`. -/
def omegaNum (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (u : List ℕ) : K :=
  omegaNumWith G p (current G p e) (omega G p e j) u

/-- The correction `Σ_{u = xy} (Ω_y • J_x − Ω_x • J_y)`. -/
def gaugeCorr (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (u : List ℕ) : σ → K :=
  gaugeCorrWith (current G p e) (omega G p e j) u

/-- The gauge variation `Ω_u • K_u − Σ_{u = xy} (Ω_y • J_x − Ω_x • J_y)`. -/
def gaugeVar (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (u : List ℕ) : σ → K :=
  gaugeVarWith p (current G p e) (omega G p e j) u

theorem gaugeVar_eq (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (u : List ℕ) :
    gaugeVar G p e j u = omega G p e j u • mom p u - gaugeCorr G p e j u := rfl

theorem omegaNumWith_congr (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K)
    {Om Om' : List ℕ → K} {u : List ℕ} (h : ∀ x : List ℕ, x ≠ [] → x.length < u.length → Om x = Om' x) :
    omegaNumWith G p J Om u = omegaNumWith G p J Om' u := by
  unfold omegaNumWith
  apply sum2_congr
  intro x y hxy hx hy
  have hx' := List.length_pos_of_ne_nil hx
  have hy' := List.length_pos_of_ne_nil hy
  have hl : x.length + y.length = u.length := by rw [← hxy, List.length_append]
  rw [h x hx (by omega), h y hy (by omega)]

theorem omegaFuel_succ (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) :
    ∀ (n : ℕ) (u : List ℕ), u ≠ [] → u.length ≤ n → omegaFuel G p e j (n + 1) u = omegaFuel G p e j n u
  | 0, u, hu, hn => absurd (List.length_pos_of_ne_nil hu) (by omega)
  | n + 1, u, hu, hn => by
    rw [omegaFuel, omegaFuel]
    by_cases h1 : u.length = 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      congr 1
      apply omegaNumWith_congr
      intro x hx hlt
      exact omegaFuel_succ G p e j n x hx (by omega)

theorem omegaFuel_eq_omega (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ} (hu : u ≠ []) :
    ∀ {n : ℕ}, u.length ≤ n → omegaFuel G p e j n u = omega G p e j u
  | 0, hn => absurd (List.length_pos_of_ne_nil hu) (by omega)
  | n + 1, hn => by
    rcases Nat.lt_or_ge n u.length with h | h
    · have : u.length = n + 1 := by omega
      unfold omega
      rw [this]
    · rw [omegaFuel_succ G p e j n u hu h, omegaFuel_eq_omega G p e j hu h]

theorem omega_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) : omega G p e j [] = 0 := rfl

theorem omega_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (j i : ℕ) :
    omega G p e j [i] = if i = j then 1 else 0 := by
  simp [omega, omegaFuel]

/-- Unfolding of the `Ω` recursion for words of length at least two (totalised division). -/
theorem omega_of_two_le (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ} (hu : 2 ≤ u.length) :
    omega G p e j u = (dot G (mom p u) (mom p u))⁻¹ * omegaNum G p e j u := by
  obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by omega⟩
  unfold omega
  rw [hn, omegaFuel]
  have h1 : ¬u.length = 1 := by omega
  simp only [h1, ↓reduceIte]
  congr 1
  unfold omegaNum
  apply omegaNumWith_congr
  intro x hx hlt
  exact omegaFuel_eq_omega G p e j hx (by omega)

/-- Physical form: with a nonzero denominator, `(K_u·K_u) Ω_u = ΩNum_u`. -/
theorem mul_omega_of_two_le (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ} (hu : 2 ≤ u.length)
    (hden : dot G (mom p u) (mom p u) ≠ 0) :
    dot G (mom p u) (mom p u) * omega G p e j u = omegaNum G p e j u := by
  rw [omega_of_two_le G p e j hu, ← mul_assoc, mul_inv_cancel₀ hden, one_mul]

theorem omegaNum_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) : omegaNum G p e j [] = 0 := rfl

theorem omegaNum_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (j i : ℕ) :
    omegaNum G p e j [i] = 0 := rfl

theorem gaugeCorr_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (j i : ℕ) :
    gaugeCorr G p e j [i] = 0 := rfl

theorem omega_eq_zero_of_not_mem_aux (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) (n : ℕ) :
    ∀ u : List ℕ, u.length = n → j ∉ u → omega G p e j u = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn hj
  rcases Nat.lt_or_ge u.length 2 with h | h
  · rcases u with _ | ⟨i, _ | ⟨i', t⟩⟩
    · rfl
    · rw [omega_singleton]
      split_ifs with hij
      · subst hij
        exact absurd (List.mem_singleton_self _) hj
      · rfl
    · simp at h
  · rw [omega_of_two_le G p e j h, omegaNum, omegaNumWith]
    rw [sum2_congr (g := fun _ _ => (0 : K)), sum2_zero, mul_zero]
    intro x y hxy hx hy
    have hx' := List.length_pos_of_ne_nil hx
    have hy' := List.length_pos_of_ne_nil hy
    have hl : x.length + y.length = u.length := by rw [← hxy, List.length_append]
    have hjx : j ∉ x := fun hm => hj (hxy ▸ List.mem_append_left y hm)
    have hjy : j ∉ y := fun hm => hj (hxy ▸ List.mem_append_right x hm)
    rw [ih x.length (by omega) x rfl hjx, ih y.length (by omega) y rfl hjy]
    ring

/-- `Ω_u = 0` when `j` does not occur in `u`. -/
theorem omega_eq_zero_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ} (hj : j ∉ u) :
    omega G p e j u = 0 :=
  omega_eq_zero_of_not_mem_aux G p e j u.length u rfl hj

theorem omegaNum_eq_zero_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ}
    (hj : j ∉ u) : omegaNum G p e j u = 0 := by
  rw [omegaNum, omegaNumWith, sum2_congr (g := fun _ _ => (0 : K)), sum2_zero]
  intro x y hxy _ _
  have hjx : j ∉ x := fun hm => hj (hxy ▸ List.mem_append_left y hm)
  have hjy : j ∉ y := fun hm => hj (hxy ▸ List.mem_append_right x hm)
  rw [omega_eq_zero_of_not_mem G p e j hjx, omega_eq_zero_of_not_mem G p e j hjy]
  ring

theorem gaugeCorr_eq_zero_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ}
    (hj : j ∉ u) : gaugeCorr G p e j u = 0 := by
  rw [gaugeCorr, gaugeCorrWith, sum2_congr (g := fun _ _ => (0 : σ → K)), sum2_zero]
  intro x y hxy _ _
  have hjx : j ∉ x := fun hm => hj (hxy ▸ List.mem_append_left y hm)
  have hjy : j ∉ y := fun hm => hj (hxy ▸ List.mem_append_right x hm)
  rw [omega_eq_zero_of_not_mem G p e j hjx, omega_eq_zero_of_not_mem G p e j hjy, zero_smul, zero_smul,
    sub_zero]

theorem gaugeVar_eq_zero_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {u : List ℕ}
    (hj : j ∉ u) : gaugeVar G p e j u = 0 := by
  rw [gaugeVar_eq, omega_eq_zero_of_not_mem G p e j hj, gaugeCorr_eq_zero_of_not_mem G p e j hj,
    zero_smul, sub_zero]

/-! ## Word bookkeeping -/

theorem split2_facts {x y w : List ℕ} (h : x ++ y = w) (hx : x ≠ []) (hy : y ≠ []) :
    (x <:+: w ∧ x.length < w.length) ∧ (y <:+: w ∧ y.length < w.length) := by
  have hx' := List.length_pos_of_ne_nil hx
  have hy' := List.length_pos_of_ne_nil hy
  have hl : x.length + y.length = w.length := by rw [← h, List.length_append]
  subst h
  exact ⟨⟨(List.prefix_append x y).isInfix, by omega⟩, ⟨(List.suffix_append x y).isInfix, by omega⟩⟩

theorem split3_facts {a b c w : List ℕ} (h : a ++ b ++ c = w) (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) :
    (a <:+: w ∧ a.length < w.length) ∧ (b <:+: w ∧ b.length < w.length) ∧
      (c <:+: w ∧ c.length < w.length) := by
  have ha' := List.length_pos_of_ne_nil ha
  have hb' := List.length_pos_of_ne_nil hb
  have hc' := List.length_pos_of_ne_nil hc
  have hl : a.length + b.length + c.length = w.length := by
    rw [← h, List.length_append, List.length_append]
  subst h
  refine ⟨⟨((List.prefix_append a b).isInfix).trans (List.prefix_append (a ++ b) c).isInfix, by omega⟩,
    ⟨List.infix_append a b c, by omega⟩, ⟨(List.suffix_append (a ++ b) c).isInfix, by omega⟩⟩

theorem singleton_of_length_lt_two {v : List ℕ} (hv : v ≠ []) (h : v.length < 2) : ∃ i, v = [i] := by
  rcases v with _ | ⟨i, _ | ⟨i', t⟩⟩
  · exact absurd rfl hv
  · exact ⟨i, rfl⟩
  · simp at h

/-! ## Dependence of the currents on the polarizations -/

theorem current_congr_pol_aux (G : Matrix σ σ K) (p : ℕ → σ → K) {e e' : ℕ → σ → K} (n : ℕ) :
    ∀ w : List ℕ, w.length = n → (∀ i ∈ w, e i = e' i) → current G p e w = current G p e' w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn he
  rcases Nat.lt_or_ge w.length 2 with h | h
  · rcases w with _ | ⟨i, _ | ⟨i', t⟩⟩
    · rfl
    · rw [current_singleton, current_singleton, he i (List.mem_singleton_self i)]
    · simp at h
  · rw [current_of_two_le G p e h, current_of_two_le G p e' h]
    congr 1
    show numerWith G p (current G p e) w = numerWith G p (current G p e') w
    rw [numerWith_eq_sums, numerWith_eq_sums]
    have hJ : ∀ v, v <:+: w → v.length < w.length → current G p e v = current G p e' v :=
      fun v hvw hlt => ih v.length (by omega) v rfl fun i hi => he i (hvw.subset hi)
    congr 1
    · apply sum2_congr
      intro x y hxy hx hy
      obtain ⟨⟨hxw, hxl⟩, ⟨hyw, hyl⟩⟩ := split2_facts hxy hx hy
      rw [hJ x hxw hxl, hJ y hyw hyl]
    · apply sum3_congr
      intro a b c habc ha hb hc
      obtain ⟨⟨haw, hal⟩, ⟨hbw, hbl⟩, ⟨hcw, hcl⟩⟩ := split3_facts habc ha hb hc
      rw [hJ a haw hal, hJ b hbw hbl, hJ c hcw hcl]

/-- The current only depends on the polarizations of its letters. -/
theorem current_congr_pol (G : Matrix σ σ K) (p : ℕ → σ → K) {e e' : ℕ → σ → K} {w : List ℕ}
    (he : ∀ i ∈ w, e i = e' i) : current G p e w = current G p e' w :=
  current_congr_pol_aux G p w.length w rfl he

/-- The numerator only depends on the polarizations of its letters. -/
theorem numer_congr_pol (G : Matrix σ σ K) (p : ℕ → σ → K) {e e' : ℕ → σ → K} {w : List ℕ}
    (he : ∀ i ∈ w, e i = e' i) : numer G p e w = numer G p e' w := by
  show numerWith G p (current G p e) w = numerWith G p (current G p e') w
  rw [numerWith_eq_sums, numerWith_eq_sums]
  have hJ : ∀ v, v <:+: w → current G p e v = current G p e' v :=
    fun v hvw => current_congr_pol G p fun i hi => he i (hvw.subset hi)
  congr 1
  · apply sum2_congr
    intro x y hxy hx hy
    obtain ⟨⟨hxw, _⟩, ⟨hyw, _⟩⟩ := split2_facts hxy hx hy
    rw [hJ x hxw, hJ y hyw]
  · apply sum3_congr
    intro a b c habc ha hb hc
    obtain ⟨⟨haw, _⟩, ⟨hbw, _⟩, ⟨hcw, _⟩⟩ := split3_facts habc ha hb hc
    rw [hJ a haw, hJ b hbw, hJ c hcw]

theorem current_update_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) {j : ℕ} (v : σ → K) {w : List ℕ}
    (hj : j ∉ w) : current G p (Function.update e j v) w = current G p e w :=
  current_congr_pol G p fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) v e

theorem numer_update_of_not_mem (G : Matrix σ σ K) (p e : ℕ → σ → K) {j : ℕ} (v : σ → K) {w : List ℕ}
    (hj : j ∉ w) : numer G p (Function.update e j v) w = numer G p e w :=
  numer_congr_pol G p fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) v e

/-! ## Physical forms of the recursions on proper sub-words -/

/-- `(K_v·K_v) J_v = numer v` for a nonempty word whose letters are on shell (length one) or whose
denominator is nonzero (length at least two). -/
theorem mul_current_eq_numer (G : Matrix σ σ K) (p e : ℕ → σ → K) {v : List ℕ} (hv : v ≠ [])
    (hk : ∀ i ∈ v, dot G (p i) (p i) = 0) (hreg : 2 ≤ v.length → dot G (mom p v) (mom p v) ≠ 0) :
    dot G (mom p v) (mom p v) • current G p e v = numer G p e v := by
  rcases Nat.lt_or_ge v.length 2 with h | h
  · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two hv h
    rw [mom_singleton, hk i (List.mem_singleton_self i), zero_smul, numer_singleton]
  · exact mul_current_of_two_le G p e h (hreg h)

/-- `(K_v·K_v) Ω_v = ΩNum v` under the same hypotheses. -/
theorem mul_omega_eq_omegaNum (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {v : List ℕ} (hv : v ≠ [])
    (hk : ∀ i ∈ v, dot G (p i) (p i) = 0) (hreg : 2 ≤ v.length → dot G (mom p v) (mom p v) ≠ 0) :
    dot G (mom p v) (mom p v) * omega G p e j v = omegaNum G p e j v := by
  rcases Nat.lt_or_ge v.length 2 with h | h
  · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two hv h
    rw [mom_singleton, hk i (List.mem_singleton_self i), zero_mul, omegaNum_singleton]
  · exact mul_omega_of_two_le G p e j h (hreg h)

/-! ## (A) The Lorenz condition -/

theorem dot_mom_numer_eq_zero_aux {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (n : ℕ) :
    ∀ w : List ℕ, w.length = n → (∀ i ∈ w, dot G (p i) (p i) = 0) →
      (∀ i ∈ w, dot G (p i) (e i) = 0) →
      (∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) →
      dot G (mom p w) (numer G p e w) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hk he hreg
  -- Lorenz on proper sub-words
  have hL : ∀ v, v <:+: w → v ≠ [] → v.length < w.length → dot G (mom p v) (current G p e v) = 0 := by
    intro v hvw hv hlt
    rcases Nat.lt_or_ge v.length 2 with h | h
    · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two hv h
      rw [mom_singleton, current_singleton]
      exact he i (hvw.subset (List.mem_singleton_self i))
    · rw [current_of_two_le G p e h, dot_smul_right,
        ih v.length (by omega) v rfl (fun i hi => hk i (hvw.subset hi)) (fun i hi => he i (hvw.subset hi))
          (fun u huv h2 hlu => hreg u (huv.trans hvw) h2 (by omega)), mul_zero]
  have hD : ∀ v, v <:+: w → v ≠ [] → v.length < w.length →
      dot G (mom p v) (mom p v) • current G p e v - numerWith G p (current G p e) v = 0 := by
    intro v hvw hv hlt
    exact sub_eq_zero.mpr (mul_current_eq_numer G p e hv (fun i hi => hk i (hvw.subset hi))
      fun h2 => hreg v hvw h2 hlt)
  show dot G (mom p w) (numerWith G p (current G p e) w) = 0
  rw [dot_mom_numerWith p hG, sum2_congr (g := fun _ _ => (0 : K)), sum3_congr (g := fun _ _ _ => (0 : K)),
    sum2_zero, sum3_zero, add_zero]
  · intro a b c habc ha hb hc
    obtain ⟨⟨haw, hal⟩, ⟨hbw, hbl⟩, ⟨hcw, hcl⟩⟩ := split3_facts habc ha hb hc
    rw [hL a haw ha hal, hL b hbw hb hbl, hL c hcw hc hcl]
    ring
  · intro x y hxy hx hy
    obtain ⟨⟨hxw, hxl⟩, ⟨hyw, hyl⟩⟩ := split2_facts hxy hx hy
    rw [hD x hxw hx hxl, hD y hyw hy hyl, hL x hxw hx hxl, hL y hyw hy hyl, dot_zero_right, dot_zero_right]
    ring

/-- **(A) Lorenz condition for the numerator.** Letters on shell and transverse, symmetric metric,
nonzero denominators of the proper contiguous sub-words of length at least two. -/
theorem dot_mom_numer_eq_zero {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) {w : List ℕ}
    (hk : ∀ i ∈ w, dot G (p i) (p i) = 0) (he : ∀ i ∈ w, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) :
    dot G (mom p w) (numer G p e w) = 0 :=
  dot_mom_numer_eq_zero_aux hG p e w.length w rfl hk he hreg

/-- **(A) Lorenz condition for the current** (the denominator of `w` itself is not needed). -/
theorem dot_mom_current_eq_zero {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) {w : List ℕ}
    (hw : w ≠ []) (hk : ∀ i ∈ w, dot G (p i) (p i) = 0) (he : ∀ i ∈ w, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) :
    dot G (mom p w) (current G p e w) = 0 := by
  rcases Nat.lt_or_ge w.length 2 with h | h
  · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two hw h
    rw [mom_singleton, current_singleton]
    exact he i (List.mem_singleton_self i)
  · rw [current_of_two_le G p e h, dot_smul_right, dot_mom_numer_eq_zero hG p e hk he hreg, mul_zero]

/-! ## (C) Covariance of the currents under `e_j := k_j` -/

/-- Exactly one block of a deconcatenation carries the variation: the substituted numerator is the
linearisation of the original one in the direction `Dv`. -/
theorem numerWith_eq_linNumerWith (G : Matrix σ σ K) (p : ℕ → σ → K) (J J' Dv : List ℕ → σ → K) (j : ℕ)
    {w : List ℕ} (hw : w.count j = 1)
    (h1 : ∀ v, v <:+: w → v ≠ [] → v.length < w.length → j ∈ v → J' v = Dv v)
    (h2 : ∀ v, v <:+: w → v ≠ [] → v.length < w.length → j ∉ v → J' v = J v ∧ Dv v = 0) :
    numerWith G p J' w = linNumerWith G p J Dv w := by
  rw [numerWith_eq_sums, linNumerWith]
  congr 1
  · apply sum2_congr
    intro x y hxy hx hy
    obtain ⟨⟨hxw, hxl⟩, ⟨hyw, hyl⟩⟩ := split2_facts hxy hx hy
    have hc : x.count j + y.count j = 1 := by rw [← List.count_append, hxy, hw]
    by_cases hjx : j ∈ x
    · have hjy : j ∉ y := by
        intro hm
        have := List.count_pos_iff.2 hjx
        have := List.count_pos_iff.2 hm
        omega
      obtain ⟨hy1, hy2⟩ := h2 y hyw hy hyl hjy
      rw [h1 x hxw hx hxl hjx, hy1, hy2, bin_zero_right, add_zero]
    · have hjy : j ∈ y := by
        rw [← List.count_pos_iff]
        have := List.count_eq_zero.2 hjx
        omega
      obtain ⟨hx1, hx2⟩ := h2 x hxw hx hxl hjx
      rw [hx1, hx2, h1 y hyw hy hyl hjy, bin_zero_left, zero_add]
  · apply sum3_congr
    intro a b c habc ha hb hc
    obtain ⟨⟨haw, hal⟩, ⟨hbw, hbl⟩, ⟨hcw, hcl⟩⟩ := split3_facts habc ha hb hc
    have hcnt : a.count j + b.count j + c.count j = 1 := by
      rw [← List.count_append, ← List.count_append, habc, hw]
    by_cases hja : j ∈ a
    · have hpa := List.count_pos_iff.2 hja
      have hjb : j ∉ b := fun hm => by have := List.count_pos_iff.2 hm; omega
      have hjc : j ∉ c := fun hm => by have := List.count_pos_iff.2 hm; omega
      obtain ⟨hb1, hb2⟩ := h2 b hbw hb hbl hjb
      obtain ⟨hc1, hc2⟩ := h2 c hcw hc hcl hjc
      rw [h1 a haw ha hal hja, hb1, hb2, hc1, hc2, tri_zero_2, tri_zero_3, add_zero, add_zero]
    · obtain ⟨ha1, ha2⟩ := h2 a haw ha hal hja
      have hza := List.count_eq_zero.2 hja
      by_cases hjb : j ∈ b
      · have hpb := List.count_pos_iff.2 hjb
        have hjc : j ∉ c := fun hm => by have := List.count_pos_iff.2 hm; omega
        obtain ⟨hc1, hc2⟩ := h2 c hcw hc hcl hjc
        rw [ha1, ha2, h1 b hbw hb hbl hjb, hc1, hc2, tri_zero_1, tri_zero_3, zero_add, add_zero]
      · obtain ⟨hb1, hb2⟩ := h2 b hbw hb hbl hjb
        have hzb := List.count_eq_zero.2 hjb
        have hjc : j ∈ c := by rw [← List.count_pos_iff]; omega
        rw [ha1, ha2, hb1, hb2, h1 c hcw hc hcl hjc, tri_zero_1, tri_zero_2, zero_add, zero_add]

theorem current_update_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) :
    current G p (Function.update e j (p j)) [j] = gaugeVar G p e j [j] := by
  rw [current_singleton, Function.update_self, gaugeVar_eq, omega_singleton, mom_singleton,
    gaugeCorr_singleton]
  simp

/-- From the numerator form at `v` to the current form at `v` (regular denominator). -/
theorem current_update_of_numer (G : Matrix σ σ K) (p e : ℕ → σ → K) (j : ℕ) {v : List ℕ}
    (hv : 2 ≤ v.length) (hden : dot G (mom p v) (mom p v) ≠ 0)
    (hnum : numer G p (Function.update e j (p j)) v =
      omegaNum G p e j v • mom p v - dot G (mom p v) (mom p v) • gaugeCorr G p e j v) :
    current G p (Function.update e j (p j)) v = gaugeVar G p e j v := by
  rw [current_of_two_le G p _ hv, hnum, gaugeVar_eq, omega_of_two_le G p e j hv, smul_sub, smul_smul,
    smul_smul, inv_mul_cancel₀ hden, one_smul]

theorem numer_update_eq_aux {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (j : ℕ) (n : ℕ) :
    ∀ w : List ℕ, w.length = n → w.count j = 1 → (∀ i ∈ w, dot G (p i) (p i) = 0) →
      (∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) →
      numer G p (Function.update e j (p j)) w =
        omegaNum G p e j w • mom p w - dot G (mom p w) (mom p w) • gaugeCorr G p e j w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hcount hk hreg
  have hA : ∀ v, v <:+: w → v ≠ [] → v.length < w.length → j ∈ v →
      current G p (Function.update e j (p j)) v = gaugeVar G p e j v := by
    intro v hvw hv hlt hjv
    have hcv : v.count j = 1 := by
      have h1 := List.Sublist.count_le j hvw.sublist
      have h2 := List.count_pos_iff.2 hjv
      omega
    rcases Nat.lt_or_ge v.length 2 with h | h
    · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two hv h
      rw [List.mem_singleton] at hjv
      subst hjv
      exact current_update_singleton G p e j
    · exact current_update_of_numer G p e j h (hreg v hvw h hlt)
        (ih v.length (by omega) v rfl hcv (fun i hi => hk i (hvw.subset hi))
          fun u huv h2 hlu => hreg u (huv.trans hvw) h2 (by omega))
  have hB : ∀ v, v <:+: w → v ≠ [] → v.length < w.length → j ∉ v →
      current G p (Function.update e j (p j)) v = current G p e v ∧ gaugeVar G p e j v = 0 :=
    fun v _ _ _ hjv => ⟨current_update_of_not_mem G p e (p j) hjv, gaugeVar_eq_zero_of_not_mem G p e j hjv⟩
  have hlin := numerWith_eq_linNumerWith G p (current G p e) (current G p (Function.update e j (p j)))
    (gaugeVar G p e j) j hcount hA hB
  show numerWith G p (current G p (Function.update e j (p j))) w = _
  rw [hlin]
  refine (linNumerWith_gaugeVarWith p hG (current G p e) (omega G p e j) w).trans ?_
  rw [sum2_congr (g := fun _ _ => (0 : σ → K)), sum2_zero, add_zero]
  · rfl
  · intro x y hxy hx hy
    obtain ⟨⟨hxw, hxl⟩, ⟨hyw, hyl⟩⟩ := split2_facts hxy hx hy
    have hDx : dot G (mom p x) (mom p x) • current G p e x - numerWith G p (current G p e) x = 0 :=
      sub_eq_zero.mpr (mul_current_eq_numer G p e hx (fun i hi => hk i (hxw.subset hi))
        fun h2 => hreg x hxw h2 hxl)
    have hDy : dot G (mom p y) (mom p y) • current G p e y - numerWith G p (current G p e) y = 0 :=
      sub_eq_zero.mpr (mul_current_eq_numer G p e hy (fun i hi => hk i (hyw.subset hi))
        fun h2 => hreg y hyw h2 hyl)
    have hCx : dot G (mom p x) (mom p x) * omega G p e j x
        - omegaNumWith G p (current G p e) (omega G p e j) x = 0 :=
      sub_eq_zero.mpr (mul_omega_eq_omegaNum G p e j hx (fun i hi => hk i (hxw.subset hi))
        fun h2 => hreg x hxw h2 hxl)
    have hCy : dot G (mom p y) (mom p y) * omega G p e j y
        - omegaNumWith G p (current G p e) (omega G p e j) y = 0 :=
      sub_eq_zero.mpr (mul_omega_eq_omegaNum G p e j hy (fun i hi => hk i (hyw.subset hi))
        fun h2 => hreg y hyw h2 hyl)
    rw [hDx, hDy, hCx, hCy, smul_zero, smul_zero, zero_smul, zero_smul]
    abel

/-- **(C) Covariance, numerator form.** For a word containing `j` exactly once, with all letters on shell,
a symmetric metric and nonzero denominators of the proper contiguous sub-words of length at least two:
`numer' w = ΩNum_w • K_w − (K_w·K_w) • Σ_{w = xy} (Ω_y • J_x − Ω_x • J_y)`, where `numer'` is the numerator
with `e_j := k_j`.  No transversality is assumed and `K_w · K_w` is not inverted. -/
theorem numer_update_eq {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (j : ℕ) {w : List ℕ}
    (hcount : w.count j = 1) (hk : ∀ i ∈ w, dot G (p i) (p i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) :
    numer G p (Function.update e j (p j)) w =
      omegaNum G p e j w • mom p w - dot G (mom p w) (mom p w) • gaugeCorr G p e j w :=
  numer_update_eq_aux hG p e j w.length w rfl hcount hk hreg

/-- **(C) Covariance, current form**: `J'_w = Ω_w • K_w − Σ_{w = xy} (Ω_y • J_x − Ω_x • J_y)`, with the
denominator of every contiguous sub-word of length at least two (including `w`) nonzero. -/
theorem current_update_eq {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (j : ℕ) {w : List ℕ}
    (hcount : w.count j = 1) (hk : ∀ i ∈ w, dot G (p i) (p i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → dot G (mom p v) (mom p v) ≠ 0) :
    current G p (Function.update e j (p j)) w =
      omega G p e j w • mom p w - gaugeCorr G p e j w := by
  have hjw : j ∈ w := List.count_pos_iff.1 (by omega)
  rcases Nat.lt_or_ge w.length 2 with h | h
  · obtain ⟨i, rfl⟩ := singleton_of_length_lt_two (List.ne_nil_of_mem hjw) h
    rw [List.mem_singleton] at hjw
    subst hjw
    exact current_update_singleton G p e j
  · exact current_update_of_numer G p e j h (hreg w (List.infix_refl w) h)
      (numer_update_eq hG p e j hcount hk fun v hvw h2 _ => hreg v hvw h2)

/-- Covariance for words with distinct letters containing `j` (the packet's formulation). -/
theorem numer_update_eq_of_nodup {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (j : ℕ) {w : List ℕ}
    (hnd : w.Nodup) (hj : j ∈ w) (hk : ∀ i ∈ w, dot G (p i) (p i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → v.length < w.length → dot G (mom p v) (mom p v) ≠ 0) :
    numer G p (Function.update e j (p j)) w =
      omegaNum G p e j w • mom p w - dot G (mom p w) (mom p w) • gaugeCorr G p e j w :=
  numer_update_eq hG p e j (List.count_eq_one_of_mem hnd hj) hk hreg

/-- Current form of the covariance for words with distinct letters containing `j`. -/
theorem current_update_eq_of_nodup {G : Matrix σ σ K} (hG : G.IsSymm) (p e : ℕ → σ → K) (j : ℕ)
    {w : List ℕ} (hnd : w.Nodup) (hj : j ∈ w) (hk : ∀ i ∈ w, dot G (p i) (p i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: w → 2 ≤ v.length → dot G (mom p v) (mom p v) ≠ 0) :
    current G p (Function.update e j (p j)) w =
      omega G p e j w • mom p w - gaugeCorr G p e j w :=
  current_update_eq hG p e j (List.count_eq_one_of_mem hnd hj) hk hreg

end YMEYM.TensorWardYM282
