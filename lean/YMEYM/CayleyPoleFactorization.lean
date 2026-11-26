import YMEYM.CayleyCutContraction
import YMEYM.CayleySoftRegular
import YMEYM.CayleyReroot

/-!
# The single physical cut of the actual Cayley recursion (prefix channel)

Momenta are power series in the expansion parameter `X` (`ι → PowerSeries K`), the word is
`I ++ R` with `|I| ≥ 3` odd and `|R| ≥ 2` even, and the prefix channel is cut:
`s_I = B(Σ I, Σ I) = X · U` with `U(0) ≠ 0` (`hcut`). Every *other* proper odd positional
interval of `I ++ R` (position `j`, length `n` with `(j, n) ≠ (0, |I|)`) has nonzero norm at the
endpoint (`hpos`); nothing is imposed on `s_I(0)` (it vanishes) nor on the root norm.

**Theorem `cut_specializes`.** `s_I · numer (I ++ R)` is a power series and its constant term is

  `− numer(I)(0) · numer([Σ I] ++ R)(0)`,

the product of the two actual lower amputated numerators (the left word `I`, root amputated at the
null momentum `−Σ I`; the right word with the channel momentum `Σ I` as its first leaf). The sign is
the amputation sign of the root convention `J = −numer/prop`: `s_I · J(I) = −numer(I)`.

Route: `CayleyCutContraction.numer_contract` (the whole `s_I`-dependence of the actual numerator is
the factor `J(I)` multiplying the actual numerator of the contracted word, up to a power series),
the infix versions of the endpoint specialization lemmas of `CayleySoftRegular`, and the momentum
dictionary of the contracted word (`lift`/`atZero` commute with `List.sum`).
-/

set_option autoImplicit false

namespace YMEYM.CayleyPoleFactorization

noncomputable section

open CayleyTrees ChiralSoftRegular CayleySoftRegular CayleyMarkedCut CayleyCutContraction

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A. Endpoint norms of intervals -/

/-- The endpoint norm of a word is nonzero. -/
def Good (G : Matrix ι ι K) (b : List (ι → PowerSeries K)) : Prop :=
  Matrix.toBilin' G (b.map atZero).sum (b.map atZero).sum ≠ 0

/-- Every odd interval of `b` of length `3 ≤ n ≤ L` has nonzero endpoint norm. -/
def IntervalGood (G : Matrix ι ι K) (b : List (ι → PowerSeries K)) (L : ℕ) : Prop :=
  ∀ c : List (ι → PowerSeries K), c <:+: b → 3 ≤ c.length → c.length ≤ L → Odd c.length → Good G c

theorem intervalGood_of_block {G : Matrix ι ι K} {w : List (ι → PowerSeries K)} {L : ℕ}
    (hr : IntervalGood G w L) {p : List (List (ι → PowerSeries K))} (hp : p ∈ oddSplits w)
    {b : List (ι → PowerSeries K)} (hb : b ∈ p) (hL : b.length ≤ L) : IntervalGood G b b.length := by
  intro c hc h3 hcl hodd
  exact hr c (hc.trans (CayleySingleSoft.block_infix hp hb)) h3 (hcl.trans hL) hodd

/-- Infix version of `CayleySoftRegular.current_specializes`. -/
theorem current_specializes_infix (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : IntervalGood G w w.length) :
    Specializes (curr (metric G) (w.map lift)) (curr (Matrix.toBilin' G) (w.map atZero)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length = 1
    · rw [curr_eq, curr_eq, if_pos (by simpa using h1), if_pos (by simpa using h1)]
      exact specializes_one
    by_cases he : w.length % 2 = 0
    · rw [curr_of_length_ne_one _ (by simpa using h1), curr_of_length_ne_one _ (by simpa using h1),
        numer_of_even _ (by simpa using he), numer_of_even _ (by simpa using he)]
      simpa using specializes_zero (K := K)
    have hodd : Odd w.length := Nat.odd_iff.mpr (by omega)
    have h3 : 3 ≤ w.length := by omega
    have hnum : Specializes (numer (metric G) (w.map lift))
        (numer (Matrix.toBilin' G) (w.map atZero)) := by
      apply numerator_specializes_of_children G w
      intro p hp b hb
      exact ih b.length (by have := length_lt_of_mem_oddSplits hp hb; omega) b
        (intervalGood_of_block hr hp hb (length_lt_of_mem_oddSplits hp hb).le) rfl
    have hp : prop (Matrix.toBilin' G) (w.map atZero) ≠ 0 :=
      hr w (List.infix_refl w) h3 le_rfl hodd
    rw [curr_of_length_ne_one _ (by simpa using h1), curr_of_length_ne_one _ (by simpa using h1),
      div_eq_mul_inv, div_eq_mul_inv]
    exact specializes_mul (specializes_neg hnum) (specializes_inv (prop_specializes G w) hp)

/-- Infix version of `CayleySoftRegular.numerator_specializes` (root may be singular). -/
theorem numerator_specializes_infix (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : IntervalGood G w (w.length - 2)) :
    Specializes (numer (metric G) (w.map lift)) (numer (Matrix.toBilin' G) (w.map atZero)) := by
  apply numerator_specializes_of_children G w
  intro p hp b hb
  apply current_specializes_infix G b
  exact intervalGood_of_block hr hp hb (by have := length_add_two_le_of_mem_oddSplits hp hb; omega)

theorem regular_of_specializes {x : LaurentSeries K} {a : K} (h : Specializes x a) :
    x ∈ regular (K := K) := by
  obtain ⟨A, hA, -⟩ := h
  exact ⟨A, hA⟩

/-! ### B. The cut hypotheses -/

section Cut

variable (G : Matrix ι ι K) (I R : List (ι → PowerSeries K))

/-- **Positional regularity away from the cut channel**: every proper odd interval of `I ++ R`
other than the prefix of length `|I|` has nonzero endpoint norm. -/
def PosGood : Prop :=
  ∀ (j : ℕ) (b : List (ι → PowerSeries K)), occurs (I ++ R) j b → 3 ≤ b.length →
    b.length % 2 = 1 → b.length + 2 ≤ (I ++ R).length → (0 < j ∨ b.length ≠ I.length) → Good G b

variable (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hR : R.length % 2 = 0) (hR2 : 2 ≤ R.length)
  (hpos : PosGood G I R)

include hI hR hR2 hpos in
/-- An interval of `I ++ R` at a positive position, or shorter than `I` at position `0`, has all
its proper odd sub-intervals (including itself) regular. -/
theorem intervalGood_of_occurs {j : ℕ} {b : List (ι → PowerSeries K)} (hocc : occurs (I ++ R) j b)
    (hj : 0 < j ∨ b.length < I.length) : IntervalGood G b b.length := by
  intro c hc h3 _ hodd
  obtain ⟨j', hj', hocc'⟩ := occurs_trans hocc hc
  have hwl : (I ++ R).length = I.length + R.length := List.length_append
  have hcl : c.length ≤ b.length := hc.length_le
  have hbl : j + b.length ≤ (I ++ R).length := by
    have := congrArg List.length hocc
    simp only [List.length_take, List.length_drop] at this
    omega
  have hcl' : j' + c.length ≤ (I ++ R).length := by
    have := congrArg List.length hocc'
    simp only [List.length_take, List.length_drop] at this
    omega
  have hw : (I ++ R).length % 2 = 1 := by simp only [List.length_append]; omega
  have hodd' := Nat.odd_iff.mp hodd
  refine hpos j' c hocc' h3 hodd' ?_ ?_
  · rcases hj with hj | hj
    · omega
    · omega
  · rcases hj with hj | hj
    · left; omega
    · right; omega

include hI hR hR2 hpos in
theorem curr_mem_regular {j : ℕ} {b : List (ι → PowerSeries K)} (hocc : occurs (I ++ R) j b)
    (hj : 0 < j ∨ b.length < I.length) :
    curr (metric G) (b.map lift) ∈ regular (K := K) :=
  regular_of_specializes (current_specializes_infix G b
    (intervalGood_of_occurs G I R hI hR hR2 hpos hocc hj))

include hI hR hpos in
/-- A proper prefix `I ++ T` longer than `I` has nonzero endpoint norm. -/
theorem good_prefix {T : List (ι → PowerSeries K)} (hT : T <+: R) (h0 : T ≠ []) (hTR : T ≠ R)
    (heven : T.length % 2 = 0) : Good G (I ++ T) := by
  have hTl : T.length ≤ R.length := hT.length_le
  have hTlt : T.length + 2 ≤ R.length := by
    rcases Nat.lt_or_ge T.length R.length with h | h
    · omega
    · exact absurd (hT.eq_of_length_le h) hTR
  have hpos0 := List.length_pos_of_ne_nil h0
  refine hpos 0 (I ++ T) ?_ ?_ ?_ ?_ (Or.inr ?_)
  · obtain ⟨T', rfl⟩ := hT
    rw [occurs, List.drop_zero, ← List.append_assoc, List.take_append_of_le_length le_rfl,
      List.take_length]
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega

end Cut

/-! ### C. Lifting: the generic hypotheses hold for the lifted word -/

section Lifted

variable (G : Matrix ι ι K) (I R : List (ι → PowerSeries K))
  (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hR : R.length % 2 = 0) (hR2 : 2 ≤ R.length)
  (hpos : PosGood G I R)

omit [Fintype ι] [DecidableEq ι] in
/-- The lifted contracted word is the lift of the contracted word. -/
theorem lift_contracted (T : List (ι → PowerSeries K)) :
    (I.map lift).sum :: T.map lift = (I.sum :: T).map lift := by
  rw [List.map_cons, lift_sum]

theorem hvert_lift (T : List (ι → LaurentSeries K)) (hT : T <+: R.map lift)
    (p : List (List (ι → LaurentSeries K)))
    (hp : p ∈ oddSplits (I.map lift ++ T) ∨ p ∈ oddSplits ((I.map lift).sum :: T)) :
    vertex (metric G) p ∈ regular (K := K) := by
  obtain ⟨T₀, -, rfl⟩ := List.prefix_map_iff.mp hT
  have hw : ∃ w₀ : List (ι → PowerSeries K), p ∈ oddSplits (w₀.map lift) := by
    rcases hp with hp | hp
    · exact ⟨I ++ T₀, by rwa [List.map_append]⟩
    · exact ⟨I.sum :: T₀, by rwa [lift_contracted] at hp⟩
  obtain ⟨w₀, hp₀⟩ := hw
  rw [oddSplits_map] at hp₀
  obtain ⟨p₀, -, rfl⟩ := List.mem_map.mp hp₀
  exact vertex_regular G p₀

include hI hR hR2 hpos in
theorem hcurr_lift (j : ℕ) (b : List (ι → LaurentSeries K))
    (hocc : occurs (I.map lift ++ R.map lift) j b) (hj : 0 < j ∨ b.length < (I.map lift).length) :
    curr (metric G) b ∈ regular (K := K) := by
  rw [← List.map_append] at hocc
  have hb : b = (((I ++ R).drop j).take b.length).map lift := by
    rw [occurs] at hocc
    rw [List.map_take, List.map_drop]
    exact hocc
  set b₀ := ((I ++ R).drop j).take b.length with hb₀
  have hocc₀ : occurs (I ++ R) j b₀ := by
    rw [occurs]
    have : b₀.length = b.length := by rw [hb, List.length_map]
    rw [this]
  rw [hb]
  refine curr_mem_regular G I R hI hR hR2 hpos hocc₀ ?_
  rcases hj with hj | hj
  · exact Or.inl hj
  · right
    rw [hb, List.length_map] at hj
    simpa using hj

include hI hR hpos in
theorem hprop_lift (T : List (ι → LaurentSeries K)) (hT : T <+: R.map lift) (h0 : T ≠ [])
    (hTR : T ≠ R.map lift) (heven : T.length % 2 = 0) :
    (prop (metric G) (I.map lift ++ T))⁻¹ ∈ regular (K := K) := by
  obtain ⟨T₀, hT₀, rfl⟩ := List.prefix_map_iff.mp hT
  have h0' : T₀ ≠ [] := by rintro rfl; exact h0 rfl
  have hTR' : T₀ ≠ R := by rintro rfl; exact hTR rfl
  have hgood := good_prefix G I R hI hR hpos hT₀ h0' hTR' (by simpa using heven)
  rw [← List.map_append, prop_lift]
  apply regular_inverse
  rw [metric_zero, ← zero_sum]
  exact hgood

end Lifted

/-! ### D. The cut factorization -/

section Main

variable (G : Matrix ι ι K) (I R : List (ι → PowerSeries K))
  (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hR : R.length % 2 = 0) (hR2 : 2 ≤ R.length)
  (hpos : PosGood G I R)

include hI hR hR2 hpos in
/-- **The contraction of the actual numerator along the prefix channel (lifted word).** -/
theorem numer_contract_lift :
    numer (metric G) ((I ++ R).map lift) -
      curr (metric G) (I.map lift) * numer (metric G) ((I.sum :: R).map lift) ∈ regular (K := K) := by
  rw [List.map_append, ← lift_contracted]
  exact numer_contract (metric G) regular (I.map lift) (R.map lift) (by simpa using hI)
    (hvert_lift G I R) (hcurr_lift G I R hI hR hR2 hpos) (hprop_lift G I R hI hR hpos) (R.map lift)
    (List.prefix_refl _) (by simpa using hR2) (by simpa using hR)

include hI hR hpos in
/-- The left lower numerator specializes (its root `−Σ I` is amputated; no condition on `s_I`). -/
theorem left_specializes :
    Specializes (numer (metric G) (I.map lift)) (numer (Matrix.toBilin' G) (I.map atZero)) := by
  apply numerator_specializes_infix
  intro c hc h3 hcl hodd
  obtain ⟨j, hocc⟩ := occurs_of_infix hc
  have hocc' : occurs (I ++ R) j c := occurs_append_left R hocc
  have hodd' := Nat.odd_iff.mp hodd
  refine hpos j c hocc' h3 hodd' ?_ (Or.inr ?_)
  · simp only [List.length_append]; omega
  · omega

include hI hR hpos in
/-- The right lower numerator (contracted word) specializes; the channel leaf is `Σ I`. -/
theorem right_specializes :
    Specializes (numer (metric G) ((I.sum :: R).map lift))
      (numer (Matrix.toBilin' G) ((I.sum :: R).map atZero)) := by
  apply numerator_specializes_infix
  intro c hc h3 hcl hodd
  have hodd' := Nat.odd_iff.mp hodd
  simp only [List.length_cons] at hcl
  rcases List.infix_cons_iff.mp hc with hc | hc
  · -- `c = Σ I :: T`, a prefix containing the leaf
    rcases List.prefix_cons_iff.mp hc with rfl | ⟨T, rfl, hT⟩
    · simp at h3
    simp only [List.length_cons] at h3 hcl hodd'
    have h0 : T ≠ [] := by rintro rfl; simp at h3
    have hTR : T ≠ R := by
      intro h; rw [h] at hcl; omega
    have hTe : T.length % 2 = 0 := by omega
    have hgood := good_prefix G I R hI hR hpos hT h0 hTR hTe
    unfold Good at hgood ⊢
    have hsum : ((I.sum :: T).map atZero).sum = ((I ++ T).map atZero).sum := by
      rw [zero_sum, zero_sum, List.sum_cons, List.sum_append]
    rw [hsum]
    exact hgood
  · -- `c` is an interval of `R`
    obtain ⟨j, hocc⟩ := occurs_of_infix hc
    have hocc' : occurs (I ++ R) (I.length + j) c := occurs_append_right hocc
    refine hpos _ c hocc' h3 hodd' ?_ (Or.inl ?_)
    · simp only [List.length_append]; omega
    · omega

variable (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
  (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U)

include hcut in
theorem prop_I_eq : prop (metric G) (I.map lift) = inclusion (PowerSeries.X * U) := by
  rw [prop_lift, hcut]

include hcut hU in
theorem prop_I_ne_zero : prop (metric G) (I.map lift) ≠ 0 := by
  rw [prop_I_eq G I U hcut]
  intro h
  have h0 : PowerSeries.X * U = 0 := (map_eq_zero_iff _ (HahnSeries.ofPowerSeries_injective)).mp h
  have hX : (PowerSeries.X : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
  rcases mul_eq_zero.mp h0 with h | h
  · exact hX h
  · exact hU (by rw [h, map_zero])

include hI3 hcut hU in
/-- **The amputation sign**: `s_I · J(I) = −numer(I)` (from `J = −numer/prop`). -/
theorem prop_mul_curr_I :
    prop (metric G) (I.map lift) * curr (metric G) (I.map lift) = -numer (metric G) (I.map lift) := by
  rw [curr_of_length_ne_one _ (by simp; omega)]
  field_simp [prop_I_ne_zero G I U hU hcut]

include hI hI3 hR hR2 hpos hU hcut in
/-- **The single physical cut of the actual Cayley recursion (prefix channel).**
`s_I · numer(I ++ R)` is a power series whose constant term is the product of the two actual lower
amputated numerators, with the amputation sign. -/
theorem cut_specializes :
    Specializes (prop (metric G) (I.map lift) * numer (metric G) ((I ++ R).map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((I.sum :: R).map atZero)) := by
  obtain ⟨D, hD⟩ := RingHom.mem_range.mp (numer_contract_lift G I R hI hR hR2 hpos)
  have hsplit : prop (metric G) (I.map lift) * numer (metric G) ((I ++ R).map lift) =
      -numer (metric G) (I.map lift) * numer (metric G) ((I.sum :: R).map lift) +
        prop (metric G) (I.map lift) * inclusion D := by
    rw [hD, ← prop_mul_curr_I G I hI3 U hU hcut]
    ring
  rw [hsplit]
  have hrest : CayleySoftRegular.Specializes (prop (metric G) (I.map lift) * inclusion D) 0 := by
    refine ⟨PowerSeries.X * U * D, ?_, ?_⟩
    · rw [prop_I_eq G I U hcut, map_mul]
    · simp
  have hL := specializes_neg (left_specializes G I R hI hR hpos)
  have hRr := right_specializes G I R hI hR hpos
  simpa using specializes_add (specializes_mul hL hRr) hrest

include hI hI3 hR hR2 hpos hU hcut in
/-- The same statement for the current with the overall propagator retained (the root norm is
assumed not identically zero along the path, so that `J = −numer/prop` is the actual quotient):
`s_I · prop(I ++ R) · J(I ++ R) = −s_I · numer(I ++ R)` specializes to
`numer(I)(0) · numer([Σ I] ++ R)(0)`. -/
theorem cut_specializes_current (hroot : prop (metric G) ((I ++ R).map lift) ≠ 0) :
    Specializes (prop (metric G) (I.map lift) *
        (prop (metric G) ((I ++ R).map lift) * curr (metric G) ((I ++ R).map lift)))
      (numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((I.sum :: R).map atZero)) := by
  have hn : ((I ++ R).map lift).length ≠ 1 := by simp; omega
  rw [curr_of_length_ne_one _ hn, mul_div_cancel₀ _ hroot]
  have := specializes_neg (cut_specializes G I R hI hI3 hR hR2 hpos U hU hcut)
  simpa using this

end Main

/-! ### E. The momentum dictionary of the lower words and the general (non-prefix) interval -/

section Interval

variable {V : Type*} [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K)

omit [Fintype ι] [DecidableEq ι] in
/-- **Cyclic rotation of the actual numerator** (iterated `CayleyReroot.numer_reroot`): moving the
legs `a :: L₁` past the amputated root. -/
theorem numer_rotate : ∀ (L₁ : List V) (a : V) (w' : List V), (a :: L₁ ++ w').length % 2 = 1 →
    numer B (a :: L₁ ++ w') = numer B (w' ++ [-(a :: L₁ ++ w').sum] ++ (a :: L₁).dropLast)
  | [], a, w', h => by
    simp only [List.dropLast_singleton, List.append_nil]
    exact CayleyReroot.numer_reroot B a w' (by simp at h; omega)
  | b :: L₂, a, w', h => by
    have h1 : (b :: L₂ ++ w').length % 2 = 0 := by
      simp only [List.length_append, List.length_cons] at h ⊢
      omega
    have hre := CayleyReroot.numer_reroot B a (b :: L₂ ++ w') h1
    have h2 : (b :: L₂ ++ (w' ++ [-(a :: (b :: L₂ ++ w')).sum])).length % 2 = 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
    have hrec := numer_rotate L₂ b (w' ++ [-(a :: (b :: L₂ ++ w')).sum]) h2
    have hr : -(b :: L₂ ++ (w' ++ [-(a :: (b :: L₂ ++ w')).sum])).sum = a := by
      simp only [List.sum_cons, List.sum_append, List.sum_nil]
      abel
    rw [hr] at hrec
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b L₂)]
    simp only [List.cons_append, List.append_assoc, List.sum_cons,
      List.nil_append] at hre hrec ⊢
    rw [hre, hrec]

omit [Fintype ι] [DecidableEq ι] in
theorem lift_neg (v : ι → PowerSeries K) : lift (-v) = -lift v := by
  funext i; simp [lift]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_neg (v : ι → PowerSeries K) : atZero (-v) = -atZero v := by
  funext i; simp [atZero]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_add (u v : ι → PowerSeries K) : atZero (u + v) = atZero u + atZero v := by
  funext i; simp [atZero]

omit [Fintype ι] [DecidableEq ι] in
/-- The endpoint of the contracted word: the channel leaf is the endpoint channel momentum. -/
theorem contracted_atZero (I R : List (ι → PowerSeries K)) :
    (I.sum :: R).map atZero = (I.map atZero).sum :: R.map atZero := by
  rw [List.map_cons, zero_sum]

variable (G : Matrix ι ι K)

/-- **The prefix cut with the endpoint words written out**: `s_I · numer(I ++ R)` specializes to
`− numer(I₀) · numer((Σ I₀) :: R₀)` with `I₀, R₀` the endpoint momenta. -/
theorem cut_specializes' (I R : List (ι → PowerSeries K))
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hR : R.length % 2 = 0) (hR2 : 2 ≤ R.length)
    (hpos : PosGood G I R) (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) :
    Specializes (prop (metric G) (I.map lift) * numer (metric G) ((I ++ R).map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((I.map atZero).sum :: R.map atZero)) := by
  rw [← contracted_atZero]
  exact cut_specializes G I R hI hI3 hR hR2 hpos U hU hcut

/-- The rotated word of `a :: L₁ ++ I ++ R` bringing the interval `I` to the front. -/
def rotated (a : ι → PowerSeries K) (L₁ I R : List (ι → PowerSeries K)) : List (ι → PowerSeries K) :=
  R ++ [-(a :: L₁ ++ I ++ R).sum] ++ (a :: L₁).dropLast

omit [Fintype ι] [DecidableEq ι] in
theorem length_rotated (a : ι → PowerSeries K) (L₁ I R : List (ι → PowerSeries K)) :
    (rotated a L₁ I R).length = R.length + 1 + L₁.length := by
  simp [rotated]; omega

omit [Fintype ι] [DecidableEq ι] in
theorem lift_rotated (a : ι → PowerSeries K) (L₁ I R : List (ι → PowerSeries K)) :
    (rotated a L₁ I R).map lift =
      R.map lift ++ [-(lift a :: L₁.map lift ++ (I.map lift ++ R.map lift)).sum] ++
        (lift a :: L₁.map lift).dropLast := by
  simp only [rotated, List.map_append, List.map_cons, List.map_nil, List.map_dropLast, lift_neg,
    ← lift_sum, List.cons_append, List.append_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem atZero_rotated (a : ι → PowerSeries K) (L₁ I R : List (ι → PowerSeries K)) :
    (rotated a L₁ I R).map atZero =
      R.map atZero ++ [-(atZero a :: L₁.map atZero ++ ((I.map atZero).sum :: R.map atZero)).sum] ++
        (atZero a :: L₁.map atZero).dropLast := by
  simp only [rotated, List.map_append, List.map_cons, List.map_nil, List.map_dropLast, atZero_neg,
    List.cons_append, List.append_assoc, List.sum_cons, List.sum_append, atZero_add, ← zero_sum]

/-- **The single physical cut of a general (non-prefix) interval.** For `w = a :: L₁ ++ I ++ R`
(`I` at a positive position), the actual numerator is rotated (`numer_rotate`) so that `I` becomes
a prefix; the regularity hypothesis `hpos` refers to the proper odd positional intervals of the
rotated word `I ++ R ++ [−Σ w] ++ (a :: L₁).dropLast`, i.e. to the proper odd cyclic intervals of
the conserved word other than `I`. The right lower factor is the actual numerator of the original
word with `I` contracted to its channel momentum, at the endpoint. -/
theorem cut_specializes_interval (a : ι → PowerSeries K) (L₁ I R : List (ι → PowerSeries K))
    (hI : I.length % 2 = 1) (hI3 : 3 ≤ I.length) (hw : (a :: L₁ ++ I ++ R).length % 2 = 1)
    (hpos : PosGood G I (rotated a L₁ I R))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G I.sum I.sum = PowerSeries.X * U) :
    Specializes (prop (metric G) (I.map lift) * numer (metric G) ((a :: L₁ ++ I ++ R).map lift))
      (-numer (Matrix.toBilin' G) (I.map atZero) *
        numer (Matrix.toBilin' G) ((a :: L₁ ++ [I.sum] ++ R).map atZero)) := by
  have hw' := hw
  simp only [List.length_append, List.length_cons] at hw'
  have hRl : (rotated a L₁ I R).length % 2 = 0 := by rw [length_rotated]; omega
  have hR2 : 2 ≤ (rotated a L₁ I R).length := by rw [length_rotated]; omega
  -- rotate the lifted word
  have hrot : numer (metric G) ((a :: L₁ ++ I ++ R).map lift) =
      numer (metric G) ((I ++ rotated a L₁ I R).map lift) := by
    have hL : (a :: L₁ ++ I ++ R).map lift = lift a :: L₁.map lift ++ (I.map lift ++ R.map lift) := by
      simp
    rw [hL, numer_rotate (metric G) (L₁.map lift) (lift a) (I.map lift ++ R.map lift)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega),
      List.map_append, lift_rotated]
    simp only [List.append_assoc]
  rw [hrot]
  have hmain := cut_specializes' G I (rotated a L₁ I R) hI hI3 hRl hR2 hpos U hU hcut
  -- rotate the endpoint right factor back
  have hback : numer (Matrix.toBilin' G) ((I.map atZero).sum :: (rotated a L₁ I R).map atZero) =
      numer (Matrix.toBilin' G) ((a :: L₁ ++ [I.sum] ++ R).map atZero) := by
    have hL : (a :: L₁ ++ [I.sum] ++ R).map atZero =
        atZero a :: L₁.map atZero ++ ((I.map atZero).sum :: R.map atZero) := by
      simp [zero_sum]
    rw [hL, numer_rotate (Matrix.toBilin' G) (L₁.map atZero) (atZero a)
      ((I.map atZero).sum :: R.map atZero)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega), atZero_rotated]
    simp only [List.cons_append, List.append_assoc]
  rw [hback] at hmain
  exact hmain

end Interval

end

end YMEYM.CayleyPoleFactorization
