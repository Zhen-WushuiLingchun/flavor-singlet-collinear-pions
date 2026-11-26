import YMEYM.ChiralSoftRegular
import YMEYM.CayleySingleSoft

/-!
# The actual NLSM Adler factor on a regular formal path

The hard and soft momenta may all depend on the expansion parameter. The
constant coefficient of the actual recursive numerator is proved to equal
its endpoint value. Combining this with the proved zero-soft recursion gives
an explicit first-order soft factor for every non-root position.

Only proper odd channels must be regular at the endpoint; the amputated root
may be null. Simultaneous collinear endpoints at which one of these channels
vanishes need a separate cancellation argument and are not covered here.
-/

namespace YMEYM.CayleySoftRegular

noncomputable section

open CayleyTrees ChiralSoftRegular

variable {K : Type*} [Field K]

/-- An actual power-series lift, with its constant coefficient specified. -/
def Specializes (x : LaurentSeries K) (y : K) : Prop :=
  ∃ A : PowerSeries K, inclusion A = x ∧ PowerSeries.constantCoeff A = y

theorem specializes_zero : Specializes (0:LaurentSeries K) (0:K) := ⟨0, by simp [inclusion]⟩

theorem specializes_one : Specializes (1:LaurentSeries K) (1:K) := ⟨1, by simp [inclusion]⟩

theorem specializes_add {x y : LaurentSeries K} {a b : K}
    (hx : Specializes x a) (hy : Specializes y b) : Specializes (x+y) (a+b) := by
  obtain ⟨A,hA,h0A⟩ := hx
  obtain ⟨B,hB,h0B⟩ := hy
  exact ⟨A+B, by simp [hA,hB,h0A,h0B]⟩

theorem specializes_mul {x y : LaurentSeries K} {a b : K}
    (hx : Specializes x a) (hy : Specializes y b) : Specializes (x*y) (a*b) := by
  obtain ⟨A,hA,h0A⟩ := hx
  obtain ⟨B,hB,h0B⟩ := hy
  exact ⟨A*B, by simp [hA,hB,h0A,h0B]⟩

theorem specializes_neg {x : LaurentSeries K} {a : K}
    (hx : Specializes x a) : Specializes (-x) (-a) := by
  obtain ⟨A,hA,h0A⟩ := hx
  exact ⟨-A, by simp [hA,h0A]⟩

theorem specializes_inv {x : LaurentSeries K} {a : K}
    (hx : Specializes x a) (ha : a ≠ 0) : Specializes x⁻¹ a⁻¹ := by
  obtain ⟨A,hA,h0A⟩ := hx
  have hA0 : PowerSeries.constantCoeff A ≠ 0 := h0A ▸ ha
  refine ⟨A⁻¹,?_,?_⟩
  · have hm : x*inclusion (A⁻¹)=1 := by
      rw [← hA, ← map_mul, PowerSeries.mul_inv_cancel A hA0, map_one]
    exact eq_inv_of_mul_eq_one_right hm
  · rw [PowerSeries.constantCoeff_inv, h0A]

theorem specializes_sum {α : Type*} (w : List α) (f : α → LaurentSeries K) (g : α → K)
    (h : ∀ a ∈ w, Specializes (f a) (g a)) : Specializes (w.map f).sum (w.map g).sum := by
  induction w with
  | nil => exact specializes_zero
  | cons a w ih =>
    exact specializes_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem specializes_prod {α : Type*} (w : List α) (f : α → LaurentSeries K) (g : α → K)
    (h : ∀ a ∈ w, Specializes (f a) (g a)) : Specializes (w.map f).prod (w.map g).prod := by
  induction w with
  | nil => exact specializes_one
  | cons a w ih =>
    exact specializes_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSum_zero (p : List (List (ι → PowerSeries K))) :
    oddSum (p.map (List.map atZero)) = atZero (oddSum p) := by
  rw [oddSum, oddSum, alt_map, ← List.map_flatten, zero_sum]

theorem prop_specializes (G : Matrix ι ι K) (w : List (ι → PowerSeries K)) :
    Specializes (prop (metric G) (w.map lift)) (prop (Matrix.toBilin' G) (w.map atZero)) := by
  refine ⟨seriesMetric G w.sum w.sum, (prop_lift G w).symm, ?_⟩
  simp only [prop, total, zero_sum, metric_zero]

theorem vertex_specializes (G : Matrix ι ι K) (p : List (List (ι → PowerSeries K))) :
    Specializes (vertex (metric G) (p.map (List.map lift)))
      (vertex (Matrix.toBilin' G) (p.map (List.map atZero))) := by
  refine ⟨(-1)^((p.length-1)/2)*seriesMetric G (oddSum p) (oddSum p), ?_, ?_⟩
  · simp only [vertex, List.length_map, oddSum_lift, metric_lift, map_mul, map_pow, map_neg, map_one]
  · simp only [vertex, List.length_map, oddSum_zero, map_mul, map_pow, map_neg, map_one, metric_zero]

theorem numerator_specializes_of_children (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hc : ∀ p ∈ oddSplits w, ∀ b ∈ p, Specializes
      (curr (metric G) (b.map lift)) (curr (Matrix.toBilin' G) (b.map atZero))) :
    Specializes (numer (metric G) (w.map lift)) (numer (Matrix.toBilin' G) (w.map atZero)) := by
  rw [numer_eq, numer_eq, oddSplits_map, oddSplits_map, List.map_map, List.map_map]
  apply specializes_sum
  intro p hp
  apply specializes_mul (vertex_specializes G p)
  simp only [List.map_map]
  exact specializes_prod p _ _ (hc p hp)

theorem current_specializes (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : RegularChannels G w w.length) :
    Specializes (curr (metric G) (w.map lift)) (curr (Matrix.toBilin' G) (w.map atZero)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length=1
    · rw [curr_eq, curr_eq, if_pos (by simpa using h1), if_pos (by simpa using h1)]
      exact specializes_one
    by_cases he : w.length%2=0
    · rw [curr_of_length_ne_one _ (by simpa using h1), curr_of_length_ne_one _ (by simpa using h1),
        numer_of_even _ (by simpa using he), numer_of_even _ (by simpa using he)]
      simpa using specializes_zero (K:=K)
    have hodd : Odd w.length := Nat.odd_iff.mpr (by omega)
    have h3 : 3 ≤ w.length := by omega
    have hnum : Specializes (numer (metric G) (w.map lift))
        (numer (Matrix.toBilin' G) (w.map atZero)) := by
      apply numerator_specializes_of_children G w
      intro p hp b hb
      apply ih b.length (by have := length_lt_of_mem_oddSplits hp hb; omega) b
      · intro c hc hc3 hcl hco
        apply hr c (hc.trans (CayleyDegree.block_sublist hp hb)) hc3
        · have := length_lt_of_mem_oddSplits hp hb
          omega
        · exact hco
      · rfl
    have hp : prop (Matrix.toBilin' G) (w.map atZero) ≠ 0 :=
      hr w (List.Sublist.refl w) h3 le_rfl hodd
    rw [curr_of_length_ne_one _ (by simpa using h1), curr_of_length_ne_one _ (by simpa using h1),
      div_eq_mul_inv, div_eq_mul_inv]
    exact specializes_mul (specializes_neg hnum) (specializes_inv (prop_specializes G w) hp)

/-- The amputated numerator specializes even when its root propagator vanishes. -/
theorem numerator_specializes (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : RegularChannels G w (w.length-2)) :
    Specializes (numer (metric G) (w.map lift)) (numer (Matrix.toBilin' G) (w.map atZero)) := by
  apply numerator_specializes_of_children G w
  intro p hp b hb
  apply current_specializes G b
  intro c hc h3 hcl hodd
  apply hr c (hc.trans (CayleyDegree.block_sublist hp hb)) h3
  · have := length_add_two_le_of_mem_oddSplits hp hb
    omega
  · exact hodd

theorem endpoint_interval_regular (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : RegularChannels G w (w.length-2)) (hodd : w.length%2=1) :
    CayleySingleSoft.Reg (Matrix.toBilin' G) (w.map atZero) := by
  intro b hb ho h3 hl
  obtain ⟨c,hc,rfl⟩ := List.sublist_map_iff.mp hb.sublist
  apply hr c hc (by simpa using h3)
  · simp only [List.length_map] at hl ho
    omega
  · exact Nat.odd_iff.mpr (by simpa using ho)

/-- A non-root soft position yields a first-order factor on any regular formal path. -/
theorem numerator_soft_order_one (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (i : ℕ) (hi : i < w.length) (hsoft : atZero w[i] = 0)
    (hnull : ∀ v ∈ w.map atZero, Matrix.toBilin' G v v = 0)
    (hr : RegularChannels G w (w.length-2)) (hodd : w.length%2=1)
    (hroot : prop (Matrix.toBilin' G) (w.map atZero) = 0) :
    ∃ A : PowerSeries K, numer (metric G) (w.map lift) = inclusion (PowerSeries.X*A) := by
  have hin : i < (w.map atZero).length := by simpa using hi
  have hs : (w.map atZero)[i] = 0 := by simpa using hsoft
  have hz := CayleySingleSoft.numer_soft_at (w.map atZero) i hin hs
    (fun v hv => hnull v (by
      rcases List.mem_append.mp hv with h | h
      · exact List.take_subset _ _ h
      · exact List.drop_subset _ _ h))
    (endpoint_interval_regular G w hr hodd) (by simpa using hodd)
  rw [hroot] at hz
  have hn : numer (Matrix.toBilin' G) (w.map atZero) = 0 := by
    split_ifs at hz <;> simpa using hz
  obtain ⟨A,hA,h0A⟩ := numerator_specializes G w hr
  have hdiv : (PowerSeries.X : PowerSeries K) ∣ A := PowerSeries.X_dvd_iff.mpr (h0A.trans hn)
  obtain ⟨Q,hQ⟩ := hdiv
  exact ⟨Q, by rw [← hA, hQ]⟩

/-- Physical endpoint conditions: null last root and conserved momenta imply the Adler factor. -/
theorem amplitude_soft_order_one (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (root : ι → PowerSeries K) (i : ℕ) (hi : i < w.length) (hsoft : atZero w[i] = 0)
    (hnull : ∀ v ∈ w.map atZero, Matrix.toBilin' G v v = 0)
    (hr : RegularChannels G w (w.length-2)) (hodd : w.length%2=1)
    (hroot : Matrix.toBilin' G (atZero root) (atZero root) = 0)
    (hcons : (w.map atZero).sum + atZero root = 0) :
    ∃ A : PowerSeries K, amplitude (metric G) ((w.map lift) ++ [lift root]) =
      inclusion (PowerSeries.X*A) := by
  have hp : prop (Matrix.toBilin' G) (w.map atZero) = 0 := by
    have hm : (w.map atZero).sum = -atZero root := eq_neg_of_add_eq_zero_left hcons
    simp [prop, total, hm, hroot]
  simpa only [amplitude, List.dropLast_concat] using
    numerator_soft_order_one G w i hi hsoft hnull hr hodd hp

end

end YMEYM.CayleySoftRegular
