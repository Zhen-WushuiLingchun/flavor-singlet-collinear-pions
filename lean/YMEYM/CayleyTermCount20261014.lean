import YMEYM.CayleyDensityContractions20261014
import YMEYM.JetFactorDegree20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyTermCount20261014.lean`.
Original SHA-256 `39c2724ece3caa0993a1cba9f5925d346d2bbc3dbdc314d9e48b04ba7307c3f2`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyTermCount20261014

open YMEYM.CayleyDensityContractions20261014

noncomputable section

variable {R A : Type*} [CommRing R]

def PolynomialCount {r : ℕ} (f : TensorPolynomial R A r) (d : ℕ) : Prop :=
  ∀ t∈f, t.factors.length=d

theorem count_nil (r d : ℕ) : PolynomialCount ([] : TensorPolynomial R A r) d := by
  intro t ht
  simp at ht

theorem count_append {r d : ℕ} {f h : TensorPolynomial R A r}
    (hf : PolynomialCount f d) (hh : PolynomialCount h d) : PolynomialCount (f++h) d := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hf t h
  · exact hh t h

theorem count_scale {r d : ℕ} (s : R) {f : TensorPolynomial R A r}
    (hf : PolynomialCount f d) : PolynomialCount (polynomialScale s f) d := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact hf u hu

theorem count_permute {r d : ℕ} (p : Fin r ≃ Fin r) {f : TensorPolynomial R A r}
    (hf : PolynomialCount f d) : PolynomialCount (polynomialPermute p f) d := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact hf u hu

theorem count_product {r s d e : ℕ} {f : TensorPolynomial R A r} {h : TensorPolynomial R A s}
    (hf : PolynomialCount f d) (hh : PolynomialCount h e) :
    PolynomialCount (polynomialProduct f h) (d+e) := by
  intro t ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  simp only [termProduct,List.length_append,hf u hu,hh v hv]

theorem count_sum {β : Type*} {r d : ℕ} (s : Finset β) (f : β → TensorPolynomial R A r)
    (hf : ∀ b∈s, PolynomialCount (f b) d) : PolynomialCount (polynomialSum s f) d := by
  intro t ht
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
  exact hf b (by simpa using hb) t ht

theorem count_constant (s : R) : PolynomialCount (constantPolynomial (A := A) s) 0 := by
  intro t ht
  have := List.mem_singleton.mp ht
  subst t
  rfl

theorem count_field (a : A) : PolynomialCount (fieldPolynomial (R := R) a) 1 := by
  intro t ht
  have := List.mem_singleton.mp ht
  subst t
  rfl

theorem count_first (a : A) : PolynomialCount (firstPolynomial (R := R) a) 1 := by
  intro t ht
  have := List.mem_singleton.mp ht
  subst t
  rfl

theorem count_second (a : A) : PolynomialCount (secondPolynomial (R := R) a) 1 := by
  intro t ht
  have := List.mem_singleton.mp ht
  subst t
  rfl

variable {c : Type*} [Fintype c]

def MatrixCount {r : ℕ} (f : MatrixTensorPolynomial R c r) (d : ℕ) : Prop :=
  ∀ a b, PolynomialCount (f a b) d

theorem matrix_count_zero (r d : ℕ) : MatrixCount (zeroMatrixPolynomial (R := R) (c := c) r) d :=
  fun _ _ => count_nil r d

theorem matrix_count_identity : MatrixCount (identityPolynomial (R := R) (c := c)) 0 :=
  fun _ _ => count_constant _

theorem matrix_count_pion : MatrixCount (pionPolynomial (R := R) (c := c)) 1 :=
  fun _ _ => count_field _

theorem matrix_count_first : MatrixCount (firstMatrixPolynomial (R := R) (c := c)) 1 :=
  fun _ _ => count_first _

theorem matrix_count_second : MatrixCount (secondMatrixPolynomial (R := R) (c := c)) 1 :=
  fun _ _ => count_second _

theorem matrix_count_scale {r d : ℕ} (s : R) {f : MatrixTensorPolynomial R c r}
    (hf : MatrixCount f d) : MatrixCount (matrixPolynomialScale s f) d :=
  fun a b => count_scale s (hf a b)

theorem matrix_count_add {r d : ℕ} {f h : MatrixTensorPolynomial R c r}
    (hf : MatrixCount f d) (hh : MatrixCount h d) : MatrixCount (matrixPolynomialAdd f h) d :=
  fun a b => count_append (hf a b) (hh a b)

theorem matrix_count_permute {r d : ℕ} (p : Fin r ≃ Fin r) {f : MatrixTensorPolynomial R c r}
    (hf : MatrixCount f d) : MatrixCount (matrixPolynomialPermute p f) d :=
  fun a b => count_permute p (hf a b)

theorem matrix_count_product {r s d e : ℕ} {f : MatrixTensorPolynomial R c r}
    {h : MatrixTensorPolynomial R c s} (hf : MatrixCount f d) (hh : MatrixCount h e) :
    MatrixCount (matrixPolynomialProduct f h) (d+e) := by
  intro a b
  exact count_sum Finset.univ _ (fun k _ => count_product (hf a k) (hh k b))

theorem matrix_count_sum {β : Type*} {r d : ℕ} (s : Finset β)
    (f : β → MatrixTensorPolynomial R c r) (hf : ∀ b∈s, MatrixCount (f b) d) :
    MatrixCount (matrixPolynomialSum s f) d :=
  fun a b => count_sum s _ (fun z hz => hf z hz a b)

theorem actual_pion_power_count (n : ℕ) : MatrixCount (pionPowerPolynomial (R := R) (c := c) n) n := by
  induction n with
  | zero => exact matrix_count_identity
  | succ n ih => exact matrix_count_product ih matrix_count_pion

theorem actual_power_response_count (n : ℕ) : MatrixCount (powerResponsePolynomial (R := R) (c := c) n) n := by
  induction n with
  | zero => exact matrix_count_zero 1 0
  | succ n ih =>
    exact matrix_count_add (matrix_count_product ih matrix_count_pion)
      (matrix_count_product (actual_pion_power_count n) matrix_count_first)

theorem actual_current_polynomial_count (ii : R) (n : ℕ) :
    MatrixCount (currentPolynomial (c := c) ii n) (n+1) := by
  apply matrix_count_sum
  intro kl hkl
  have hs := Finset.mem_antidiagonal.mp hkl
  have h := matrix_count_scale ((-ii)^kl.1*ii^kl.2)
    (matrix_count_product (matrix_count_product (actual_pion_power_count (R := R) (c := c) kl.1) matrix_count_first)
      (actual_pion_power_count (R := R) (c := c) kl.2))
  convert h using 1 <;> omega

theorem actual_full_current_count (ii : R) (n : ℕ) :
    MatrixCount (fullCurrentPolynomial (c := c) ii n) n := by
  cases n with
  | zero => exact matrix_count_zero 1 0
  | succ n => exact actual_current_polynomial_count ii n

theorem actual_derivative_current_count (ii : R) (n : ℕ) :
    MatrixCount (derivativeCurrentPolynomial (c := c) ii n) n := by
  cases n with
  | zero => exact matrix_count_zero 2 0
  | succ n =>
    apply matrix_count_sum
    intro kl hkl
    have hs := Finset.mem_antidiagonal.mp hkl
    apply matrix_count_scale
    apply matrix_count_add
    · apply matrix_count_add
      · convert matrix_count_product
          (matrix_count_product (actual_power_response_count kl.1) matrix_count_first)
          (actual_pion_power_count (R := R) (c := c) kl.2) using 1 <;> omega
      · convert matrix_count_product
          (matrix_count_product (actual_pion_power_count (R := R) (c := c) kl.1) matrix_count_second)
          (actual_pion_power_count (R := R) (c := c) kl.2) using 1 <;> omega
    · apply matrix_count_permute
      convert matrix_count_product
        (matrix_count_product (actual_pion_power_count (R := R) (c := c) kl.1) matrix_count_first)
        (actual_power_response_count kl.2) using 1 <;> omega

theorem actual_covariant_current_count (ii : R) (n : ℕ) :
    MatrixCount (covariantCurrentPolynomial (c := c) ii n) n := by
  apply matrix_count_add (actual_derivative_current_count ii n)
  apply matrix_count_scale
  apply matrix_count_sum
  intro kl hkl
  have hs := Finset.mem_antidiagonal.mp hkl
  apply matrix_count_add
  · convert matrix_count_product (actual_full_current_count ii kl.1) (actual_full_current_count ii kl.2)
      using 1 <;> omega
  · apply matrix_count_scale
    apply matrix_count_permute
    convert matrix_count_product (actual_full_current_count ii kl.1) (actual_full_current_count ii kl.2)
      using 1 <;> omega

theorem actual_tensor_series_count {r s : ℕ} (f : MatrixTensorSeries R c r) (h : MatrixTensorSeries R c s)
    (hf : ∀ k, MatrixCount (f k) k) (hh : ∀ k, MatrixCount (h k) k) (n : ℕ) :
    MatrixCount (tensorSeriesProduct f h n) n := by
  apply matrix_count_sum
  intro kl hkl
  have hs := Finset.mem_antidiagonal.mp hkl
  convert matrix_count_product (hf kl.1) (hh kl.2) using 1 <;> omega

theorem actual_jj_count (ii : R) (n : ℕ) : MatrixCount (jjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_full_current_count ii) (actual_full_current_count ii) n

theorem actual_dd_count (ii : R) (n : ℕ) : MatrixCount (ddSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_covariant_current_count ii) (actual_covariant_current_count ii) n

theorem actual_ddj_count (ii : R) (n : ℕ) : MatrixCount (ddjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_dd_count ii) (actual_full_current_count ii) n

theorem actual_ddjj_count (ii : R) (n : ℕ) : MatrixCount (ddjjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_ddj_count ii) (actual_full_current_count ii) n

theorem actual_jjj_count (ii : R) (n : ℕ) : MatrixCount (jjjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_jj_count ii) (actual_full_current_count ii) n

theorem actual_jjjj_count (ii : R) (n : ℕ) : MatrixCount (jjjjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_jjj_count ii) (actual_full_current_count ii) n

theorem actual_jjjjj_count (ii : R) (n : ℕ) : MatrixCount (jjjjjSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_jjjj_count ii) (actual_full_current_count ii) n

theorem actual_sixj_count (ii : R) (n : ℕ) : MatrixCount (sixJSeries (c := c) ii n) n :=
  actual_tensor_series_count _ _ (actual_jjjjj_count ii) (actual_full_current_count ii) n

end

end YMEYM.CayleyTermCount20261014

