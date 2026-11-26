import YMEYM.CayleyWordMatrix20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyCurrentWords20261014.lean`.
Original SHA-256 `cd79c1c5d97c037044b7864cdb610d24120a38bf969de55a7c851816d64fbff9`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyCurrentWords20261014

open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyWordMatrix20261014

noncomputable section

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

def pionPowerWords : ℕ → WordTensor R ι
  | 0 => identityWords
  | n+1 => wordProduct 0 (pionPowerWords n) pionWords

def powerResponseWords : ℕ → WordTensor R ι
  | 0 => fun _ => []
  | n+1 => wordAdd (wordProduct 1 (powerResponseWords n) pionWords)
      (wordProduct 0 (pionPowerWords n) firstWords)

def currentWords (ii : R) (n : ℕ) : WordTensor R ι :=
  wordSum (Finset.antidiagonal n) (fun kl => wordScale ((-ii)^kl.1*ii^kl.2)
    (wordProduct 1 (wordProduct 0 (pionPowerWords kl.1) firstWords) (pionPowerWords kl.2)))

def fullCurrentWords (ii : R) : ℕ → WordTensor R ι
  | 0 => fun _ => []
  | n+1 => currentWords ii n

def derivativeCurrentWords (ii : R) : ℕ → WordTensor R ι
  | 0 => fun _ => []
  | n+1 => wordSum (Finset.antidiagonal n) (fun kl => wordScale ((-ii)^kl.1*ii^kl.2)
      (wordAdd (wordAdd
        (wordProduct 2 (wordProduct 1 (powerResponseWords kl.1) firstWords) (pionPowerWords kl.2))
        (wordProduct 2 (wordProduct 0 (pionPowerWords kl.1) secondWords) (pionPowerWords kl.2)))
        (wordPermute swapTwo (wordProduct 1 (wordProduct 0 (pionPowerWords kl.1) firstWords)
          (powerResponseWords kl.2)))))

def covariantCurrentWords (ii : R) (n : ℕ) : WordTensor R ι :=
  wordAdd (derivativeCurrentWords ii n) (wordScale ii
    (wordSum (Finset.antidiagonal n) (fun kl => wordAdd
      (wordProduct 1 (fullCurrentWords ii kl.1) (fullCurrentWords ii kl.2))
      (wordScale (-1) (wordPermute swapTwo
        (wordProduct 1 (fullCurrentWords ii kl.1) (fullCurrentWords ii kl.2)))))))

def wordSeriesProduct (r : ℕ) (f h : ℕ → WordTensor R ι) (n : ℕ) : WordTensor R ι :=
  wordSum (Finset.antidiagonal n) (fun kl => wordProduct r (f kl.1) (h kl.2))

def jjWords (ii : R) := wordSeriesProduct 1 (fullCurrentWords (ι := ι) ii) (fullCurrentWords ii)

def ddWords (ii : R) := wordSeriesProduct 2 (covariantCurrentWords (ι := ι) ii) (covariantCurrentWords ii)

def ddjWords (ii : R) := wordSeriesProduct 4 (ddWords (ι := ι) ii) (fullCurrentWords ii)

def ddjjWords (ii : R) := wordSeriesProduct 5 (ddjWords (ι := ι) ii) (fullCurrentWords ii)

def jjjWords (ii : R) := wordSeriesProduct 2 (jjWords (ι := ι) ii) (fullCurrentWords ii)

def jjjjWords (ii : R) := wordSeriesProduct 3 (jjjWords (ι := ι) ii) (fullCurrentWords ii)

def jjjjjWords (ii : R) := wordSeriesProduct 4 (jjjjWords (ι := ι) ii) (fullCurrentWords ii)

def sixJWords (ii : R) := wordSeriesProduct 5 (jjjjjWords (ι := ι) ii) (fullCurrentWords ii)

theorem actual_pion_power_words (n : ℕ) :
    Represents (pionPowerPolynomial (R := R) (c := c) n) (pionPowerWords (ι := ι) n) := by
  induction n with
  | zero => exact represents_identity
  | succ n ih => exact represents_product ih represents_pion

theorem actual_power_response_words (n : ℕ) :
    Represents (powerResponsePolynomial (R := R) (c := c) n) (powerResponseWords (ι := ι) n) := by
  induction n with
  | zero => exact represents_zero 1
  | succ n ih =>
    exact represents_add (represents_product ih represents_pion)
      (represents_product (actual_pion_power_words n) represents_first)

theorem actual_current_words (ii : R) (n : ℕ) :
    Represents (currentPolynomial (c := c) ii n) (currentWords (ι := ι) ii n) := by
  apply represents_sum
  intro kl _
  exact represents_scale _ (represents_product
    (represents_product (actual_pion_power_words kl.1) represents_first) (actual_pion_power_words kl.2))

theorem actual_full_current_words (ii : R) (n : ℕ) :
    Represents (fullCurrentPolynomial (c := c) ii n) (fullCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => exact represents_zero 1
  | succ n => exact actual_current_words ii n

theorem actual_derivative_current_words (ii : R) (n : ℕ) :
    Represents (derivativeCurrentPolynomial (c := c) ii n) (derivativeCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => exact represents_zero 2
  | succ n =>
    apply represents_sum
    intro kl _
    apply represents_scale
    apply represents_add
    · apply represents_add
      · exact represents_product (represents_product (actual_power_response_words kl.1) represents_first)
          (actual_pion_power_words kl.2)
      · exact represents_product (represents_product (actual_pion_power_words kl.1) represents_second)
          (actual_pion_power_words kl.2)
    · exact represents_permute swapTwo (represents_product
        (represents_product (actual_pion_power_words kl.1) represents_first) (actual_power_response_words kl.2))

theorem actual_covariant_current_words (ii : R) (n : ℕ) :
    Represents (covariantCurrentPolynomial (c := c) ii n) (covariantCurrentWords (ι := ι) ii n) := by
  apply represents_add (actual_derivative_current_words ii n)
  apply represents_scale
  apply represents_sum
  intro kl _
  have hp := represents_product (actual_full_current_words (c := c) (ι := ι) ii kl.1)
    (actual_full_current_words ii kl.2)
  exact represents_add hp (represents_scale (-1) (represents_permute swapTwo hp))

theorem actual_series_product_words {r s : ℕ} (f : MatrixTensorSeries R c r) (h : MatrixTensorSeries R c s)
    (ff hh : ℕ → WordTensor R ι) (hf : ∀ n, Represents (f n) (ff n)) (hhyp : ∀ n, Represents (h n) (hh n))
    (n : ℕ) : Represents (tensorSeriesProduct f h n) (wordSeriesProduct r ff hh n) := by
  apply represents_sum
  intro kl _
  exact represents_product (hf kl.1) (hhyp kl.2)

theorem actual_jj_words (ii : R) (n : ℕ) : Represents (jjSeries (c := c) ii n) (jjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_full_current_words ii) (actual_full_current_words ii) n

theorem actual_dd_words (ii : R) (n : ℕ) : Represents (ddSeries (c := c) ii n) (ddWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_covariant_current_words ii) (actual_covariant_current_words ii) n

theorem actual_ddj_words (ii : R) (n : ℕ) : Represents (ddjSeries (c := c) ii n) (ddjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_dd_words ii) (actual_full_current_words ii) n

theorem actual_ddjj_words (ii : R) (n : ℕ) : Represents (ddjjSeries (c := c) ii n) (ddjjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_ddj_words ii) (actual_full_current_words ii) n

theorem actual_jjj_words (ii : R) (n : ℕ) : Represents (jjjSeries (c := c) ii n) (jjjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_jj_words ii) (actual_full_current_words ii) n

theorem actual_jjjj_words (ii : R) (n : ℕ) : Represents (jjjjSeries (c := c) ii n) (jjjjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_jjj_words ii) (actual_full_current_words ii) n

theorem actual_jjjjj_words (ii : R) (n : ℕ) : Represents (jjjjjSeries (c := c) ii n) (jjjjjWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_jjjj_words ii) (actual_full_current_words ii) n

theorem actual_sixj_words (ii : R) (n : ℕ) : Represents (sixJSeries (c := c) ii n) (sixJWords (ι := ι) ii n) :=
  actual_series_product_words _ _ _ _ (actual_jjjjj_words ii) (actual_full_current_words ii) n

end

end YMEYM.CayleyCurrentWords20261014

