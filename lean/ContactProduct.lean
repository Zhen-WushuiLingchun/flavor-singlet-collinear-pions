import ContactRegular
import ContactShell

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open MvPolynomial YMEYM.LinearDivisorCriterion255
open scoped BigOperators

/-- Given the charge-only quartic reduction, the skinny tests force all linear charge factors. -/
theorem contact_product_of_bulk_quartic (hquartic : BulkQuarticContract) : ContactProductContract := by
  intro r Δ hr he hd hbulk hskinny
  have h3 : 3 ≤ r := by omega
  obtain ⟨coeff, hc⟩ := hquartic r Δ hr he hd hbulk
  have hdep (x y : Pair r → ℚ)
      (hxy : ∀ i, MvPolynomial.eval x (chargePoly r i) = MvPolynomial.eval y (chargePoly r i)) :
      MvPolynomial.eval x Δ = MvPolynomial.eval y Δ := by
    simp only [hc, map_sum, map_mul, eval_C, map_prod, hxy]
  have hdvd (i : Fin r) : chargePoly r i ∣ Δ := by
    apply dvd_of_vanish_on_hyperplane _ _ (chargePoly_linear r i).1 (chargePoly_linear r i).2
      (chargePoly_ne_zero h3 i)
    intro x hx
    let v (j : Fin r) := charge r (shellRealize r x) j
    have hi : v i = 0 := by
      simpa only [v, ← shellRealize_charge, MvPolynomial.aeval_eq_eval] using hx
    have hv : ∑ j, v j = 0 := by
      change ∑ j, charge r (shellRealize r x) j = 0
      rw [charge_sum_eq_virtuality, shellRealize_virtuality r h3 x, mul_zero]
    obtain ⟨s, hs, hsv, hzero, hcharge⟩ := exists_zero_row_of_charge i v hr hi hv
    obtain ⟨t, ht, hrows, hfix⟩ := exists_regular_same_charge s {i} he (by simp) hs hsv
    have hnew (j : Fin r) : charge r t j = v j := (hrows j).trans (hcharge j)
    let y (e : Pair r) := t e.val.1 e.val.2
    have htable : shellRealize r y = t := shellRealize_from_table r h3 t ht.1 ht.2.1
    have hy : MvPolynomial.eval y Δ = 0 := by
      exact hskinny t i ht ⟨(hnew i).trans hi, fun j _ _ => (hfix i (by simp) j).trans (hzero j)⟩
    have heq : MvPolynomial.eval x Δ = MvPolynomial.eval y Δ := by
      apply hdep x y
      intro j
      rw [shellRealize_charge, shellRealize_charge, htable, hnew]
    simpa [MvPolynomial.aeval_eq_eval] using heq.trans hy
  have h := prod_pow_dvd (Finset.univ : Finset (Fin r)) (chargePoly r) (fun _ => 1) Δ
    (fun i _ => (chargePoly_linear r i).1) (fun i _ => (chargePoly_linear r i).2)
    (fun i _ => chargePoly_ne_zero h3 i)
    (fun i _ j _ hij => chargePoly_ne_smul h3 i j hij)
    (fun i _ => by simp [hdvd i])
  simpa only [pow_one] using h

end PionProjection.HiddenZeros
