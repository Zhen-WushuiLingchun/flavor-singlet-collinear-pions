import ContactProduct
import SparseProducts

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open MvPolynomial SparseProducts
open scoped BigOperators

private theorem charge_sub {r : ℕ} (s t : Fin r → Fin r → ℚ) (i : Fin r) :
    charge r (s - t) i = charge r s i - charge r t i := by
  simp [charge, Finset.sum_sub_distrib]
  ring

/-- Polynomial vanishing at regular points holds throughout a fixed sparse charge fiber. -/
private theorem bulk_vanish_on_sparse {r : ℕ} (hr : 3 ≤ r) (he : r % 2 = 0)
    {p : ShellRing r} (hp : BulkVanishing r p) :
    VanishesSparse (Finset.univ : Finset (Fin r)) 4 (chargePoly r) p := by
  rintro x ⟨S, _, hSc, hS⟩
  let s := shellRealize r x
  have hs : IsTable r s := shellRealize_table r x
  have hvs : virtuality r s = 0 := shellRealize_virtuality r hr x
  obtain ⟨u, hu, hcharge, _, hchannels⟩ := exists_regular_all_channels s ∅ he (by simp) hs hvs
  let direction (e : Pair r) := (u - s) e.val.1 e.val.2
  let bad := Finset.univ.image (fun I : ChannelIndex r =>
    -(channel I.val s) / (channel I.val u - channel I.val s))
  apply line_vanish x direction p bad
  intro a hb
  let t := s + a • (u - s)
  have ht : IsTable r t :=
    ⟨by intro i j; simp [t, hs.1 i j, hu.1.1 i j], by intro i; simp [t, hs.2 i, hu.1.2 i]⟩
  have htcharge (i : Fin r) : charge r t i = charge r s i := by
    simp [t, charge_add, charge_smul, charge_sub, hcharge]
  have hvt : virtuality r t = 0 := by
    have h₁ := charge_sum_eq_virtuality r t
    have h₂ := charge_sum_eq_virtuality r s
    simp only [htcharge] at h₁
    linarith
  have hreg : Regular r t := by
    apply regular_of_channels t he
    intro I hI
    simp only [t, map_add, map_smul, smul_eq_mul, map_sub] at hI
    by_cases hz : channel I.val u - channel I.val s = 0
    · have hcs : channel I.val s = 0 := by simpa [hz] using hI
      exact hchannels I (by linarith)
    have heq : a = -(channel I.val s) / (channel I.val u - channel I.val s) :=
      (eq_div_iff hz).mpr (by linarith)
    apply hb
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  have hzero := hp t ⟨ht, hvt, hreg⟩ ⟨S, by omega, fun i hi => by
    rw [htcharge, ← shellRealize_charge]
    exact hS i (Finset.mem_univ i) hi⟩
  change MvPolynomial.eval (fun e => t e.val.1 e.val.2) p = 0 at hzero
  simpa [t, direction, s, shellRealize_free, smul_eq_mul] using hzero

private theorem balanced_charges (r : ℕ) (hr : 3 ≤ r) :
    BalancedOn (Finset.univ : Finset (Fin r)) (chargePoly r) := by
  refine ⟨?_, ?_⟩
  · apply MvPolynomial.funext
    intro x
    simp only [map_sum, shellRealize_charge, map_zero]
    rw [charge_sum_eq_virtuality, shellRealize_virtuality r hr x, mul_zero]
  · intro t hsum
    obtain ⟨s, htable, hvirt, hcharge⟩ := charge_map.{0}.2.2.1 r t hr hsum
    let x (e : Pair r) := s e.val.1 e.val.2
    refine ⟨x, fun i _ => ?_⟩
    rw [shellRealize_charge, shellRealize_from_table r hr s htable hvirt, hcharge]

theorem bulk_quartic : BulkQuarticContract := by
  intro r Δ hr he hd hbulk
  exact products_coeff (balanced_quartic_products Finset.univ (chargePoly r) Δ
    (fun i _ => chargePoly_linear r i) (balanced_charges r (by omega)) hd
    (bulk_vanish_on_sparse (by omega) he hbulk))

theorem contact_product : ContactProductContract := contact_product_of_bulk_quartic bulk_quartic

theorem contact_uniqueness : ContactUniquenessContract := contact_uniqueness_of_product contact_product

end PionProjection.HiddenZeros
