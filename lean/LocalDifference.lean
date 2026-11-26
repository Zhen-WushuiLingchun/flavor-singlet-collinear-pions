import YMEYM.HiddenZerosFrozen
import Mathlib.Data.List.Prime

set_option autoImplicit false
universe u

namespace PionProjection.HiddenZeros

open scoped nonZeroDivisors

theorem local_difference : LocalDifferenceContract := by
  intro R _ _ _ c z hpair hclear hlen
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z
  have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  obtain ⟨d, n, g, hdrel, hgd, hgn⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (b : R) hb a
  have hg : g ≠ 0 := by
    intro hzero
    exact hb (by rw [← hgd, hzero, zero_mul])
  have hd : d ≠ 0 := by
    intro hzero
    exact hb (by rw [← hgd, hzero, mul_zero])
  let F := FractionRing R
  let φ := algebraMap R F
  have hφinj : Function.Injective φ := IsFractionRing.injective R F
  have hφg : φ g ≠ 0 := by simpa [φ, map_ne_zero_iff _ hφinj] using hg
  have heq : z * φ d = φ n := by
    apply mul_left_cancel₀ hφg
    calc
      φ g * (z * φ d) = z * φ (g * d) := by rw [map_mul, mul_left_comm]
      _ = φ (g * n) := by simpa only [hgd, hgn] using hab
      _ = φ g * φ n := map_mul _ _ _
  have hdclear : ∀ k < c.length, d ∣ (c.eraseIdx k).prod := by
    intro k hk
    obtain ⟨A, hA⟩ := hclear k hk
    apply hdrel.dvd_of_dvd_mul_right
    refine ⟨A, hφinj ?_⟩
    calc
      φ ((c.eraseIdx k).prod * n) = φ (c.eraseIdx k).prod * (z * φ d) := by rw [map_mul, heq]
      _ = φ (d * A) := by rw [← mul_assoc, hA, map_mul, mul_comm (φ A)]
  have hunit : IsUnit d := by
    by_contra hnonunit
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnonunit hd
    have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    obtain ⟨v, hv, hpv⟩ := hp'.dvd_prod_iff.mp (hpd.trans (hdclear 0 (by omega)))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_eraseIdx hv)
    obtain ⟨w, hw, hpw⟩ := hp'.dvd_prod_iff.mp (hpd.trans (hdclear j hj))
    obtain ⟨k, hk, hkj, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hw
    have hrel : IsRelPrime (c.get ⟨j, hj⟩) (c.get ⟨k, hk⟩) := by
      rcases lt_or_gt_of_ne hkj with h | h
      · exact (List.pairwise_iff_get.mp hpair ⟨k, hk⟩ ⟨j, hj⟩ h).symm
      · exact List.pairwise_iff_get.mp hpair ⟨j, hj⟩ ⟨k, hk⟩ h
    exact hp'.not_isUnit (hrel hpv hpw)
  obtain ⟨e, he⟩ : d ∣ n := hunit.dvd
  refine ⟨e, mul_right_cancel₀ (show φ d ≠ 0 by simpa [φ, map_ne_zero_iff _ hφinj] using hd) ?_⟩
  calc
    z * φ d = φ n := heq
    _ = φ e * φ d := by rw [he, map_mul, mul_comm]

end PionProjection.HiddenZeros
