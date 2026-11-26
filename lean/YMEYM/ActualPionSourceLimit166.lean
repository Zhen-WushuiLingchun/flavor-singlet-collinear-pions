import YMEYM.CayleyBoundarySpecialization159
import YMEYM.CayleyPionLimit
import YMEYM.PhysicalCayleyBoundary163

set_option autoImplicit false
namespace YMEYM.ActualPionSourceLimit166
noncomputable section
open CayleyTrees CayleySoftRegular CayleyRemainderSpecialization
open DiskKernelRows DiskPionWeightedLimit DiskActualPeriodSpecialization
variable {K V W : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module (LaurentSeries K) W]

/-- Conservation on the actual path transports the parent pairing, even
though the endpoint first hard pion is zero. -/
theorem mandelstam_specializes_of_conservation
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W) (n : ℕ)
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hx : p 1 = 0)
    (hc : q 1 + ((hardLabels n).map q).sum + P = 0) (i j : ℕ) :
    Specializes (DiskSource.mandelstam D q P n i j)
      (DiskSource.mandelstam B p (-((hardLabels n).map p).sum) n i j) := by
  have hP : -((1 :: hardLabels n).map q).sum = P := by
    simp only [List.map_cons, List.sum_cons]
    exact (eq_neg_of_add_eq_zero_right hc).symm
  have hQ : -((1 :: hardLabels n).map p).sum = -((hardLabels n).map p).sum := by
    simp only [List.map_cons, List.sum_cons, hx, zero_add]
  have h := CayleyBoundarySpecialization159.mandelstam_specializes_of_pairings
    B D p q hp (1 :: hardLabels n) n i j
  rwa [hP,hQ] at h

/-- The complete actual polynomial-period disk source has the half-column
limit on every conserving path satisfying the explicit remaining-channel
conditions of 055. No period or weighted-zero hypothesis is supplied. -/
theorem actual_source_limit
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W) (n : ℕ)
    (hn : 6 ≤ n) (he : Even n)
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hx : p 1 = 0)
    (hnull : ∀ i ∈ hardLabels n, B (p i) (p i) = 0)
    (ha : B (p (n-1)) (p (n-1)) = 0)
    (hreg : ∀ r ∈ columns n, RemainingChannels B p (1 :: (r ++ [n-1])))
    (hl : ∀ r ∈ columns n, ProperChannels B p r)
    (hs : ∀ u v, D u v = D v u)
    (hqx : D (q 1) (q 1) = 0) (hP : D P P = 0)
    (hc : q 1 + ((hardLabels n).map q).sum + P = 0)
    (hne : D (q 1) P ≠ 0) (hqa : q (n-1) = (1/2 : LaurentSeries K) • P) :
    Specializes
      (DiskSource.diskSource D q P n
        (actualPeriod (LaurentSeries K) n (DiskSource.mandelstam D q P n)))
      (weightedLower n (DiskSource.mandelstam B p (-((hardLabels n).map p).sum) n)
        (actualPeriod K n (DiskSource.mandelstam B p (-((hardLabels n).map p).sum) n))
        (fun r => CayleyTrees.numer B (r.map p))) := by
  have hpair := mandelstam_specializes_of_conservation B D p q P n hp hx hc
  have hcols : ∀ r ∈ columns n, Specializes (DiskSource.Cvec D q P n r)
      ((1/2 : K) * CayleyTrees.numer B (r.map p)) := by
    intro r hr
    apply CayleyPionLimit.Cvec_specializes_half B D p q P hp n hn he r hr hx
    · intro i hi
      exact hnull i ((List.mem_permutations'.mp hr).mem_iff.mp hi)
    · exact ha
    · exact hreg r hr
    · exact hl r hr
    · exact hs
    · exact hqx
    · exact hP
    · exact hc
    · exact hne
    · exact hqa
  have h := DiskShiftFamily.diskSourceCanonical_specializes n _ _ _ _ _ _ hpair
    (fun r _ t _ => actual_period_specializes n _ _ hpair r t) hcols
  rw [half_normalization] at h
  exact h

/-- The actual disk source has zero first-pion boundary on the explicit
055 channel domain. The lower weighted identity is proved in 163. -/
theorem actual_source_zero
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W) (n : ℕ)
    (hn : 6 ≤ n) (he : Even n)
    (hB : ∀ u v, B u v = B v u)
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hx : p 1 = 0)
    (hnull : ∀ i ∈ hardLabels n, B (p i) (p i) = 0)
    (ha : B (p (n-1)) (p (n-1)) = 0)
    (hroot : CayleyTrees.prop B ((hardLabels n).map p) = 0)
    (hodd : ∀ T : List V, T.Subperm ((hardLabels n).map p) →
      3 ≤ T.length → T.length < (hardLabels n).length → T.length % 2 = 1 →
      CayleyTrees.prop B T ≠ 0)
    (hreg : ∀ r ∈ columns n, RemainingChannels B p (1 :: (r ++ [n-1])))
    (hs : ∀ u v, D u v = D v u)
    (hqx : D (q 1) (q 1) = 0) (hP : D P P = 0)
    (hc : q 1 + ((hardLabels n).map q).sum + P = 0)
    (hne : D (q 1) P ≠ 0) (hqa : q (n-1) = (1/2 : LaurentSeries K) • P) :
    Specializes
      (DiskSource.diskSource D q P n
        (actualPeriod (LaurentSeries K) n (DiskSource.mandelstam D q P n)))
      (0 : K) := by
  have hl : ∀ r ∈ columns n, ProperChannels B p r := by
    intro r hr c hc h3 ho hlt
    have hrp := List.mem_permutations'.mp hr
    obtain ⟨d, hd, hsub⟩ := hc.subperm.trans hrp.subperm
    apply hodd (c.map p)
    · exact ⟨d.map p, hd.map p, hsub.map p⟩
    · simpa using h3
    · simpa only [List.length_map, ← hrp.length_eq] using hlt
    · simpa using ho
  have h := actual_source_limit B D p q P n hn he hp hx hnull ha hreg hl
    hs hqx hP hc hne hqa
  rw [PhysicalCayleyBoundary163.actual_cayley_weighted_zero
    B p n he hn hB hx hnull hroot hodd] at h
  exact h

end
end YMEYM.ActualPionSourceLimit166
