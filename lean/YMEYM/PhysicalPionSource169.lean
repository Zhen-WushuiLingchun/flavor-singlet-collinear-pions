import YMEYM.ActualPionSourceLimit166
import YMEYM.PionRemainingDomain168

set_option autoImplicit false
namespace YMEYM.PhysicalPionSource169
noncomputable section
open CayleyTrees CayleySoftRegular CayleyPairingSpecialization
open DiskKernelRows DiskPeriodBG DiskActualPeriodSpecialization
open PhysicalMassDictionary160
variable {K V W : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module (LaurentSeries K) W]

omit [CharZero K] in
/-- Null conserved paths force the zero hard root at a pion endpoint. -/
theorem endpoint_hard_root_zero
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W) (n : ℕ)
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hx : p 1 = 0) (hP : D P P = 0)
    (hc : q 1 + ((hardLabels n).map q).sum + P = 0) :
    CayleyTrees.prop B ((hardLabels n).map p) = 0 := by
  have hsum : ((1 :: hardLabels n).map q).sum = -P := by
    simp only [List.map_cons, List.sum_cons]
    exact eq_neg_of_add_eq_zero_left hc
  have h := pairing_sum_specializes B D p q hp
    (1 :: hardLabels n) (1 :: hardLabels n)
  rw [hsum] at h
  simp only [map_neg, LinearMap.neg_apply, neg_neg, hP,
    List.map_cons, List.sum_cons, hx, zero_add] at h
  exact (CayleyPairingSpecialization.specializes_unique h specializes_zero)

omit [CharZero K] in
/-- Actual noncut endpoint masses imply the physical hard odd-word domain. -/
theorem proper_odd_of_noncut
    (B : LinearMap.BilinForm K V) (p : ℕ → V) (n : ℕ)
    (hs : ∀ u v, B u v = B v u)
    (hnull : ∀ i ∈ hardLabels n, B (p i) (p i) = 0)
    (hother : ∀ r ∈ columns n, ∀ T : List ℕ,
      T.Sublist (r ++ [n-1]) → 2 ≤ T.length →
      T.length < (r ++ [n-1]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    ∀ T : List V, T.Subperm ((hardLabels n).map p) →
      3 ≤ T.length → T.length < (hardLabels n).length → T.length % 2 = 1 →
      CayleyTrees.prop B T ≠ 0 := by
  intro T hT h3 hlt _
  obtain ⟨E,hTE,hE⟩ := hT
  obtain ⟨L,hL,hmap⟩ := List.sublist_map_iff.mp hE
  have hperm : T.Perm (L.map p) := by simpa [hmap] using hTE.symm
  have hlen := hperm.length_eq
  simp only [List.length_map] at hlen
  have hmem : hardLabels n ∈ columns n := List.mem_permutations'.mpr (List.Perm.refl _)
  have hmass := hother (hardLabels n) hmem L
    (hL.trans (List.sublist_append_left _ _)) (by omega)
    (by simp only [List.length_append,List.length_singleton]; omega)
    (by intro h; have := h.length_eq; omega)
  rw [mass_pairTable B p hs L (fun i hi => hnull i (hL.subset hi))] at hmass
  simpa only [CayleyTrees.prop, total, hperm.sum_eq] using hmass

/-- The actual first-pion disk source specializes to zero on the explicit
noncut physical channel domain. Root and endpoint null conditions are derived
from the conserving null path rather than supplied separately. -/
theorem actual_source_zero
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W) (n : ℕ)
    (hn : 6 ≤ n) (he : Even n)
    (hB : ∀ u v, B u v = B v u) (hD : ∀ u v, D u v = D v u)
    (hp : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hx : p 1 = 0)
    (hqnull : ∀ i ∈ 1 :: hardLabels n, D (q i) (q i) = 0)
    (hP : D P P = 0)
    (hc : q 1 + ((hardLabels n).map q).sum + P = 0)
    (hne : D (q 1) P ≠ 0) (hqa : q (n-1) = (1/2 : LaurentSeries K) • P)
    (hother : ∀ r ∈ columns n, ∀ T : List ℕ,
      T.Sublist (r ++ [n-1]) → 2 ≤ T.length →
      T.length < (r ++ [n-1]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    Specializes
      (DiskSource.diskSource D q P n
        (actualPeriod (LaurentSeries K) n (DiskSource.mandelstam D q P n))) (0 : K) := by
  have hnull : ∀ i ∈ hardLabels n, B (p i) (p i) = 0 := by
    intro i hi
    have h := hp i i
    rw [hqnull i (List.mem_cons_of_mem 1 hi)] at h
    exact CayleyPairingSpecialization.specializes_unique h specializes_zero
  have ha : B (p (n-1)) (p (n-1)) = 0 := by
    have h := hp (n-1) (n-1)
    simp only [hqa, map_smul, LinearMap.smul_apply, smul_eq_mul, hP, mul_zero] at h
    exact CayleyPairingSpecialization.specializes_unique h specializes_zero
  have hnullall : ∀ i ∈ hardLabels n ++ [n-1], B (p i) (p i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hnull i hi
    · simpa only [List.mem_singleton.mp hi] using ha
  exact ActualPionSourceLimit166.actual_source_zero B D p q P n hn he hB hp hx hnull ha
    (endpoint_hard_root_zero B D p q P n hp hx hP hc)
    (proper_odd_of_noncut B p n hB hnull hother)
    (PionRemainingDomain168.remaining_columns B p n he hn hB hx hnullall hother)
    hD (hqnull 1 List.mem_cons_self) hP hc hne hqa

end
end YMEYM.PhysicalPionSource169
