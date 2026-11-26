import YMEYM.ActualCayleyWeightedBoundary161
import YMEYM.GramHalfParentBridge162

/-! The actual first-pion lower weighted boundary at a general physical
endpoint. A single 154 formal path supplies every intermediate regularity
condition; 158 realizes it as an actual Cayley Gram pairing, and 159 returns
the polynomial-period contraction to the given endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.PhysicalCayleyBoundary163

noncomputable section

open DiskKernelRows DiskPeriodBG DiskPionWeightedLimit
open DiskActualPeriodSpecialization DiskAmputatedSine085
open HalfParentGenericDeformation154 FiniteGramRealization158
open PhysicalMassDictionary160 GramHalfParentBridge162
open ActualCayleyWeightedBoundary161 CayleyBoundarySpecialization159
open BGRightCut140

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem subperm_map_any {α β : Type*} {A C : List α}
    (h : A.Subperm C) (f : α → β) : (A.map f).Subperm (C.map f) := by
  obtain ⟨D, hp, hs⟩ := h
  exact ⟨D.map f, hp.map f, hs.map f⟩

/-- The finite-support leg agrees with each leg accessed by the actual
029 equal-split source. The only extra endpoint label is 1, whose physical
vector is assumed zero. -/
theorem endpointLeg_supported_eq (n : ℕ) (H : List ℕ) (k : ℕ → V)
    (hH : H = hardLabels n) (hk1 : k 1 = 0) (i : ℕ) :
    DiskSource.endpointLegN K (supportedLeg H k)
      (-(H.map (supportedLeg H k)).sum) n i =
    DiskSource.endpointLegN K k (-(H.map k).sum) n i := by
  have hmap : H.map (supportedLeg H k) = H.map k :=
    supportedLeg_map H H k (fun _ hi => hi)
  rw [hmap]
  unfold DiskSource.endpointLegN
  by_cases hi : 1 ≤ i ∧ i ≤ n - 2
  · simp only [hi, ite_true]
    by_cases hi1 : i = 1
    · subst i
      have hno : 1 ∉ H := by
        rw [hH]
        simp only [hardLabels, List.mem_range'_1]
        omega
      simp [supportedLeg, hno, hk1]
    · have hm : i ∈ H := by
        rw [hH]
        simp only [hardLabels, List.mem_range'_1]
        omega
      simp [supportedLeg, hm]
  · simp only [hi, ite_false]

theorem mandelstam_supported_eq (B : V →ₗ[K] V →ₗ[K] K)
    (n : ℕ) (H : List ℕ) (k : ℕ → V)
    (hH : H = hardLabels n) (hk1 : k 1 = 0) :
    DiskSource.mandelstam B (supportedLeg H k)
      (-(H.map (supportedLeg H k)).sum) n =
    DiskSource.mandelstam B k (-(H.map k).sum) n := by
  funext i j
  unfold DiskSource.mandelstam
  rw [endpointLeg_supported_eq (K := K) n H k hH hk1 i,
    endpointLeg_supported_eq (K := K) n H k hH hk1 j]

/-- The actual lower Cayley numerator is annihilated by the actual
polynomial period at every physical zero-root pion endpoint. All proper odd
Cayley channels are regular; no even or half-parent channel exclusion is
assumed at the endpoint. -/
theorem actual_cayley_weighted_zero
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (n : ℕ)
    (hn : Even n) (hn6 : 6 ≤ n)
    (hsymm : ∀ v w, B v w = B w v)
    (hk1 : k 1 = 0)
    (hnull : ∀ i ∈ hardLabels n, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B ((hardLabels n).map k) = 0)
    (hodd : ∀ T : List V, T.Subperm ((hardLabels n).map k) →
      3 ≤ T.length → T.length < (hardLabels n).length → T.length % 2 = 1 →
      CayleyTrees.prop B T ≠ 0) :
    let H := hardLabels n
    let P := -(H.map k).sum
    let s := DiskSource.mandelstam B k P n
    weightedLower n s (actualPeriod K n s)
      (fun r => CayleyTrees.numer B (r.map k)) = 0 := by
  dsimp only
  let H := hardLabels n
  let P := -(H.map k).sum
  let s₀ := DiskSource.mandelstam B k P n
  have hnd : H.Nodup := List.nodup_range'
  have hlen : H.length = n - 3 := by simp [H, hardLabels]
  have h3 : 3 ≤ H.length := by omega
  have hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    have hm := List.mem_range'_1.mp hi
    omega
  have hno1 : 1 ∉ H := by
    intro h
    have hm := List.mem_range'_1.mp h
    omega
  have hroot : sA s₀ H = 0 := by
    rw [PhysicalMassDictionary160.mass_mandelstam_hard B k P hsymm n H hhard hnull]
    exact hprop
  obtain ⟨t, p, hp, he, hproot, hpregular, hphalf⟩ :=
    half_parent_regular_path_exists s₀ H hnd h3 hroot
  let sf := laurentTable p
  let q : ℕ → Label H → LaurentSeries K := letter H
  let D : (Label H → LaurentSeries K) →ₗ[LaurentSeries K]
      (Label H → LaurentSeries K) →ₗ[LaurentSeries K] LaurentSeries K :=
    metric H sf
  let Q : Label H → LaurentSeries K := -(H.map q).sum
  have hsymmD : ∀ v w, D v w = D w v := metric_symmetric H sf
  have hnullD : ∀ i ∈ H, D (q i) (q i) = 0 := by
    intro i _
    exact letter_null H sf i
  have hpropD : CayleyTrees.prop D (H.map q) = 0 := by
    rw [FiniteGramRealization158.prop_eq_mass H sf H hnd (fun _ hi => hi)]
    exact hproot
  have hoddD : ∀ T : List (Label H → LaurentSeries K),
      T.Subperm (H.map q) → 3 ≤ T.length → T.length < H.length →
      T.length % 2 = 1 → CayleyTrees.prop D T ≠ 0 :=
    PhysicalMassDictionary160.gram_proper_odd_words H sf hnd hpregular
  have hrightD : sA (DiskSource.mandelstam D q Q n) (H ++ [n-1]) = 0 := by
    exact GramHalfParentBridge162.model_right_root H sf n (by omega)
      hnd hhard hproot
  have hfullD : sA (DiskSource.mandelstam D q Q n)
      (1 :: H ++ [n-1]) = 0 := by
    exact GramHalfParentBridge162.model_full_root H sf n (by omega)
      hnd hno1 hhard hproot
  have hotherD : ∀ r ∈ columns n, ∀ T,
      T.Sublist (r ++ [n-1]) → 2 ≤ T.length →
      T.length < (r ++ [n-1]).length → ¬T.Perm r →
      sA (DiskSource.mandelstam D q Q n) T ≠ 0 := by
    intro r hr T hT hT2 hlt hc
    exact GramHalfParentBridge162.model_noncut_regular H sf n (by omega)
      hnd hhard hproot hpregular hphalf r
      (List.mem_permutations'.mp hr) T hT hT2 hlt hc
  have hupper : weightedLower n (DiskSource.mandelstam D q Q n)
      (actualPeriod (LaurentSeries K) n (DiskSource.mandelstam D q Q n))
      (fun r => CayleyTrees.numer D (r.map q)) = 0 :=
    ActualCayleyWeightedBoundary161.actual_cayley_weighted_zero_regular
      D q Q n hn hn6 hsymmD hnullD hpropD hoddD hfullD hrightD hotherD
  have hpairHard : ∀ i ∈ H, ∀ j ∈ H,
      sp (endpointTable p) i j = 2 * B (k i) (k j) := by
    intro i hi j hj
    rw [he]
    have hh := CayleyRowBCJ152.sp_mandelstam_hard B k P n i j hsymm
      (hhard i hi) (hhard j hj)
    simpa only [s₀, hsymm (k j) (k i)] using hh
  have hpair : ∀ i j,
      CayleySoftRegular.Specializes (D (q i) (q j))
        (B (supportedLeg H k i) (supportedLeg H k j)) :=
    FiniteGramRealization158.pair_specializes H p B k hnull hpairHard
  have hregSpec : ∀ r ∈ columns n,
      ActualCayleyKK148.ProperOddSubwords B (supportedLeg H k) r := by
    intro r hr T hT hT3 hTl hTo
    have hrp : r.Perm H := List.mem_permutations'.mp hr
    have hTH : T.Subperm H := hT.trans hrp.subperm
    have hTlen : T.length < H.length := by
      have hrlen := hrp.length_eq
      omega
    rw [supportedLeg_map H T k (fun i hi => hTH.subset hi)]
    exact hodd (T.map k) (subperm_map_any hTH k)
      (by simpa using hT3) (by simpa using hTlen) (by simpa using hTo)
  have hspec := CayleyBoundarySpecialization159.weighted_actual_specializes
    B D (supportedLeg H k) q hpair n hregSpec
  dsimp only at hspec
  have hupperSpec : CayleySoftRegular.Specializes
      (weightedLower n (DiskSource.mandelstam D q Q n)
        (actualPeriod (LaurentSeries K) n (DiskSource.mandelstam D q Q n))
        (fun r => CayleyTrees.numer D (r.map q))) (0 : K) := by
    rw [hupper]
    exact CayleySoftRegular.specializes_zero
  have hlower := BGRightCut140.specializes_unique hspec hupperSpec
  change weightedLower n
    (DiskSource.mandelstam B (supportedLeg H k)
      (-(H.map (supportedLeg H k)).sum) n)
    (actualPeriod K n
      (DiskSource.mandelstam B (supportedLeg H k)
        (-(H.map (supportedLeg H k)).sum) n))
    (fun r => CayleyTrees.numer B (r.map (supportedLeg H k))) = 0 at hlower
  rw [mandelstam_supported_eq (K := K) B n H k rfl hk1] at hlower
  have hnum : ∀ r ∈ columns n,
      CayleyTrees.numer B (r.map (supportedLeg H k)) =
        CayleyTrees.numer B (r.map k) := by
    intro r hr
    have hrp : r.Perm H := List.mem_permutations'.mp hr
    rw [supportedLeg_map H r k (fun i hi => hrp.mem_iff.mp hi)]
  have hcongr := ActualCayleyWeightedBoundary161.weighted_congr n s₀
    (actualPeriod K n s₀)
    (fun r => CayleyTrees.numer B (r.map (supportedLeg H k)))
    (fun r => CayleyTrees.numer B (r.map k)) hnum
  exact hcongr.symm.trans hlower

end
end YMEYM.PhysicalCayleyBoundary163
