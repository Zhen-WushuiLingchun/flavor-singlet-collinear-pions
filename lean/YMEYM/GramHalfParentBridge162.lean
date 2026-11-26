import YMEYM.HalfParentTable157
import YMEYM.PhysicalMassDictionary160

set_option autoImplicit false
namespace YMEYM.GramHalfParentBridge162
noncomputable section
open DiskPeriodBG CayleyTrees HalfParentTable157 FiniteGramRealization158
open HalfParentGenericDeformation154 DiskAmputatedSine085
variable {K : Type*} [Field K] [CharZero K]

def modelTable (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ) : ℕ → ℕ → K :=
  DiskSource.mandelstam (metric H s) (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n

theorem canonical_pair (H : List ℕ) (s : ℕ → ℕ → K)
    (i j : ℕ) (hi : i ∈ H) (hj : j ∈ H) :
    canonical s i j = 2 * metric H s (letter H i) (letter H j) := by
  rw [metric_letter H s i j hi hj]
  by_cases hij : i = j
  · subst j
    simp [canonical]
  · simp only [canonical,hij,ite_false]
    field_simp

theorem halfPair_eq_metric (H : List ℕ) (s : ℕ → ℕ → K)
    (i : ℕ) (hi : i ∈ H) :
    halfPair H (canonical s) i = -metric H s (letter H i) (H.map (letter (K := K) H)).sum := by
  have he : (H.map (sp (canonical s) i)).sum =
      2 * metric H s (letter H i) (H.map (letter (K := K) H)).sum := by
    simp only [map_list_sum,List.map_map,Function.comp_def]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hh : sp (canonical s) i j = canonical s i j := by
      unfold sp
      split
      · rfl
      · exact canonical_symmetric s j i
    rw [hh,canonical_pair H s i j hi hj]
  unfold halfPair hardPairSum
  rw [he]
  field_simp

theorem modelTable_extended (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (hH : H.Nodup)
    (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2) (hroot : sA s H = 0)
    (i j : ℕ) (hi : i ∈ H++[n-1]) (hj : j ∈ H++[n-1]) :
    modelTable H s n i j = extendCanonical H (n-1) s i j := by
  have hp : metric H s (H.map (letter (K := K) H)).sum (H.map (letter (K := K) H)).sum = 0 := by
    have hh := prop_eq_mass H s H hH (fun _ hi => hi)
    exact hh.trans hroot
  have ha : ¬ (1 ≤ n-1 ∧ n-1 ≤ n-2) := by omega
  have hleg : DiskSource.endpointLegN K (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n (n-1) =
      (1/2 : K) • (-(H.map (letter (K := K) H)).sum) := by
    simp only [DiskSource.endpointLegN,ite_eq_right ha]; simp
  rcases List.mem_append.mp hi with hi | hi
  · have hi' : i ≠ n-1 := by have := hb i hi; omega
    have hli : DiskSource.endpointLegN K (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n i = letter H i := by
      simp [DiskSource.endpointLegN,hb i hi]
    rcases List.mem_append.mp hj with hj | hj
    · have hj' : j ≠ n-1 := by have := hb j hj; omega
      have hlj : DiskSource.endpointLegN K (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n j = letter H j := by
        simp [DiskSource.endpointLegN,hb j hj]
      simp only [modelTable,DiskSource.mandelstam,hli,hlj,extendCanonical,
        extend_hard H (n-1) (canonical s) i j hi' hj']
      exact (canonical_pair H s i j hi hj).symm
    · have hj' := List.mem_singleton.mp hj
      subst j
      simp only [modelTable,DiskSource.mandelstam,hli,hleg,extendCanonical,
        extend_anchor_right H (n-1) (canonical s) i hi',map_smul,smul_eq_mul,map_neg]
      rw [halfPair_eq_metric H s i hi]
      ring
  · have hi' := List.mem_singleton.mp hi
    subst i
    rcases List.mem_append.mp hj with hj | hj
    · have hj' : j ≠ n-1 := by have := hb j hj; omega
      have hlj : DiskSource.endpointLegN K (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n j = letter H j := by
        simp [DiskSource.endpointLegN,hb j hj]
      simp only [modelTable,DiskSource.mandelstam,hleg,hlj,extendCanonical,
        extend_anchor_left H (n-1) (canonical s) j hj',map_smul,LinearMap.smul_apply,
        smul_eq_mul,map_neg,LinearMap.neg_apply]
      rw [halfPair_eq_metric H s j hj,metric_symmetric H s ((H.map (letter (K := K) H)).sum) (letter H j)]
      ring
    · have hj' := List.mem_singleton.mp hj
      subst j
      simp only [modelTable,DiskSource.mandelstam,hleg,extendCanonical,
        extend_anchor_diagonal,map_smul,LinearMap.smul_apply,smul_eq_mul,
        map_neg,LinearMap.neg_apply,hp]; simp

theorem mass_modelTable (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (hH : H.Nodup)
    (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2) (hroot : sA s H = 0)
    (A : List ℕ) (hA : ∀ i ∈ A, i ∈ H++[n-1]) :
    sA (modelTable H s n) A = sA (extendCanonical H (n-1) s) A := by
  apply PhysicalMassDictionary160.mass_congr_on
  intro i hi j hj
  unfold sp
  split
  · exact modelTable_extended H s n hn hH hb hroot i j (hA i hi) (hA j hj)
  · exact modelTable_extended H s n hn hH hb hroot j i (hA j hj) (hA i hi)

theorem model_noncut_regular (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (hH : H.Nodup)
    (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2) (hroot : sA s H = 0)
    (hr : ProperRegular s H)
    (hh : ∀ U : List ℕ, U.Sublist H → 0 < U.length → U.length < H.length →
      (sA s U + sA s (complement H U))/2 ≠ 0)
    (r : List ℕ) (hp : r.Perm H) (T : List ℕ)
    (hT : T.Sublist (r++[n-1])) (hT2 : 2 ≤ T.length)
    (hlt : T.length < (r++[n-1]).length) (hc : ¬T.Perm r) :
    sA (modelTable H s n) T ≠ 0 := by
  have ha : n-1 ∉ H := by intro he; have := hb (n-1) he; omega
  rw [mass_modelTable H s n hn hH hb hroot T (fun i hi => by
    have hm := hT.subset hi
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (hp.mem_iff.mp hm)
    · exact List.mem_append_right _ hm)]
  exact noncut_regular_of_half_parent H (n-1) s hH ha hroot hr hh r hp T hT hT2 hlt hc

theorem model_right_root (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (hH : H.Nodup)
    (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2) (hroot : sA s H = 0) :
    sA (modelTable H s n) (H++[n-1]) = 0 := by
  rw [mass_modelTable H s n hn hH hb hroot (H++[n-1]) (fun _ hi => hi)]
  exact mass_extendCanonical_full_root H (n-1) s hH
    (fun he => by have := hb (n-1) he; omega) hroot

omit [CharZero K] in
theorem model_anchor_pair_zero (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (h1 : 1 ∉ H) (i : ℕ) : sp (modelTable H s n) 1 i = 0 := by
  have hleg : DiskSource.endpointLegN K (letter (K := K) H) (-(H.map (letter (K := K) H)).sum) n 1 = 0 := by
    simp [DiskSource.endpointLegN,show 1 ≤ n-2 by omega,letter,h1]
  unfold sp modelTable DiskSource.mandelstam
  split <;> simp only [hleg,map_zero,LinearMap.zero_apply,mul_zero]

theorem model_full_root (H : List ℕ) (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 3 ≤ n) (hH : H.Nodup) (h1 : 1 ∉ H)
    (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2) (hroot : sA s H = 0) :
    sA (modelTable H s n) (1::H++[n-1]) = 0 := by
  change sA (modelTable H s n) (1::(H++[n-1])) = 0
  rw [sA,model_right_root H s n hn hH hb hroot]
  simp only [model_anchor_pair_zero H s n hn h1,List.map_const',List.sum_replicate,
    nsmul_zero,add_zero]

end
end YMEYM.GramHalfParentBridge162

