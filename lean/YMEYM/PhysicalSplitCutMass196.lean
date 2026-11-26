import YMEYM.DiskSplitTable
import YMEYM.PhysicalMassDictionary160

/-! The actual split Mandelstam table, its null full word, and the marked
right-block mass in the original physical vector space. -/
set_option autoImplicit false

namespace YMEYM.PhysicalSplitCutMass196

open CayleyTrees DiskPeriodBG DiskKernelRows
open DiskSplitTable PhysicalMassDictionary160

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The physical split table is exactly the pair table of its explicit
split legs, at every ordered pair of labels. -/
theorem splitMandelstam_eq_pairTable
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n : ℕ) (c : K) :
    splitMandelstam B k P n c =
      pairTable B (splitLeg k P n c) := rfl

/-- Sorted-pair access used by the actual BG recursion has the same
physical pairing dictionary when `B` is symmetric. -/
theorem sp_splitMandelstam
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hSym : ∀ v w, B v w = B w v)
    (n : ℕ) (c : K) (i j : ℕ) :
    sp (splitMandelstam B k P n c) i j =
      2 * B (splitLeg k P n c i) (splitLeg k P n c j) := by
  rw [splitMandelstam_eq_pairTable]
  exact sp_pairTable B (splitLeg k P n c) hSym i j

variable [CharZero K]

private theorem hard_plus_split_mass
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hSym : ∀ v w, B v w = B w v)
    (n : ℕ) (hn : 4 ≤ n) (c : K) (A : List ℕ)
    (hA : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n - 2)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hPnull : B P P = 0) :
    sA (splitMandelstam B k P n c) (A ++ [n - 1]) =
      B (total (A.map k) + c • P) (total (A.map k) + c • P) := by
  let leg := splitLeg k P n c
  have hnull : ∀ i ∈ A ++ [n - 1], B (leg i) (leg i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hiA | hiLast
    · have hiRange := hA i hiA
      change B (splitLeg k P n c i) (splitLeg k P n c i) = 0
      rw [splitLeg_hard k P n hn c i hiRange.1 hiRange.2]
      exact hKnull i hiRange.1 hiRange.2
    · have he := List.mem_singleton.mp hiLast
      subst i
      change B (splitLeg k P n c (n - 1))
        (splitLeg k P n c (n - 1)) = 0
      rw [splitLeg_left k P n hn c]
      simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hPnull]
  have hmap : A.map leg = A.map k := by
    apply List.map_congr_left
    intro i hi
    exact splitLeg_hard k P n hn c i (hA i hi).1 (hA i hi).2
  have htotal : total ((A ++ [n - 1]).map leg) =
      total (A.map k) + c • P := by
    simp only [List.map_append, List.map_singleton]
    rw [hmap]
    change total (A.map k ++ [splitLeg k P n c (n - 1)]) = _
    rw [splitLeg_left k P n hn c]
    simp [total]
  rw [splitMandelstam_eq_pairTable,
    mass_pairTable B leg hSym (A ++ [n - 1]) hnull]
  change B (total ((A ++ [n - 1]).map leg))
    (total ((A ++ [n - 1]).map leg)) = _
  rw [htotal]

/-- Every marked block uses its actual physical momentum `k_I+cP`;
the root invariant is the corresponding quadratic form, with no cut-zero
assumption. -/
theorem marked_cut_mass
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hSym : ∀ v w, B v w = B w v)
    (n : ℕ) (hn : 4 ≤ n) (c : K) (I : List ℕ)
    (hI : I.Subperm (hardLabels n))
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hPnull : B P P = 0) :
    sA (splitMandelstam B k P n c) (I ++ [n - 1]) =
      B (total (I.map k) + c • P) (total (I.map k) + c • P) := by
  apply hard_plus_split_mass B k P hSym n hn c I
  · intro i hi
    have hh : i ∈ hardLabels n := hI.subset hi
    have hr := List.mem_range'_1.mp hh
    constructor <;> omega
  · exact hKnull
  · exact hPnull

/-- Conservation of all hard legs against a null parent forces the full
first word to be massless for every split parameter `c`. -/
theorem full_first_word_mass_zero
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hSym : ∀ v w, B v w = B w v)
    (n : ℕ) (hn : 4 ≤ n) (c : K)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 → B (k i) (k i) = 0)
    (hPnull : B P P = 0)
    (hConserve : total ((1 :: hardLabels n).map k) + P = 0) :
    sA (splitMandelstam B k P n c)
      (1 :: hardLabels n ++ [n - 1]) = 0 := by
  have hRange : ∀ i ∈ 1 :: hardLabels n, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with he | hh
    · subst i
      constructor <;> omega
    · have hr := List.mem_range'_1.mp hh
      constructor <;> omega
  have hmass := hard_plus_split_mass B k P hSym n hn c
    (1 :: hardLabels n) hRange hKnull hPnull
  have hT : total ((1 :: hardLabels n).map k) = -P :=
    eq_neg_of_add_eq_zero_left hConserve
  have hQ : total ((1 :: hardLabels n).map k) + c • P =
      (c - 1) • P := by
    rw [hT, sub_smul, one_smul]
    abel
  rw [hmass, hQ]
  simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hPnull]

end YMEYM.PhysicalSplitCutMass196
