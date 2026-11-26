import YMEYM.DiskActualPeriodSpecialization

/-! A full-parent Mandelstam table and its unequal split.  Both ordered
entries are scaled, so the sorted access `DiskPeriodBG.sp` has the same
convention on either order of a pair. -/
set_option autoImplicit false
namespace YMEYM.DiskSplitTable

noncomputable section

/-- Relative momentum of a disk label: hard labels have factor one, the
distinguished label `n-1` has factor `c`, and label `n` has factor `1-c`. -/
def splitFactor {K : Type*} [CommRing K] (n : ℕ) (c : K) (i : ℕ) : K :=
  if i = n - 1 then c else if i = n then 1 - c else 1

/-- The Mandelstam table obtained by splitting a full parent at the two
last disk labels.  Diagonal and mixed entries have the corresponding products
of factors; no symmetry of the starting table is assumed. -/
def splitTable {K : Type*} [CommRing K] (n : ℕ) (c : K)
    (s : ℕ → ℕ → K) (i j : ℕ) : K :=
  splitFactor n c i * splitFactor n c j * s i j

theorem factor_hard {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (i : ℕ) (hi : i ≤ n - 2) : splitFactor n c i = 1 := by
  have hix : i ≠ n - 1 := by omega
  have hin : i ≠ n := by omega
  simp [splitFactor, hix, hin]

theorem factor_left {K : Type*} [CommRing K] (n : ℕ) (c : K) :
    splitFactor n c (n - 1) = c := by simp [splitFactor]

theorem factor_right {K : Type*} [CommRing K] (n : ℕ) (hn : 1 ≤ n)
    (c : K) : splitFactor n c n = 1 - c := by
  have h : n ≠ n - 1 := by omega
  simp [splitFactor, h]

theorem splitTable_hard {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (s : ℕ → ℕ → K) (i j : ℕ)
    (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    splitTable n c s i j = s i j := by
  simp [splitTable, factor_hard n hn c i hi, factor_hard n hn c j hj]

theorem splitTable_hard_left {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (s : ℕ → ℕ → K) (i : ℕ) (hi : i ≤ n - 2) :
    splitTable n c s i (n - 1) = c * s i (n - 1) := by
  simp [splitTable, factor_hard n hn c i hi, factor_left]

theorem splitTable_left_hard {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (s : ℕ → ℕ → K) (i : ℕ) (hi : i ≤ n - 2) :
    splitTable n c s (n - 1) i = c * s (n - 1) i := by
  simp [splitTable, factor_hard n hn c i hi, factor_left]

/-- The scaling agrees with the sorted-pair access used by the actual BG
and KLT definitions, even for a nonsymmetric input table. -/
theorem sp_splitTable {K : Type*} [CommRing K] (n : ℕ) (c : K)
    (s : ℕ → ℕ → K) (i j : ℕ) :
    DiskPeriodBG.sp (splitTable n c s) i j =
      splitFactor n c i * splitFactor n c j * DiskPeriodBG.sp s i j := by
  by_cases h : i ≤ j
  · simp [DiskPeriodBG.sp, splitTable, h]
  · simp [DiskPeriodBG.sp, splitTable, h, mul_comm]

theorem sp_splitTable_hard {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (s : ℕ → ℕ → K) (i j : ℕ)
    (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    DiskPeriodBG.sp (splitTable n c s) i j = DiskPeriodBG.sp s i j := by
  rw [sp_splitTable, factor_hard n hn c i hi, factor_hard n hn c j hj]
  simp

theorem sp_splitTable_left {K : Type*} [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) (s : ℕ → ℕ → K) (i : ℕ) (hi : i ≤ n - 2) :
    DiskPeriodBG.sp (splitTable n c s) i (n - 1) =
      c * DiskPeriodBG.sp s i (n - 1) := by
  rw [sp_splitTable, factor_hard n hn c i hi, factor_left]
  simp

section PhysicalDictionary

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Reuse the actual 029 endpoint dictionary with twice the parent momentum:
the last two labels then each carry the full parent `P`. -/
def fullParentTable (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n : ℕ) : ℕ → ℕ → K :=
  DiskSource.mandelstam B k ((2 : K) • P) n

/-- Unequal split legs formed from the full-parent endpoint dictionary. -/
def splitLeg (k : ℕ → V) (P : V) (n : ℕ) (c : K) (i : ℕ) : V :=
  splitFactor n c i • DiskSource.endpointLegN K k ((2 : K) • P) n i

def splitMandelstam (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n : ℕ) (c : K) (i j : ℕ) : K :=
  2 * B (splitLeg k P n c i) (splitLeg k P n c j)

omit [CharZero K] in
theorem splitLeg_hard (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n)
    (c : K) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n - 2) :
    splitLeg k P n c i = k i := by
  simp [splitLeg, factor_hard n hn c i hi', DiskSource.endpointLegN, hi, hi']

theorem splitLeg_left (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n)
    (c : K) : splitLeg k P n c (n - 1) = c • P := by
  have hh : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
  have hfull : DiskSource.endpointLegN K k ((2 : K) • P) n (n - 1) = P := by
    unfold DiskSource.endpointLegN
    rw [if_neg hh, if_pos (Or.inl rfl), smul_smul]
    norm_num
  rw [splitLeg, factor_left, hfull]

theorem splitLeg_right (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n)
    (c : K) : splitLeg k P n c n = (1 - c) • P := by
  have hh : ¬ (1 ≤ n ∧ n ≤ n - 2) := by omega
  have hnx : n ≠ n - 1 := by omega
  have hfull : DiskSource.endpointLegN K k ((2 : K) • P) n n = P := by
    unfold DiskSource.endpointLegN
    rw [if_neg hh, if_pos (Or.inr rfl), smul_smul]
    norm_num
  rw [splitLeg, factor_right n (by omega) c, hfull]

omit [CharZero K] in
/-- The full ordered table, including both parent labels and diagonals,
is exactly the factor-scaled actual `DiskSource.mandelstam` table. -/
theorem splitMandelstam_eq_splitTable (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (c : K) :
    splitMandelstam B k P n c =
      splitTable n c (fullParentTable B k P n) := by
  funext i j
  simp only [splitMandelstam, splitLeg, splitTable, fullParentTable,
    DiskSource.mandelstam]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- At `c=1/2` the two unequal-split legs become exactly the 029 equal
half-parent legs, including all labels outside the disk range. -/
theorem splitLeg_half (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n) (i : ℕ) :
    splitLeg k P n (1 / 2 : K) i = DiskSource.endpointLegN K k P n i := by
  by_cases hh : 1 ≤ i ∧ i ≤ n - 2
  · rw [splitLeg_hard k P n hn (1 / 2 : K) i hh.1 hh.2]
    simp [DiskSource.endpointLegN, hh]
  · by_cases hx : i = n - 1
    · subst i
      rw [splitLeg_left k P n hn]
      have hhard : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
      unfold DiskSource.endpointLegN
      rw [if_neg hhard, if_pos (Or.inl rfl)]
    · by_cases hn' : i = n
      · subst i
        rw [splitLeg_right k P n hn]
        have hhalf : (1 : K) - 1 / 2 = 1 / 2 := by ring
        rw [hhalf]
        have hhard : ¬ (1 ≤ n ∧ n ≤ n - 2) := by omega
        unfold DiskSource.endpointLegN
        rw [if_neg hhard, if_pos (Or.inr rfl)]
      · simp [splitLeg, DiskSource.endpointLegN, hh, hx, hn']

/-- The split table specializes exactly to the frozen equal-split
`DiskSource.mandelstam` definition; this is an equality of complete tables. -/
theorem splitMandelstam_half (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n) :
    splitMandelstam B k P n (1 / 2 : K) = DiskSource.mandelstam B k P n := by
  funext i j
  simp only [splitMandelstam, DiskSource.mandelstam,
    splitLeg_half k P n hn i, splitLeg_half k P n hn j]

theorem splitTable_half_fullParent (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (hn : 4 ≤ n) :
    splitTable n (1 / 2 : K) (fullParentTable B k P n) =
      DiskSource.mandelstam B k P n := by
  rw [← splitMandelstam_eq_splitTable, splitMandelstam_half B k P n hn]

end PhysicalDictionary

end
end YMEYM.DiskSplitTable
