import YMEYM.CanonicalFoldedRow139

/-! The actual canonical leading cut row, extracted from the folded cubic
Ward row by a finite second difference in its free reference phase. -/
set_option autoImplicit false
namespace YMEYM.CanonicalLeadingCutRow194
noncomputable section
open DiskPeriodBG DiskKernelRows CanonicalRowSupport132
open CanonicalSuffixSupport139 CanonicalFoldedRow139
open CanonicalIntervalPhase133
open FoldedRowCoefficient136 CayleyRowIdentity ActualBGFolded126

variable {K : Type*} [Field K] [CharZero K]

private def secondDiff (F : K → K) : K := F 1 - 2 * F 0 + F (-1)

omit [CharZero K] in
private theorem secondDiff_add (F G : K → K) :
    secondDiff (fun z => F z + G z) = secondDiff F + secondDiff G := by
  unfold secondDiff
  ring

omit [CharZero K] in
private theorem secondDiff_mul (c : K) (F : K → K) :
    secondDiff (fun z => c * F z) = c * secondDiff F := by
  unfold secondDiff
  ring

omit [CharZero K] in
private theorem secondDiff_sum {α : Type*} (xs : List α) (F : α → K → K) :
    secondDiff (fun z => (xs.map fun x => F x z).sum) =
      (xs.map fun x => secondDiff (F x)).sum := by
  induction xs with
  | nil => simp [secondDiff]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [secondDiff_add, ih]

/-- The signed coefficient of the free reference phase squared in the
actual folded cubic row. -/
def foldedLeadingCoefficient (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) : K :=
  ((cuts1 I).map fun c => (-1 : K) ^ c.2.2.length *
    ((shuffles c.1 c.2.2.reverse).map fun P =>
      -sp s a c.2.1 * (numer s (P ++ [c.2.1, a]) B).1).sum).sum

private theorem secondDiff_row_term (s : ℕ → ℕ → K) (a : ℕ)
    (B A : List ℕ) (x : ℕ) (V P : List ℕ) :
    secondDiff (fun L =>
      (-sp s a x * (rowPhase s a L A x V P) ^ 2 / 2 -
          (sp s a x) ^ 3 / 6) * (numer s (P ++ [x, a]) B).1 +
        sp s a x * (numer s (P ++ [x, a]) B).2 / 6) =
      -sp s a x * (numer s (P ++ [x, a]) B).1 := by
  unfold secondDiff rowPhase
  ring

theorem secondDiff_cubicRow (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) :
    secondDiff (fun L => cubicRow s a B I L) =
      foldedLeadingCoefficient s a B I := by
  unfold cubicRow foldedLeadingCoefficient
  rw [secondDiff_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [secondDiff_mul, secondDiff_sum]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro P _
  exact secondDiff_row_term s a B c.1 c.2.1 c.2.2 P

/-- The actual folded leading coefficient vanishes on the same proper-regular
zero-root Ward domain as the cubic row, with no chosen phase value. -/
theorem foldedLeadingCoefficient_zero (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (hI : I.Nodup) (haI : a ∉ I)
    (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    foldedLeadingCoefficient s a B I = 0 := by
  rw [← secondDiff_cubicRow]
  unfold secondDiff
  change cubicRow s a B I 1 - 2 * cubicRow s a B I 0 +
    cubicRow s a B I (-1) = 0
  rw [cubicRow_zero s a B I 1 hI haI hB hproper hroot,
    cubicRow_zero s a B I 0 hI haI hB hproper hroot,
    cubicRow_zero s a B I (-1) hI haI hB hproper hroot]
  ring

/-- The literal `K₁` row contracted with the leading BG numerator. -/
def canonicalLeadingRow (n : ℕ) (s : ℕ → ℕ → K)
    (B β I : List ℕ) : K :=
  (I.permutations'.map fun τ =>
    K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1).sum

private def leadingTerm (n : ℕ) (s : ℕ → ℕ → K) (B β : List ℕ)
    (t : ℕ × List ℕ) : K :=
  (eta n t.1 : K) * q n s t.1 *
    (numer s (t.2.drop β.length ++ [n - 1]) B).1

omit [CharZero K] in
private theorem leading_at_suffix (n : ℕ) (s : ℕ → ℕ → K)
    (B β τ : List ℕ) :
    K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1 =
      ((termsOf n (β ++ τ)).map (leadingTerm n s B β)).sum := by
  unfold K1row
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hw := (CanonicalRowSupport132.mem_termsOf_iff n (β ++ τ) t).mp ht
  unfold leadingTerm
  rw [hw.2]
  simp only [List.drop_left]

omit [CharZero K] in
private theorem leading_eq_suffixTerms (n : ℕ) (s : ℕ → ℕ → K)
    (B β I : List ℕ) (hI : I.Nodup) :
    canonicalLeadingRow n s B β I =
      ((suffixTerms n β I).map (leadingTerm n s B β)).sum := by
  unfold canonicalLeadingRow
  simp only [leading_at_suffix]
  exact sum_suffix_terms n β I hI (leadingTerm n s B β)

omit [CharZero K] in
private theorem leadingTerm_interval (n u v : ℕ) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hv : v ≤ n - 2) (s : ℕ → ℕ → K) (B β : List ℕ)
    (c : List ℕ × ℕ × List ℕ) (hc : c ∈ cuts1 (interval u v))
    (P : List ℕ) :
    leadingTerm n s B β (c.2.1, β ++ (P ++ [c.2.1])) =
      -(-1 : K) ^ (n - 2 - v) *
        ((-1 : K) ^ c.2.2.length *
          (-sp s (n - 1) c.2.1 *
            (numer s (P ++ [c.2.1, n - 1]) B).1)) := by
  obtain ⟨hul, hlv, he⟩ := interval_cut_unique u v c hc
  have hV : c.2.2 = (innerHigh c.2.1 v).reverse :=
    congrArg (fun t => t.2.2) he
  have hlen : c.2.2.length = v - c.2.1 := by
    rw [hV]
    simp only [innerHigh, List.length_reverse, List.length_range']
  have heta : (eta n c.2.1 : K) =
      (-1 : K) ^ (n - 2 - v) * (-1 : K) ^ c.2.2.length := by
    rw [eta_interval_factor n c.2.1 v
      ((mem_hardLabels_iff n c.2.1).mpr ⟨by omega, by omega⟩) hlv hv, hlen]
    push_cast
    rfl
  unfold leadingTerm
  simp only [List.drop_left]
  rw [heta, q_eq_sp n c.2.1 (by omega) hn4 s]
  simp only [List.append_assoc, List.singleton_append]
  ring

/-- On a true interval suffix, the actual canonical `K₁` row is the signed
folded phase-square coefficient. -/
theorem canonicalLeadingRow_eq_folded (n u v : ℕ) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v)) :
    canonicalLeadingRow n s B β (interval u v) =
      -(-1 : K) ^ (n - 2 - v) *
        foldedLeadingCoefficient s (n - 1) B (interval u v) := by
  rw [leading_eq_suffixTerms n s B β _ (interval_nodup u v)]
  rw [((suffixTerms_interval_perm n u v hu huv hv β hβ).map
    (leadingTerm n s B β)).sum_eq]
  unfold foldedTerms foldedLeadingCoefficient
  simp only [List.map_map, Function.comp_def]
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [← mul_assoc, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro P hP
  simpa only [mul_assoc] using
    leadingTerm_interval n u v hn4 hu hv s B β c hc P

/-- The actual canonical leading row vanishes on supported interval suffixes. -/
theorem canonicalLeadingRow_interval_zero (n u v : ℕ) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hB : B.Perm (interval u v ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    canonicalLeadingRow n s B β (interval u v) = 0 := by
  rw [canonicalLeadingRow_eq_folded n u v hn4 hu huv hv s B β hβ]
  rw [foldedLeadingCoefficient_zero s (n - 1) B (interval u v)
    (interval_nodup u v)
    (by simp only [interval, List.mem_range'_1]; omega)
    hB hproper hroot, mul_zero]

/-- An exterior word not respecting the canonical shuffle has no literal
supported suffix terms. -/
theorem canonicalLeadingRow_zero_of_outer_nonsupport (n u v : ℕ)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hnot : β ∉ shuffles (outerLow u) (outerHigh n v)) :
    canonicalLeadingRow n s B β (interval u v) = 0 := by
  have he : suffixTerms n β (interval u v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨l, W⟩ ht
    obtain ⟨τ, hτ, rfl, ht⟩ := (mem_suffixTerms n l β _ W).mp ht
    exact hnot (supported_interval_prefix n u l v hu huv hv β τ hβ hτ ht)
  rw [leading_eq_suffixTerms n s B β _ (interval_nodup u v), he]
  simp

/-- The interval theorem covers every exterior ordering, including those
with empty literal support. -/
theorem canonicalLeadingRow_interval_zero_all_exterior (n u v : ℕ)
    (hn4 : 4 ≤ n) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hB : B.Perm (interval u v ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    canonicalLeadingRow n s B β (interval u v) = 0 := by
  by_cases hb : β ∈ shuffles (outerLow u) (outerHigh n v)
  · exact canonicalLeadingRow_interval_zero n u v hn4 hu huv hv s B β hb
      hB hproper hroot
  · exact canonicalLeadingRow_zero_of_outer_nonsupport n u v hu huv hv
      s B β hβ hb

/-- If the suffix alphabet is not a contiguous hard-label interval, its
canonical `K₁` row has no supported terms. -/
theorem canonicalLeadingRow_zero_of_noninterval (n : ℕ)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (hgap : ∀ u v, 2 ≤ u → u ≤ v → v ≤ n - 2 →
      ¬ I.Perm (List.range' u (v + 1 - u))) :
    canonicalLeadingRow n s B β I = 0 := by
  have he : suffixTerms n β I = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨l, W⟩ ht
    obtain ⟨τ, hτ, rfl, ht⟩ := (mem_suffixTerms n l β I W).mp ht
    have hτne : τ ≠ [] := by
      intro he
      subst τ
      exact hne (List.Perm.nil_eq hτ).symm
    obtain ⟨u, v, hu, hul, hlv, hv, hperm⟩ :=
      supported_suffix_interval n l β τ hτne ht
    exact hgap u v hu (by omega) hv (hτ.symm.trans hperm)
  rw [leading_eq_suffixTerms n s B β I hI, he]
  simp

omit [CharZero K] in
theorem canonicalLeadingRow_perm (n : ℕ) (s : ℕ → ℕ → K)
    (B β I J : List ℕ) (hIJ : I.Perm J) :
    canonicalLeadingRow n s B β I = canonicalLeadingRow n s B β J := by
  unfold canonicalLeadingRow
  exact (hIJ.permutations'.map _).sum_eq

/-- A suffix alphabet permutation of a hard interval has the same actual
canonical leading row as its sorted interval representative. -/
theorem canonicalLeadingRow_interval_perm_zero (n u v : ℕ)
    (hn4 : 4 ≤ n) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Perm (interval u v))
    (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hB : B.Perm (I ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    canonicalLeadingRow n s B β I = 0 := by
  rw [canonicalLeadingRow_perm n s B β I (interval u v) hI]
  exact canonicalLeadingRow_interval_zero_all_exterior n u v hn4 hu huv hv
    s B β hβ (hB.trans (hI.append_right _)) hproper hroot

private theorem exterior_subset_of_interval_perm (n u v : ℕ)
    (hu : 2 ≤ u) (huv : u ≤ v) (_hv : v ≤ n - 2)
    (β I : List ℕ) (hI : I.Perm (interval u v))
    (hβhard : β ⊆ hardLabels n)
    (hβdis : ∀ x ∈ β, x ∉ I) :
    β ⊆ outerLow u ++ outerHigh n v := by
  intro x hx
  have hh := (mem_hardLabels_iff n x).mp (hβhard hx)
  have hnot : x ∉ interval u v := by
    intro hxi
    exact hβdis x hx (hI.mem_iff.mpr hxi)
  simp only [interval, List.mem_range'_1] at hnot
  simp only [outerLow, outerHigh, List.mem_append, List.mem_reverse,
    List.mem_range'_1]
  by_cases hxu : x < u
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- Actual canonical `K₁` cut-row identity for every nonempty duplicate-free
hard suffix and every disjoint exterior hard word.  Supported suffixes reduce
to a true interval; all other suffixes have no literal canonical terms. -/
theorem canonicalLeadingRow_zero (n : ℕ) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (_hIsub : I.Subperm (hardLabels n))
    (hβhard : β ⊆ hardLabels n)
    (hβdis : ∀ x ∈ β, x ∉ I)
    (hB : B.Perm (I ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    canonicalLeadingRow n s B β I = 0 := by
  by_cases hs : ∃ u v, 2 ≤ u ∧ u ≤ v ∧ v ≤ n - 2 ∧ I.Perm (interval u v)
  · obtain ⟨u, v, hu, huv, hv, hp⟩ := hs
    exact canonicalLeadingRow_interval_perm_zero n u v hn4 hu huv hv s B β I hp
      (exterior_subset_of_interval_perm n u v hu huv hv β I hp hβhard hβdis)
      hB hproper hroot
  · apply canonicalLeadingRow_zero_of_noninterval n s B β I hI hne
    intro u v hu huv hv hp
    exact hs ⟨u, v, hu, huv, hv, hp⟩

/-- Direct interface for an exterior permutation of the complementary hard
alphabet.  The conclusion unfolds to the literal finite `K1row * numer.1`
sum used in the canonical source cut. -/
theorem canonicalLeadingRow_zero_of_exterior_perm (n : ℕ) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (hIsub : I.Subperm (hardLabels n))
    (hβ : β.Perm ((hardLabels n).diff I))
    (hB : B.Perm (I ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    (I.permutations'.map fun τ =>
      K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1).sum = 0 := by
  have hH : (hardLabels n).Nodup := List.nodup_range'
  have hβhard : β ⊆ hardLabels n := by
    intro x hx
    exact List.diff_subset _ _ ((hβ.mem_iff).mp hx)
  have hβdis : ∀ x ∈ β, x ∉ I := by
    intro x hx
    exact ((hH.mem_sdiff_iff).mp ((hβ.mem_iff).mp hx)).2
  exact canonicalLeadingRow_zero n hn4 s B β I hI hne hIsub hβhard hβdis
    hB hproper hroot

end
end YMEYM.CanonicalLeadingCutRow194
