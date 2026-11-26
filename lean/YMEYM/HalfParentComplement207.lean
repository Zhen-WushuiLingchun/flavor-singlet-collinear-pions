import YMEYM.PhysicalMassDictionary160

/-! Complementary equal-half-parent words have opposite total momentum on
the conserved hard slice, and therefore equal actual Cayley masses. -/
set_option autoImplicit false
namespace YMEYM.HalfParentComplement207
noncomputable section
open CayleyTrees DiskKernelRows DiskPeriodBG
open PhysicalMassDictionary160

variable {K V : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]

/-- Conservation identifies the complementary hard word plus one half
parent with the negative of the marked hard word plus one half parent. -/
theorem total_complement_half_eq_neg (k : ℕ → V) (P : V) (n : ℕ)
    (I : List ℕ) (hI : I.Subperm (hardLabels n))
    (hConserve : total ((1 :: hardLabels n).map k) + P = 0) :
    total (((1 :: hardLabels n).diff I).map k) + (1 / 2 : K) • P =
      -(total (I.map k) + (1 / 2 : K) • P) := by
  let H := 1 :: hardLabels n
  let E := H.diff I
  have hsub : I.Subperm H := hI.trans
    (show (hardLabels n).Subperm H from List.subperm_cons_self)
  have hp : (I ++ E).Perm H :=
    List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hsub)
  have hsum : total (I.map k) + total (E.map k) = total (H.map k) := by
    unfold total
    simpa only [List.map_append, List.sum_append] using (hp.map k).sum_eq
  have hhalf : (1 / 2 : K) • P + (1 / 2 : K) • P = P := by
    rw [← add_smul]
    norm_num
  have hzero : (total (I.map k) + (1 / 2 : K) • P) +
      (total (E.map k) + (1 / 2 : K) • P) = 0 := by
    calc
      _ = (total (I.map k) + total (E.map k)) +
          ((1 / 2 : K) • P + (1 / 2 : K) • P) := by abel
      _ = total (H.map k) + P := by rw [hsum, hhalf]
      _ = 0 := hConserve
  exact eq_neg_of_add_eq_zero_right hzero

/-- The two actual Cayley propagators coincide. Symmetry of `B` is not
needed: both arguments are negated, so bilinearity alone suffices. -/
theorem prop_complement_half_eq (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (I : List ℕ)
    (hI : I.Subperm (hardLabels n))
    (hConserve : total ((1 :: hardLabels n).map k) + P = 0) :
    prop B ((((1 :: hardLabels n).diff I).map k) ++ [(1 / 2 : K) • P]) =
      prop B ((I.map k) ++ [(1 / 2 : K) • P]) := by
  have htotal := total_complement_half_eq_neg (K := K) k P n I hI hConserve
  unfold prop
  simp only [total, List.sum_append, List.sum_singleton] at htotal ⊢
  rw [htotal]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

omit [CharZero K] in
/-- The equal-split Mandelstam mass of a hard word with the first parent
is its actual Cayley propagator. -/
theorem mass_mandelstam_hard_half (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (A : List ℕ)
    (hn : 4 ≤ n) (hsym : ∀ v w, B v w = B w v)
    (hA : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ A, B (k i) (k i) = 0)
    (hPnull : B P P = 0) :
    sA (DiskSource.mandelstam B k P n) (A ++ [n - 1]) =
      prop B (A.map k ++ [(1 / 2 : K) • P]) := by
  let leg := DiskSource.endpointLegN K k P n
  have hhard (i : ℕ) (hi : i ∈ A) : leg i = k i := by
    simp [leg, DiskSource.endpointLegN, hA i hi]
  have hparent : leg (n - 1) = (1 / 2 : K) • P := by
    have hn1 : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
    simp only [leg, DiskSource.endpointLegN, ite_eq_right hn1]
    simp
  have hlegnull : ∀ i ∈ A ++ [n - 1], B (leg i) (leg i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rw [hhard i hi]
      exact hnull i hi
    · simp only [List.mem_singleton] at hi
      subst i
      rw [hparent]
      simp [hPnull]
  have hmass := mass_pairTable B leg hsym (A ++ [n - 1]) hlegnull
  have hmap : (A ++ [n - 1]).map leg = A.map k ++ [(1 / 2 : K) • P] := by
    rw [List.map_append]
    congr 1
    · exact List.map_congr_left (fun i hi => hhard i hi)
    · simp [hparent]
  change sA (pairTable B leg) (A ++ [n - 1]) = _
  rw [hmass, hmap]

/-- On a conserved hard slice, complementary equal-half-parent Mandelstam
masses agree. The propagator equality needs only the stated null legs and
parent, rather than regularity of other subwords. -/
theorem mass_mandelstam_complement_half_eq (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ) (I : List ℕ)
    (hn : 4 ≤ n) (hI : I.Subperm (hardLabels n))
    (hsym : ∀ v w, B v w = B w v)
    (hnull : ∀ i ∈ 1 :: hardLabels n, B (k i) (k i) = 0)
    (hPnull : B P P = 0)
    (hConserve : total ((1 :: hardLabels n).map k) + P = 0) :
    sA (DiskSource.mandelstam B k P n)
        (((1 :: hardLabels n).diff I) ++ [n - 1]) =
      sA (DiskSource.mandelstam B k P n) (I ++ [n - 1]) := by
  let E := (1 :: hardLabels n).diff I
  have hI_mem : ∀ i ∈ I, i ∈ 1 :: hardLabels n := by
    intro i hi
    exact List.mem_cons_of_mem 1 (hI.subset hi)
  have hE_mem : ∀ i ∈ E, i ∈ 1 :: hardLabels n := by
    intro i hi
    exact (List.diff_subset (1 :: hardLabels n) I) hi
  have hbound : ∀ i ∈ 1 :: hardLabels n, 1 ≤ i ∧ i ≤ n - 2 := by
    intro i hi
    rcases List.mem_cons.mp hi with hi | hi
    · subst i
      omega
    · simp only [hardLabels, List.mem_range'] at hi
      omega
  rw [mass_mandelstam_hard_half B k P n E hn hsym
      (fun i hi => hbound i (hE_mem i hi))
      (fun i hi => hnull i (hE_mem i hi)) hPnull,
    mass_mandelstam_hard_half B k P n I hn hsym
      (fun i hi => hbound i (hI_mem i hi))
      (fun i hi => hnull i (hI_mem i hi)) hPnull]
  exact prop_complement_half_eq B k P n I hI hConserve

end
end YMEYM.HalfParentComplement207
