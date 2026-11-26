import YMEYM.ActualPeriodReconstruction137
import YMEYM.BGRightCut140

set_option autoImplicit false
namespace YMEYM.ActualPeriodRootCut145
open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization
open BGRightCut140 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem specializes_ne_zero {y : LaurentSeries K} {a : K}
    (hy : Specializes y a) (ha : a ≠ 0) : y ≠ 0 := by
  intro hz
  have hzero : Specializes y (0 : K) := by rw [hz]; exact specializes_zero
  have hh := BGRightCut140.specializes_unique hy hzero
  exact ha hh

omit [CharZero K] in
theorem proper_regular_along_cut (s : ℕ → ℕ → PowerSeries K) (x : ℕ) (I : List ℕ)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x::I) → 2 ≤ T.length →
      T.length < (x::I).length → ¬ T.Perm I → sA (endpointTable s) T ≠ 0) :
    DiskAmputatedSine085.ProperRegular (laurentTable s) (x::I) := by
  intro A hA hlen T hT hT2
  by_cases hp : T.Perm I
  · rw [DiskLeadingDuality.sA_perm _ hp]
    exact cut_channel_ne_zero s I U hU hcut
  · exact specializes_ne_zero (sA_specializes s T)
      (hother T (hT.trans hA) hT2 (lt_of_le_of_lt hT.length_le hlen) hp)

/-- The actual polynomial period reconstructs the amputated right block
at a root-adjacent cut. All premises describe the explicit series path. -/
theorem actual_period_root_cut (s : ℕ → ℕ → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β C : List ℕ) (hβ : β ∈ columns n) (hC : C.Perm β)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) (β ++ [n-1]) = inclusion (PowerSeries.X * U))
    (hroot : sA (laurentTable s) (1 :: β ++ [n-1]) = 0)
    (hother : ∀ δ ∈ columns n, ∀ T, T.Sublist (1 :: δ ++ [n-1]) →
      2 ≤ T.length → T.length < (1 :: δ ++ [n-1]).length →
      ¬ T.Perm (δ ++ [n-1]) → sA (endpointTable s) T ≠ 0) :
    (numer (endpointTable s) (β ++ [n-1]) ((n-1)::C)).2 =
      ((columns n).map fun δ => actualPeriod K n (endpointTable s) β δ *
        (numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).1).sum := by
  have hr := proper_regular_along_cut s 1 (β ++ [n-1]) U hU hcut (hother β hβ)
  have hδβ : ∀ δ ∈ columns n, δ.Perm β := by
    intro δ hδ
    exact (List.mem_permutations'.mp hδ).trans (List.mem_permutations'.mp hβ).symm
  have hJ : ∀ δ ∈ columns n, ((n-1)::C).Perm (δ ++ [n-1]) := by
    intro δ hδ
    have hp : ((n-1)::δ).Perm (δ ++ [n-1]) := by
      simpa using (List.perm_append_comm (l₁ := [n-1]) (l₂ := δ))
    exact ((hC.trans (hδβ δ hδ).symm).cons (n-1)).trans hp
  have hlen : ∀ δ ∈ columns n, 2 ≤ (δ ++ [n-1]).length := by
    intro δ hδ
    have hh := (List.mem_permutations'.mp hδ).length_eq
    simp only [hardLabels, List.length_range'] at hh
    simp only [List.length_append, List.length_singleton]
    omega
  have hx : ∀ δ ∈ columns n, 1 ∉ δ ++ [n-1] := by
    intro δ hδ
    have hno := DiskActualPeriodRepresentative.row_no_anchor n δ hδ
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hno, by omega⟩
  have hmass : ∀ δ ∈ columns n,
      sA (laurentTable s) (δ ++ [n-1]) = sA (laurentTable s) (β ++ [n-1]) := by
    intro δ hδ
    exact DiskLeadingDuality.sA_perm _ ((hδβ δ hδ).append_right [n-1])
  have hres : ∀ δ ∈ columns n, SpecPair
      (sA (laurentTable s) (β ++ [n-1]) *
        (numer (laurentTable s) (1 :: δ ++ [n-1]) (((n-1)::C)++[1])).1,
       sA (laurentTable s) (β ++ [n-1]) *
        (numer (laurentTable s) (1 :: δ ++ [n-1]) (((n-1)::C)++[1])).2)
      (-(numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).1,
       -(numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).2) := by
    intro δ hδ
    have hc := (hmass δ hδ).trans hcut
    simpa only [hmass δ hδ, List.cons_append] using numer_single_cut_specializes s 1
      (δ ++ [n-1]) ((n-1)::C) (hlen δ hδ) (hJ δ hδ) (hx δ hδ)
      U hU hc (hother δ hδ)
  have hcfull : (((n-1)::C)++[1]).Perm (1 :: β ++ [n-1]) := by
    exact (List.perm_append_comm.trans ((hJ β hβ).cons 1))
  have hrecon := ActualPeriodReconstruction137.actual_period_reconstruction
    (laurentTable s) n hn β (((n-1)::C)++[1]) hβ hr hroot hcfull
  have hsum := specializes_sum (columns n)
    (fun δ => actualPeriod (LaurentSeries K) n (laurentTable s) β δ *
      (sA (laurentTable s) (β ++ [n-1]) *
        (numer (laurentTable s) (1 :: δ ++ [n-1]) (((n-1)::C)++[1])).1))
    (fun δ => actualPeriod K n (endpointTable s) β δ *
      (-(numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).1))
    (fun δ hδ => specializes_mul
      (actual_period_specializes n (laurentTable s) (endpointTable s)
        (fun i j => ⟨s i j, rfl, rfl⟩) β δ) (hres δ hδ).1)
  have heq : sA (laurentTable s) (β ++ [n-1]) *
      (numer (laurentTable s) (1 :: β ++ [n-1]) (((n-1)::C)++[1])).2 =
      ((columns n).map fun δ => actualPeriod (LaurentSeries K) n (laurentTable s) β δ *
        (sA (laurentTable s) (β ++ [n-1]) *
          (numer (laurentTable s) (1 :: δ ++ [n-1]) (((n-1)::C)++[1])).1)).sum := by
    rw [hrecon, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro δ _
    ring
  rw [← heq] at hsum
  have hz := BGRightCut140.specializes_unique (hres β hβ).2 hsum
  have hneg : ∀ L : List (List ℕ),
      (L.map fun δ => actualPeriod K n (endpointTable s) β δ *
        (-(numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).1)).sum =
      -(L.map fun δ => actualPeriod K n (endpointTable s) β δ *
        (numer (endpointTable s) (δ ++ [n-1]) ((n-1)::C)).1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons δ L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  rw [hneg] at hz
  exact neg_inj.mp hz

end YMEYM.ActualPeriodRootCut145
