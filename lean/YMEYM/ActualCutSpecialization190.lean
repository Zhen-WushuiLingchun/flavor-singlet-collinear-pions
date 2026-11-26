import YMEYM.ActualLowerPeriodIdentification186

/-! Entrywise Laurent specialization for the actual cut slice and its
fixed-label lower-period expression. -/
set_option autoImplicit false

namespace YMEYM.ActualCutSpecialization190

open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization
open CayleySoftRegular BGRightCut140 BGLabelTransport144
open ActualPeriodCutSlice183

noncomputable section
variable {K : Type*} [Field K]

private def liftedTable (s' : ℕ → ℕ → LaurentSeries K)
    (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j)) :
    ℕ → ℕ → PowerSeries K := fun i j => Classical.choose (hs i j)

private theorem laurent_liftedTable (s' : ℕ → ℕ → LaurentSeries K)
    (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j)) :
    laurentTable (liftedTable s' s hs) = s' := by
  funext i j
  exact (Classical.choose_spec (hs i j)).1

private theorem endpoint_liftedTable (s' : ℕ → ℕ → LaurentSeries K)
    (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j)) :
    endpointTable (liftedTable s' s hs) = s := by
  funext i j
  exact (Classical.choose_spec (hs i j)).2

/-- A root-amputated actual BG numerator specializes when only its strictly
shorter first-word channels are regular at the endpoint. -/
theorem numer_specializes_of_proper_regular
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (A B : List ℕ) (hr : DiskAmputatedSine085.ProperRegular s A) :
    SpecPair (numer s' A B) (numer s A B) := by
  let p := liftedTable s' s hs
  have hl : laurentTable p = s' := laurent_liftedTable s' s hs
  have he : endpointTable p = s := endpoint_liftedTable s' s hs
  have hrp : DiskAmputatedSine085.ProperRegular (endpointTable p) A := by
    simpa only [he] using hr
  have hnum : SpecPair (numer (laurentTable p) A B)
      (numer (endpointTable p) A B) := by
    unfold numer
    apply numerAux_specializes p
    intro U V hU hlt
    apply phi_specializes_of_regular
    change DiskLeadingInsertion.Regular (endpointTable p) U
    exact hrp U hU hlt
  simpa only [hl, he] using hnum

/-- The actual 183 slice specializes without regularity of the large
period factor; only the right-block numerators need proper regularity. -/
theorem cutSlice_specializes [CharZero K]
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (n : ℕ) (β I J eta : List ℕ)
    (hr : ∀ R ∈ I.permutations',
      DiskAmputatedSine085.ProperRegular s (R ++ [n - 1])) :
    Specializes (cutSlice s' n β I J eta) (cutSlice s n β I J eta) := by
  unfold cutSlice
  apply specializes_sum I.permutations'
  intro R hR
  exact specializes_mul
    (actual_period_specializes n s' s hs β (eta ++ R))
    (numer_specializes_of_proper_regular s' s hs (R ++ [n - 1]) J (hr R hR)).1

/-- A single right-block proper-regularity hypothesis suffices, since it is
invariant under the permutations enumerated in `cutSlice`. -/
theorem cutSlice_specializes_of_one_right_regular [CharZero K]
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (n : ℕ) (β I J eta : List ℕ)
    (hr : DiskAmputatedSine085.ProperRegular s (I ++ [n - 1])) :
    Specializes (cutSlice s' n β I J eta) (cutSlice s n β I J eta) := by
  apply cutSlice_specializes s' s hs n β I J eta
  intro R hR
  have hp : (I ++ [n - 1]).Perm (R ++ [n - 1]) :=
    (List.mem_permutations'.mp hR).symm.append_right [n - 1]
  exact ActualPeriodReconstruction137.proper_regular_perm s hp hr

/-- Power-series path form used by the affine paths of 146/147. -/
theorem cutSlice_specializes_powerSeries [CharZero K]
    (p : ℕ → ℕ → PowerSeries K)
    (n : ℕ) (β I J eta : List ℕ)
    (hr : DiskAmputatedSine085.ProperRegular (endpointTable p) (I ++ [n - 1])) :
    Specializes (cutSlice (laurentTable p) n β I J eta)
      (cutSlice (endpointTable p) n β I J eta) := by
  exact cutSlice_specializes_of_one_right_regular
    (laurentTable p) (endpointTable p)
    (fun i j => ⟨p i j, rfl, rfl⟩) n β I J eta hr

private theorem sp_specializes_of_entries
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j)) (i j : ℕ) :
    Specializes (sp s' i j) (sp s i j) := by
  unfold sp
  split_ifs <;> exact hs _ _

/-- Replacing one marked block by `q` commutes with entrywise endpoint
specialization; this is only finite sums of symmetric pairings. -/
theorem collapsedTable_specializes
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (I : List ℕ) (q i j : ℕ) :
    Specializes (collapsedTable s' I q i j) (collapsedTable s I q i j) := by
  by_cases hi : i = q
  · subst i
    by_cases hj : j = q
    · subst j
      simpa [collapsedTable] using (specializes_zero (K := K))
    · simpa [collapsedTable, hj] using
        (specializes_sum I (fun k => sp s' k j) (fun k => sp s k j)
          (fun k _ => sp_specializes_of_entries s' s hs k j))
  · by_cases hj : j = q
    · subst j
      simpa [collapsedTable, hi] using
        (specializes_sum I (fun k => sp s' i k) (fun k => sp s i k)
          (fun k _ => sp_specializes_of_entries s' s hs i k))
    · simpa [collapsedTable, hi, hj] using hs i j

/-- The fixed exterior label map requires no injectivity for polynomial
specialization; its injectivity is supplied separately by 186. -/
theorem pullback_collapsed_specializes
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (I : List ℕ) (q : ℕ) (e : ℕ → ℕ) (i j : ℕ) :
    Specializes
      (pullback e (collapsedTable s' I q) i j)
      (pullback e (collapsedTable s I q) i j) := by
  exact sp_specializes_of_entries _ _
    (fun a b => collapsedTable_specializes s' s hs I q a b) (e i) (e j)

/-- The exact two-term 186 right-hand side with fixed labels and words. -/
def identifiedRHS [CharZero K] (s : ℕ → ℕ → K) (n m : ℕ)
    (tau J I rho eta : List ℕ) (q : ℕ)
    (e : ℕ → ℕ) (r d : List ℕ) : K :=
  let t := collapsedTable s (I ++ [n - 1]) q
  (numer s (tau ++ [n - 1]) J).1 *
      actualPeriod K m (pullback e t) r d +
    (numer s (tau ++ [n - 1]) J).2 *
      (if rho = eta then 1 else 0)

/-- Both terms of the fixed-label actual lower-period expression specialize.
The polynomial period needs no regularity; only the right BG numerator does. -/
theorem identifiedRHS_specializes [CharZero K]
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (n m : ℕ) (tau J I rho eta : List ℕ) (q : ℕ)
    (e : ℕ → ℕ) (r d : List ℕ)
    (hr : DiskAmputatedSine085.ProperRegular s (tau ++ [n - 1])) :
    Specializes (identifiedRHS s' n m tau J I rho eta q e r d)
      (identifiedRHS s n m tau J I rho eta q e r d) := by
  have hn := numer_specializes_of_proper_regular s' s hs (tau ++ [n - 1]) J hr
  have hp := actual_period_specializes m
    (pullback e (collapsedTable s' (I ++ [n - 1]) q))
    (pullback e (collapsedTable s (I ++ [n - 1]) q))
    (fun i j => pullback_collapsed_specializes s' s hs (I ++ [n - 1]) q e i j) r d
  have hc : Specializes
      (if rho = eta then (1 : LaurentSeries K) else 0)
      (if rho = eta then (1 : K) else 0) := by
    split_ifs <;> first | exact specializes_one | exact specializes_zero
  unfold identifiedRHS
  exact specializes_add (specializes_mul hn.1 hp) (specializes_mul hn.2 hc)

/-- Conditional transport of an actual Laurent cut equation to its endpoint.
The Laurent equation is an input here; no cut factorization is assumed proved. -/
theorem endpoint_eq_of_laurent_eq [CharZero K]
    (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (n m : ℕ) (β I J eta tau rho : List ℕ) (q : ℕ)
    (e : ℕ → ℕ) (r d : List ℕ)
    (hr : ∀ R ∈ I.permutations',
      DiskAmputatedSine085.ProperRegular s (R ++ [n - 1]))
    (htau : DiskAmputatedSine085.ProperRegular s (tau ++ [n - 1]))
    (hLaurent : cutSlice s' n β I J eta =
      identifiedRHS s' n m tau J I rho eta q e r d) :
    cutSlice s n β I J eta =
      identifiedRHS s n m tau J I rho eta q e r d := by
  have hl := cutSlice_specializes s' s hs n β I J eta hr
  have hrhs := identifiedRHS_specializes s' s hs n m tau J I rho eta q e r d htau
  rw [hLaurent] at hl
  exact specializes_unique hl hrhs

end
end YMEYM.ActualCutSpecialization190
