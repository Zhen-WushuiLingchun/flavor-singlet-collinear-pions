import YMEYM.DiskSoftOrder

/-! Third-order singlet softness for the actual cubic disk source with a
polynomial period family. All Cayley soft zeros are derived from the positional
physical domain, rather than assumed as amplitude relations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace YMEYM.DiskSingletSoft
noncomputable section
open ChiralSoftRegular CayleyCollinearInterpolation DiskSoftOrder
variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def seriesMandelstam (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (P : ι → PowerSeries K) (n i j : ℕ) : PowerSeries K :=
  2 * seriesMetric G (DiskShiftFamily.legS k P n i) (DiskShiftFamily.legS k P n j)

theorem mandelstam_lift (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (P : ι → PowerSeries K) (n : ℕ) :
    DiskSource.mandelstam (metric G) (fun i => lift (k i)) (lift P) n =
      fun i j => inclusion (seriesMandelstam G k P n i j) := by
  funext i j
  simp only [DiskSource.mandelstam, DiskShiftFamily.endpointLegN_lift, metric_lift,
    seriesMandelstam, map_mul, map_ofNat]

theorem half_parent (Q : ι → K) : DiskShiftFamily.halfVec (parent Q) = equalSoft Q := by
  funext i
  simp only [DiskShiftFamily.halfVec,parent,soft,equalSoft,one_mul]
  simp only [div_eq_mul_inv,map_mul,map_one]
  ring

theorem half_parent_factor (Q : ι → K) :
    DiskShiftFamily.halfVec (parent Q) =
      (PowerSeries.X : PowerSeries K) • (fun i => PowerSeries.C (Q i/2)) := by
  rw [half_parent]; rfl

theorem frequency_divisible (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (Q : ι → K) (n : ℕ) (hn : 2 ≤ n) (l : ℕ) :
    PowerSeries.X ∣ seriesMandelstam G k (parent Q) n l (n-1) := by
  have he : DiskShiftFamily.legS k (parent Q) n (n-1) =
      DiskShiftFamily.halfVec (parent Q) := by
    unfold DiskShiftFamily.legS
    rw [if_neg (show ¬(1 ≤ n-1 ∧ n-1 ≤ n-2) by omega)]
    simp
  unfold seriesMandelstam
  rw [he,half_parent_factor,LinearMap.map_smul,smul_eq_mul]
  exact ⟨2 * seriesMetric G (DiskShiftFamily.legS k (parent Q) n l)
    (fun i => PowerSeries.C (Q i/2)),by ring⟩

theorem Cvec_order_two (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K)
    (Q : ι → K) (n : ℕ) (r : List ℕ)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (t : ι → PowerSeries K)
    (hw : hardWord l M t = [k 1] ++ r.map k)
    (h : CayleySplitSoft.Physical G Q l M t) :
    Order 2 (DiskSource.Cvec (metric G) (fun i => lift (k i)) (lift (parent Q)) n r) := by
  obtain ⟨E,hE⟩ := CayleySplitSoft.equal_split_amplitude h
  refine ⟨E,?_⟩
  rw [DiskSource.Cvec_eq_amplitude, ← DiskShiftFamily.diskWordS_lift]
  simpa only [DiskShiftFamily.diskWordS,half_parent,hw] using hE

/-- The kinematic hypothesis is the original positional channel domain for every
actual basis word. No soft expansion, amplitude identity or disk value is assumed. -/
theorem diskSource_order_three (F : DiskShiftFamily.PeriodFamily) (G : Matrix ι ι K)
    (k : ℕ → ι → PowerSeries K) (Q : ι → K) (n : ℕ) (hn : 6 ≤ n)
    (hpaths : ∀ r ∈ DiskKernelRows.columns n,
      ∃ l M t, hardWord l M t = [k 1] ++ r.map k ∧ CayleySplitSoft.Physical G Q l M t) :
    Order 3 (DiskSourceRelabel.diskSourceOf (metric G)
      (DiskShiftFamily.P2of F (LaurentSeries K))
      (fun i => lift (k i)) (lift (parent Q)) n) := by
  unfold DiskSourceRelabel.diskSourceOf DiskSource.diskSource
  rw [mandelstam_lift]
  apply canonical_order_three n (seriesMandelstam G k (parent Q) n)
    (frequency_divisible G k Q n (by omega))
  · intro r hr t ht
    apply regular_of_specializes
    exact DiskShiftFamily.P2of_specializes F n _
      (fun i j => PowerSeries.constantCoeff (seriesMandelstam G k (parent Q) n i j))
      (fun i j => ⟨seriesMandelstam G k (parent Q) n i j,rfl,rfl⟩) r t
  · intro r hr
    obtain ⟨l,M,t,hw,h⟩ := hpaths r hr
    exact Cvec_order_two G k Q n r l M t hw h

end
end YMEYM.DiskSingletSoft
