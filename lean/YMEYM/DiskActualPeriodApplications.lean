import YMEYM.DiskActualPeriodSpecialization
import YMEYM.DiskSingletSoft

/-! Applications of the actual 081 period family to the existing degree and
singlet-soft arguments.  Their independent kinematic and representation
hypotheses remain explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace YMEYM.DiskActualPeriodApplications

noncomputable section
open DiskActualPeriodFamily DiskActualPeriodSpecialization
open ChiralSoftRegular CayleyCollinearInterpolation DiskSoftOrder

/-- The actual continued disk source has the 046 third-order singlet zero
on the declared positional physical channel domain. -/
theorem actual_diskSource_order_three
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (k : ℕ → ι → PowerSeries K) (Q : ι → K)
    (n : ℕ) (hn : 6 ≤ n)
    (hpaths : ∀ r ∈ DiskKernelRows.columns n,
      ∃ l M t, hardWord l M t = [k 1] ++ r.map k ∧
        CayleySplitSoft.Physical G Q l M t) :
    Order 3 (DiskSourceRelabel.diskSourceOf (metric G)
      (actualPeriod (LaurentSeries K))
      (fun i => lift (k i)) (lift (CayleyCollinearInterpolation.parent Q)) n) := by
  exact DiskSingletSoft.diskSource_order_three family G k Q n hn hpaths

/-- The polynomial degree input of 034 is now the proved actual BG family.
The remaining leading-channel and numerator-representation premises are kept. -/
theorem actual_disk_numerator_degree
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {N : ℕ} (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hreg : DiskShiftDegree.DiskLeadingRegular G p a)
    (numDisk : Polynomial K)
    (hrep : algebraMap (Polynomial K) (RatFunc K) numDisk =
      DiskShiftFamily.diskAz family G p a *
        SourceDenominator.cden (CayleyDegree.metric G)
          ((DiskShiftFamily.hardWord N).map (ChiralShift.shifted p a))) :
    numDisk.natDegree ≤ 8 + 2 * (SourceDenominator.civs N).card := by
  exact DiskShiftDegree.hdeg_of_hrep family family_degree G p a hreg numDisk hrep

end
end YMEYM.DiskActualPeriodApplications
