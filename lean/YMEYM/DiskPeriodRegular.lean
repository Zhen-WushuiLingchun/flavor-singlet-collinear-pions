import YMEYM.DiskPeriodBG
import YMEYM.DiskSource
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Regular specialization of the six-input BG period

The BG current is first formed over free Mandelstam indeterminates. Its product
with the KLT kernel is proved to have a unique polynomial representative.
Only that representative is evaluated at physical data. In particular,
specialization permits s1234 = 0; it never evaluates a BG division there.
The construction is six-input only. General multiplicity remains open.
-/

set_option autoImplicit false

namespace YMEYM.DiskPeriodRegular
noncomputable section

open MvPolynomial

/-- The displayed matrix over a ring. Its body is a literal copy of P2six;
`matrix_eq_frozen` checks that copy, rather than assuming a new period identity. -/
def matrixPoly {R : Type*} [CommRing R] (s : ℕ → ℕ → R) : Fin 6 → Fin 6 → R :=
  ![
    ![(s 1 2)*(-(s 2 3) - (s 2 4) - (s 2 5)) + (-(s 1 4) - (s 2 4) - (s 3 4))*(s 4 5) - ((s 1 2) + (s 1 3) + (s 2 3))*((s 3 4) + (s 3 5) + (s 4 5)),
      -((-(s 1 4) - (s 2 4))*(s 3 5)),
      -((s 1 3)*(-(s 2 4) - (s 2 5))),
      (s 1 3)*(s 2 5),
      (s 1 4)*(s 3 5),
      -((s 1 4)*(s 2 5))],
    ![-((-(s 1 3) - (s 2 3))*(s 4 5)),
      (s 1 2)*(-(s 2 3) - (s 2 4) - (s 2 5)) + (-(s 1 3) - (s 2 3) - (s 3 4))*(s 3 5) - ((s 1 2) + (s 1 4) + (s 2 4))*((s 3 4) + (s 3 5) + (s 4 5)),
      (s 1 3)*(s 4 5),
      -((s 1 3)*(s 2 5)),
      -((s 1 4)*(-(s 2 3) - (s 2 5))),
      (s 1 4)*(s 2 5)],
    ![-((s 1 2)*(-(s 3 4) - (s 3 5))),
      (s 1 2)*(s 3 5),
      (s 1 3)*(-(s 2 3) - (s 3 4) - (s 3 5)) + (-(s 1 4) - (s 2 4) - (s 3 4))*(s 4 5) - ((s 1 2) + (s 1 3) + (s 2 3))*((s 2 4) + (s 2 5) + (s 4 5)),
      -((s 2 5)*(-(s 1 4) - (s 3 4))),
      -((s 1 4)*(s 3 5)),
      (s 1 4)*(s 2 5)],
    ![(s 1 2)*(s 4 5),
      -((s 1 2)*(s 3 5)),
      -((-(s 1 2) - (s 2 3))*(s 4 5)),
      (-(s 1 2) - (s 2 3) - (s 2 4))*(s 2 5) + (s 1 3)*(-(s 2 3) - (s 3 4) - (s 3 5)) - ((s 1 3) + (s 1 4) + (s 3 4))*((s 2 4) + (s 2 5) + (s 4 5)),
      (s 1 4)*(s 3 5),
      -((s 1 4)*(-(s 2 3) - (s 3 5)))],
    ![(s 1 2)*(s 4 5),
      -((s 1 2)*(-(s 3 4) - (s 4 5))),
      -((s 1 3)*(s 4 5)),
      (s 1 3)*(s 2 5),
      (-(s 1 3) - (s 2 3) - (s 3 4))*(s 3 5) - ((s 1 2) + (s 1 4) + (s 2 4))*((s 2 3) + (s 2 5) + (s 3 5)) + (s 1 4)*(-(s 2 4) - (s 3 4) - (s 4 5)),
      -((s 2 5)*(-(s 1 3) - (s 3 4)))],
    ![-((s 1 2)*(s 4 5)),
      (s 1 2)*(s 3 5),
      (s 1 3)*(s 4 5),
      -((s 1 3)*(-(s 2 4) - (s 4 5))),
      -((-(s 1 2) - (s 2 4))*(s 3 5)),
      (-(s 1 2) - (s 2 3) - (s 2 4))*(s 2 5) - ((s 1 3) + (s 1 4) + (s 3 4))*((s 2 3) + (s 2 5) + (s 3 5)) + (s 1 4)*(-(s 2 4) - (s 3 4) - (s 4 5))]]

theorem matrix_eq_frozen {K : Type*} [Field K] (s : ℕ → ℕ → K) :
    matrixPoly s = DiskKernelRows.P2six s := rfl

theorem map_matrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → ℕ → R) (i j : Fin 6) :
    f (matrixPoly s i j) = matrixPoly (fun a b => f (s a b)) i j := by
  fin_cases i <;> fin_cases j <;> simp [matrixPoly]

/-- The exact eleven BG auxiliary denominators; not the physical regular domain. -/
def channels {R : Type*} [CommRing R] (s : ℕ → ℕ → R) : Fin 11 → R :=
  ![s 1 2, s 1 3, s 1 4, s 2 3, s 2 4, s 3 4,
    s 1 2 + s 1 3 + s 2 3, s 1 2 + s 1 4 + s 2 4,
    s 1 3 + s 1 4 + s 3 4, s 2 3 + s 2 4 + s 3 4,
    s 1 2 + s 1 3 + s 1 4 + s 2 3 + s 2 4 + s 3 4]

def BGRegular {R : Type*} [CommRing R] (s : ℕ → ℕ → R) : Prop :=
  ∀ i, channels s i ≠ 0

theorem map_channels {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → ℕ → R) (i : Fin 11) :
    f (channels s i) = channels (fun a b => f (s a b)) i := by
  fin_cases i <;> simp [channels]

theorem BG_eq_matrix {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (h : BGRegular s) (i j : Fin 6) :
    DiskPeriodBG.P2BG 6 s (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) =
      matrixPoly s i j := by
  rw [matrix_eq_frozen]
  exact DiskPeriodBG.P2BG_six s (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
    (h 6) (h 7) (h 8) (h 9) (h 10) i j

abbrev PeriodRing := MvPolynomial (ℕ × ℕ) ℚ
abbrev PeriodField := FractionRing PeriodRing

def indeterminates (a b : ℕ) : PeriodRing := X (a, b)
def freeMandelstam (a b : ℕ) : PeriodField :=
  algebraMap PeriodRing PeriodField (indeterminates a b)
def periodPolynomial (i j : Fin 6) : PeriodRing := matrixPoly indeterminates i j

theorem variables_regular : BGRegular indeterminates := by
  intro i h
  have he := congrArg (MvPolynomial.eval (fun _ : ℕ × ℕ => (1 : ℚ))) h
  fin_cases i <;> norm_num [channels, indeterminates] at he

theorem free_regular : BGRegular freeMandelstam := by
  intro i h
  have he : algebraMap PeriodRing PeriodField (channels indeterminates i) = 0 := by
    rw [map_channels]
    exact h
  exact variables_regular i ((IsFractionRing.injective PeriodRing PeriodField)
    (he.trans (map_zero (algebraMap PeriodRing PeriodField)).symm))

/-- The rational BG object equals the polynomial image before any endpoint restriction. -/
theorem generic_BG_eq_polynomial (i j : Fin 6) :
    DiskPeriodBG.P2BG 6 freeMandelstam (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) =
      algebraMap PeriodRing PeriodField (periodPolynomial i j) := by
  rw [BG_eq_matrix freeMandelstam free_regular]
  exact (map_matrix (algebraMap PeriodRing PeriodField) indeterminates i j).symm

/-- Polynomial representative uniqueness follows from the actual fraction-field embedding. -/
theorem unique_polynomial (i j : Fin 6) :
    ∃! p : PeriodRing, algebraMap PeriodRing PeriodField p =
      DiskPeriodBG.P2BG 6 freeMandelstam (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) := by
  refine ⟨periodPolynomial i j, (generic_BG_eq_polynomial i j).symm, ?_⟩
  intro p hp
  exact (IsFractionRing.injective PeriodRing PeriodField) (hp.trans (generic_BG_eq_polynomial i j))

/-- Selected by the proved BG representation property, rather than by endpoint data. -/
def regularRepresentative (i j : Fin 6) : PeriodRing :=
  Classical.choose (unique_polynomial i j).exists

theorem regularRepresentative_spec (i j : Fin 6) :
    algebraMap PeriodRing PeriodField (regularRepresentative i j) =
      DiskPeriodBG.P2BG 6 freeMandelstam (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) :=
  Classical.choose_spec (unique_polynomial i j).exists

theorem regularRepresentative_eq_polynomial (i j : Fin 6) :
    regularRepresentative i j = periodPolynomial i j :=
  (IsFractionRing.injective PeriodRing PeriodField)
    ((regularRepresentative_spec i j).trans (generic_BG_eq_polynomial i j))

variable {K : Type*} [Field K] [CharZero K]

/-- Specialization acts on the polynomial ring, not on its whole fraction field. -/
def regularPeriod (s : ℕ → ℕ → K) (i j : Fin 6) : K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
    (regularRepresentative i j)

theorem regularPeriod_eq_matrix (s : ℕ → ℕ → K) (i j : Fin 6) :
    regularPeriod s i j = matrixPoly s i j := by
  unfold regularPeriod
  rw [regularRepresentative_eq_polynomial]
  unfold periodPolynomial
  rw [map_matrix]
  simp [indeterminates]

theorem regularPeriod_eq_frozen (s : ℕ → ℕ → K) (i j : Fin 6) :
    regularPeriod s i j = DiskKernelRows.P2six s i j := by
  rw [regularPeriod_eq_matrix, matrix_eq_frozen]

theorem regularPeriod_agrees_BG (s : ℕ → ℕ → K) (h : BGRegular s) (i j : Fin 6) :
    regularPeriod s i j =
      DiskPeriodBG.P2BG 6 s (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) := by
  rw [regularPeriod_eq_matrix, BG_eq_matrix s h]

/-- Word-indexed six-input period. Only the six basis words enter the source. -/
def periodWords (s : ℕ → ℕ → K) (a b : List ℕ) : K :=
  regularPeriod s (DiskKernelRows.idxSix a) (DiskKernelRows.idxSix b)

theorem periodWords_basis (s : ℕ → ℕ → K) (i j : Fin 6) :
    periodWords s (DiskKernelRows.colSix i) (DiskKernelRows.colSix j) =
      DiskKernelRows.P2six s i j := by
  simp only [periodWords, DiskKernelRows.idxSix_colSix, regularPeriod_eq_frozen]

variable {V : Type*} [AddCommGroup V] [Module K V]

def regularDiskSix (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) : K :=
  DiskSource.diskSource B k P 6 (periodWords (DiskSource.mandelstam B k P 6))

/-- The actual six-input identity with the regular BG period, with no auxiliary BG
denominator hypothesis and no assumed period agreement. -/
theorem regularDiskSix_eq_treeSum (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 → B (k i) (k i) = 0)
    (hP : B P P = 0) (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), k i) + P = 0)
    (hreg : DiskSource.RegularChannels B k P 6) :
    regularDiskSix B k P =
      ChiralAction.treeSum B P ((List.range (6 - 2)).map fun i => k (i + 1)) := by
  exact DiskSource.theorem1Statement_six_of_P2six B
    (fun _ => periodWords (DiskSource.mandelstam B k P 6)) k P
    (periodWords_basis _) hsymm hnull hP hcons hreg

end
end YMEYM.DiskPeriodRegular
