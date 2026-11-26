import YMEYM.DiskDomainSine
import YMEYM.DiskCorrectionEquation

/-! Mass equations for the actual first-word insertion currents.
Only the root of the fixed second word must be nonzero at this step. -/
set_option autoImplicit false
namespace YMEYM.DiskDomainMass
open DiskPeriodBG DiskLeadingDuality DiskInsertionMass DiskCorrectionEquation
open DiskDomainCubic DiskDomainQuartic DiskDomainQuadratic DiskDomainSine
open DiskInsertionMoments DiskWeightedInsertion
variable {K : Type*} [Field K]

theorem leading_mass_domain (s : ℕ → ℕ → K) (A B : List ℕ)
    (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * domainCurrent s B A = (numer s A B).1 := by
  unfold domainCurrent
  rw [phi_fst_transpose s A B, mass_current s B A hr, numer_fst_transpose s B A]

theorem correction_mass_domain (s : ℕ → ℕ → K) (A B : List ℕ)
    (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * correctionCurrent s B A = (numer s A B).2 := by
  unfold correctionCurrent
  by_cases hp : B.Perm A
  · rw [sA_perm s hp]
    apply mass_correction s A B
    intro hA
    have hB : 2 ≤ B.length := by rw [hp.length_eq];exact hA
    simpa only [sA_perm s hp] using hr hB
  · rw [phi_zero_of_not_perm s hp]
    simp only [mul_zero]
    exact (numer_correction_support s A B hp).symm

theorem cosine_mass (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (A B : List ℕ)
    (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * cosineCurrent s wt x B A =
      DiskWeightedInsertion.insert x (fun w => (numer s w B).2) A -
      3 * moment2 wt x (fun w => (numer s w B).1) A := by
  have h0 : (fun w => (numer s w B).1) =
      (fun w => sA s B * domainCurrent s B w) :=
    funext (fun w => (leading_mass_domain s w B hr).symm)
  have h2 : (fun w => (numer s w B).2) =
      (fun w => sA s B * correctionCurrent s B w) :=
    funext (fun w => (correction_mass_domain s w B hr).symm)
  rw [h0,h2,insert_mul,moment2_mul]
  unfold cosineCurrent
  ring

theorem sine_mass (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ) (A B : List ℕ)
    (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * sineCurrent s wt x B A =
      weighted wt x (fun w => (numer s w B).2) A -
      moment3 wt x (fun w => (numer s w B).1) A := by
  have h0 : (fun w => (numer s w B).1) =
      (fun w => sA s B * domainCurrent s B w) :=
    funext (fun w => (leading_mass_domain s w B hr).symm)
  have h2 : (fun w => (numer s w B).2) =
      (fun w => sA s B * correctionCurrent s B w) :=
    funext (fun w => (correction_mass_domain s w B hr).symm)
  rw [h0,h2,weighted_mul,moment3_mul]
  unfold sineCurrent
  ring

theorem cosine_current_recursion (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * cosineCurrent s wt x B A =
      ((decomp2 B).map fun b => cosineQuadratic s wt x b.1 b.2 A).sum +
      ((decomp3 B).map fun b => cubicDomainBoundary s x b.1 b.2.1 b.2.2 A).sum +
      ((decomp4 B).map fun b =>
        quarticDomainBoundary s x b.1 b.2.1 b.2.2.1 b.2.2.2 A).sum := by
  rw [cosine_mass s wt x A B hr]
  exact cosine_numerator_recursion s wt x A B

theorem sine_current_recursion (s : ℕ → ℕ → K) (wt : ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : 2 ≤ B.length → sA s B ≠ 0) :
    sA s B * sineCurrent s wt x B A =
      ((decomp2 B).map fun b => sineQuadratic s wt x b.1 b.2 A).sum +
      weighted wt x (fun w => cubPart s (phi s) w B) A +
      weighted wt x (fun w => quartPart (phi s) w B) A := by
  rw [sine_mass s wt x A B hr]
  exact sine_numerator_recursion s wt x A B

end YMEYM.DiskDomainMass
