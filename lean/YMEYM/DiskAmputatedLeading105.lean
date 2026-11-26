import YMEYM.DiskProperEndpoint085

/-! The actual leading numerator insertion survives on a zero whole root.
Only proper second-word subchannels are divided in the imported BG current. -/
set_option autoImplicit false

namespace YMEYM.DiskAmputatedLeading105

open DiskPeriodBG DiskWeightedInsertion DiskEndpointOperator
open DiskInsertionMass DiskInsertionQuadratic DiskLeadingInsertion DiskLeadingDuality
open DiskAmputatedSine085 DiskProperEndpoint085
open CayleyRowIdentity

variable {K : Type*} [Field K]

/-- The numerator product rule, with its indispensable prefix-weight boundary
term, remains valid when the whole second word is not regular. -/
theorem weighted_numer_endpoint_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => (numer s B w).1) A =
      endpoint x (fun w => (numer s w A).1) B +
        endpoint x (fun w => (w.map (sp s x)).sum * (phi s w A).1) B := by
  rw [weighted_numer, endpoint_numer]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  have hleft : Regular s p.1 := proper_regular_decomp2_left s B hr p hp
  have hright : Regular s p.2 := proper_regular_decomp2_right s B hr p hp
  have hleftFn : weighted (sp s x) x (fun w => (phi s p.1 w).1) =
      (fun v => endpoint x (fun w => (phi s w v).1) p.1) := by
    funext v
    exact weighted_current s x p.1 v hleft
  have hrightFn : weighted (sp s x) x (fun w => (phi s p.2 w).1) =
      (fun v => endpoint x (fun w => (phi s w v).1) p.2) := by
    funext v
    exact weighted_current s x p.2 v hright
  rw [hleftFn, hrightFn]

/-- The endpoint only evaluates strictly shorter words. Its numerator may
therefore be replaced by mass times current without assuming `Regular s B`. -/
theorem endpoint_numer_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    endpoint x (fun w => (numer s w A).1) B =
      sA s B * endpoint x (fun w => (phi s w A).1) B -
        endpoint x (fun w => (w.map (sp s x)).sum * (phi s w A).1) B := by
  calc
    endpoint x (fun w => (numer s w A).1) B =
        endpoint x (fun w => sA s w * (phi s w A).1) B := by
      apply endpoint_congr_proper
      intro U hsub hshort
      exact (mass_current s U A
        (fun htwo => hr U hsub hshort U (List.Sublist.refl U) htwo)).symm
    _ = _ := endpoint_mass s x (fun w => (phi s w A).1) B

/-- Actual leading BG numerator BCJ insertion after amputating the second
word's root propagator. The full root may have zero mass. -/
theorem weighted_numer_eq_root_mass_endpoint (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => (numer s B w).1) A =
      sA s B * endpoint x (fun w => (phi s w A).1) B := by
  calc
    weighted (sp s x) x (fun w => (numer s B w).1) A =
        endpoint x (fun w => (numer s w A).1) B +
          endpoint x (fun w => (w.map (sp s x)).sum * (phi s w A).1) B :=
      weighted_numer_endpoint_proper s x B A hr
    _ = _ := by
      rw [endpoint_numer_mass_proper s x B A hr]
      ring

/-- The same actual numerator row with its two word slots transposed. -/
theorem weighted_numer_transposed_eq_root_mass_endpoint
    (s : ℕ → ℕ → K) (x : ℕ) (B A : List ℕ)
    (hr : ProperRegular s B) :
    weighted (sp s x) x (fun w => (numer s w B).1) A =
      sA s B * endpoint x (fun w => (phi s w A).1) B := by
  have ht : (fun w => (numer s w B).1) =
      (fun w => (numer s B w).1) := by
    funext w
    exact numer_fst_transpose s w B
  rw [ht]
  exact weighted_numer_eq_root_mass_endpoint s x B A hr

theorem weighted_numer_zero_on_zero_root (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B)
    (hroot : sA s B = 0) :
    weighted (sp s x) x (fun w => (numer s w B).1) A = 0 := by
  rw [weighted_numer_transposed_eq_root_mass_endpoint s x B A hr,
    hroot, zero_mul]

/-- The first-order monodromy prefix is the Mandelstam sum over the letters
strictly before the inserted `x`. The two orientations agree because `sp`
is symmetric by definition. -/
theorem prefix_mass_orientation (s : ℕ → ℕ → K) (x : ℕ)
    (P : List ℕ) :
    (P.map (sp s x)).sum = (P.map fun i => sp s i x).sum := by
  congr 1
  apply List.map_congr_left
  intro i _
  exact sp_comm s x i

/-- Literal cut expansion of the actual leading numerator. The cut list
counts positions, so repeated physical momenta are not collapsed. -/
theorem cut_numer_eq_root_mass_endpoint (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    ((cuts A).map fun p =>
      (p.1.map fun i => sp s i x).sum *
        (numer s (p.1 ++ x :: p.2) B).1).sum =
      sA s B * endpoint x (fun w => (phi s w A).1) B := by
  calc
    _ = ((cuts A).map fun p =>
          (p.1.map (sp s x)).sum *
            (numer s (p.1 ++ x :: p.2) B).1).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      rw [prefix_mass_orientation s x p.1]
    _ = weighted (sp s x) x (fun w => (numer s w B).1) A := by
      exact (weighted_cuts (sp s x) x (fun w => (numer s w B).1) A).symm
    _ = _ := weighted_numer_transposed_eq_root_mass_endpoint s x B A hr

theorem cut_numer_zero_on_zero_root (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B)
    (hroot : sA s B = 0) :
    ((cuts A).map fun p =>
      (p.1.map fun i => sp s i x).sum *
        (numer s (p.1 ++ x :: p.2) B).1).sum = 0 := by
  rw [cut_numer_eq_root_mass_endpoint s x B A hr, hroot, zero_mul]

end YMEYM.DiskAmputatedLeading105
