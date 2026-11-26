import YMEYM.DiskProperContact085

/-! Root-mass transport of the candidate's endpoint terms needs only
strictly shorter words: an endpoint deletes one distinguished letter. -/
set_option autoImplicit false
namespace YMEYM.DiskProperEndpoint085

open DiskPeriodBG DiskDomainCubic DiskDomainQuadratic DiskDomainMass
open DiskSineCandidate074 DiskSineContactMass077 DiskAmputatedSine085 DiskProperContact085
open DiskWeightedInsertion DiskInsertionMoments DiskEndpointOperator
open DiskInsertionMass DiskInsertionQuadratic DiskLeadingInsertion

variable {K : Type*} [Field K]

theorem endpoint_congr_proper (x : ℕ) (f g : List ℕ → K)
    (B : List ℕ)
    (h : ∀ U : List ℕ, U.Sublist B → U.length < B.length → f U = g U) :
    endpoint x f B = endpoint x g B := by
  cases B using List.reverseRecOn with
  | nil => simp [endpoint_nil]
  | append_singleton M b =>
    cases M with
    | nil => simp [endpoint_single]
    | cons a T =>
      rw [List.cons_append, endpoint_edges, endpoint_edges]
      have hleft : f (a :: T) = g (a :: T) := by
        apply h
        · simpa only [List.cons_append] using
            (List.sublist_append_left (a :: T) [b])
        · simp
      have hright : f (T ++ [b]) = g (T ++ [b]) := by
        apply h
        · exact List.sublist_append_right [a] (T ++ [b])
        · exact Nat.lt_succ_self _
      simp only [hleft, hright]

theorem endpoint_correction_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * endpoint x (fun C => correctionCurrent s C A) B =
      endpoint x (fun C => (numer s A C).2) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B := by
  have he := endpoint_mass s x (fun C => correctionCurrent s C A) B
  have hc : gradient (sp s x) (fun C => correctionCurrent s C A) =
      (fun C => gradient (sp s x) (correctionCurrent s C) A) :=
    funext (fun C => gradient_correction_support s (sp s x) C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C * correctionCurrent s C A) B =
      endpoint x (fun C => (numer s A C).2) B := by
    apply endpoint_congr_proper
    intro C hC hlen
    exact correction_mass_domain s A C (hr C hC hlen C (List.Sublist.refl C))
  rw [hm] at he
  linear_combination -he

theorem endpoint_gradient2_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * endpoint x
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B := by
  have he := endpoint_mass s x
    (fun C => gradient2 (sp s x) (domainCurrent s C) A) B
  have hc : gradient (sp s x)
      (fun C => gradient2 (sp s x) (domainCurrent s C) A) =
      (fun C => gradient3 (sp s x) (domainCurrent s C) A) :=
    funext (fun C => gradient_cross_cubic s x C A)
  rw [hc] at he
  have hm : endpoint x (fun C => sA s C *
      gradient2 (sp s x) (domainCurrent s C) A) B =
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B := by
    apply endpoint_congr_proper
    intro C hC hlen
    unfold gradient2
    dsimp only
    rw [← leading_mass_domain s A C (hr C hC hlen C (List.Sublist.refl C))]
    ring
  rw [hm] at he
  linear_combination -he

theorem sine_linear_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineLinear s x B A =
      endpoint x (fun C => (numer s A C).2) B -
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B -
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B := by
  have h1 := endpoint_correction_mass_proper s x B A hr
  have h2 := endpoint_gradient2_mass_proper s x B A hr
  unfold sineLinear
  linear_combination h1 - h2

theorem sine_closed_mass_proper (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) :
    sA s B * sineClosed s x B A =
      endpoint x (fun C => (numer s A C).2) B -
      endpoint x (fun C =>
        gradient2 (sp s x) (fun v => (numer s v C).1) A) B +
      endpoint x (fun C => gradient (sp s x) (correctionCurrent s C) A) B -
      endpoint x (fun C => gradient3 (sp s x) (domainCurrent s C) A) B +
      gradient (sp s x) (higherSineContact s x B) A +
      gradient (sp s x) (crossSineContact s x B) A := by
  unfold sineClosed
  rw [mul_add, sine_linear_mass_proper s x B A hr]
  rw [DiskSineClosedMass077.gradient_smul_current]
  have hm : (fun v => sA s B * sineContact s x B v) =
      fun v => higherSineContact s x B v + crossSineContact s x B v :=
    funext (fun v => sine_contact_mass_split_proper s x B v hr)
  rw [hm]
  simp only [gradient, mul_add]
  ring

end YMEYM.DiskProperEndpoint085
