import YMEYM.DiskProperContact125

/-! Proper channel support for the three- and four-vertex source defects. -/
set_option autoImplicit false

namespace YMEYM.DiskProperSource125

open DiskPeriodBG DiskLeadingInsertion DiskAmputatedSine085
open DiskContactForcing DiskContactVertices DiskWordConvolution
open DiskEndpointOperator DiskWeightedInsertion DiskInsertionQuadratic
open DiskContactMulticuts DiskContactMass DiskContactCovariance DiskContactQuartic
open DiskProperContact125 DiskCorrectionInsertionRecursion
open DiskCorrectionInsertionClosed DiskContactCuts

variable {K : Type*} [Field K]

theorem regular_split3_proper (s : ℕ → ℕ → K) (A U V W : List ℕ)
    (hr : ProperRegular s A) (hcat : U ++ V ++ W = A)
    (hU : U ≠ []) (hV : V ≠ []) (hW : W ≠ []) :
    Regular s U ∧ Regular s V ∧ Regular s W := by
  have hu : U.Sublist A := by
    rw [← hcat]
    exact (List.sublist_append_left U V).trans
      (List.sublist_append_left (U ++ V) W)
  have hv : V.Sublist A := by
    rw [← hcat]
    exact (List.sublist_append_right U V).trans
      (List.sublist_append_left (U ++ V) W)
  have hw : W.Sublist A := by
    rw [← hcat]
    exact List.sublist_append_right (U ++ V) W
  have hl : U.length + V.length + W.length = A.length := by
    rw [← hcat, List.length_append, List.length_append]
  have hUl : 0 < U.length := List.length_pos_iff.mpr hU
  have hVl : 0 < V.length := List.length_pos_iff.mpr hV
  have hWl : 0 < W.length := List.length_pos_iff.mpr hW
  exact ⟨hr U hu (by omega), hr V hv (by omega), hr W hw (by omega)⟩

theorem regular_split4_proper (s : ℕ → ℕ → K) (A U V W T : List ℕ)
    (hr : ProperRegular s A) (hcat : U ++ V ++ W ++ T = A)
    (hU : U ≠ []) (hV : V ≠ []) (hW : W ≠ []) (hT : T ≠ []) :
    Regular s U ∧ Regular s V ∧ Regular s W ∧ Regular s T := by
  have hu : U.Sublist A := by
    rw [← hcat]
    exact (List.sublist_append_left U V).trans
      ((List.sublist_append_left (U ++ V) W).trans
        (List.sublist_append_left (U ++ V ++ W) T))
  have hv : V.Sublist A := by
    rw [← hcat]
    exact (List.sublist_append_right U V).trans
      ((List.sublist_append_left (U ++ V) W).trans
        (List.sublist_append_left (U ++ V ++ W) T))
  have hw : W.Sublist A := by
    rw [← hcat]
    exact (List.sublist_append_right (U ++ V) W).trans
      (List.sublist_append_left (U ++ V ++ W) T)
  have ht : T.Sublist A := by
    rw [← hcat]
    exact List.sublist_append_right (U ++ V ++ W) T
  have hl : U.length + V.length + W.length + T.length = A.length := by
    rw [← hcat, List.length_append, List.length_append, List.length_append]
  have hUl : 0 < U.length := List.length_pos_iff.mpr hU
  have hVl : 0 < V.length := List.length_pos_iff.mpr hV
  have hWl : 0 < W.length := List.length_pos_iff.mpr hW
  have hTl : 0 < T.length := List.length_pos_iff.mpr hT
  exact ⟨hr U hu (by omega), hr V hv (by omega), hr W hw (by omega),
    hr T ht (by omega)⟩

theorem endpoint_zero (x : ℕ) (A : List ℕ) :
    endpoint x (fun _ => (0 : K)) A = 0 := by
  unfold endpoint
  simp [convolution_zero_left, convolution_zero_right]

theorem edge0_nil (s : ℕ → ℕ → K) (x : ℕ) :
    edge0 s x [] = (fun _ => (0 : K)) := by
  funext B
  exact endpoint_nil x (fun U => current0 s U B)

theorem normalizedCubic_nil_first (s : ℕ → ℕ → K) (V W : List ℕ) :
    normalizedCubic s [] V W = (fun _ => (0 : K)) := by
  funext B
  simp [normalizedCubic, r3, l3, kdot, current0_nil,
    commutator_zero_left_fun, commutator_zero_left]

theorem normalizedCubic_nil_second (s : ℕ → ℕ → K) (U W : List ℕ) :
    normalizedCubic s U [] W = (fun _ => (0 : K)) := by
  funext B
  simp [normalizedCubic, kdot]

theorem normalizedCubic_nil_third (s : ℕ → ℕ → K) (U V : List ℕ) :
    normalizedCubic s U V [] = (fun _ => (0 : K)) := by
  funext B
  simp [normalizedCubic, r3, l3, kdot, current0_nil,
    commutator_zero_right_fun, commutator_zero_right]

theorem cubic_defect_nil_first (s : ℕ → ℕ → K) (x : ℕ)
    (V W B : List ℕ) :
    weighted (sp s x) x (normalizedCubic s [] V W) B -
      endpoint x (fun Z => normalizedCubic s Z V W B) [] -
      endpoint x (fun Z => normalizedCubic s [] Z W B) V -
      endpoint x (fun Z => normalizedCubic s [] V Z B) W =
      rawCubicBoundary s x [] V W B + cubicTransportVertex s x [] V W B := by
  simp [normalizedCubic_nil_first, weighted_zero, endpoint_nil, endpoint_zero,
    rawCubicBoundary, cubicTransportVertex, edge0_nil, current0_nil,
    r3, l3, kdot, letter, commutator_zero_left_fun,
    commutator_zero_left]

theorem cubic_defect_nil_second (s : ℕ → ℕ → K) (x : ℕ)
    (U W B : List ℕ) :
    weighted (sp s x) x (normalizedCubic s U [] W) B -
      endpoint x (fun Z => normalizedCubic s Z [] W B) U -
      endpoint x (fun Z => normalizedCubic s U Z W B) [] -
      endpoint x (fun Z => normalizedCubic s U [] Z B) W =
      rawCubicBoundary s x U [] W B + cubicTransportVertex s x U [] W B := by
  simp [normalizedCubic_nil_second, weighted_zero, endpoint_nil, endpoint_zero,
    rawCubicBoundary, cubicTransportVertex, edge0_nil, current0_nil,
    r3, l3, kdot, letter, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_left, commutator_zero_right]

theorem cubic_defect_nil_third (s : ℕ → ℕ → K) (x : ℕ)
    (U V B : List ℕ) :
    weighted (sp s x) x (normalizedCubic s U V []) B -
      endpoint x (fun Z => normalizedCubic s Z V [] B) U -
      endpoint x (fun Z => normalizedCubic s U Z [] B) V -
      endpoint x (fun Z => normalizedCubic s U V Z B) [] =
      rawCubicBoundary s x U V [] B + cubicTransportVertex s x U V [] B := by
  simp [normalizedCubic_nil_third, weighted_zero, endpoint_nil, endpoint_zero,
    rawCubicBoundary, cubicTransportVertex, edge0_nil, current0_nil,
    r3, l3, kdot, letter, commutator_zero_right_fun, commutator_zero_right]

/-- The 064 cubic source covariance does not need the full root mass. -/
theorem cubic_forcing_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    weighted (sp s x) x (fun W => cubPart s (phi s) A W) B -
      endpoint x (fun U => cubPart s (phi s) U B) A =
      quadraticSource s x A B + cubicTransport s x A B := by
  simp only [cubic_allCuts_normalized, weighted_triSum_parameter, endpoint_triSum]
  rw [← cubic_boundary_sum, ← cubic_transport_sum, ← triSum_add]
  have he : ∀ U V W, U ++ V ++ W = A →
      weighted (sp s x) x (normalizedCubic s U V W) B -
        endpoint x (fun Z => normalizedCubic s Z V W B) U -
        endpoint x (fun Z => normalizedCubic s U Z W B) V -
        endpoint x (fun Z => normalizedCubic s U V Z B) W =
        rawCubicBoundary s x U V W B + cubicTransportVertex s x U V W B := by
    intro U V W hcat
    by_cases hU : U = []
    · subst U
      exact cubic_defect_nil_first s x V W B
    by_cases hV : V = []
    · subst V
      exact cubic_defect_nil_second s x U W B
    by_cases hW : W = []
    · subst W
      exact cubic_defect_nil_third s x U V B
    obtain ⟨hu, hv, hw⟩ := regular_split3_proper s A U V W hr hcat hU hV hW
    exact cubic_vertex_defect s x U V W B hu hv hw
  have hh := triSum_congr _ _ A he
  simp only [triSum_sub, triSum_add] at hh ⊢
  linear_combination hh

theorem quarticVertex_nil_first (s : ℕ → ℕ → K) (V W T : List ℕ) :
    quarticVertex s [] V W T = (fun _ => (0 : K)) := by
  funext B
  simp [quarticVertex, current0_nil, commutator_zero_left_fun,
    commutator_zero_left]

theorem quarticVertex_nil_second (s : ℕ → ℕ → K) (U W T : List ℕ) :
    quarticVertex s U [] W T = (fun _ => (0 : K)) := by
  funext B
  simp [quarticVertex, current0_nil, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_left]

theorem quarticVertex_nil_third (s : ℕ → ℕ → K) (U V T : List ℕ) :
    quarticVertex s U V [] T = (fun _ => (0 : K)) := by
  funext B
  simp [quarticVertex, current0_nil, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_right]

theorem quarticVertex_nil_fourth (s : ℕ → ℕ → K) (U V W : List ℕ) :
    quarticVertex s U V W [] = (fun _ => (0 : K)) := by
  funext B
  simp [quarticVertex, current0_nil, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_right]

theorem quartic_defect_nil_first (s : ℕ → ℕ → K) (x : ℕ)
    (V W T B : List ℕ) :
    weighted (sp s x) x (quarticVertex s [] V W T) B -
      endpoint x (fun Z => quarticVertex s Z V W T B) [] -
      endpoint x (fun Z => quarticVertex s [] Z W T B) V -
      endpoint x (fun Z => quarticVertex s [] V Z T B) W -
      endpoint x (fun Z => quarticVertex s [] V W Z B) T =
      quarticBoundaryVertex s x [] V W T B := by
  simp [quarticVertex_nil_first, weighted_zero, endpoint_nil, endpoint_zero,
    quarticBoundaryVertex, quarticSlot0, quarticSlot1, quarticSlot2, quarticSlot3,
    current0_nil, r3, l3, letter, commutator_zero_left_fun,
    commutator_zero_left]

theorem quartic_defect_nil_second (s : ℕ → ℕ → K) (x : ℕ)
    (U W T B : List ℕ) :
    weighted (sp s x) x (quarticVertex s U [] W T) B -
      endpoint x (fun Z => quarticVertex s Z [] W T B) U -
      endpoint x (fun Z => quarticVertex s U Z W T B) [] -
      endpoint x (fun Z => quarticVertex s U [] Z T B) W -
      endpoint x (fun Z => quarticVertex s U [] W Z B) T =
      quarticBoundaryVertex s x U [] W T B := by
  simp [quarticVertex_nil_second, weighted_zero, endpoint_nil, endpoint_zero,
    quarticBoundaryVertex, quarticSlot0, quarticSlot1, quarticSlot2, quarticSlot3,
    current0_nil, r3, l3, letter, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_left, commutator_zero_right]

theorem quartic_defect_nil_third (s : ℕ → ℕ → K) (x : ℕ)
    (U V T B : List ℕ) :
    weighted (sp s x) x (quarticVertex s U V [] T) B -
      endpoint x (fun Z => quarticVertex s Z V [] T B) U -
      endpoint x (fun Z => quarticVertex s U Z [] T B) V -
      endpoint x (fun Z => quarticVertex s U V Z T B) [] -
      endpoint x (fun Z => quarticVertex s U V [] Z B) T =
      quarticBoundaryVertex s x U V [] T B := by
  simp [quarticVertex_nil_third, weighted_zero, endpoint_nil, endpoint_zero,
    quarticBoundaryVertex, quarticSlot0, quarticSlot1, quarticSlot2, quarticSlot3,
    current0_nil, r3, l3, letter, commutator_zero_left_fun,
    commutator_zero_right_fun, commutator_zero_left, commutator_zero_right]

theorem quartic_defect_nil_fourth (s : ℕ → ℕ → K) (x : ℕ)
    (U V W B : List ℕ) :
    weighted (sp s x) x (quarticVertex s U V W []) B -
      endpoint x (fun Z => quarticVertex s Z V W [] B) U -
      endpoint x (fun Z => quarticVertex s U Z W [] B) V -
      endpoint x (fun Z => quarticVertex s U V Z [] B) W -
      endpoint x (fun Z => quarticVertex s U V W Z B) [] =
      quarticBoundaryVertex s x U V W [] B := by
  simp [quarticVertex_nil_fourth, weighted_zero, endpoint_nil, endpoint_zero,
    quarticBoundaryVertex, quarticSlot0, quarticSlot1, quarticSlot2, quarticSlot3,
    current0_nil, r3, l3, letter, commutator_zero_right_fun,
    commutator_zero_right]

theorem quartic_forcing_sum_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    weighted (sp s x) x (fun W => quartPart (phi s) A W) B -
      endpoint x (fun U => quartPart (phi s) U B) A =
      quadSum (fun U V W T => quarticBoundaryVertex s x U V W T B) A := by
  simp only [quartic_allCuts, weighted_quadSum_parameter, endpoint_quadSum]
  have he : ∀ U V W T, U ++ V ++ W ++ T = A →
      weighted (sp s x) x (quarticVertex s U V W T) B -
        endpoint x (fun Z => quarticVertex s Z V W T B) U -
        endpoint x (fun Z => quarticVertex s U Z W T B) V -
        endpoint x (fun Z => quarticVertex s U V Z T B) W -
        endpoint x (fun Z => quarticVertex s U V W Z B) T =
        quarticBoundaryVertex s x U V W T B := by
    intro U V W T hcat
    by_cases hU : U = []
    · subst U
      exact quartic_defect_nil_first s x V W T B
    by_cases hV : V = []
    · subst V
      exact quartic_defect_nil_second s x U W T B
    by_cases hW : W = []
    · subst W
      exact quartic_defect_nil_third s x U V T B
    by_cases hT : T = []
    · subst T
      exact quartic_defect_nil_fourth s x U V W B
    obtain ⟨hu, hv, hw, ht⟩ :=
      regular_split4_proper s A U V W T hr hcat hU hV hW hT
    exact quartic_vertex_defect s x U V W T B hu hv hw ht
  have hh := quadSum_congr _ _ A he
  simp only [quadSum_sub] at hh ⊢
  linear_combination hh

theorem quartic_forcing_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    weighted (sp s x) x (fun W => quartPart (phi s) A W) B -
      endpoint x (fun U => quartPart (phi s) U B) A =
      quarticBoundary s x A B := by
  rw [quartic_forcing_sum_proper s x A B hr, quartic_boundary_sum]

theorem source_covariance_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    weighted (sp s x) x (higher s A) B -
      endpoint x (fun U => higher s U B) A =
      quadraticSource s x A B + cubicSource s x A B := by
  have hc := cubic_forcing_proper s x A B hr
  have hq := quartic_forcing_proper s x A B hr
  have hcancel := source_cancellation s x A B
  unfold higher
  rw [weighted_add, endpoint_add]
  linear_combination hc + hq + hcancel

theorem contact_equation_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    sA s A * contact s x A B =
      bracketSum (current0 s) (contact s x) A B +
      bracketSum (contact s x) (current0 s) A B +
      weighted (sp s x) x (higher s A) B -
      endpoint x (fun U => higher s U B) A := by
  have hm := contact_mass_proper s x A B hr
  have hs := source_covariance_proper s x A B hr
  linear_combination hm - hs

end YMEYM.DiskProperSource125
