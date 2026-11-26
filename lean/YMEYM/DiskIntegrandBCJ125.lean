import YMEYM.DiskCorrectionInsertionClosed
import YMEYM.DiskAmputatedLeading105
import YMEYM.DiskProperSource125

/-! Amputated second-word BCJ for the literal 029 disk numerator. -/
set_option autoImplicit false

namespace YMEYM.DiskIntegrandBCJ125

open DiskPeriodBG DiskWeightedInsertion DiskLeadingInsertion DiskLeadingDuality
open DiskInsertionQuadratic DiskInsertionMass DiskEndpointOperator
open DiskCorrectionInsertionRecursion DiskCorrectionInsertionClosed
open DiskContactMass DiskContactForcing DiskContactQuartic DiskContactCovariance
open DiskContactMulticuts DiskContactCuts DiskContactVertices DiskWordConvolution
open DiskAmputatedSine085 DiskProperEndpoint085 CayleyRowIdentity
open DiskCorrectionEquation DiskProperSource125

variable {K : Type*} [Field K]

/-- The source's three proper daughter words require no nonzero root mass. -/
theorem regular_decomp3_proper (s : ℕ → ℕ → K) (A : List ℕ)
    (hr : ProperRegular s A) (q : List ℕ × List ℕ × List ℕ)
    (hq : q ∈ decomp3 A) :
    Regular s q.1 ∧ Regular s q.2.1 ∧ Regular s q.2.2 := by
  obtain ⟨_, _, _, hconcat⟩ := decomp3_spec hq
  obtain ⟨h1, h2, h3⟩ := decomp3_len hq
  have hu : q.1.Sublist A := by
    rw [← hconcat]
    exact (List.sublist_append_left q.1 q.2.1).trans
      (List.sublist_append_left (q.1 ++ q.2.1) q.2.2)
  have hv : q.2.1.Sublist A := by
    rw [← hconcat]
    exact (List.sublist_append_right q.1 q.2.1).trans
      (List.sublist_append_left (q.1 ++ q.2.1) q.2.2)
  have hw : q.2.2.Sublist A := by
    rw [← hconcat]
    exact List.sublist_append_right (q.1 ++ q.2.1) q.2.2
  exact ⟨hr q.1 hu h1, hr q.2.1 hv h2, hr q.2.2 hw h3⟩

/-- A bracket with vanishing empty slots reads only the two nonempty
`decomp2` blocks, both of which are strictly shorter than its root. -/
theorem bracketSum_congr_decomp (f g f' g' : List ℕ → List ℕ → K)
    (A B : List ℕ)
    (hf0 : ∀ W, f [] W = 0) (hg0 : ∀ W, g [] W = 0)
    (hf0' : ∀ W, f' [] W = 0) (hg0' : ∀ W, g' [] W = 0)
    (hf : ∀ p ∈ decomp2 A, ∀ W, f p.1 W = f' p.1 W)
    (hg : ∀ p ∈ decomp2 A, ∀ W, g p.2 W = g' p.2 W) :
    bracketSum f g A B = bracketSum f' g' A B := by
  rw [bracketSum_decomp f g hf0 hg0,
    bracketSum_decomp f' g' hf0' hg0']
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [funext (hf p hp), funext (hg p hp)]

/-- The 056 defect equation before replacing the full-root numerator by a
divided current. Only proper first-word channels enter the proof. -/
theorem amputated_defect_equation_proper (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) :
    weighted (sp s x) x (fun W => (numer s A W).2) B -
      sA s A * endpoint x (fun U => (phi s U B).2) A =
      bracketSum (current0 s) (defect s x) A B +
      bracketSum (defect s x) (current0 s) A B +
      weighted (sp s x) x (higher s A) B -
      endpoint x (fun U => higher s U B) A := by
  have hw := weighted_numer_correction s x A B
  have hleft := bracketSum_congr_decomp
    (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W)
    (fun U W => (phi s U W).2)
    (fun U W => endpoint x (fun V => (phi s V W).1) U)
    (fun U W => (phi s U W).2) A B
    (by intro W; simp [DiskPeriodBG.phi_nil, weighted_zero])
    (by intro W; simp [DiskPeriodBG.phi_nil])
    (by intro W; exact endpoint_nil x (fun U => (phi s U W).1))
    (by intro W; simp [DiskPeriodBG.phi_nil])
    (fun p hp W => weighted_current s x p.1 W
      (proper_regular_decomp2_left s A hr p hp))
    (fun _ _ _ => rfl)
  have hright := bracketSum_congr_decomp
    (fun U W => (phi s U W).2)
    (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W)
    (fun U W => (phi s U W).2)
    (fun U W => endpoint x (fun V => (phi s V W).1) U) A B
    (by intro W; simp [DiskPeriodBG.phi_nil])
    (by intro W; simp [DiskPeriodBG.phi_nil, weighted_zero])
    (by intro W; simp [DiskPeriodBG.phi_nil])
    (by intro W; exact endpoint_nil x (fun U => (phi s U W).1))
    (fun _ _ _ => rfl)
    (fun p hp W => weighted_current s x p.2 W
      (proper_regular_decomp2_right s A hr p hp))
  rw [hleft, hright] at hw
  have heq := funext (fun U => correction_numer_brackets s U B)
  have he := congrArg (fun f => endpoint x f A) heq
  simp only [endpoint_add, endpoint_bracketSum] at he
  have hm : endpoint x (fun U => (numer s U B).2) A =
      sA s A * endpoint x (fun U => (phi s U B).2) A -
        endpoint x (fun U => (U.map (sp s x)).sum * (phi s U B).2) A := by
    calc
      _ = endpoint x (fun U => sA s U * (phi s U B).2) A := by
        apply endpoint_congr_proper
        intro U hu hshort
        exact (mass_correction s U B
          (fun htwo => hr U hu hshort U (List.Sublist.refl U) htwo)).symm
      _ = _ := endpoint_mass s x (fun U => (phi s U B).2) A
  rw [hm] at he
  unfold defect
  rw [bracketSum_sub_left, bracketSum_sub_right]
  rw [show current0 s = (fun U W => (phi s U W).1) from rfl]
  linear_combination hw - he

/-- The literal 029 correction numerator has a full-root mass factor after
weighted insertion in its second word. No inverse of that mass is used. -/
theorem weighted_numer_correction_eq_mass_endpoint_contact
    (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ)
    (hr : ProperRegular s A) :
    weighted (sp s x) x (fun W => (numer s A W).2) B =
      sA s A * (endpoint x (fun U => (phi s U B).2) A +
        contact s x A B) := by
  have hleft : bracketSum (current0 s) (defect s x) A B =
      bracketSum (current0 s) (contact s x) A B := by
    apply bracketSum_congr_decomp
      (current0 s) (defect s x) (current0 s) (contact s x) A B
      (by intro W; simp [current0_nil])
      (by intro W; exact defect_short s x [] W (by simp))
      (by intro W; simp [current0_nil])
      (by intro W; exact contact_nil s x W)
      (fun _ _ _ => rfl)
      (fun p hp W => defect_eq_contact s x p.2 W
        (proper_regular_decomp2_right s A hr p hp))
  have hright : bracketSum (defect s x) (current0 s) A B =
      bracketSum (contact s x) (current0 s) A B := by
    apply bracketSum_congr_decomp
      (defect s x) (current0 s) (contact s x) (current0 s) A B
      (by intro W; exact defect_short s x [] W (by simp))
      (by intro W; simp [current0_nil])
      (by intro W; exact contact_nil s x W)
      (by intro W; simp [current0_nil])
      (fun p hp W => defect_eq_contact s x p.1 W
        (proper_regular_decomp2_left s A hr p hp))
      (fun _ _ _ => rfl)
  have hd := amputated_defect_equation_proper s x A B hr
  rw [hleft, hright] at hd
  have hc := contact_equation_proper s x A B hr
  linear_combination hd - hc

theorem weighted_numer_correction_zero_root (s : ℕ → ℕ → K) (x : ℕ)
    (A B : List ℕ) (hr : ProperRegular s A) (hroot : sA s A = 0) :
    weighted (sp s x) x (fun W => (numer s A W).2) B = 0 := by
  rw [weighted_numer_correction_eq_mass_endpoint_contact s x A B hr,
    hroot, zero_mul]

omit [Field K] in
/-- Sorted-pair access is idempotent. -/
theorem sp_idem (s : ℕ → ℕ → K) (i j : ℕ) :
    sp (sp s) i j = sp s i j := by
  change (if i ≤ j then sp s i j else sp s j i) = sp s i j
  by_cases h : i ≤ j
  · simp [h]
  · simp only [if_neg h]
    exact sp_comm s j i

/-- The 029 singleton momentum pairing is exactly the prefix weight of the
049 positional weighted insertion; no extra factor of two occurs. -/
theorem kdot_sp_singleton (s : ℕ → ℕ → K) (x : ℕ) (P : List ℕ) :
    kdot (sp s) [x] P = (P.map (sp s x)).sum := by
  simp only [kdot, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  exact sp_idem s x i

/-- Literal positional-cut form of the amputated second-word order-two BCJ
identity on a zero whole root. It is stronger than the distinct-label domain:
the finite list of cuts counts positions even if labels repeat. -/
theorem cut_numer_correction_zero_root (s : ℕ → ℕ → K) (x : ℕ)
    (A W : List ℕ) (hr : ProperRegular s A) (hroot : sA s A = 0) :
    ((cuts W).map fun p =>
      kdot (sp s) [x] p.1 * (numer s A (p.1 ++ [x] ++ p.2)).2).sum = 0 := by
  calc
    _ = ((cuts W).map fun p =>
        (p.1.map (sp s x)).sum * (numer s A (p.1 ++ x :: p.2)).2).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      rw [kdot_sp_singleton]
      simp only [List.append_assoc, List.singleton_append]
    _ = weighted (sp s x) x (fun V => (numer s A V).2) W :=
      (weighted_cuts (sp s x) x (fun V => (numer s A V).2) W).symm
    _ = 0 := weighted_numer_correction_zero_root s x A W hr hroot

/-- The exact 096 §1 Eq. (1) domain. Distinct labels and permutation support
are retained in this interface; the algebraic result above proves more. -/
theorem literal_second_word_bcj (s : ℕ → ℕ → K) (x : ℕ)
    (A W : List ℕ) (_hnodup : A.Nodup) (_hperm : (x :: W).Perm A)
    (hr : ProperRegular s A) (hroot : sA s A = 0) :
    ((cuts W).map fun p =>
      kdot (sp s) [x] p.1 * (numer s A (p.1 ++ [x] ++ p.2)).2).sum = 0 :=
  cut_numer_correction_zero_root s x A W hr hroot

end YMEYM.DiskIntegrandBCJ125
