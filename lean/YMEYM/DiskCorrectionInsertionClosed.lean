import YMEYM.DiskContactCovariance

/-! Strong-induction closure of the actual second-order insertion defect. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionInsertionClosed
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskContactVertices DiskContactMass
open DiskContactForcing DiskContactQuartic DiskContactCovariance DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem correction_short (s : ℕ → ℕ → K) (A B : List ℕ) (h : A.length≤1) :
    (phi s A B).2=0 := by
  cases A with
  | nil => simp [DiskPeriodBG.phi_nil]
  | cons a A =>
    have ha : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst A
    by_cases hb : B.Perm [a]
    · rw [List.perm_singleton.mp hb,phi_single]
    · rw [phi_zero_of_not_perm s hb]

theorem weighted_zero (wt : ℕ → K) (x : ℕ) (B : List ℕ) :
    weighted wt x (fun _ => (0 : K)) B=0 := by
  simpa only [zero_mul] using weighted_mul wt x 0 (fun _ => (0 : K)) B

theorem defect_short (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (h : A.length≤1) :
    defect s x A B=0 := by
  unfold defect
  rw [funext (fun W => correction_short s A W h),weighted_zero]
  cases A with
  | nil => simp [endpoint_nil]
  | cons a A =>
    have ha : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst A
    simp [endpoint_single]

theorem contact_nil (s : ℕ → ℕ → K) (x : ℕ) (B : List ℕ) : contact s x [] B=0 := by
  simp [contact,leftLift,rightLift,convolution_nil,letter]

theorem contact_short (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (h : A.length≤1) :
    contact s x A B=0 := by
  cases A with
  | nil => exact contact_nil s x B
  | cons a A =>
    have ha : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst A
    simp [contact,leftLift,rightLift,convolution_cons,convolution_nil,letter,
      leftContact,rightContact,bracketSum,cuts_nil,current0_nil,commutator_zero_left,commutator_zero_right]

theorem defect_eq_contact_aux (s : ℕ → ℕ → K) (x : ℕ) :
    ∀ n : ℕ,∀ A : List ℕ,A.length=n → Regular s A → ∀ B : List ℕ,
      defect s x A B=contact s x A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hr B
    by_cases hA : 2≤A.length
    · have hsmall : ∀ U : List ℕ,U.Sublist A → U.length<A.length →
          defect s x U=contact s x U := by
        intro U hu hlen
        funext W
        exact ih U.length (by omega) U rfl (regular_sublist s hr hu) W
      have hd0 : ∀ W,defect s x [] W=0 := fun W => defect_short s x [] W (by simp)
      have hc0 : ∀ W,contact s x [] W=0 := contact_nil s x
      have hf0 : ∀ W,current0 s [] W=0 := by intro W; rw [current0_nil]
      have hL : bracketSum (current0 s) (defect s x) A B=
          bracketSum (current0 s) (contact s x) A B := by
        rw [bracketSum_decomp _ _ hf0 hd0,bracketSum_decomp _ _ hf0 hc0]
        congr 1
        apply List.map_congr_left
        intro p hp
        have hu : p.2.Sublist A := by rw [← (decomp2_spec _ _ hp).2.2]; exact List.sublist_append_right _ _
        rw [hsmall p.2 hu (decomp2_len hp).2]
      have hR : bracketSum (defect s x) (current0 s) A B=
          bracketSum (contact s x) (current0 s) A B := by
        rw [bracketSum_decomp _ _ hd0 hf0,bracketSum_decomp _ _ hc0 hf0]
        congr 1
        apply List.map_congr_left
        intro p hp
        have hu : p.1.Sublist A := by rw [← (decomp2_spec _ _ hp).2.2]; exact List.sublist_append_left _ _
        rw [hsmall p.1 hu (decomp2_len hp).1]
      have hd := defect_equation s x A B hr
      change sA s A*defect s x A B=bracketSum (current0 s) (defect s x) A B+
        bracketSum (defect s x) (current0 s) A B+ _ - _ at hd
      rw [hL,hR,← contact_equation s x A B hr] at hd
      exact mul_left_cancel₀ (hr A (List.Sublist.refl A) hA) hd
    · rw [defect_short s x A B (by omega),contact_short s x A B (by omega)]

/-- Actual second-word insertion at order two, with its explicit contact.
Only the denominator domain already required by the BG recursion is assumed. -/
theorem defect_eq_contact (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    defect s x A B=contact s x A B :=
  defect_eq_contact_aux s x A.length A rfl hr B

theorem weighted_correction (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (fun W => (phi s A W).2) B=
      endpoint x (fun U => (phi s U B).2) A+contact s x A B := by
  have h := defect_eq_contact s x A B hr
  unfold defect at h
  linear_combination h

theorem contact_edges (s : ℕ → ℕ → K) (x a b : ℕ) (M B : List ℕ) :
    contact s x (a::(M++[b])) B =
      (if a=x then leftContact s x (M++[b]) B else 0)-
      (if b=x then rightContact s x (a::M) B else 0) := by
  unfold contact leftLift rightLift
  rw [convolution_letter_left]
  have he : a::(M++[b])=(a::M)++[b] := rfl
  rw [he,convolution_letter_right]

theorem weighted_correction_edges (s : ℕ → ℕ → K) (x a b : ℕ) (M B : List ℕ)
    (hx : x≠a) (hr : Regular s (a::(M++[b]))) :
    weighted (sp s x) x (fun W => (phi s (a::(M++[b])) W).2) B=
      if b=x then (phi s (a::M) B).2-rightContact s x (a::M) B else 0 := by
  rw [weighted_correction s x _ B hr,endpoint_edges,contact_edges]
  simp only [if_neg (Ne.symm hx),sub_zero,zero_sub]
  split_ifs <;> ring

/-- The actual anchored insertion used by KLT last-column elimination. -/
theorem anchored_correction_insertion (s : ℕ → ℕ → K) (x b : ℕ) (M B : List ℕ)
    (hx : x≠1) (hr : Regular s (1::(M++[b]))) :
    ((cuts B).map fun p =>
      (sp s 1 x+(p.1.map fun i => sp s i x).sum)*
      (phi s (1::(M++[b])) (1::(p.1++x::p.2))).2).sum =
      if b=x then (phi s (1::M) (1::B)).2-rightContact s x (1::M) (1::B) else 0 := by
  have h := weighted_correction_edges s x 1 b M (1::B) hx hr
  rw [weighted,weighted_cuts,insert_cuts,← List.sum_map_mul_left,← CayleyRowIdentity.sum_map_add] at h
  convert h using 1
  congr 1
  apply List.map_congr_left
  intro p _
  have he : (p.1.map (sp s x)).sum=(p.1.map fun i => sp s i x).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    exact sp_comm s x i
  rw [he,sp_comm s x 1]
  ring

end YMEYM.DiskCorrectionInsertionClosed
