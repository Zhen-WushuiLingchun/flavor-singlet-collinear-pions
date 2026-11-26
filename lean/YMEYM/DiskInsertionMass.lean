import YMEYM.DiskEndpointOperator

/-! The region-mass commutator cancels the weighted-insertion boundary term. -/
set_option autoImplicit false
namespace YMEYM.DiskInsertionMass
open DiskPeriodBG DiskLeadingDuality DiskLeadingEquation DiskWeightedInsertion DiskEndpointOperator
variable {K : Type*} [Field K]

theorem sA_snoc (s : ℕ → ℕ → K) (A : List ℕ) (x : ℕ) :
    sA s (A++[x]) = (A.map (sp s x)).sum+sA s A := by
  rw [sA_perm s List.perm_append_comm]
  rfl

theorem gradient_current (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.gradient (sp s x) (fun w => (phi s A w).1) B =
      (A.map (sp s x)).sum*(phi s A B).1 := by
  unfold DiskWeightedInsertion.gradient
  by_cases hp : B.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
  · simp [phi_zero_of_not_perm s hp]

theorem current_singleton (s : ℕ → ℕ → K) (A : List ℕ) (x : ℕ) :
    (phi s A [x]).1=letter x A := by
  by_cases h : A=[x]
  · subst A;simp [phi_single,letter]
  · rw [phi_zero_of_not_perm s (by
      intro hp
      exact h (List.perm_singleton.mp hp.symm))]
    simp [letter,h]

theorem endpoint_mass (s : ℕ → ℕ → K) (x : ℕ) (f : List ℕ → K) (A : List ℕ) :
    endpoint x (fun w => sA s w*f w) A =
      sA s A*endpoint x f A-endpoint x (DiskWeightedInsertion.gradient (sp s x) f) A := by
  induction A using List.reverseRecOn with
  | nil => simp [endpoint_nil]
  | append_singleton A b _ =>
    cases A with
    | nil => simp [endpoint_single]
    | cons a M =>
      rw [List.cons_append]
      rw [endpoint_edges,endpoint_edges,endpoint_edges]
      by_cases hb : b=x <;> by_cases ha : a=x
      · subst a;subst b
        simp only [ite_true,DiskWeightedInsertion.gradient]
        have hd := sA_snoc s (x::M) x
        have ht : sA s (x::(M++[x])) =
            ((M++[x]).map (sp s x)).sum+sA s (M++[x]) := rfl
        simp only [List.cons_append] at hd
        linear_combination -(f (x::M))*hd + f (M++[x])*ht
      · subst b
        simp only [ite_true,if_neg ha,DiskWeightedInsertion.gradient,sub_zero]
        have hd := sA_snoc s (a::M) x
        simp only [List.cons_append] at hd
        rw [hd]
        ring
      · subst a
        simp only [if_neg hb,ite_true,DiskWeightedInsertion.gradient,zero_sub,sA]
        ring
      · simp [hb,ha]

theorem mass_current (s : ℕ → ℕ → K) (A B : List ℕ)
    (hr : 2 ≤ A.length → sA s A ≠ 0) :
    sA s A*(phi s A B).1 = (numer s A B).1 := by
  by_cases hA : 2 ≤ A.length
  · rw [phi_fst_recursion s A B hA]
    field_simp [hr hA]
  · cases A with
    | nil => simp [phi_nil,sA,numer,numerAux,quadPart,decomp2]
    | cons a A =>
      have hnil : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hA;omega)
      subst A
      simp [sA,numer,numerAux,quadPart,decomp2]

end YMEYM.DiskInsertionMass
