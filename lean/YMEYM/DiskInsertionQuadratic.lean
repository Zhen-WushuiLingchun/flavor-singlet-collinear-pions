import YMEYM.DiskInsertionMass

/-! Telescoping of the endpoint operator through the full BG quadratic sum. -/
set_option autoImplicit false
namespace YMEYM.DiskInsertionQuadratic
open DiskPeriodBG DiskPeriodHomogeneity DiskKernelRows CayleyRowIdentity CayleyShuffleSplits
open DiskShufflePrimitive DiskWordConvolution DiskLeadingShuffle DiskLeadingDuality
open DiskWeightedInsertion DiskEndpointOperator DiskInsertionMass DiskLeadingEquation
variable {K : Type*} [Field K]

def bracketSum (f g : List ℕ → List ℕ → K) (A B : List ℕ) : K :=
  ((cuts A).map fun p => DiskWordConvolution.commutator (f p.1) (g p.2) B).sum

theorem bracketSum_exchange (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum f g A B = ((cuts B).map fun q =>
      convolution (fun w => f w q.1) (fun w => g w q.2) A -
      convolution (fun w => f w q.2) (fun w => g w q.1) A).sum := by
  unfold bracketSum DiskWordConvolution.commutator convolution cutSum
  simp only [← sum_map_sub]
  rw [double_sum_swap]
  congr 1
  apply List.map_congr_left
  intro q _
  congr 1
  apply List.map_congr_left
  intro p _
  ring

theorem endpoint_bracketSum (x : ℕ) (f g : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun w => bracketSum f g w B) A =
      bracketSum (fun u v => endpoint x (fun w => f w v) u) g A B+
      bracketSum f (fun u v => endpoint x (fun w => g w v) u) A B := by
  have he : (fun w => bracketSum f g w B) =
      (fun w => ((cuts B).map fun q =>
        convolution (fun u => f u q.1) (fun u => g u q.2) w-
        convolution (fun u => f u q.2) (fun u => g u q.1) w).sum) :=
    funext (fun w => bracketSum_exchange f g w B)
  rw [he,endpoint_list_sum,bracketSum_exchange,bracketSum_exchange,← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [endpoint_sub,endpoint_convolution,endpoint_convolution]
  ring

theorem convolution_zero_left (f : List ℕ → K) (A : List ℕ) :
    convolution (fun _ => (0:K)) f A=0 := by simp [convolution,cutSum]

theorem convolution_zero_right (f : List ℕ → K) (A : List ℕ) :
    convolution f (fun _ => (0:K)) A=0 := by simp [convolution,cutSum]

theorem bracketSum_decomp (f g : List ℕ → List ℕ → K)
    (hf : ∀ B,f [] B=0) (hg : ∀ B,g [] B=0) (A B : List ℕ) :
    bracketSum f g A B = ((decomp2 A).map fun p =>
      DiskWordConvolution.commutator (f p.1) (g p.2) B).sum := by
  have hf' : f []=(fun _ => 0) := funext hf
  have hg' : g []=(fun _ => 0) := funext hg
  by_cases ha : A=[]
  · subst A
    simp [bracketSum,cuts_nil,decomp2,hf',hg',DiskWordConvolution.commutator,
      convolution_zero_left,convolution_zero_right]
  · rw [bracketSum,cuts_eq_decomp A ha]
    simp [List.map_append,hf',hg',DiskWordConvolution.commutator,
      convolution_zero_left,convolution_zero_right]

theorem numer_eq_bracketSum (s : ℕ → ℕ → K) (A B : List ℕ) :
    (numer s A B).1=bracketSum (fun u v => (phi s u v).1) (fun u v => (phi s u v).1) A B := by
  rw [bracketSum_decomp _ _ (by intro B;simp [DiskPeriodBG.phi_nil]) (by intro B;simp [DiskPeriodBG.phi_nil])]
  exact numer_fst_commutators s A B

theorem endpoint_numer (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    endpoint x (fun w => (numer s w B).1) A =
      ((decomp2 A).map fun p =>
        DiskWordConvolution.commutator
          (fun v => endpoint x (fun u => (phi s u v).1) p.1)
          (fun v => (phi s p.2 v).1) B+
        DiskWordConvolution.commutator (fun v => (phi s p.1 v).1)
          (fun v => endpoint x (fun u => (phi s u v).1) p.2) B).sum := by
  have he := funext (fun w => numer_eq_bracketSum s w B)
  rw [he,endpoint_bracketSum]
  rw [bracketSum_decomp _ _ (by intro v;exact endpoint_nil _ _)
    (by intro v;simp [DiskPeriodBG.phi_nil]),
    bracketSum_decomp _ _ (by intro v;simp [DiskPeriodBG.phi_nil]) (by intro v;exact endpoint_nil _ _),
    ← sum_map_add]

theorem endpoint_as_decomp (x : ℕ) (f : List ℕ → K) (hf : f []=0) (A : List ℕ) :
    endpoint x f A = ((decomp2 A).map fun p =>
      f p.1*letter x p.2-f p.2*letter x p.1).sum := by
  unfold endpoint
  exact (decomp_commutator f (letter x) hf (by simp [letter]) A).symm

theorem weighted_numer (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    weighted (sp s x) x (fun w => (numer s A w).1) B =
      ((decomp2 A).map fun p =>
        DiskWordConvolution.commutator
          (weighted (sp s x) x (fun w => (phi s p.1 w).1)) (fun w => (phi s p.2 w).1) B+
        DiskWordConvolution.commutator (fun w => (phi s p.1 w).1)
          (weighted (sp s x) x (fun w => (phi s p.2 w).1)) B).sum+
      endpoint x (fun w => (w.map (sp s x)).sum*(phi s w B).1) A := by
  rw [weighted_numer_recursion,endpoint_as_decomp x _ (by simp),← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [gradient_current,gradient_current,current_singleton,current_singleton]
  ring

theorem endpoint_congr_sublist (x : ℕ) (f g : List ℕ → K) (A : List ℕ)
    (h : ∀ U,U.Sublist A → f U=g U) : endpoint x f A=endpoint x g A := by
  unfold endpoint convolution cutSum
  congr 1 <;> (congr 1; apply List.map_congr_left; intro p hp)
  · change f p.1*letter x p.2=g p.1*letter x p.2
    rw [h p.1 (by rw [← mem_cuts.mp hp];exact List.sublist_append_left _ _)]
  · change letter x p.1*f p.2=letter x p.1*g p.2
    rw [h p.2 (by rw [← mem_cuts.mp hp];exact List.sublist_append_right _ _)]

end YMEYM.DiskInsertionQuadratic
