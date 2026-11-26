import YMEYM.DiskCorrectionEquation
import YMEYM.DiskLeadingInsertion

/-! The exact linearized BG equation for the actual second-order insertion
 defect. Its inhomogeneous source contains only the literal leading currents. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionInsertionRecursion
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingShuffle DiskCorrectionShuffle
open DiskLeadingEquation DiskLeadingDuality DiskWeightedInsertion DiskWordConvolution
open DiskEndpointOperator DiskInsertionMass DiskInsertionQuadratic DiskLeadingInsertion
open DiskCorrectionEquation DiskShufflePrimitive CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

def higher (s : ℕ → ℕ → K) (A B : List ℕ) : K :=
  cubPart s (phi s) A B + quartPart (phi s) A B

def defect (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  weighted (sp s x) x (fun W => (phi s A W).2) B -
    endpoint x (fun U => (phi s U B).2) A

theorem gradient_correction (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    DiskWeightedInsertion.gradient (sp s x) (fun w => (phi s A w).2) B =
      (A.map (sp s x)).sum*(phi s A B).2 := by
  unfold DiskWeightedInsertion.gradient
  by_cases hp : B.Perm A
  · rw [(hp.map (sp s x)).sum_eq]
  · simp [phi_zero_of_not_perm s hp]

theorem correction_singleton (s : ℕ → ℕ → K) (A : List ℕ) (x : ℕ) :
    (phi s A [x]).2=0 := by
  by_cases h : A=[x]
  · subst A; simp [phi_single]
  · rw [phi_zero_of_not_perm s (by
      intro hp
      exact h (List.perm_singleton.mp hp.symm))]

theorem bracketSum_sub_left (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum (fun U W => f U W-g U W) h A B =
      bracketSum f h A B-bracketSum g h A B := by
  simp only [bracketSum,DiskWordConvolution.commutator,
    convolution_sub_left,convolution_sub_right,← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

theorem bracketSum_sub_right (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum f (fun U W => g U W-h U W) A B =
      bracketSum f g A B-bracketSum f h A B := by
  simp only [bracketSum,DiskWordConvolution.commutator,
    convolution_sub_left,convolution_sub_right,← sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

theorem correction_numer_brackets (s : ℕ → ℕ → K) (A B : List ℕ) :
    (numer s A B).2 =
      bracketSum (fun U W => (phi s U W).1) (fun U W => (phi s U W).2) A B +
      bracketSum (fun U W => (phi s U W).2) (fun U W => (phi s U W).1) A B +
      higher s A B := by
  rw [bracketSum_decomp _ _ (by intro W;simp [DiskPeriodBG.phi_nil])
    (by intro W;simp [DiskPeriodBG.phi_nil]),
    bracketSum_decomp _ _ (by intro W;simp [DiskPeriodBG.phi_nil])
      (by intro W;simp [DiskPeriodBG.phi_nil]), ← sum_map_add]
  have he := quad_snd_commutators s A B
  change (quadPart (phi s) A B).2+_+_= _+(cubPart s (phi s) A B+quartPart (phi s) A B)
  rw [he]
  ring

theorem weighted_bracketSum (wt : ℕ → K) (x : ℕ)
    (f g : List ℕ → List ℕ → K)
    (hf : ∀ U, Primitive (f U)) (hg : ∀ U, Primitive (g U)) (A B : List ℕ) :
    weighted wt x (fun W => bracketSum f g A W) B =
      bracketSum (fun U W => weighted wt x (f U) W) g A B +
      bracketSum f (fun U W => weighted wt x (g U) W) A B +
      ((cuts A).map fun p =>
        DiskWeightedInsertion.gradient wt (f p.1) B*g p.2 [x] -
        DiskWeightedInsertion.gradient wt (g p.2) B*f p.1 [x]).sum := by
  simp only [bracketSum]
  rw [weighted_list_sum]
  simp only [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [weighted_commutator wt x _ _ (hf p.1) (hg p.2)]
  ring

theorem weighted_numer_correction (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    weighted (sp s x) x (fun W => (numer s A W).2) B =
      bracketSum (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W)
        (fun U W => (phi s U W).2) A B +
      bracketSum (fun U W => (phi s U W).1)
        (fun U W => weighted (sp s x) x (fun V => (phi s U V).2) W) A B +
      bracketSum (fun U W => weighted (sp s x) x (fun V => (phi s U V).2) W)
        (fun U W => (phi s U W).1) A B +
      bracketSum (fun U W => (phi s U W).2)
        (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W) A B +
      endpoint x (fun U => (U.map (sp s x)).sum*(phi s U B).2) A +
      weighted (sp s x) x (higher s A) B := by
  rw [funext (correction_numer_brackets s A),weighted_add,weighted_add,
    weighted_bracketSum (sp s x) x (fun U W => (phi s U W).1)
      (fun U W => (phi s U W).2) (fun U => phiFuel_leading_primitive s U.length U)
      (fun U => phiFuel_correction_primitive s U.length U),
    weighted_bracketSum (sp s x) x (fun U W => (phi s U W).2)
      (fun U W => (phi s U W).1) (fun U => phiFuel_correction_primitive s U.length U)
      (fun U => phiFuel_leading_primitive s U.length U)]
  simp only [correction_singleton,mul_zero,zero_sub,sub_zero,gradient_correction,current_singleton]
  have hb : ((cuts A).map fun p =>
      -((p.2.map (sp s x)).sum*(phi s p.2 B).2*letter x p.1)).sum +
      ((cuts A).map fun p => (p.1.map (sp s x)).sum*(phi s p.1 B).2*letter x p.2).sum =
      endpoint x (fun U => (U.map (sp s x)).sum*(phi s U B).2) A := by
    simp only [endpoint,convolution,cutSum,← sum_map_add,← sum_map_sub]
    congr 1
    apply List.map_congr_left
    intro p _
    ring
  linear_combination hb

theorem bracketSum_congr_sublist (f g f' g' : List ℕ → List ℕ → K) (A B : List ℕ)
    (hf : ∀ U, U.Sublist A → ∀ W, f U W=f' U W)
    (hg : ∀ U, U.Sublist A → ∀ W, g U W=g' U W) :
    bracketSum f g A B=bracketSum f' g' A B := by
  unfold bracketSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have h1 : p.1.Sublist A := by rw [← mem_cuts.mp hp];exact List.sublist_append_left _ _
  have h2 : p.2.Sublist A := by rw [← mem_cuts.mp hp];exact List.sublist_append_right _ _
  rw [funext (hf p.1 h1),funext (hg p.2 h2)]

/-- Exact inhomogeneous equation for the actual second-order insertion defect.
The only analytic domain is the already declared BG `Regular` condition. -/
theorem defect_equation (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ)
    (hr : Regular s A) :
    sA s A * defect s x A B =
      bracketSum (fun U W => (phi s U W).1) (defect s x) A B +
      bracketSum (defect s x) (fun U W => (phi s U W).1) A B +
      weighted (sp s x) x (higher s A) B -
      endpoint x (fun U => higher s U B) A := by
  have hw := weighted_numer_correction s x A B
  have hleft := bracketSum_congr_sublist
    (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W)
    (fun U W => (phi s U W).2)
    (fun U W => endpoint x (fun V => (phi s V W).1) U)
    (fun U W => (phi s U W).2) A B
    (fun U hu W => weighted_current s x U W (regular_sublist s hr hu))
    (fun _ _ _ => rfl)
  have hright := bracketSum_congr_sublist
    (fun U W => (phi s U W).2)
    (fun U W => weighted (sp s x) x (fun V => (phi s U V).1) W)
    (fun U W => (phi s U W).2)
    (fun U W => endpoint x (fun V => (phi s V W).1) U) A B
    (fun _ _ _ => rfl)
    (fun U hu W => weighted_current s x U W (regular_sublist s hr hu))
  rw [hleft,hright] at hw
  have hnum : (fun W => (numer s A W).2) =
      (fun W => sA s A*(phi s A W).2) := by
    funext W
    exact (mass_correction s A W (hr A (List.Sublist.refl A))).symm
  rw [hnum,weighted_mul] at hw
  have heq := funext (fun U => correction_numer_brackets s U B)
  have he := congrArg (fun f => endpoint x f A) heq
  simp only [endpoint_add,endpoint_bracketSum] at he
  have hm : endpoint x (fun U => (numer s U B).2) A =
      sA s A*endpoint x (fun U => (phi s U B).2) A -
      endpoint x (fun U => (U.map (sp s x)).sum*(phi s U B).2) A := by
    calc
      _ = endpoint x (fun U => sA s U*(phi s U B).2) A := by
        apply endpoint_congr_sublist
        intro U hu
        exact (mass_correction s U B (hr U hu)).symm
      _ = _ := endpoint_mass s x (fun U => (phi s U B).2) A
  rw [hm] at he
  unfold defect
  rw [bracketSum_sub_left,bracketSum_sub_right]
  linear_combination hw - he

end YMEYM.DiskCorrectionInsertionRecursion
