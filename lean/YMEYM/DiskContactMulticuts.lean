import YMEYM.DiskContactCuts

/-! Full three- and four-block cuts, with exact conversion to nonempty cuts. -/
set_option autoImplicit false
namespace YMEYM.DiskContactMulticuts
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass
open DiskCorrectionContactCalculus DiskContactCuts DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

theorem cutSum_congr (F G : List ℕ → List ℕ → K) (A : List ℕ)
    (h : ∀ U V, U++V=A → F U V=G U V) : cutSum F A=cutSum G A := by
  unfold cutSum
  congr 1
  apply List.map_congr_left
  intro p hp
  exact h p.1 p.2 (mem_cuts.mp hp)

theorem triSum_congr (F G : List ℕ → List ℕ → List ℕ → K) (A : List ℕ)
    (h : ∀ U V W, U++V++W=A → F U V W=G U V W) : triSum F A=triSum G A := by
  unfold triSum
  apply cutSum_congr
  intro U VW h1
  apply cutSum_congr
  intro V W h2
  apply h
  simpa only [← h2,List.append_assoc] using h1

theorem triSum_add (F G : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => F U V W+G U V W) A=triSum F A+triSum G A := by
  simp only [triSum,cutSum_add]

theorem triSum_sub (F G : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => F U V W-G U V W) A=triSum F A-triSum G A := by
  simp only [triSum,cutSum_sub]

theorem triSum_smul (c : K) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => c*F U V W) A=c*triSum F A := by
  simp only [triSum,cutSum_smul]

theorem endpoint_cutSum_parameter (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K)
    (A B : List ℕ) :
    endpoint x (fun Z => cutSum (F Z) B) A =
      cutSum (fun U V => endpoint x (fun Z => F Z U V) A) B :=
  endpoint_list_sum x (cuts B) (fun p Z => F Z p.1 p.2) A

theorem endpoint_quadSum (x : ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → K)
    (A : List ℕ) :
    endpoint x (quadSum F) A =
      quadSum (fun U V W T => endpoint x (fun Z => F Z V W T) U) A+
      quadSum (fun U V W T => endpoint x (fun Z => F U Z W T) V) A+
      quadSum (fun U V W T => endpoint x (fun Z => F U V Z T) W) A+
      quadSum (fun U V W T => endpoint x (F U V W) T) A := by
  unfold quadSum
  rw [endpoint_cutSum]
  have hleft : (fun U VWT => endpoint x (fun Z => triSum (F Z) VWT) U) =
      (fun U VWT => triSum (fun V W T => endpoint x (fun Z => F Z V W T) U) VWT) := by
    funext U VWT
    simp only [triSum,endpoint_cutSum_parameter]
  rw [hleft]
  simp only [endpoint_triSum,← cutSum_add]
  congr 1
  funext U V
  ring

theorem cutSum_decomp (F : List ℕ → List ℕ → K)
    (h1 : ∀ U,F [] U=0) (h2 : ∀ U,F U []=0) (A : List ℕ) :
    cutSum F A=((decomp2 A).map fun p => F p.1 p.2).sum := by
  by_cases hA : A=[]
  · subst A; simp [cutSum_nil,decomp2,h1]
  · simp [cutSum,cuts_eq_decomp A hA,h1,h2]

theorem triSum_decomp (F : List ℕ → List ℕ → List ℕ → K)
    (h1 : ∀ U V,F [] U V=0) (h2 : ∀ U V,F U [] V=0) (h3 : ∀ U V,F U V []=0)
    (A : List ℕ) :
    triSum F A=((decomp3 A).map fun p => F p.1 p.2.1 p.2.2).sum := by
  unfold triSum
  rw [cutSum_decomp _ (by intro V; simp [cutSum,h1]) (by intro U; simp [cutSum_nil,h2])]
  simp only [decomp3,sum_map_flatMap,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  exact cutSum_decomp (F p.1) (h2 p.1) (h3 p.1) p.2

theorem quadSum_decomp (F : List ℕ → List ℕ → List ℕ → List ℕ → K)
    (h1 : ∀ U V W,F [] U V W=0) (h2 : ∀ U V W,F U [] V W=0)
    (h3 : ∀ U V W,F U V [] W=0) (h4 : ∀ U V W,F U V W []=0) (A : List ℕ) :
    quadSum F A=((decomp4 A).map fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2).sum := by
  unfold quadSum
  rw [cutSum_decomp _ (by intro V; simp [triSum,cutSum,h1])
    (by intro U; simp [triSum,cutSum_nil,h2])]
  simp only [decomp4,sum_map_flatMap,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  exact triSum_decomp (F p.1) (h2 p.1) (h3 p.1) (h4 p.1) p.2

theorem cutSum_swap (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A B : List ℕ) :
    cutSum (fun U V => cutSum (F U V) B) A =
      cutSum (fun W T => cutSum (fun U V => F U V W T) A) B :=
  double_sum_swap (cuts A) (cuts B) (fun p q => F p.1 p.2 q.1 q.2)

theorem triSum_cut_first (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun UV W T => cutSum (fun U V => F U V W T) UV) A=quadSum F A := by
  unfold quadSum triSum
  have he : (fun UV WT => cutSum (fun W T => cutSum (fun U V => F U V W T) UV) WT) =
      (fun UV WT => cutSum (fun U V => cutSum (F U V) WT) UV) := by
    funext UV WT
    exact cutSum_swap (fun W T U V => F U V W T) WT UV
  rw [he,cutSum_assoc]

theorem triSum_cut_middle (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U VW T => cutSum (fun V W => F U V W T) VW) A=quadSum F A := by
  simp only [quadSum,triSum,cutSum_assoc]

theorem triSum_cut_last (F : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V WT => cutSum (F U V) WT) A=quadSum F A := rfl

theorem triSum_letter_first (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => letter x U*F V W) A=convolution (letter x) (cutSum F) A := by
  simp only [triSum,cutSum_smul,convolution]

theorem triSum_letter_last (x : ℕ) (F : List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => F U V*letter x W) A=convolution (cutSum F) (letter x) A := by
  unfold triSum convolution
  rw [← cutSum_assoc]
  simp only [cutSum_mul_right]

theorem quadSum_letter_first (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => letter x U*F V W T) A=convolution (letter x) (triSum F) A := by
  simp only [quadSum,triSum,cutSum_smul,convolution]

theorem quadSum_letter_last (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => F U V W*letter x T) A=convolution (triSum F) (letter x) A := by
  unfold quadSum
  simp only [triSum_letter_last,convolution]
  rw [← cutSum_assoc]
  simp only [cutSum_mul_right]
  rfl

theorem quadSum_letter_second (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => letter x V*F U W T) A =
      triSum (fun U VW T => convolution (letter x) (fun W => F U W T) VW) A :=
  (triSum_cut_middle (fun U V W T => letter x V*F U W T) A).symm

theorem quadSum_letter_third (x : ℕ) (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => F U V T*letter x W) A =
      triSum (fun U VW T => convolution (fun V => F U V T) (letter x) VW) A :=
  (triSum_cut_middle (fun U V W T => F U V T*letter x W) A).symm

end YMEYM.DiskContactMulticuts
