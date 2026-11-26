import YMEYM.DiskContactForcing

/-! Exact four-slot contraction of the literal quartic BG source. -/
set_option autoImplicit false
namespace YMEYM.DiskContactQuartic
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskContactVertices DiskContactMass
open DiskContactForcing DiskLeadingDuality CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

def d4 (f g h j : List ℕ → K) (B : List ℕ) : K :=
  DiskWordConvolution.commutator (DiskWordConvolution.commutator f g)
    (DiskWordConvolution.commutator h j) B

theorem endpoint_d4_first (x : ℕ) (f : List ℕ → List ℕ → K)
    (g h j : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => d4 (f U) g h j B) A =
      d4 (fun W => endpoint x (fun U => f U W) A) g h j B := by
  unfold d4
  rw [endpoint_commutator_left]
  simp only [endpoint_commutator_left]

theorem endpoint_d4_second (x : ℕ) (f : List ℕ → K)
    (g : List ℕ → List ℕ → K) (h j : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => d4 f (g U) h j B) A =
      d4 f (fun W => endpoint x (fun U => g U W) A) h j B := by
  unfold d4
  rw [endpoint_commutator_left]
  simp only [endpoint_commutator_right]

theorem endpoint_d4_third (x : ℕ) (f g : List ℕ → K)
    (h : List ℕ → List ℕ → K) (j : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => d4 f g (h U) j B) A =
      d4 f g (fun W => endpoint x (fun U => h U W) A) j B := by
  unfold d4
  rw [endpoint_commutator_right]
  simp only [endpoint_commutator_left]

theorem endpoint_d4_last (x : ℕ) (f g h : List ℕ → K)
    (j : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => d4 f g h (j U) B) A =
      d4 f g h (fun W => endpoint x (fun U => j U W) A) B := by
  unfold d4
  rw [endpoint_commutator_right]
  simp only [endpoint_commutator_right]

theorem weighted_d4 (s : ℕ → ℕ → K) (x : ℕ) (U V W T B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) (hT : Regular s T) :
    weighted (sp s x) x (d4 (current0 s U) (current0 s V) (current0 s W) (current0 s T)) B =
      d4 (edge0 s x U) (current0 s V) (current0 s W) (current0 s T) B+
      d4 (current0 s U) (edge0 s x V) (current0 s W) (current0 s T) B+
      d4 (current0 s U) (current0 s V) (edge0 s x W) (current0 s T) B+
      d4 (current0 s U) (current0 s V) (current0 s W) (edge0 s x T) B+
      letter x V*(U.map (sp s x)).sum*r3 (current0 s U) (current0 s W) (current0 s T) B-
      letter x U*(V.map (sp s x)).sum*r3 (current0 s V) (current0 s W) (current0 s T) B+
      letter x T*(W.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (current0 s W) B-
      letter x W*(T.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (current0 s T) B := by
  unfold d4
  rw [weighted_double_commutator (sp s x) x _ _ _ _
    (current0_primitive s U) (current0_primitive s V) (current0_primitive s W) (current0_primitive s T),
    funext (fun B => weighted_current0 s x U B hU),
    funext (fun B => weighted_current0 s x V B hV),
    funext (fun B => weighted_current0 s x W B hW),
    funext (fun B => weighted_current0 s x T B hT)]
  simp only [single_current0,funext (gradient_current0 s x U),funext (gradient_current0 s x V),
    funext (gradient_current0 s x W),funext (gradient_current0 s x T)]
  unfold grade r3 l3
  simp only [commutator_smul_left,commutator_smul_right]
  ring

def quarticSlot0 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  ((U.map (sp s x)).sum-(V.map (sp s x)).sum)*r3 (current0 s U) (current0 s V) (current0 s W) B+
    (V.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (current0 s W) B

def quarticSlot1 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  -(U.map (sp s x)).sum*r3 (current0 s U) (current0 s V) (current0 s W) B-
    (W.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (current0 s W) B

def quarticSlot2 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  (U.map (sp s x)).sum*r3 (current0 s U) (current0 s V) (current0 s W) B+
    (W.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (current0 s W) B

def quarticSlot3 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  -(V.map (sp s x)).sum*r3 (current0 s U) (current0 s V) (current0 s W) B+
    ((V.map (sp s x)).sum-(W.map (sp s x)).sum)*l3 (current0 s U) (current0 s V) (current0 s W) B

def quarticBoundaryVertex (s : ℕ → ℕ → K) (x : ℕ) (U V W T B : List ℕ) : K :=
  letter x U*quarticSlot0 s x V W T B+letter x V*quarticSlot1 s x U W T B+
    letter x W*quarticSlot2 s x U V T B+quarticSlot3 s x U V W B*letter x T

theorem quartic_vertex_defect (s : ℕ → ℕ → K) (x : ℕ) (U V W T B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) (hT : Regular s T) :
    weighted (sp s x) x (quarticVertex s U V W T) B-
      endpoint x (fun Z => quarticVertex s Z V W T B) U-
      endpoint x (fun Z => quarticVertex s U Z W T B) V-
      endpoint x (fun Z => quarticVertex s U V Z T B) W-
      endpoint x (fun Z => quarticVertex s U V W Z B) T =
      quarticBoundaryVertex s x U V W T B := by
  change weighted (sp s x) x (fun Z => d4 (current0 s U) (current0 s V) (current0 s T) (current0 s W) Z+
      d4 (current0 s U) (current0 s W) (current0 s V) (current0 s T) Z) B- _ - _ - _ - _ = _
  rw [weighted_add,weighted_d4 s x U V T W B hU hV hT hW,weighted_d4 s x U W V T B hU hW hV hT]
  have hq : ∀ U V W T B, quarticVertex s U V W T B=
      d4 (current0 s U) (current0 s V) (current0 s T) (current0 s W) B+
      d4 (current0 s U) (current0 s W) (current0 s V) (current0 s T) B := by intros; rfl
  simp only [hq,endpoint_add,endpoint_d4_first,endpoint_d4_second,endpoint_d4_third,endpoint_d4_last]
  change _ = quarticBoundaryVertex s x U V W T B
  unfold quarticBoundaryVertex quarticSlot0 quarticSlot1 quarticSlot2 quarticSlot3 r3 l3
  have hs := funext (commutator_swap (current0 s T) (current0 s W))
  simp only [hs,commutator_neg_right]
  rw [commutator_jacobi (current0 s V) (current0 s W) (current0 s T) B]
  rw [commutator_swap (DiskWordConvolution.commutator (current0 s U) (current0 s W)) (current0 s V) B,
    commutator_jacobi (current0 s U) (current0 s V) (current0 s W) B]
  unfold edge0
  ring

theorem quadSum_congr (F G : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ)
    (h : ∀ U V W T,U++V++W++T=A → F U V W T=G U V W T) : quadSum F A=quadSum G A := by
  unfold quadSum
  apply cutSum_congr
  intro U VWT h1
  apply triSum_congr
  intro V W T h2
  apply h
  simpa only [← h2,List.append_assoc] using h1

theorem quadSum_add (F G : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => F U V W T+G U V W T) A=quadSum F A+quadSum G A := by
  simp only [quadSum,triSum_add,cutSum_add]

theorem quadSum_sub (F G : List ℕ → List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    quadSum (fun U V W T => F U V W T-G U V W T) A=quadSum F A-quadSum G A := by
  simp only [quadSum,triSum_sub,cutSum_sub]

theorem quartic_forcing_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (fun W => quartPart (phi s) A W) B-
      endpoint x (fun U => quartPart (phi s) U B) A =
      quadSum (fun U V W T => quarticBoundaryVertex s x U V W T B) A := by
  simp only [quartic_allCuts,weighted_quadSum_parameter,endpoint_quadSum]
  have he : ∀ U V W T,U++V++W++T=A →
      weighted (sp s x) x (quarticVertex s U V W T) B-
        endpoint x (fun Z => quarticVertex s Z V W T B) U-
        endpoint x (fun Z => quarticVertex s U Z W T B) V-
        endpoint x (fun Z => quarticVertex s U V Z T B) W-
        endpoint x (fun Z => quarticVertex s U V W Z B) T =
        quarticBoundaryVertex s x U V W T B := by
    intro U V W T h
    have hr' : Regular s (U++V++W++T) := by simpa only [h] using hr
    have huv := regular_sublist s hr' (List.sublist_append_left (U++V++W) T)
    have hu := regular_sublist s huv (List.sublist_append_left (U++V) W)
    exact quartic_vertex_defect s x U V W T B
      (regular_sublist s hu (List.sublist_append_left U V))
      (regular_sublist s hu (List.sublist_append_right U V))
      (regular_sublist s huv (List.sublist_append_right (U++V) W))
      (regular_sublist s hr' (List.sublist_append_right (U++V++W) T))
  have hh := quadSum_congr _ _ A he
  simp only [quadSum_sub] at hh ⊢
  linear_combination hh

theorem slot0_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    triSum (fun U V W => quarticSlot0 s x U V W B) A =
      bracketSum (grade s x (current0 s)) (bracketSum (current0 s) (current0 s)) A B-
      bracketSum (current0 s) (bracketSum (grade s x (current0 s)) (current0 s)) A B+
      bracketSum (bracketSum (current0 s) (grade s x (current0 s))) (current0 s) A B := by
  simp only [bracketSum_r3,bracketSum_l3,← triSum_sub,← triSum_add]
  apply triSum_congr
  intro U V W _
  unfold quarticSlot0 grade r3 l3
  simp only [commutator_smul_left_fun,commutator_smul_right_fun]
  ring

theorem triSum_neg (F : List ℕ → List ℕ → List ℕ → K) (A : List ℕ) :
    triSum (fun U V W => -F U V W) A= -triSum F A := by
  simpa only [neg_one_mul] using triSum_smul (-1 : K) F A

theorem slot3_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    triSum (fun U V W => quarticSlot3 s x U V W B) A =
      -(bracketSum (current0 s) (bracketSum (grade s x (current0 s)) (current0 s)) A B)+
      bracketSum (bracketSum (current0 s) (grade s x (current0 s))) (current0 s) A B-
      bracketSum (bracketSum (current0 s) (current0 s)) (grade s x (current0 s)) A B := by
  simp only [bracketSum_r3,bracketSum_l3,← triSum_neg,← triSum_sub,← triSum_add]
  apply triSum_congr
  intro U V W _
  unfold quarticSlot3 grade r3 l3
  simp only [commutator_smul_left_fun,commutator_smul_right_fun]
  ring

theorem leftLift_r3_middle (x : ℕ) (f h : List ℕ → K) (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => r3 f (g U) h W) A B=r3 f (leftLift x g A) h B := by
  unfold r3
  rw [leftLift_commutator_right]
  rw [funext (leftLift_commutator_left x g h A)]

theorem rightLift_r3_middle (x : ℕ) (f h : List ℕ → K) (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => r3 f (g U) h W) A B=r3 f (rightLift x g A) h B := by
  unfold r3
  rw [rightLift_commutator_right]
  rw [funext (rightLift_commutator_left x g h A)]

theorem leftLift_l3_middle (x : ℕ) (f h : List ℕ → K) (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => l3 f (g U) h W) A B=l3 f (leftLift x g A) h B := by
  unfold l3
  rw [leftLift_commutator_left]
  rw [funext (leftLift_commutator_right x f g A)]

theorem rightLift_l3_middle (x : ℕ) (f h : List ℕ → K) (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => l3 f (g U) h W) A B=l3 f (rightLift x g A) h B := by
  unfold l3
  rw [rightLift_commutator_left]
  rw [funext (rightLift_commutator_right x f g A)]

theorem leftLift_neg (x : ℕ) (f : List ℕ → List ℕ → K) (A B : List ℕ) :
    leftLift x (fun U W => -f U W) A B= -leftLift x f A B := by
  unfold leftLift
  simpa only [neg_one_mul] using convolution_smul_right (-1 : K) (letter x) (fun U => f U B) A

theorem rightLift_neg (x : ℕ) (f : List ℕ → List ℕ → K) (A B : List ℕ) :
    rightLift x (fun U W => -f U W) A B= -rightLift x f A B := by
  unfold rightLift
  simpa only [neg_one_mul] using convolution_smul_left (-1 : K) (fun U => f U B) (letter x) A

theorem slot1_normalized (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    quarticSlot1 s x U V W B=
      -r3 (grade s x (current0 s) U) (current0 s V) (current0 s W) B-
      l3 (current0 s U) (current0 s V) (grade s x (current0 s) W) B := by
  unfold quarticSlot1 grade r3 l3
  simp only [commutator_smul_left_fun,commutator_smul_right_fun]
  ring

theorem slot2_normalized (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    quarticSlot2 s x U V W B=
      r3 (grade s x (current0 s) U) (current0 s V) (current0 s W) B+
      l3 (current0 s U) (current0 s V) (grade s x (current0 s) W) B := by
  unfold quarticSlot2 grade r3 l3
  simp only [commutator_smul_left_fun,commutator_smul_right_fun]

theorem slot1_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    quadSum (fun U V W T => letter x V*quarticSlot1 s x U W T B) A =
      -(bracketSum (grade s x (current0 s)) (leftLift x (bracketSum (current0 s) (current0 s))) A B)-
      bracketSum (bracketSum (rightLift x (current0 s)) (current0 s)) (grade s x (current0 s)) A B := by
  rw [quadSum_letter_second]
  have he : ∀ U V W, convolution (letter x) (fun Z => quarticSlot1 s x U Z W B) V =
      -r3 (grade s x (current0 s) U) (leftLift x (current0 s) V) (current0 s W) B-
      l3 (current0 s U) (leftLift x (current0 s) V) (grade s x (current0 s) W) B := by
    intro U V W
    simp only [slot1_normalized]
    change leftLift x (fun Z T => -r3 (grade s x (current0 s) U) (current0 s Z) (current0 s W) T-
      l3 (current0 s U) (current0 s Z) (grade s x (current0 s) W) T) V B= _
    rw [leftLift_sub,leftLift_neg,leftLift_r3_middle,leftLift_l3_middle]
  simp only [he,triSum_sub,triSum_neg]
  rw [funext (fun U => funext (leftLift_bracketSum x (current0 s) (current0 s) U)),
    funext (fun U => funext (middleLift_bracketSum x (current0 s) (current0 s) U)),
    bracketSum_r3,bracketSum_l3]

theorem slot2_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    quadSum (fun U V W T => quarticSlot2 s x U V T B*letter x W) A =
      bracketSum (grade s x (current0 s)) (bracketSum (rightLift x (current0 s)) (current0 s)) A B+
      bracketSum (rightLift x (bracketSum (current0 s) (current0 s))) (grade s x (current0 s)) A B := by
  rw [quadSum_letter_third]
  have he : ∀ U V W, convolution (fun Z => quarticSlot2 s x U Z W B) (letter x) V =
      r3 (grade s x (current0 s) U) (rightLift x (current0 s) V) (current0 s W) B+
      l3 (current0 s U) (rightLift x (current0 s) V) (grade s x (current0 s) W) B := by
    intro U V W
    simp only [slot2_normalized]
    change rightLift x (fun Z T => r3 (grade s x (current0 s) U) (current0 s Z) (current0 s W) T+
      l3 (current0 s U) (current0 s Z) (grade s x (current0 s) W) T) V B= _
    rw [rightLift_add,rightLift_r3_middle,rightLift_l3_middle]
  simp only [he,triSum_add]
  rw [funext (fun U => funext (rightLift_bracketSum x (current0 s) (current0 s) U)),
    bracketSum_r3,bracketSum_l3]

def quarticBoundary (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  leftLift x (fun U W =>
    bracketSum (grade s x (current0 s)) (bracketSum (current0 s) (current0 s)) U W-
    bracketSum (current0 s) (bracketSum (grade s x (current0 s)) (current0 s)) U W+
    bracketSum (bracketSum (current0 s) (grade s x (current0 s))) (current0 s) U W) A B-
  bracketSum (grade s x (current0 s)) (leftLift x (bracketSum (current0 s) (current0 s))) A B-
  bracketSum (bracketSum (rightLift x (current0 s)) (current0 s)) (grade s x (current0 s)) A B+
  bracketSum (grade s x (current0 s)) (bracketSum (rightLift x (current0 s)) (current0 s)) A B+
  bracketSum (rightLift x (bracketSum (current0 s) (current0 s))) (grade s x (current0 s)) A B+
  rightLift x (fun U W =>
    -(bracketSum (current0 s) (bracketSum (grade s x (current0 s)) (current0 s)) U W)+
    bracketSum (bracketSum (current0 s) (grade s x (current0 s))) (current0 s) U W-
    bracketSum (bracketSum (current0 s) (current0 s)) (grade s x (current0 s)) U W) A B

theorem quartic_boundary_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    quadSum (fun U V W T => quarticBoundaryVertex s x U V W T B) A=quarticBoundary s x A B := by
  have hm : (fun U V W T => letter x W*quarticSlot2 s x U V T B)=
      (fun U V W T => quarticSlot2 s x U V T B*letter x W) := by funext U V W T; ring
  unfold quarticBoundaryVertex
  simp only [quadSum_add,hm,quadSum_letter_first,quadSum_letter_last,slot1_sum,slot2_sum]
  rw [funext (fun A => slot0_sum s x A B),funext (fun A => slot3_sum s x A B)]
  unfold quarticBoundary leftLift rightLift
  ring

theorem quartic_forcing (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (fun W => quartPart (phi s) A W) B-
      endpoint x (fun U => quartPart (phi s) U B) A=quarticBoundary s x A B := by
  rw [quartic_forcing_sum s x A B hr,quartic_boundary_sum]

end YMEYM.DiskContactQuartic
