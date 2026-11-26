import YMEYM.DiskContactMass

/-! Matching the literal cubic and quartic forcing with the contact mass source. -/
set_option autoImplicit false
namespace YMEYM.DiskContactForcing
open DiskShufflePrimitive DiskWordConvolution DiskWeightedInsertion DiskEndpointOperator
open DiskPeriodBG DiskLeadingShuffle DiskLeadingInsertion DiskInsertionMass DiskInsertionQuadratic
open DiskCorrectionContactCalculus DiskContactCuts DiskContactTransport DiskContactMulticuts
open DiskCorrectionEquation DiskCorrectionInsertionRecursion DiskContactVertices DiskContactMass
open DiskLeadingDuality CayleyRowIdentity CayleyShuffleSplits DiskKernelRows
variable {K : Type*} [Field K]

def edge0 (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  endpoint x (fun U => current0 s U B) A

def r3 (f g h : List ℕ → K) (B : List ℕ) : K :=
  DiskWordConvolution.commutator f (DiskWordConvolution.commutator g h) B

def l3 (f g h : List ℕ → K) (B : List ℕ) : K :=
  DiskWordConvolution.commutator (DiskWordConvolution.commutator f g) h B

theorem current0_primitive (s : ℕ → ℕ → K) (A : List ℕ) : Primitive (current0 s A) :=
  phiFuel_leading_primitive s A.length A

theorem gradient_current0 (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    gradient (sp s x) (current0 s A) B=grade s x (current0 s) A B :=
  gradient_current s x A B

theorem single_current0 (s : ℕ → ℕ → K) (x : ℕ) (A : List ℕ) :
    current0 s A [x]=letter x A := current_singleton s A x

theorem weighted_current0 (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (current0 s A) B=edge0 s x A B := weighted_current s x A B hr

theorem commutator_list_sum_left {I : Type*} (L : List I) (f : I → List ℕ → K)
    (g : List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator (fun W => (L.map fun i => f i W).sum) g B =
      (L.map fun i => DiskWordConvolution.commutator (f i) g B).sum := by
  induction L with
  | nil => simp only [List.map_nil,List.sum_nil,commutator_zero_left]
  | cons i L ih => simp only [List.map_cons,List.sum_cons,commutator_add_left,ih]

theorem commutator_list_sum_right {I : Type*} (L : List I) (f : List ℕ → K)
    (g : I → List ℕ → K) (B : List ℕ) :
    DiskWordConvolution.commutator f (fun W => (L.map fun i => g i W).sum) B =
      (L.map fun i => DiskWordConvolution.commutator f (g i) B).sum := by
  induction L with
  | nil => simp only [List.map_nil,List.sum_nil,commutator_zero_right]
  | cons i L ih => simp only [List.map_cons,List.sum_cons,commutator_add_right,ih]

theorem bracketSum_r3 (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum f (bracketSum g h) A B=triSum (fun U V W => r3 (f U) (g V) (h W) B) A := by
  unfold bracketSum triSum cutSum r3
  simp only [commutator_list_sum_right]

theorem bracketSum_l3 (f g h : List ℕ → List ℕ → K) (A B : List ℕ) :
    bracketSum (bracketSum f g) h A B=triSum (fun U V W => l3 (f U) (g V) (h W) B) A := by
  have he : bracketSum (bracketSum f g) h A B =
      cutSum (fun UV W => cutSum (fun U V => l3 (f U) (g V) (h W) B) UV) A := by
    unfold bracketSum cutSum l3
    simp only [commutator_list_sum_left]
  rw [he,cutSum_assoc]
  rfl

def normalizedCubic (s : ℕ → ℕ → K) (U V W B : List ℕ) : K :=
  -(kdot s U V*r3 (current0 s U) (current0 s V) (current0 s W) B+
    kdot s V W*l3 (current0 s U) (current0 s V) (current0 s W) B)

theorem cubicVertex_normalized (s : ℕ → ℕ → K) (U V W B : List ℕ) :
    cubicVertex s U V W B=normalizedCubic s U V W B := by
  have h1 := funext (commutator_swap (current0 s W) (current0 s V))
  have h2 := funext (commutator_swap (current0 s V) (current0 s U))
  unfold cubicVertex normalizedCubic r3 l3
  rw [h1,h2,commutator_neg_right,commutator_neg_left]
  ring

theorem cubic_allCuts_normalized (s : ℕ → ℕ → K) (A B : List ℕ) :
    cubPart s (phi s) A B=triSum (fun U V W => normalizedCubic s U V W B) A := by
  rw [cubic_allCuts]
  apply triSum_congr
  intro U V W _
  exact cubicVertex_normalized s U V W B

theorem letter_kdot_left (s : ℕ → ℕ → K) (x : ℕ) (U V : List ℕ) :
    letter x U*kdot s U V=letter x U*(V.map (sp s x)).sum := by
  by_cases hU : U=[x] <;> simp [letter,hU,kdot]

theorem letter_kdot_right (s : ℕ → ℕ → K) (x : ℕ) (U V : List ℕ) :
    letter x V*kdot s U V=letter x V*(U.map (sp s x)).sum := by
  rw [DiskContactTransport.kdot_comm s U V]
  exact letter_kdot_left s x V U

theorem weighted_neg (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    weighted wt x (fun W => -f W) B= -(weighted wt x f B) := by
  simpa using weighted_mul wt x (-1) f B

theorem endpoint_neg (x : ℕ) (f : List ℕ → K) (A : List ℕ) :
    endpoint x (fun U => -f U) A= -(endpoint x f A) := by
  simpa using endpoint_mul x (-1) f A

theorem weighted_pair (s : ℕ → ℕ → K) (x : ℕ) (U V B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) :
    weighted (sp s x) x (DiskWordConvolution.commutator (current0 s U) (current0 s V)) B =
      DiskWordConvolution.commutator (edge0 s x U) (current0 s V) B+
      DiskWordConvolution.commutator (current0 s U) (edge0 s x V) B+
      letter x V*grade s x (current0 s) U B-letter x U*grade s x (current0 s) V B := by
  have hw := weighted_commutator (sp s x) x (current0 s U) (current0 s V)
    (current0_primitive s U) (current0_primitive s V) B
  rw [funext (fun W => weighted_current0 s x U W hU),
    funext (fun W => weighted_current0 s x V W hV),
    gradient_current0,gradient_current0,single_current0,single_current0] at hw
  linear_combination hw

theorem weighted_r3 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) :
    weighted (sp s x) x (r3 (current0 s U) (current0 s V) (current0 s W)) B =
      r3 (edge0 s x U) (current0 s V) (current0 s W) B+
      r3 (current0 s U) (edge0 s x V) (current0 s W) B+
      r3 (current0 s U) (current0 s V) (edge0 s x W) B+
      letter x W*(V.map (sp s x)).sum*
        DiskWordConvolution.commutator (current0 s U) (current0 s V) B-
      letter x V*(W.map (sp s x)).sum*
        DiskWordConvolution.commutator (current0 s U) (current0 s W) B-
      letter x U*((V.map (sp s x)).sum+(W.map (sp s x)).sum)*
        DiskWordConvolution.commutator (current0 s V) (current0 s W) B :=
  actual_nested_right s x U V W B hU hV hW

theorem weighted_l3 (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) :
    weighted (sp s x) x (l3 (current0 s U) (current0 s V) (current0 s W)) B =
      l3 (edge0 s x U) (current0 s V) (current0 s W) B+
      l3 (current0 s U) (edge0 s x V) (current0 s W) B+
      l3 (current0 s U) (current0 s V) (edge0 s x W) B+
      letter x V*(U.map (sp s x)).sum*
        DiskWordConvolution.commutator (current0 s U) (current0 s W) B-
      letter x U*(V.map (sp s x)).sum*
        DiskWordConvolution.commutator (current0 s V) (current0 s W) B+
      letter x W*((U.map (sp s x)).sum+(V.map (sp s x)).sum)*
        DiskWordConvolution.commutator (current0 s U) (current0 s V) B := by
  unfold l3
  rw [weighted_commutator (sp s x) x _ _
      (commutator_primitive _ _ (current0_primitive s U) (current0_primitive s V))
      (current0_primitive s W),
    funext (fun C => weighted_pair s x U V C hU hV),
    funext (fun C => weighted_current0 s x W C hW),
    commutator_single _ _ (current0_primitive s U).1 (current0_primitive s V).1,
    single_current0,gradient_commutator,
    funext (gradient_current0 s x U),funext (gradient_current0 s x V)]
  unfold grade
  simp only [commutator_sub_left,commutator_add_left,commutator_smul_left,
    commutator_smul_right]
  ring

theorem endpoint_r3_first (x : ℕ) (f : List ℕ → List ℕ → K)
    (g h : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => r3 (f U) g h B) A =
      r3 (fun W => endpoint x (fun U => f U W) A) g h B :=
  endpoint_commutator_left x f (DiskWordConvolution.commutator g h) A B

theorem endpoint_r3_middle (x : ℕ) (f h : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => r3 f (g U) h B) A =
      r3 f (fun W => endpoint x (fun U => g U W) A) h B := by
  unfold r3
  rw [endpoint_commutator_right,
    funext (fun W => endpoint_commutator_left x g h A W)]

theorem endpoint_r3_last (x : ℕ) (f g : List ℕ → K)
    (h : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => r3 f g (h U) B) A =
      r3 f g (fun W => endpoint x (fun U => h U W) A) B := by
  unfold r3
  rw [endpoint_commutator_right,
    funext (fun W => endpoint_commutator_right x g h A W)]

theorem endpoint_l3_first (x : ℕ) (f : List ℕ → List ℕ → K)
    (g h : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => l3 (f U) g h B) A =
      l3 (fun W => endpoint x (fun U => f U W) A) g h B := by
  unfold l3
  rw [endpoint_commutator_left,
    funext (fun W => endpoint_commutator_left x f g A W)]

theorem endpoint_l3_middle (x : ℕ) (f h : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => l3 f (g U) h B) A =
      l3 f (fun W => endpoint x (fun U => g U W) A) h B := by
  unfold l3
  rw [endpoint_commutator_left,
    funext (fun W => endpoint_commutator_right x f g A W)]

theorem endpoint_l3_last (x : ℕ) (f g : List ℕ → K)
    (h : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun U => l3 f g (h U) B) A =
      l3 f g (fun W => endpoint x (fun U => h U W) A) B :=
  endpoint_commutator_right x (DiskWordConvolution.commutator f g) h A B

theorem endpoint_cubic_first (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    endpoint x (fun Z => normalizedCubic s Z V W B) U =
      -((kdot s U V-(V.map (sp s x)).sum)*r3 (edge0 s x U) (current0 s V) (current0 s W) B+
        kdot s V W*l3 (edge0 s x U) (current0 s V) (current0 s W) B) := by
  unfold normalizedCubic
  rw [endpoint_neg,endpoint_add,endpoint_kdot_left,endpoint_mul,
    endpoint_r3_first,endpoint_l3_first]
  rfl

theorem endpoint_cubic_middle (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    endpoint x (fun Z => normalizedCubic s U Z W B) V =
      -((kdot s U V-(U.map (sp s x)).sum)*r3 (current0 s U) (edge0 s x V) (current0 s W) B+
        (kdot s V W-(W.map (sp s x)).sum)*l3 (current0 s U) (edge0 s x V) (current0 s W) B) := by
  unfold normalizedCubic
  rw [endpoint_neg,endpoint_add,endpoint_kdot_right,endpoint_kdot_left,
    endpoint_r3_middle,endpoint_l3_middle]
  rfl

theorem endpoint_cubic_last (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    endpoint x (fun Z => normalizedCubic s U V Z B) W =
      -(kdot s U V*r3 (current0 s U) (current0 s V) (edge0 s x W) B+
        (kdot s V W-(V.map (sp s x)).sum)*l3 (current0 s U) (current0 s V) (edge0 s x W) B) := by
  unfold normalizedCubic
  rw [endpoint_neg,endpoint_add,endpoint_mul,endpoint_kdot_right,
    endpoint_r3_last,endpoint_l3_last]
  rfl

def pairLeft (s : ℕ → ℕ → K) (x : ℕ) (U V B : List ℕ) : K :=
  (U.map (sp s x)).sum*(kdot s U V+(U.map (sp s x)).sum+(V.map (sp s x)).sum)*
    DiskWordConvolution.commutator (current0 s U) (current0 s V) B

def pairRight (s : ℕ → ℕ → K) (x : ℕ) (U V B : List ℕ) : K :=
  (V.map (sp s x)).sum*(kdot s U V+(U.map (sp s x)).sum+(V.map (sp s x)).sum)*
    DiskWordConvolution.commutator (current0 s U) (current0 s V) B

def rawCubicBoundary (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  -kdot s U V*(letter x W*(V.map (sp s x)).sum*
      DiskWordConvolution.commutator (current0 s U) (current0 s V) B-
    letter x V*(W.map (sp s x)).sum*
      DiskWordConvolution.commutator (current0 s U) (current0 s W) B-
    letter x U*((V.map (sp s x)).sum+(W.map (sp s x)).sum)*
      DiskWordConvolution.commutator (current0 s V) (current0 s W) B)-
  kdot s V W*(letter x V*(U.map (sp s x)).sum*
      DiskWordConvolution.commutator (current0 s U) (current0 s W) B-
    letter x U*(V.map (sp s x)).sum*
      DiskWordConvolution.commutator (current0 s V) (current0 s W) B+
    letter x W*((U.map (sp s x)).sum+(V.map (sp s x)).sum)*
      DiskWordConvolution.commutator (current0 s U) (current0 s V) B)

def cubicTransportVertex (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) : K :=
  -((V.map (sp s x)).sum*r3 (edge0 s x U) (current0 s V) (current0 s W) B+
    (U.map (sp s x)).sum*r3 (current0 s U) (edge0 s x V) (current0 s W) B+
    (W.map (sp s x)).sum*l3 (current0 s U) (edge0 s x V) (current0 s W) B+
    (V.map (sp s x)).sum*l3 (current0 s U) (current0 s V) (edge0 s x W) B)

theorem cubic_vertex_defect (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ)
    (hU : Regular s U) (hV : Regular s V) (hW : Regular s W) :
    weighted (sp s x) x (normalizedCubic s U V W) B-
      endpoint x (fun Z => normalizedCubic s Z V W B) U-
      endpoint x (fun Z => normalizedCubic s U Z W B) V-
      endpoint x (fun Z => normalizedCubic s U V Z B) W =
      rawCubicBoundary s x U V W B+cubicTransportVertex s x U V W B := by
  rw [endpoint_cubic_first,endpoint_cubic_middle,endpoint_cubic_last]
  unfold normalizedCubic
  rw [weighted_neg,weighted_add,weighted_mul,weighted_mul,
    weighted_r3 s x U V W B hU hV hW,weighted_l3 s x U V W B hU hV hW]
  unfold rawCubicBoundary cubicTransportVertex
  ring

theorem cubic_boundary_contracted (s : ℕ → ℕ → K) (x : ℕ) (U V W B : List ℕ) :
    rawCubicBoundary s x U V W B =
      letter x U*pairLeft s x V W B-pairRight s x U V B*letter x W := by
  have h1 := letter_kdot_left s x U V
  have h2 := letter_kdot_right s x U V
  have h3 := letter_kdot_left s x V W
  have h4 := letter_kdot_right s x V W
  unfold rawCubicBoundary pairLeft pairRight
  linear_combination
    ((V.map (sp s x)).sum+(W.map (sp s x)).sum)*
      DiskWordConvolution.commutator (current0 s V) (current0 s W) B*h1+
    (W.map (sp s x)).sum*DiskWordConvolution.commutator (current0 s U) (current0 s W) B*h2-
    (U.map (sp s x)).sum*DiskWordConvolution.commutator (current0 s U) (current0 s W) B*h3-
    ((U.map (sp s x)).sum+(V.map (sp s x)).sum)*
      DiskWordConvolution.commutator (current0 s U) (current0 s V) B*h4

theorem commutator_smul_left_fun (c : K) (f g : List ℕ → K) :
    DiskWordConvolution.commutator (fun W => c*f W) g =
      (fun W => c*DiskWordConvolution.commutator f g W) :=
  funext (commutator_smul_left c f g)

theorem commutator_smul_right_fun (c : K) (f g : List ℕ → K) :
    DiskWordConvolution.commutator f (fun W => c*g W) =
      (fun W => c*DiskWordConvolution.commutator f g W) :=
  funext (commutator_smul_right c f g)

theorem quadratic_left_cutSum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    dotBracketSum s (grade s x (current0 s)) (current0 s) A B+
      grade s x (leftContact s x) A B=cutSum (fun U V => pairLeft s x U V B) A := by
  unfold dotBracketSum leftContact bracketSum cutSum pairLeft grade
  simp only [commutator_smul_left,← List.sum_map_mul_left,← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hq : (A.map (sp s x)).sum=(p.1.map (sp s x)).sum+(p.2.map (sp s x)).sum := by
    rw [← mem_cuts.mp hp,List.map_append,List.sum_append]
  rw [hq]
  ring

theorem quadratic_right_cutSum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    dotBracketSum s (current0 s) (grade s x (current0 s)) A B+
      grade s x (rightContact s x) A B=cutSum (fun U V => pairRight s x U V B) A := by
  unfold dotBracketSum rightContact bracketSum cutSum pairRight grade
  simp only [commutator_smul_right,← List.sum_map_mul_left,← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hq : (A.map (sp s x)).sum=(p.1.map (sp s x)).sum+(p.2.map (sp s x)).sum := by
    rw [← mem_cuts.mp hp,List.map_append,List.sum_append]
  rw [hq]
  ring

theorem cubic_boundary_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    triSum (fun U V W => rawCubicBoundary s x U V W B) A=quadraticSource s x A B := by
  simp only [cubic_boundary_contracted,triSum_sub,triSum_letter_first,triSum_letter_last]
  unfold quadraticSource leftLift rightLift
  simp only [quadratic_left_cutSum,quadratic_right_cutSum]

def cubicTransport (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  -(bracketSum (edge0 s x) (bracketSum (grade s x (current0 s)) (current0 s)) A B+
    bracketSum (grade s x (current0 s)) (bracketSum (edge0 s x) (current0 s)) A B+
    bracketSum (bracketSum (current0 s) (edge0 s x)) (grade s x (current0 s)) A B+
    bracketSum (bracketSum (current0 s) (grade s x (current0 s))) (edge0 s x) A B)

theorem cubic_transport_sum (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) :
    triSum (fun U V W => cubicTransportVertex s x U V W B) A=cubicTransport s x A B := by
  unfold cubicTransport
  simp only [bracketSum_r3,bracketSum_l3,← triSum_add]
  rw [← neg_one_mul,← triSum_smul]
  apply triSum_congr
  intro U V W _
  unfold cubicTransportVertex grade r3 l3
  simp only [commutator_smul_left_fun,commutator_smul_right_fun]
  ring

theorem cubic_forcing (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (fun W => cubPart s (phi s) A W) B-
      endpoint x (fun U => cubPart s (phi s) U B) A =
      quadraticSource s x A B+cubicTransport s x A B := by
  simp only [cubic_allCuts_normalized,weighted_triSum_parameter,endpoint_triSum]
  rw [← cubic_boundary_sum,← cubic_transport_sum,← triSum_add]
  have he : ∀ U V W, U++V++W=A →
      weighted (sp s x) x (normalizedCubic s U V W) B-
        endpoint x (fun Z => normalizedCubic s Z V W B) U-
        endpoint x (fun Z => normalizedCubic s U Z W B) V-
        endpoint x (fun Z => normalizedCubic s U V Z B) W =
        rawCubicBoundary s x U V W B+cubicTransportVertex s x U V W B := by
    intro U V W h
    have hu : U.Sublist A := by rw [← h]; exact (List.sublist_append_left U V).trans (List.sublist_append_left (U++V) W)
    have hv : V.Sublist A := by rw [← h]; exact (List.sublist_append_right U V).trans (List.sublist_append_left (U++V) W)
    have hw : W.Sublist A := by rw [← h]; exact List.sublist_append_right (U++V) W
    exact cubic_vertex_defect s x U V W B (regular_sublist s hr hu) (regular_sublist s hr hv) (regular_sublist s hr hw)
  have hh := triSum_congr _ _ A he
  simp only [triSum_sub,triSum_add] at hh ⊢
  linear_combination hh

end YMEYM.DiskContactForcing
