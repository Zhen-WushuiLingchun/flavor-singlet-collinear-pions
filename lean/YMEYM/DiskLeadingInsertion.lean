import YMEYM.DiskInsertionQuadratic

/-! The weighted insertion identity of the actual leading BG current.
It is proved by its recursion on a specified nonzero-channel domain. -/
set_option autoImplicit false
namespace YMEYM.DiskLeadingInsertion
open DiskPeriodBG DiskKernelRows DiskLeadingCollapse DiskLeadingEquation DiskInsertionMass
open DiskWeightedInsertion DiskEndpointOperator DiskInsertionQuadratic CayleyRowIdentity
variable {K : Type*} [Field K]

theorem insert_cuts (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    insert x f B=((cuts B).map fun p => f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [DiskWeightedInsertion.insert,cuts_nil]
  | cons b B ih =>
    simp only [DiskWeightedInsertion.insert,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def]
    rw [ih]

theorem weighted_cuts (wt : ℕ → K) (x : ℕ) (f : List ℕ → K) (B : List ℕ) :
    weighted wt x f B=((cuts B).map fun p =>
      (p.1.map wt).sum*f (p.1++x::p.2)).sum := by
  induction B generalizing f with
  | nil => simp [weighted,cuts_nil]
  | cons b B ih =>
    simp only [weighted,cuts_cons,List.map_cons,List.sum_cons,List.map_map,
      List.nil_append,List.cons_append,Function.comp_def,List.map_nil,List.sum_nil,
      zero_mul,zero_add]
    rw [ih,insert_cuts]
    simp only [add_mul,CayleyRowIdentity.sum_map_add,List.sum_map_mul_left]
    ring

theorem weighted_short (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hA : A.length≤1) :
    weighted (sp s x) x (fun w => (phi s A w).1) B=0 := by
  by_cases hB : B=[]
  · subst B;rfl
  · rw [weighted_cuts]
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hl := congrArg List.length (mem_cuts.mp hp)
    have hb := List.length_pos_iff.mpr hB
    rw [phi_zero_length s A (p.1++x::p.2) (by
      simp only [List.length_append,List.length_cons] at hl ⊢
      omega)]
    simp

/-- Nonzero original subword region invariants. In particular, the root of
the off-shell BG current must be nonzero; no massless-root division is used. -/
def Regular (s : ℕ → ℕ → K) (A : List ℕ) : Prop :=
  ∀ U : List ℕ,U.Sublist A → 2 ≤ U.length → sA s U≠0

theorem regular_sublist (s : ℕ → ℕ → K) {A U : List ℕ}
    (hr : Regular s A) (hu : U.Sublist A) : Regular s U :=
  fun W hw hn => hr W (hw.trans hu) hn

theorem weighted_current_aux (s : ℕ → ℕ → K) (x : ℕ) :
    ∀ n : ℕ, ∀ A : List ℕ, A.length=n → Regular s A → ∀ B : List ℕ,
      weighted (sp s x) x (fun w => (phi s A w).1) B=
        endpoint x (fun w => (phi s w B).1) A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hr B
    by_cases hA : 2 ≤ A.length
    · have hsmall : ∀ U : List ℕ,U.Sublist A → U.length<A.length →
          weighted (sp s x) x (fun w => (phi s U w).1) =
            (fun v => endpoint x (fun w => (phi s w v).1) U) := by
        intro U hu hlen
        funext v
        exact ih U.length (by omega) U rfl (regular_sublist s hr hu) v
      have hw : weighted (sp s x) x (fun w => (numer s A w).1) B=
          endpoint x (fun w => (numer s w B).1) A+
          endpoint x (fun w => (w.map (sp s x)).sum*(phi s w B).1) A := by
        rw [weighted_numer,endpoint_numer]
        congr 1
        congr 1
        apply List.map_congr_left
        intro p hp
        have he := (decomp2_spec _ _ hp).2.2
        have h1 : p.1.Sublist A := by rw [← he];exact List.sublist_append_left _ _
        have h2 : p.2.Sublist A := by rw [← he];exact List.sublist_append_right _ _
        rw [hsmall p.1 h1 (decomp2_len hp).1,hsmall p.2 h2 (decomp2_len hp).2]
      have hm : endpoint x (fun w => (numer s w B).1) A =
          sA s A*endpoint x (fun w => (phi s w B).1) A-
          endpoint x (fun w => (w.map (sp s x)).sum*(phi s w B).1) A := by
        calc
          _ = endpoint x (fun w => sA s w*(phi s w B).1) A := by
            apply endpoint_congr_sublist
            intro U hu
            exact (mass_current s U B (hr U hu)).symm
          _ = _ := endpoint_mass s x (fun w => (phi s w B).1) A
      have heq : (fun w => (numer s A w).1) =
          (fun w => sA s A*(phi s A w).1) := by
        funext w
        exact (mass_current s A w (hr A (List.Sublist.refl A))).symm
      rw [heq,weighted_mul,hm,sub_add_cancel] at hw
      exact mul_left_cancel₀ (hr A (List.Sublist.refl A) hA) hw
    · rw [weighted_short s x A B (by omega)]
      cases A with
      | nil => simp [endpoint_nil]
      | cons a A =>
        have he : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hA;omega)
        subst A
        simp [endpoint_single]

/-- Off-shell leading BG insertion, derived on its actual denominator domain.
For a word with a distinct fixed first leg, inserting x only leaves a right
endpoint current when x is the last letter. -/
theorem weighted_current (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) (hr : Regular s A) :
    weighted (sp s x) x (fun w => (phi s A w).1) B=
      endpoint x (fun w => (phi s w B).1) A :=
  weighted_current_aux s x A.length A rfl hr B

theorem weighted_current_edges (s : ℕ → ℕ → K) (x a b : ℕ) (M B : List ℕ)
    (hr : Regular s (a::(M++[b]))) :
    weighted (sp s x) x (fun w => (phi s (a::(M++[b])) w).1) B =
      (if b=x then (phi s (a::M) B).1 else 0)-
      (if a=x then (phi s (M++[b]) B).1 else 0) := by
  rw [weighted_current s x _ B hr,endpoint_edges]

/-- The anchored insertion sum appearing when the last KLT column letter
is removed. All quantities are the literal BG and Mandelstam definitions. -/
theorem anchored_insertion (s : ℕ → ℕ → K) (x b : ℕ) (M B : List ℕ)
    (hx : x≠1) (hr : Regular s (1::(M++[b]))) :
    ((cuts B).map fun p =>
      (sp s 1 x+(p.1.map fun i => sp s i x).sum)*
      (phi s (1::(M++[b])) (1::(p.1++x::p.2))).1).sum =
        if b=x then (phi s (1::M) (1::B)).1 else 0 := by
  have h := weighted_current_edges s x 1 b M (1::B) hr
  simp only [if_neg (Ne.symm hx),sub_zero] at h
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

end YMEYM.DiskLeadingInsertion
