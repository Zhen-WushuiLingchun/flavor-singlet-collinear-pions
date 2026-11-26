import YMEYM.CartesianGapSectors20261005
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Inorder node paths for the frozen actual Cartesian gap chart.
Independent contiguous-list intervals contain their common ancestor node.
The positive unit is constructed as a finite sum of descendant monomials.
No interval factorization or determinant is supplied as a hypothesis. -/

namespace YMEYM.CartesianIntervalUnits20261005

set_option autoImplicit false
noncomputable section
open YMEYM.CartesianGapSectors20261005

abbrev Path := List Bool

def nodePaths : GapShape → List Path
  | .leaf => []
  | .node L R => (nodePaths L).map (false :: ·) ++ [] :: (nodePaths R).map (true :: ·)

def nonrootPaths : GapShape → List Path
  | .leaf => []
  | .node L R => (nodePaths L).map (false :: ·) ++ (nodePaths R).map (true :: ·)

theorem nodePaths_length (S : GapShape) : (nodePaths S).length = S.size := by
  induction S with
  | leaf => rfl
  | node L R ihL ihR => simp only [nodePaths, GapShape.size, List.length_append,
      List.length_map, List.length_cons, ihL, ihR]; omega

theorem nonrootPaths_length (S : GapShape) : (nonrootPaths S).length = S.size - 1 := by
  cases S with
  | leaf => rfl
  | node L R => simp [nonrootPaths, nodePaths_length, GapShape.size]

theorem empty_not_mem_nonrootPaths (S : GapShape) : [] ∉ nonrootPaths S := by
  cases S <;> simp [nonrootPaths]

/-- All nonroot ratios are actual finite coordinates, in inorder, with the
root coordinate fixed to 1.  The dimension is exactly `S.size - 1`. -/
def ratioAt (S : GapShape) (t : Fin (S.size - 1) → ℝ) (p : Path) : ℝ :=
  if hp : p ∈ nonrootPaths S then
    t ⟨(nonrootPaths S).idxOf p, by
      rw [← nonrootPaths_length]
      exact List.idxOf_lt_length_iff.mpr hp⟩
  else 1

theorem ratioAt_empty (S : GapShape) (t : Fin (S.size - 1) → ℝ) : ratioAt S t [] = 1 := by
  simp [ratioAt, empty_not_mem_nonrootPaths]

theorem ratioAt_nonneg (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i) : ∀ p, 0 ≤ ratioAt S t p := by
  intro p
  unfold ratioAt
  split
  · exact ht _
  · norm_num

theorem nonrootPaths_mem_iff (S : GapShape) (p : Path) :
    p ∈ nonrootPaths S ↔ p ∈ nodePaths S ∧ p ≠ [] := by
  cases S <;> cases p <;> simp [nonrootPaths, nodePaths, List.mem_map]

def realize : (S : GapShape) → (Path → ℝ) → GapChart
  | .leaf, _ => .leaf
  | .node L R, x => .node (x []) (realize L (fun p => x (false :: p)))
      (realize R (fun p => x (true :: p)))

def rootChart (S : GapShape) (t : Fin (S.size - 1) → ℝ) : GapChart := realize S (ratioAt S t)

theorem realize_shape (S : GapShape) (x : Path → ℝ) : (realize S x).shape = S := by
  induction S generalizing x with
  | leaf => rfl
  | node L R ihL ihR => simp only [realize, GapChart.shape, ihL, ihR]

theorem rootChart_shape (S : GapShape) (t : Fin (S.size - 1) → ℝ) : (rootChart S t).shape = S :=
  realize_shape S _

theorem realize_strictChild (S : GapShape) (x : Path → ℝ)
    (hx : ∀ p ∈ nodePaths S, 0 < x p ∧ x p < 1) : (realize S x).strictChild := by
  induction S generalizing x with
  | leaf => trivial
  | node L R ihL ihR =>
    have hroot := hx [] (by simp [nodePaths])
    refine ⟨hroot.1, hroot.2, ihL _ ?_, ihR _ ?_⟩
    · intro p hp
      exact hx (false :: p) (by simp [nodePaths, hp])
    · intro p hp
      exact hx (true :: p) (by simp [nodePaths, hp])

theorem rootChart_rootAdmissible (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    (rootChart S t).rootAdmissible := by
  cases S with
  | leaf => simp [GapShape.size] at hS
  | node L R =>
    change ratioAt (.node L R) t [] = 1 ∧ _ ∧ _
    refine ⟨ratioAt_empty _ _, realize_strictChild L _ ?_, realize_strictChild R _ ?_⟩
    · intro p hp
      have hn : false :: p ∈ nonrootPaths (.node L R) := by simp [nonrootPaths, hp]
      simp only [ratioAt, dite_eq_left hn]
      exact ht _
    · intro p hp
      have hn : true :: p ∈ nonrootPaths (.node L R) := by simp [nonrootPaths, hp]
      simp only [ratioAt, dite_eq_left hn]
      exact ht _

def pathWeight {A : Type*} [CommSemiring A] (x : Path → A) : Path → A
  | [] => x []
  | b :: p => x [] * pathWeight (fun q => x (b :: q)) p

theorem realize_rawGaps (S : GapShape) (x : Path → ℝ) :
    (realize S x).rawGaps = (nodePaths S).map (pathWeight x) := by
  induction S generalizing x with
  | leaf => rfl
  | node L R ihL ihR =>
    simp only [realize, GapChart.rawGaps, nodePaths, ihL, ihR,
      List.map_append, List.map_cons, List.map_map, Function.comp_def, pathWeight]

theorem rootChart_rawGaps (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).rawGaps = (nodePaths S).map (pathWeight (ratioAt S t)) :=
  realize_rawGaps S _

theorem rootChart_normalizedGaps (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    (rootChart S t).normalizedGaps =
      ((nodePaths S).map (pathWeight (ratioAt S t))).map
        (· / ((nodePaths S).map (pathWeight (ratioAt S t))).sum) := by
  rw [GapChart.normalizedGaps, rootChart_rawGaps]

/-- A literal contiguous sublist, independently of the tree or ratios. -/
def Interval {A : Type*} (J W : List A) : Prop := ∃ L R, W = L ++ J ++ R

def Prefix {A : Type*} (p q : List A) : Prop := ∃ R, q = p ++ R

theorem prefix_append_cons {A : Type*} (J L R : List A) (a : A)
    (h : Prefix J (L ++ a :: R)) : Prefix J L ∨ a ∈ J := by
  induction L generalizing J with
  | nil =>
    cases J with
    | nil => exact Or.inl ⟨[], rfl⟩
    | cons b bs =>
      obtain ⟨C, hC⟩ := h
      have hab : a = b := (List.cons.inj hC).1
      exact Or.inr (by simp [hab])
  | cons b bs ih =>
    cases J with
    | nil => exact Or.inl ⟨b :: bs, rfl⟩
    | cons c cs =>
      obtain ⟨C, hC⟩ := h
      have he := List.cons.inj hC
      have hbc := he.1
      subst c
      rcases ih cs ⟨C, he.2⟩ with ⟨D, hD⟩ | hm
      · exact Or.inl ⟨D, by simp only [List.cons_append, hD]⟩
      · exact Or.inr (List.mem_cons_of_mem b hm)

theorem interval_append_cons {A : Type*} (J L R : List A) (a : A)
    (h : Interval J (L ++ a :: R)) : Interval J L ∨ a ∈ J ∨ Interval J R := by
  induction L generalizing J with
  | nil =>
    obtain ⟨B, C, hBC⟩ := h
    cases B with
    | nil =>
      rcases prefix_append_cons J [] R a ⟨C, hBC⟩ with hpre | hm
      · obtain ⟨D, hD⟩ := hpre
        exact Or.inl ⟨[], D, hD⟩
      · exact Or.inr (Or.inl hm)
    | cons b bs =>
      have he := List.cons.inj hBC
      exact Or.inr (Or.inr ⟨bs, C, he.2⟩)
  | cons b bs ih =>
    obtain ⟨B, C, hBC⟩ := h
    cases B with
    | nil =>
      rcases prefix_append_cons J (b :: bs) R a ⟨C, hBC⟩ with ⟨D, hD⟩ | hm
      · exact Or.inl ⟨[], D, hD⟩
      · exact Or.inr (Or.inl hm)
    | cons c cs =>
      have he := List.cons.inj hBC
      rcases ih J ⟨cs, C, he.2⟩ with ⟨D, E, hDE⟩ | hm | hr
      · exact Or.inl ⟨b :: D, E, by simp only [List.cons_append, hDE]⟩
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hr)

theorem interval_map_lift {A B : Type*} (f : A → B) (W : List A) (J : List B)
    (h : Interval J (W.map f)) : ∃ I, Interval I W ∧ J = I.map f := by
  obtain ⟨L, R, hLR⟩ := h
  have hLR' : W.map f = L ++ (J ++ R) := by simpa only [List.append_assoc] using hLR
  obtain ⟨WL, WR, hW, hfL, hfR⟩ := List.map_eq_append_iff.mp hLR'
  obtain ⟨WI, WC, hWR, hfI, hfC⟩ := List.map_eq_append_iff.mp hfR
  exact ⟨WI, ⟨WL, WC, by rw [hW, hWR, List.append_assoc]⟩, hfI.symm⟩

/-- The common ancestor is itself in the actual contiguous inorder interval.
This is the interval-LCA fact, not an assumed denominator decomposition. -/
theorem interval_contains_ancestor (S : GapShape) (J : List Path)
    (hJ : Interval J (nodePaths S)) (hne : J ≠ []) :
    ∃ w ∈ J, ∀ p ∈ J, Prefix w p := by
  induction S generalizing J with
  | leaf =>
    obtain ⟨L, R, hLR⟩ := hJ
    have : J = [] := by
      have hlen := congrArg List.length hLR
      simp only [nodePaths, List.length_nil, List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    exact (hne this).elim
  | node L R ihL ihR =>
    rcases interval_append_cons J ((nodePaths L).map (false :: ·))
      ((nodePaths R).map (true :: ·)) [] hJ with hl | hm | hr
    · obtain ⟨I, hI, hmap⟩ := interval_map_lift (false :: ·) (nodePaths L) J hl
      have hIne : I ≠ [] := by intro he; simp only [he, List.map_nil] at hmap; exact hne hmap
      obtain ⟨w, hw, hwp⟩ := ihL I hI hIne
      refine ⟨false :: w, by simp [hmap, hw], ?_⟩
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (by simpa only [hmap] using hp)
      obtain ⟨C, hC⟩ := hwp q hq
      exact ⟨C, by simp only [List.cons_append, hC]⟩
    · exact ⟨[], hm, fun p _ => ⟨p, rfl⟩⟩
    · obtain ⟨I, hI, hmap⟩ := interval_map_lift (true :: ·) (nodePaths R) J hr
      have hIne : I ≠ [] := by intro he; simp only [he, List.map_nil] at hmap; exact hne hmap
      obtain ⟨w, hw, hwp⟩ := ihR I hI hIne
      refine ⟨true :: w, by simp [hmap, hw], ?_⟩
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (by simpa only [hmap] using hp)
      obtain ⟨C, hC⟩ := hwp q hq
      exact ⟨C, by simp only [List.cons_append, hC]⟩

def descendantWeight {A : Type*} [CommSemiring A] (x : Path → A) : Path → Path → A
  | _, [] => 1
  | w, b :: p => x (w ++ [b]) * descendantWeight x (w ++ [b]) p

theorem descendantWeight_cons_shift {A : Type*} [CommSemiring A]
    (x : Path → A) (b : Bool) (w p : Path) :
    descendantWeight (fun q => x (b :: q)) w p = descendantWeight x (b :: w) p := by
  induction p generalizing w with
  | nil => rfl
  | cons c cs ih => simp only [descendantWeight, List.cons_append, ih]

theorem pathWeight_root_mul {A : Type*} [CommSemiring A] (x : Path → A) (p : Path) :
    pathWeight x p = x [] * descendantWeight x [] p := by
  induction p generalizing x with
  | nil => simp [pathWeight, descendantWeight]
  | cons b bs ih =>
    simp only [pathWeight, descendantWeight, List.nil_append, ih,
      descendantWeight_cons_shift]

theorem pathWeight_append {A : Type*} [CommSemiring A] (x : Path → A) (w p : Path) :
    pathWeight x (w ++ p) = pathWeight x w * descendantWeight x w p := by
  induction w generalizing x with
  | nil => exact pathWeight_root_mul x p
  | cons b bs ih =>
    simp only [List.cons_append, pathWeight, ih, descendantWeight_cons_shift, mul_assoc]

def intervalUnitValue {A : Type*} [CommSemiring A] (x : Path → A) (w : Path) (J : List Path) : A :=
  (J.map (fun p => descendantWeight x w (p.drop w.length))).sum

theorem interval_sum_factor {A : Type*} [CommSemiring A] (x : Path → A)
    (w : Path) (J : List Path) (hprefix : ∀ p ∈ J, Prefix w p) :
    (J.map (pathWeight x)).sum = pathWeight x w * intervalUnitValue x w J := by
  unfold intervalUnitValue
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨C, rfl⟩ := hprefix p hp
  simp only [List.drop_append_length, pathWeight_append]

theorem descendantWeight_nonneg (x : Path → ℝ) (hx : ∀ p, 0 ≤ x p) (w p : Path) :
    0 ≤ descendantWeight x w p := by
  induction p generalizing w with
  | nil => norm_num [descendantWeight]
  | cons b bs ih => exact mul_nonneg (hx _) (ih _)

theorem intervalUnitValue_ge_one (x : Path → ℝ) (hx : ∀ p, 0 ≤ x p)
    (w : Path) (J : List Path) (hw : w ∈ J) : 1 ≤ intervalUnitValue x w J := by
  obtain ⟨L, R, hLR⟩ := List.mem_iff_append.mp hw
  have hL : 0 ≤ (L.map (fun p => descendantWeight x w (p.drop w.length))).sum :=
    List.sum_nonneg (by intro a ha; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact descendantWeight_nonneg x hx w _)
  have hR : 0 ≤ (R.map (fun p => descendantWeight x w (p.drop w.length))).sum :=
    List.sum_nonneg (by intro a ha; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact descendantWeight_nonneg x hx w _)
  simp only [intervalUnitValue, hLR, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons, List.drop_length, descendantWeight]
  linarith

/-- A finite sum of genuine monomials, with natural coefficients. -/
def intervalUnitPolynomial (w : Path) (J : List Path) : MvPolynomial Path ℕ :=
  intervalUnitValue MvPolynomial.X w J

theorem descendantWeight_eval (x : Path → ℝ) (w p : Path) :
    MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) x
      (descendantWeight MvPolynomial.X w p) = descendantWeight x w p := by
  induction p generalizing w with
  | nil => simp [descendantWeight]
  | cons b bs ih => simp only [descendantWeight, map_mul, MvPolynomial.eval₂Hom_X', ih]

theorem intervalUnitPolynomial_eval (x : Path → ℝ) (w : Path) (J : List Path) :
    MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) x (intervalUnitPolynomial w J) =
      intervalUnitValue x w J := by
  induction J with
  | nil => simp [intervalUnitPolynomial, intervalUnitValue]
  | cons p ps ih =>
    simp only [intervalUnitPolynomial, intervalUnitValue, List.map_cons, List.sum_cons,
      map_add, descendantWeight_eval] at ih ⊢
    rw [ih]

def finiteSubstitution (S : GapShape) (p : Path) : MvPolynomial (Fin (S.size - 1)) ℕ :=
  if hp : p ∈ nonrootPaths S then
    MvPolynomial.X ⟨(nonrootPaths S).idxOf p, by
      rw [← nonrootPaths_length]
      exact List.idxOf_lt_length_iff.mpr hp⟩
  else 1

def finiteIntervalUnitPolynomial (S : GapShape) (w : Path) (J : List Path) :
    MvPolynomial (Fin (S.size - 1)) ℕ :=
  MvPolynomial.bind₁ (finiteSubstitution S) (intervalUnitPolynomial w J)

theorem finiteSubstitution_eval (S : GapShape) (t : Fin (S.size - 1) → ℝ) (p : Path) :
    MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteSubstitution S p) = ratioAt S t p := by
  unfold finiteSubstitution ratioAt
  split <;> simp

theorem finiteIntervalUnitPolynomial_eval (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (w : Path) (J : List Path) :
    MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) =
      intervalUnitValue (ratioAt S t) w J := by
  rw [finiteIntervalUnitPolynomial, MvPolynomial.eval₂Hom_bind₁]
  simp only [finiteSubstitution_eval]
  exact intervalUnitPolynomial_eval _ _ _

/-- Every independent contiguous inorder interval has an actual gap factor
and a polynomial unit on exactly the old chart's nonroot finite coordinates.
The identity holds at all real ratios, including collapsed boundary faces. -/
theorem contiguous_interval_positive_unit (S : GapShape) (J : List Path)
    (hJ : Interval J (nodePaths S)) (hne : J ≠ []) :
    ∃ w ∈ J, (∀ p ∈ J, Prefix w p) ∧
      ∀ t : Fin (S.size - 1) → ℝ,
        (J.map (pathWeight (ratioAt S t))).sum =
          pathWeight (ratioAt S t) w *
            MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ∧
        ((∀ i, 0 ≤ t i) →
          1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J)) := by
  obtain ⟨w, hw, hp⟩ := interval_contains_ancestor S J hJ hne
  refine ⟨w, hw, hp, ?_⟩
  intro t
  rw [finiteIntervalUnitPolynomial_eval]
  exact ⟨interval_sum_factor _ w J hp,
    fun ht => intervalUnitValue_ge_one _ (ratioAt_nonneg S t ht) w J hw⟩

theorem interval_mem {A : Type*} {J W : List A} (hJ : Interval J W)
    {p : A} (hp : p ∈ J) : p ∈ W := by
  obtain ⟨L, R, rfl⟩ := hJ
  simp [hp]

/-- The polynomial identity really refers to a contiguous sublist of the
frozen chart's literal `rawGaps`, even when boundary values coincide. -/
theorem literal_raw_interval_unit (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (B : List ℝ) (hB : Interval B (rootChart S t).rawGaps) (hne : B ≠ []) :
    ∃ J w, Interval J (nodePaths S) ∧ B = J.map (pathWeight (ratioAt S t)) ∧
      w ∈ J ∧ (∀ p ∈ J, Prefix w p) ∧
      B.sum = pathWeight (ratioAt S t) w *
        MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ∧
      ((∀ i, 0 ≤ t i) →
        1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J)) := by
  rw [rootChart_rawGaps] at hB
  obtain ⟨J, hJ, hmap⟩ := interval_map_lift _ _ _ hB
  have hJne : J ≠ [] := by intro h; simp only [h, List.map_nil] at hmap; exact hne hmap
  obtain ⟨w, hw, hp, he⟩ := contiguous_interval_positive_unit S J hJ hJne
  exact ⟨J, w, hJ, hmap, hw, hp, by simpa only [hmap] using (he t).1, (he t).2⟩

def normalizedInterval (S : GapShape) (t : Fin (S.size - 1) → ℝ) (J : List Path) : List ℝ :=
  (J.map (pathWeight (ratioAt S t))).map (· / (rootChart S t).rawGaps.sum)

theorem normalizedInterval_is_literal (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (J : List Path) (hJ : Interval J (nodePaths S)) :
    Interval (normalizedInterval S t J) (rootChart S t).normalizedGaps := by
  obtain ⟨L, R, hLR⟩ := hJ
  rw [rootChart_normalizedGaps, hLR]
  refine ⟨(L.map (pathWeight (ratioAt S t))).map (· / (rootChart S t).rawGaps.sum),
    (R.map (pathWeight (ratioAt S t))).map (· / (rootChart S t).rawGaps.sum), ?_⟩
  simp only [normalizedInterval, List.map_append, rootChart_rawGaps, hLR]

theorem normalized_interval_positive_unit (S : GapShape) (J : List Path)
    (hJ : Interval J (nodePaths S)) (hne : J ≠ []) :
    ∃ w ∈ J, ∀ t : Fin (S.size - 1) → ℝ,
      (normalizedInterval S t J).sum =
        (pathWeight (ratioAt S t) w / (rootChart S t).rawGaps.sum) *
          MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ∧
      ((∀ i, 0 ≤ t i) →
        1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J)) := by
  obtain ⟨w, hw, _, he⟩ := contiguous_interval_positive_unit S J hJ hne
  refine ⟨w, hw, fun t => ⟨?_, (he t).2⟩⟩
  rw [normalizedInterval, sum_map_div, (he t).1]
  ring

theorem polynomial_eval_contDiff {m : ℕ} (P : MvPolynomial (Fin m) ℕ) :
    ContDiff ℝ ⊤ (fun t : Fin m → ℝ => MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin m → ℝ => (a : ℝ)))
  | add P Q ihP ihQ => simpa only [map_add] using ihP.add ihQ
  | mul_X P i ihP =>
    simpa only [map_mul, MvPolynomial.eval₂Hom_X'] using ihP.mul (contDiff_apply ℝ ℝ i)

theorem actual_unit_contDiff (S : GapShape) (w : Path) (J : List Path) :
    ContDiff ℝ ⊤ (fun t : Fin (S.size - 1) → ℝ => intervalUnitValue (ratioAt S t) w J) := by
  simpa only [finiteIntervalUnitPolynomial_eval] using polynomial_eval_contDiff
    (finiteIntervalUnitPolynomial S w J)

/-- True real Fréchet smoothness of the actual reciprocal unit, at every
nonnegative ratio point; in particular on every face of the closed cube. -/
theorem actual_unit_inv_contDiffAt (S : GapShape) (w : Path) (J : List Path)
    (hw : w ∈ J) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ContDiffAt ℝ ⊤ (fun u : Fin (S.size - 1) → ℝ => (intervalUnitValue (ratioAt S u) w J)⁻¹) t := by
  have hpos := intervalUnitValue_ge_one _ (ratioAt_nonneg S t ht) w J hw
  exact (actual_unit_contDiff S w J).contDiffAt.inv (by linarith)

theorem nodePaths_nodup (S : GapShape) : (nodePaths S).Nodup := by
  induction S with
  | leaf => simp [nodePaths]
  | node L R ihL ihR =>
    apply List.nodup_append.mpr
    refine ⟨ihL.map (fun _ _ h => (List.cons.inj h).2),
      List.nodup_cons.mpr ⟨by simp, ihR.map (fun _ _ h => (List.cons.inj h).2)⟩, ?_⟩
    intro p hp q hq he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_cons.mp hq with rfl | hq
    · simp at he
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
      simp at he

theorem interval_nodup {A : Type*} {J W : List A} (hJ : Interval J W) (hW : W.Nodup) : J.Nodup := by
  obtain ⟨L, R, hLR⟩ := hJ
  rw [hLR] at hW
  exact (List.nodup_append.mp (List.nodup_append.mp hW).1).2.1

theorem nodePaths_prefix_closed (S : GapShape) (p : Path) (hp : p ∈ nodePaths S)
    (w : Path) (hw : Prefix w p) : w ∈ nodePaths S := by
  induction S generalizing p w with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    cases w with
    | nil => simp [nodePaths]
    | cons b bs =>
      simp only [nodePaths, List.mem_append, List.mem_cons, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
      · obtain ⟨C, hC⟩ := hw
        have he := List.cons.inj hC
        have hb := he.1
        subst b
        have h := ihL q hq bs ⟨C, he.2⟩
        simp [nodePaths, h]
      · obtain ⟨C, hC⟩ := hw
        simp at hC
      · obtain ⟨C, hC⟩ := hw
        have he := List.cons.inj hC
        have hb := he.1
        subst b
        have h := ihR q hq bs ⟨C, he.2⟩
        simp [nodePaths, h]

theorem descendantWeight_zero_of_strict_descendant (S : GapShape) (p : Path)
    (hp : p ∈ nodePaths S) (w : Path) (hw : Prefix w p) (hne : p ≠ w) :
    descendantWeight (ratioAt S (fun _ => 0)) w (p.drop w.length) = 0 := by
  obtain ⟨C, rfl⟩ := hw
  cases C with
  | nil => simp at hne
  | cons b bs =>
    have hnode : w ++ [b] ∈ nodePaths S := nodePaths_prefix_closed S _ hp _
      ⟨bs, by simp only [List.append_assoc, List.singleton_append]⟩
    have hn : w ++ [b] ∈ nonrootPaths S := (nonrootPaths_mem_iff S _).mpr
      ⟨hnode, by simp⟩
    simp only [List.drop_append_length, descendantWeight, ratioAt, dite_eq_left hn,
      zero_mul]

theorem sum_single_support {A : Type*} [DecidableEq A] (f : A → ℝ) (w : A) (J : List A)
    (hnd : J.Nodup) (hw : w ∈ J) (hf : f w = 1)
    (hz : ∀ p ∈ J, p ≠ w → f p = 0) : (J.map f).sum = 1 := by
  induction J with
  | nil => simp at hw
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    by_cases he : p = w
    · subst p
      have hzero : (ps.map f).sum = 0 := List.sum_eq_zero (by
        intro a ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact hz q (List.mem_cons_of_mem w hq) (fun h => hp (by simpa only [h] using hq)))
      simp only [List.map_cons, List.sum_cons, hf, hzero, add_zero]
    · have hwps : w ∈ ps := (List.mem_cons.mp hw).resolve_left (Ne.symm he)
      have htail := ih hps hwps (fun q hq => hz q (List.mem_cons_of_mem p hq))
      simp only [List.map_cons, List.sum_cons, hz p (List.mem_cons_self) he, htail, zero_add]

theorem actual_unit_at_zero (S : GapShape) (J : List Path)
    (hJ : Interval J (nodePaths S)) (w : Path) (hw : w ∈ J)
    (hp : ∀ p ∈ J, Prefix w p) : intervalUnitValue (ratioAt S (fun _ => 0)) w J = 1 := by
  apply sum_single_support _ w J (interval_nodup hJ (nodePaths_nodup S)) hw
  · simp [descendantWeight]
  · intro p hmem hne
    exact descendantWeight_zero_of_strict_descendant S p (interval_mem hJ hmem) w (hp p hmem) hne

theorem finite_unit_constantCoeff (S : GapShape) (J : List Path)
    (hJ : Interval J (nodePaths S)) (w : Path) (hw : w ∈ J)
    (hp : ∀ p ∈ J, Prefix w p) :
    MvPolynomial.constantCoeff (finiteIntervalUnitPolynomial S w J) = 1 := by
  have h := actual_unit_at_zero S J hJ w hw hp
  rw [← finiteIntervalUnitPolynomial_eval, MvPolynomial.eval₂Hom_zero'_apply] at h
  change ((MvPolynomial.constantCoeff (finiteIntervalUnitPolynomial S w J) : ℕ) : ℝ) = 1 at h
  exact_mod_cast h

theorem ratioAt_bounds (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : ∀ p, 0 ≤ ratioAt S t p ∧ ratioAt S t p ≤ 1 := by
  intro p
  unfold ratioAt
  split
  · exact ht _
  · exact ⟨by norm_num, le_rfl⟩

theorem descendantWeight_bounds (x : Path → ℝ) (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1)
    (w p : Path) : 0 ≤ descendantWeight x w p ∧ descendantWeight x w p ≤ 1 := by
  induction p generalizing w with
  | nil => simp [descendantWeight]
  | cons b bs ih =>
    have ha := hx (w ++ [b])
    have hb := ih (w ++ [b])
    exact ⟨mul_nonneg ha.1 hb.1, by change x (w ++ [b]) * descendantWeight x (w ++ [b]) bs ≤ 1; nlinarith⟩

theorem intervalUnitValue_le_length (x : Path → ℝ) (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1)
    (w : Path) (J : List Path) : intervalUnitValue x w J ≤ J.length := by
  induction J with
  | nil => simp [intervalUnitValue]
  | cons p ps ih =>
    have hh := (descendantWeight_bounds x hx w (p.drop w.length)).2
    simp only [intervalUnitValue, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

theorem finite_unit_closedCube_bounds (S : GapShape) (w : Path) (J : List Path)
    (hw : w ∈ J) (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ∧
      MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ≤ J.length := by
  rw [finiteIntervalUnitPolynomial_eval]
  exact ⟨intervalUnitValue_ge_one _ (ratioAt_nonneg S t (fun i => (ht i).1)) w J hw,
    intervalUnitValue_le_length _ (ratioAt_bounds S t ht) w J⟩

theorem actual_normalizer_bounds (S : GapShape) (hS : 0 < S.size)
    (t : Fin (S.size - 1) → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    1 ≤ (rootChart S t).rawGaps.sum ∧ (rootChart S t).rawGaps.sum ≤ S.size := by
  have hm : [] ∈ nodePaths S := by cases S <;> simp_all [nodePaths, GapShape.size]
  have he := interval_sum_factor (ratioAt S t) [] (nodePaths S) (fun p _ => ⟨p, rfl⟩)
  rw [pathWeight, ratioAt_empty, one_mul] at he
  rw [rootChart_rawGaps, he]
  exact ⟨intervalUnitValue_ge_one _ (ratioAt_nonneg S t (fun i => (ht i).1)) [] _ hm,
    by simpa only [nodePaths_length] using intervalUnitValue_le_length _ (ratioAt_bounds S t ht) [] (nodePaths S)⟩

/-- Read the ratios already present in the frozen `GapChart`, without
reconstructing a different notion of Cartesian chart. -/
def chartRatios : GapChart → Path → ℝ
  | .leaf, _ => 1
  | .node a _ _, [] => a
  | .node _ L _, false :: p => chartRatios L p
  | .node _ _ R, true :: p => chartRatios R p

theorem realize_chartRatios (T : GapChart) : realize T.shape (chartRatios T) = T := by
  induction T with
  | leaf => rfl
  | node a L R ihL ihR =>
    simp only [GapChart.shape, realize, chartRatios, ihL, ihR]

theorem realize_congr (S : GapShape) (x y : Path → ℝ)
    (h : ∀ p ∈ nodePaths S, x p = y p) : realize S x = realize S y := by
  induction S generalizing x y with
  | leaf => rfl
  | node L R ihL ihR =>
    have hroot := h [] (by simp [nodePaths])
    have hl := ihL (fun p => x (false :: p)) (fun p => y (false :: p))
      (fun p hp => h (false :: p) (by simp [nodePaths, hp]))
    have hr := ihR (fun p => x (true :: p)) (fun p => y (true :: p))
      (fun p hp => h (true :: p) (by simp [nodePaths, hp]))
    simp only [realize, hroot, hl, hr]

def chartParameters (T : GapChart) : Fin (T.shape.size - 1) → ℝ :=
  fun i => chartRatios T ((nonrootPaths T.shape).get ⟨i.val, by
    rw [nonrootPaths_length]
    exact i.isLt⟩)

theorem ratioAt_chartParameters_of_mem (T : GapChart) (p : Path)
    (hp : p ∈ nonrootPaths T.shape) : ratioAt T.shape (chartParameters T) p = chartRatios T p := by
  simp only [ratioAt, dite_eq_left hp, chartParameters, List.get_eq_getElem,
    List.getElem_idxOf]

theorem chartRatios_empty_of_rootAdmissible (T : GapChart) (hT : T.rootAdmissible) : chartRatios T [] = 1 := by
  cases T with
  | leaf => exact hT.elim
  | node a L R => exact hT.1

theorem rootChart_chartParameters (T : GapChart) (hT : T.rootAdmissible) :
    rootChart T.shape (chartParameters T) = T := by
  change realize T.shape (ratioAt T.shape (chartParameters T)) = T
  calc
    _ = realize T.shape (chartRatios T) := by
      apply realize_congr
      intro p hp
      by_cases he : p = []
      · subst p
        rw [ratioAt_empty, chartRatios_empty_of_rootAdmissible T hT]
      · exact ratioAt_chartParameters_of_mem T p ((nonrootPaths_mem_iff _ _).mpr ⟨hp, he⟩)
    _ = T := realize_chartRatios T

theorem strictChild_chartRatios (T : GapChart) (hT : T.strictChild) :
    ∀ p ∈ nodePaths T.shape, 0 < chartRatios T p ∧ chartRatios T p < 1 := by
  induction T with
  | leaf => simp [GapChart.shape, nodePaths]
  | node a L R ihL ihR =>
    obtain ⟨ha, ha1, hl, hr⟩ := hT
    intro p hp
    simp only [GapChart.shape, nodePaths, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
    · exact ihL hl q hq
    · exact ⟨ha, ha1⟩
    · exact ihR hr q hq

theorem rootAdmissible_chartRatios_nonroot (T : GapChart) (hT : T.rootAdmissible) :
    ∀ p ∈ nonrootPaths T.shape, 0 < chartRatios T p ∧ chartRatios T p < 1 := by
  cases T with
  | leaf => exact hT.elim
  | node a L R =>
    intro p hp
    simp only [GapChart.shape, nonrootPaths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact strictChild_chartRatios L hT.2.1 q hq
    · exact strictChild_chartRatios R hT.2.2 q hq

theorem chartParameters_openCube (T : GapChart) (hT : T.rootAdmissible) :
    ∀ i, 0 < chartParameters T i ∧ chartParameters T i < 1 := by
  intro i
  exact rootAdmissible_chartRatios_nonroot T hT _ (List.get_mem _ _)

/-- Cumulative continuation: the prior actual ordered-point cover now
lands in a genuine fixed-shape finite open cube, without a new cover axiom. -/
theorem finite_cube_cover_of_ordered_points {m : ℕ} (z : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hzero : z 0 = 0) (hone : z (Fin.last m) = 1)
    (hseam : (consecutiveGaps z).Nodup) :
    ∃ S ∈ shapesOfGapCount m, ∃ t : Fin (S.size - 1) → ℝ,
      (∀ i, 0 < t i ∧ t i < 1) ∧ (rootChart S t).normalizedGaps = consecutiveGaps z := by
  obtain ⟨S, hS, T, hshape, hT, hg⟩ := finite_cartesian_cover_of_ordered_points z hz hzero hone hseam
  refine ⟨T.shape, by simpa only [hshape] using hS, chartParameters T,
    chartParameters_openCube T hT, ?_⟩
  rw [rootChart_chartParameters T hT]
  exact hg

theorem nonrootPaths_nodup (S : GapShape) : (nonrootPaths S).Nodup := by
  cases S with
  | leaf => simp [nonrootPaths]
  | node L R =>
    have h := List.nodup_append.mp (nodePaths_nodup (.node L R))
    apply List.nodup_append.mpr
    exact ⟨h.1, (List.nodup_cons.mp h.2.1).2,
      fun p hp q hq => h.2.2 p hp q (List.mem_cons_of_mem [] hq)⟩

theorem chartRatios_realize (S : GapShape) (x : Path → ℝ) (p : Path)
    (hp : p ∈ nodePaths S) : chartRatios (realize S x) p = x p := by
  induction S generalizing x p with
  | leaf => simp [nodePaths] at hp
  | node L R ihL ihR =>
    simp only [nodePaths, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
    · exact ihL _ q hq
    · rfl
    · exact ihR _ q hq

def decodeParameters (S : GapShape) (T : GapChart) : Fin (S.size - 1) → ℝ :=
  fun i => chartRatios T ((nonrootPaths S).get ⟨i.val, by
    rw [nonrootPaths_length]
    exact i.isLt⟩)

theorem decode_rootChart (S : GapShape) (t : Fin (S.size - 1) → ℝ) :
    decodeParameters S (rootChart S t) = t := by
  funext i
  let j : Fin (nonrootPaths S).length := ⟨i.val, by rw [nonrootPaths_length]; exact i.isLt⟩
  let p : Path := (nonrootPaths S).get j
  have hp : p ∈ nonrootPaths S := List.get_mem _ j
  change chartRatios (realize S (ratioAt S t)) p = t i
  rw [chartRatios_realize S _ p ((nonrootPaths_mem_iff S p).mp hp).1]
  unfold ratioAt
  rw [dite_eq_left hp]
  apply congrArg t
  apply Fin.ext
  exact List.get_idxOf (nonrootPaths_nodup S) j

/-- Literal normalized intervals, without assuming distinct boundary gap
values or an independently supplied factorization of their sum. -/
theorem literal_normalized_interval_unit (S : GapShape) (t : Fin (S.size - 1) → ℝ)
    (B : List ℝ) (hB : Interval B (rootChart S t).normalizedGaps) (hne : B ≠ []) :
    ∃ J w, Interval J (nodePaths S) ∧ B = normalizedInterval S t J ∧ w ∈ J ∧
      (∀ p ∈ J, Prefix w p) ∧
      B.sum = (pathWeight (ratioAt S t) w / (rootChart S t).rawGaps.sum) *
        MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J) ∧
      ((∀ i, 0 ≤ t i) →
        1 ≤ MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) t (finiteIntervalUnitPolynomial S w J)) := by
  rw [rootChart_normalizedGaps, List.map_map] at hB
  obtain ⟨J, hJ, hmap⟩ := interval_map_lift _ _ _ hB
  have hb : B = normalizedInterval S t J := by
    simpa only [normalizedInterval, List.map_map, rootChart_rawGaps] using hmap
  have hJne : J ≠ [] := by intro h; simp only [h, List.map_nil] at hmap; exact hne hmap
  obtain ⟨w, hw, hp, he⟩ := contiguous_interval_positive_unit S J hJ hJne
  refine ⟨J, w, hJ, hb, hw, hp, ?_, (he t).2⟩
  rw [hb, normalizedInterval, sum_map_div, (he t).1]
  ring


end
end YMEYM.CartesianIntervalUnits20261005
