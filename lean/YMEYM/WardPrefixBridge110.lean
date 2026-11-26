import YMEYM.DiskAmputatedWard110
import YMEYM.BraidedWardCoefficients104

/-! Exact dictionary from 029's literal cut weights to the positional
insertion convention of 101 and the deletion coefficient of 104. -/
set_option autoImplicit false

namespace YMEYM.WardPrefixBridge110

open TruncatedPhase095 DiskPeriodBG DiskAmputatedWard110
open BraidedDynkin099 BraidedExtension101 BraidedWardCoefficients104
open CayleyRowIdentity

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def phaseUnit (w : K) : (R4 K)ˣ := (q4_isUnit K w).unit

theorem phaseUnit_coe (w : K) : (phaseUnit w : R4 K) = q4 K w :=
  (q4_isUnit K w).unit_spec

theorem phaseUnit_zero : phaseUnit (0 : K) = 1 := by
  apply Units.ext
  simpa only [phaseUnit_coe, Units.val_one] using q4_zero K

theorem phaseUnit_add (u v : K) :
    phaseUnit (u + v) = phaseUnit u * phaseUnit v := by
  apply Units.ext
  simpa only [phaseUnit_coe, Units.val_mul] using q4_add K u v

theorem phaseUnit_neg (w : K) : phaseUnit (-w) = (phaseUnit w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← phaseUnit_add, add_neg_cancel, phaseUnit_zero]

def pairPhase (s : ℕ → ℕ → K) (i j : ℕ) : (R4 K)ˣ :=
  phaseUnit (sp s i j)

theorem qWord_phase (s : ℕ → ℕ → K) (x : ℕ) (P : List ℕ) :
    qWord (pairPhase s) x P = phaseUnit ((P.map (sp s x)).sum) := by
  induction P with
  | nil =>
      simpa [qWord] using (phaseUnit_zero (K := K)).symm
  | cons y ys ih =>
      calc
        qWord (pairPhase s) x (y :: ys) =
            pairPhase s x y * qWord (pairPhase s) x ys := rfl
        _ = phaseUnit (sp s x y) * phaseUnit ((ys.map (sp s x)).sum) := by
          rw [ih]; rfl
        _ = phaseUnit (sp s x y + (ys.map (sp s x)).sum) :=
          (phaseUnit_add _ _).symm
        _ = phaseUnit (((y :: ys).map (sp s x)).sum) := rfl

theorem qSignWord_phase (s : ℕ → ℕ → K) (sign : Bool)
    (x : ℕ) (P : List ℕ) :
    (qSignWord (pairPhase s) sign x P : R4 K) =
      q4 K (if sign then (P.map (sp s x)).sum
        else -((P.map (sp s x)).sum)) := by
  cases sign with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [qSignWord_neg, qWord_phase, ← phaseUnit_neg, phaseUnit_coe]
  | true =>
      simp only [↓reduceIte]
      rw [qSignWord_pos, qWord_phase, phaseUnit_coe]

/-- A direct positional-cut expansion of 101's recursive insertion sum,
including a nonempty existing prefix. No distinct-label hypothesis is used. -/
theorem insertionSum_cuts_prefix {R : Type*} [CommRing R]
    (q : ℕ → ℕ → Rˣ) (sign : Bool) (x : ℕ)
    (f : List ℕ → R) (P A : List ℕ) :
    insertionSum q sign x f P A =
      ((cuts A).map fun c =>
        (qSignWord q sign x (P ++ c.1) : R) *
          f (P ++ c.1 ++ x :: c.2)).sum := by
  induction A generalizing P with
  | nil => simp [insertionSum, cuts, qSignWord]
  | cons y ys ih =>
      rw [insertionSum, cuts_cons]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      rw [ih (P ++ [y])]
      simp only [List.append_assoc, List.nil_append, List.append_nil,
        List.cons_append]

/-- 096's literal phase sum is exactly the insertion convention of 101. -/
theorem actualWard_eq_insertionSum (s : ℕ → ℕ → K) (sign : Bool)
    (x : ℕ) (B A : List ℕ) :
    actualWard sign s x B A =
      insertionSum (pairPhase s) sign x (actualF s B) [] A := by
  rw [insertionSum_cuts_prefix]
  unfold actualWard
  simp only [List.nil_append]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [qSignWord_phase]
  rfl

/-- The 104 deletion coefficient agrees with the actual Ward row on any
finite word polynomial whose relevant insertion coefficients are the actual
029 numerators. This is a dictionary, not an assumed Ward identity. -/
theorem delete_coeff_eq_actualWard (s : ℕ → ℕ → K) (sign : Bool)
    (x : ℕ) (B A : List ℕ) (F : WordPoly (R4 K) ℕ)
    (hF : ∀ c ∈ cuts A,
      F (c.1 ++ x :: c.2) = actualF s B (c.1 ++ x :: c.2)) :
    delete (pairPhase s) sign x F A = actualWard sign s x B A := by
  rw [delete_coeff_eq_insertionSum, insertionSum_cuts_prefix]
  unfold actualWard
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [List.nil_append]
  rw [qSignWord_phase, hF c hc]
  rfl

/-- Finite support consists of the words obtained by the literal cuts.
Equal words from distinct cuts receive their actual coefficient once; 104's
deletion operator supplies their positional multiplicity. -/
def actualFiniteRow (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : WordPoly (R4 K) ℕ := by
  classical
  let S : Finset (List ℕ) :=
    ((cuts A).map fun c => c.1 ++ x :: c.2).toFinset
  refine Finsupp.onFinset S
    (fun w => if w ∈ S then actualF s B w else 0) ?_
  intro w hw
  by_contra hnot
  simp [hnot] at hw

omit [CharZero K] in
theorem actualFiniteRow_insert (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (c : List ℕ × List ℕ) (hc : c ∈ cuts A) :
    actualFiniteRow s x B A (c.1 ++ x :: c.2) =
      actualF s B (c.1 ++ x :: c.2) := by
  classical
  have hmem : c.1 ++ x :: c.2 ∈
      (((cuts A).map fun d => d.1 ++ x :: d.2).toFinset) := by
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨c, hc, rfl⟩
  change (if c.1 ++ x :: c.2 ∈
      (((cuts A).map fun d => d.1 ++ x :: d.2).toFinset)
    then actualF s B (c.1 ++ x :: c.2) else 0) = _
  exact if_pos hmem

/-- Unconditional 104 deletion dictionary, with a constructed finite row. -/
theorem actualWard_eq_delete (s : ℕ → ℕ → K) (sign : Bool)
    (x : ℕ) (B A : List ℕ) :
    actualWard sign s x B A =
      delete (pairPhase s) sign x (actualFiniteRow s x B A) A :=
  (delete_coeff_eq_actualWard s sign x B A (actualFiniteRow s x B A)
    (actualFiniteRow_insert s x B A)).symm

/-- Both 104 deletion coefficients vanish on the actual zero root. -/
theorem actual_delete_both (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    delete (pairPhase s) true x (actualFiniteRow s x B A) A = 0 ∧
    delete (pairPhase s) false x (actualFiniteRow s x B A) A = 0 := by
  constructor
  · rw [← actualWard_eq_delete]
    exact actual_ward_plus s x B A hr hroot
  · rw [← actualWard_eq_delete]
    exact actual_ward_minus s x B A hr hroot

end
end YMEYM.WardPrefixBridge110
