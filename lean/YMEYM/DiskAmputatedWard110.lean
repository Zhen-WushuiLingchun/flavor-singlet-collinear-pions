import YMEYM.WardPhaseAlgebra110
import YMEYM.DiskProperForced085
import YMEYM.DiskAmputatedCosine108
import YMEYM.DiskAmputatedLeading105

/-! The two truncated singleton Ward rows of the actual 029 disk BG
numerators, before division by the whole-word root mass. -/
set_option autoImplicit false

namespace YMEYM.DiskAmputatedWard110

open DiskPeriodBG DiskWeightedInsertion DiskLeadingInsertion
open DiskInsertionMoments CayleyRowIdentity
open DiskAmputatedSine085 DiskProperForced085
open DiskAmputatedCosine108 DiskAmputatedLeading105
open DiskLeadingDuality TruncatedPhase095 WardPhaseAlgebra110

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The actual even truncation of the 029 amputated numerator, in the
characteristic-zero phase ring `K[z]/(z⁴)`. The second word is held fixed. -/
def actualF (s : ℕ → ℕ → K) (B W : List ℕ) : R4 K :=
  const4 K (numer s W B).1 - z4 K ^ 2 * const4 K ((numer s W B).2 / 6)

/-- Mandelstam prefix weight, summed over the literal prefix positions. -/
def prefixWeight (s : ℕ → ℕ → K) (x : ℕ)
    (c : List ℕ × List ℕ) : K := (c.1.map (sp s x)).sum

/-- The two orientations on the same literal cut list; cuts are positional,
so repeated labels are not collapsed. -/
def actualWard (sign : Bool) (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) : R4 K :=
  ((cuts A).map fun c =>
    q4 K (if sign then prefixWeight s x c else -prefixWeight s x c) *
      actualF s B (c.1 ++ x :: c.2)).sum

omit [CharZero K] in
/-- Unlike the BG current `phi`, the recursion numerator of a singleton word
has no two-, three- or four-block source. This treats `A=[]` exactly. -/
theorem numer_singleton_zero (s : ℕ → ℕ → K) (x : ℕ) (B : List ℕ) :
    numer s [x] B = (0, 0) := by
  simp [numer, numerAux, quadPart, cubPart, quartPart, decomp2, decomp3,
    decomp4]

omit [CharZero K] in
theorem actual_ward_empty (sign : Bool) (s : ℕ → ℕ → K) (x : ℕ)
    (B : List ℕ) : actualWard sign s x B [] = 0 := by
  simp [actualWard, actualF, prefixWeight, cuts, numer_singleton_zero, const4]

omit [CharZero K] in
theorem sum_linear {J : Type*} (L : List J) (f g : J → K)
    (a b : K) :
    (L.map fun j => a * f j + b * g j).sum =
      a * (L.map f).sum + b * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- The four scalar coefficients, each derived from a different actual BG
identity. The leading shuffle requires a nonempty base word; the empty case
is proved separately using `numer_singleton_zero`. -/
theorem actual_four_coefficients (s : ℕ → ℕ → K)
    (x : ℕ) (B A : List ℕ) (hA : A ≠ [])
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    let L := cuts A
    let p : List ℕ × List ℕ → K := prefixWeight s x
    let u : List ℕ × List ℕ → K :=
      fun c => (numer s (c.1 ++ x :: c.2) B).1
    let v : List ℕ × List ℕ → K :=
      fun c => (numer s (c.1 ++ x :: c.2) B).2
    (L.map u).sum = 0 ∧
    (L.map fun c => p c * u c).sum = 0 ∧
    (L.map fun c => p c ^ 2 * u c / 2 - v c / 6).sum = 0 ∧
    (L.map fun c => p c ^ 3 * u c / 6 - p c * v c / 6).sum = 0 := by
  dsimp only
  let L := cuts A
  let p : List ℕ × List ℕ → K := prefixWeight s x
  let u : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).1
  let v : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).2
  have h0i : insert x (fun w => (numer s w B).1) A = 0 := by
    rw [insert_eq_shuffle]
    exact numer_leading_domain_shuffle s B [x] A (by simp) hA
  have h0 : (L.map u).sum = 0 := by
    rw [DiskLeadingInsertion.insert_cuts] at h0i
    exact h0i
  have h1 : (L.map fun c => p c * u c).sum = 0 := by
    have h := cut_numer_zero_on_zero_root s x B A hr hroot
    convert h using 1
    congr 1
    apply List.map_congr_left
    intro c _
    change prefixWeight s x c * (numer s (c.1 ++ x :: c.2) B).1 =
      (c.1.map fun i => sp s i x).sum * (numer s (c.1 ++ x :: c.2) B).1
    rw [prefixWeight, prefix_mass_orientation]
  have hcos : (L.map v).sum =
      3 * (L.map fun c => p c ^ 2 * u c).sum := by
    exact cosine_cut_identity_zero_root s x B A hr hroot
  have hsine : (L.map fun c => p c * v c).sum =
      (L.map fun c => p c ^ 3 * u c).sum := by
    have h := actual_amputated_sine_zero s x B A hr hroot
    unfold amputatedSine at h
    rw [DiskInsertionMoments.weighted_cuts, moment3_cuts] at h
    exact sub_eq_zero.mp h
  have h2 : (L.map fun c => p c ^ 2 * u c / 2 - v c / 6).sum = 0 := by
    have hc : (L.map fun c => p c ^ 2 * u c / 2 - v c / 6).sum =
        (1 / 2 : K) * (L.map fun c => p c ^ 2 * u c).sum -
          (1 / 6 : K) * (L.map v).sum := by
      calc
        _ = (L.map fun c => (1 / 2 : K) * (p c ^ 2 * u c) +
              (-1 / 6 : K) * v c).sum := by
              congr 1; apply List.map_congr_left; intro c _; ring
        _ = _ := by rw [sum_linear]; ring
    rw [hc, hcos]
    ring
  have h3 : (L.map fun c => p c ^ 3 * u c / 6 - p c * v c / 6).sum = 0 := by
    have hc : (L.map fun c => p c ^ 3 * u c / 6 - p c * v c / 6).sum =
        (1 / 6 : K) * (L.map fun c => p c ^ 3 * u c).sum -
          (1 / 6 : K) * (L.map fun c => p c * v c).sum := by
      calc
        _ = (L.map fun c => (1 / 6 : K) * (p c ^ 3 * u c) +
              (-1 / 6 : K) * (p c * v c)).sum := by
              congr 1; apply List.map_congr_left; intro c _; ring
        _ = _ := by rw [sum_linear]; ring
    rw [hc, hsine]
    ring
  exact ⟨h0, h1, h2, h3⟩

/-- Positive singleton relation for the *actual* amputated BG numerator.
`ProperRegular` constrains only strictly shorter second-word channels. -/
theorem actual_ward_plus_nonempty (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hA : A ≠ [])
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    actualWard true s x B A = 0 := by
  let L := cuts A
  let p : List ℕ × List ℕ → K := prefixWeight s x
  let u : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).1
  let v : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).2
  obtain ⟨h0, h1, h2, h3⟩ := actual_four_coefficients s x B A hA hr hroot
  exact phase_sum_zero L p u v h0 h1 h2 h3

/-- Negative singleton relation; the numerator is even in the formal phase. -/
theorem actual_ward_minus_nonempty (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hA : A ≠ [])
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    actualWard false s x B A = 0 := by
  let L := cuts A
  let p : List ℕ × List ℕ → K := prefixWeight s x
  let u : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).1
  let v : List ℕ × List ℕ → K :=
    fun c => (numer s (c.1 ++ x :: c.2) B).2
  obtain ⟨h0, h1, h2, h3⟩ := actual_four_coefficients s x B A hA hr hroot
  exact phase_sum_zero_negative L p u v h0 h1 h2 h3

/-- Positive actual singleton relation, including the empty base word. -/
theorem actual_ward_plus (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) (hroot : sA s B = 0) :
    actualWard true s x B A = 0 := by
  by_cases hA : A = []
  · subst A
    exact actual_ward_empty true s x B
  · exact actual_ward_plus_nonempty s x B A hA hr hroot

/-- Negative actual singleton relation, including the empty base word. -/
theorem actual_ward_minus (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ) (hr : ProperRegular s B) (hroot : sA s B = 0) :
    actualWard false s x B A = 0 := by
  by_cases hA : A = []
  · subst A
    exact actual_ward_empty false s x B
  · exact actual_ward_minus_nonempty s x B A hA hr hroot

/-- Both signs are equations in `R4`, with no inversion of `z` or of the
whole-word Mandelstam root. -/
theorem actual_ward_both (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ)
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    actualWard true s x B A = 0 ∧ actualWard false s x B A = 0 :=
  ⟨actual_ward_plus s x B A hr hroot,
   actual_ward_minus s x B A hr hroot⟩

/-- Literal cut statement in the positive convention of 096 §4. -/
theorem actual_ward_plus_cuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ)
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    ((cuts A).map fun c => q4 K ((c.1.map (sp s x)).sum) *
      (const4 K (numer s (c.1 ++ x :: c.2) B).1 -
        z4 K ^ 2 * const4 K ((numer s (c.1 ++ x :: c.2) B).2 / 6))).sum = 0 :=
  actual_ward_plus s x B A hr hroot

/-- Literal cut statement in the negative convention of 096 §4. -/
theorem actual_ward_minus_cuts (s : ℕ → ℕ → K) (x : ℕ)
    (B A : List ℕ)
    (hr : ProperRegular s B) (hroot : sA s B = 0) :
    ((cuts A).map fun c => q4 K (-((c.1.map (sp s x)).sum)) *
      (const4 K (numer s (c.1 ++ x :: c.2) B).1 -
        z4 K ^ 2 * const4 K ((numer s (c.1 ++ x :: c.2) B).2 / 6))).sum = 0 :=
  actual_ward_minus s x B A hr hroot

end
end YMEYM.DiskAmputatedWard110
