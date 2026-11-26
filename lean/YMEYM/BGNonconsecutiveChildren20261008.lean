import YMEYM.BGInteriorChildCut20261008
import YMEYM.BGSecondWordNonconsecutive20261008

/-! Actual nonconsecutive cut children. Only CONTIGUOUS second-word children
inherit absence of a marked block. Encompassing currents use strictly smaller
numerator induction data and their derived regular mass. -/
noncomputable section
namespace YMEYM.BGNonconsecutiveChildren20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorVertexCut20261008 BGInteriorInsertion20261008
  BGInteriorChildCut20261008 BGInteriorVertexRow20261008
  BGSecondWordNonconsecutive20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- A contiguous child cannot contain a cut absent from its original word. -/
theorem no_second_cut_context (I B C : List ℕ)
    (hno : ¬ HasSecondCut I B) (hc : ∃ U V, B = U ++ C ++ V) :
    ¬ HasSecondCut I C := by
  rintro ⟨U,J,V,he,hJ⟩
  obtain ⟨L,R,hB⟩ := hc
  apply hno
  exact ⟨L ++ U,J,V ++ R,by simp only [hB,he,List.append_assoc],hJ⟩

/-- Transfer a strict-child zero numerator cut through its actual regular
mass. Off-permutation currents vanish from the original recursive support. -/
theorem current_cut_zero_of_numer_zero
    (s : ℕ → ℕ → PowerSeries K) (A B : List ℕ) (d : LaurentSeries K)
    (hA2 : 2 ≤ A.length) (hm : sA (endpointTable s) A ≠ 0)
    (hn : SpecPair (scaledPair d (numer (laurentTable s) A B)) (0,0)) :
    SpecPair (scaledPair d (phi (laurentTable s) A B)) (0,0) := by
  by_cases hp : B.Perm A
  · have hi := specializes_inv (sA_specializes s A) hm
    have h₀ := specializes_mul hn.1 hi
    have h₂ := specializes_mul hn.2 hi
    rw [phi_val (laurentTable s) hA2 hp]
    constructor
    · convert h₀ using 1 <;> simp only [scaledPair,div_eq_mul_inv,zero_mul]
      ring
    · convert h₂ using 1 <;> simp only [scaledPair,div_eq_mul_inv,zero_mul]
      ring
  · rw [phi_zero_of_not_perm (laurentTable s) hp]
    constructor <;> simpa only [scaledPair,mul_zero] using (specializes_zero (K := K))

/-- Explicitly strict smaller exterior contexts; closed by induction in
the final numerator theorem, never a postulated parent residue. -/
def StrictNonconsecutiveCutData (s : ℕ → ℕ → PowerSeries K)
    (X I Z : List ℕ) : Prop :=
  ∀ R S, R.Sublist X → S.Sublist Z →
    R.length + S.length < X.length + Z.length → R ++ S ≠ [] →
    ∀ B, ¬ HasSecondCut I B → SpecPair
      (scaledPair (sA (laurentTable s) I)
        (numer (laurentTable s) (R ++ I ++ S) B)) (0,0)

/-- The exact-I row is literally zero; every larger encompassing child is
handled by a strict smaller numerator and its derived nonzero own mass. -/
theorem marked_current_cut_zero_from_strict_data
    (s : ℕ → ℕ → PowerSeries K) (X I Z B L C : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hL : L.Sublist (X ++ I ++ Z)) (hproper : L.length < (X ++ I ++ Z).length)
    (hmarked : I.Sublist L) (hno : ¬ HasSecondCut I B)
    (hc : ∃ U V, B = U ++ C ++ V)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z) :
    SpecPair (scaledPair (sA (laurentTable s) I)
      (phi (laurentTable s) L C)) (0,0) := by
  obtain ⟨R,S,hR,hS,he⟩ := cut_sublist_context_shape X I Z L hA hL hmarked
  subst L
  by_cases hext : R ++ S = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hext
    rw [List.nil_append,List.append_nil,
      phi_internal_zero_of_no_second_cut (laurentTable s) I B C hno hc]
    constructor <;> simpa only [scaledPair,mul_zero] using (specializes_zero (K := K))
  · have hlen : R.length + S.length < X.length + Z.length := by
      simp only [List.length_append] at hproper
      omega
    have hA2 : 2 ≤ (R ++ I ++ S).length := by
      simp only [List.length_append]
      omega
    have hnot : ¬ (R ++ I ++ S).Perm I := by
      intro hp
      have hpLen := hp.length_eq
      have hpos := List.length_pos_of_ne_nil hext
      simp only [List.length_append] at hpLen hpos
      omega
    have hm := hother _ hL hA2 hproper hnot
    exact current_cut_zero_of_numer_zero s _ C _ hA2 hm
      (ih R S hR hS hlen hext C (no_second_cut_context I B C hno hc))

/-- All original matrix entries specialize after scaling the unique marked
first row. Every other row is regular; no desired vertex cut is assumed. -/
theorem nonconsecutive_matrix_row_data {n : ℕ}
    (s : ℕ → ℕ → PowerSeries K) (X I Z B : List ℕ)
    (L R : Fin n → List ℕ) (r : Fin n)
    (hA : (X ++ I ++ Z).Nodup) (hI2 : 2 ≤ I.length)
    (hL : ∀ i, (L i).Sublist (X ++ I ++ Z))
    (hproper : ∀ i, (L i).length < (X ++ I ++ Z).length)
    (hmarked : I.Sublist (L r)) (hno : ∀ i, i ≠ r → ¬ I.Sublist (L i))
    (hB : ∀ j, ∃ U V, B = U ++ R j ++ V)
    (hsecond : ¬ HasSecondCut I B)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0)
    (ih : StrictNonconsecutiveCutData s X I Z) :
    ∀ i j, SpecPair
      (rowScale (sA (laurentTable s) I) r
        (fun a b => phi (laurentTable s) (L a) (R b)) i j)
      (rowProduct (0,0) r
        (fun a b => phi (endpointTable s) (L a) (R b)) i j) := by
  intro i j
  by_cases he : i = r
  · subst i
    simpa only [rowScale,rowProduct,ite_true,truncatedProduct,
      zero_mul,zero_add,scaledPair] using
      marked_current_cut_zero_from_strict_data s X I Z B (L r) (R j)
        hA hI2 (hL r) (hproper r) hmarked hsecond (hB j) hother ih
  · have hreg := regular_of_no_cut_context s X I Z (L i) hA (hL i)
      (hproper i) (hno i he) hother
    simpa only [rowScale,rowProduct,ite_eq_right he] using
      phi_specializes_of_regular s (L i) (R j) hreg

end YMEYM.BGNonconsecutiveChildren20261008
