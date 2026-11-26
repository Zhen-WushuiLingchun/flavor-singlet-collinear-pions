import YMEYM.KLTChannelValues
import YMEYM.DiskCorrectionContactCalculus

namespace PionProjection.KLTResidue
open YMEYM DiskPeriodBG
section
variable {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K)

private theorem unitChannel (A : List ℕ) :
    0 ≤ sA (fun _ _ => (1 : ℚ)) A := by
  induction A with
  | nil => simp [sA]
  | cons i A ih =>
    simp only [sA, sp, ite_self]
    exact add_nonneg (List.sum_nonneg (by simp)) ih

theorem genericChannelNonzero {A : List ℕ} (h : 2 ≤ A.length) : sA genTable A ≠ 0 := by
  intro he
  have v := channelValue (fun _ _ => (1 : ℚ)) A
  obtain ⟨N,D,hD,hF,hK⟩ := v
  rw [he, mul_zero] at hF
  have hn : N = 0 := IsFractionRing.injective Tab TabF (by simpa using hF.symm)
  rw [hn, map_zero] at hK
  have hz := (mul_eq_zero.mp hK).resolve_left hD
  obtain ⟨i,j,A,rfl⟩ : ∃ i j t, A = i :: j :: t := by
    cases A with
    | nil => simp at h
    | cons i A => cases A with
      | nil => simp at h
      | cons j A => exact ⟨_,_,_,rfl⟩
  have nn := unitChannel (j::A)
  have rest : 0 ≤ (A.map (fun _ => (1:ℚ))).sum := List.sum_nonneg (by simp)
  simp only [sA, List.map_cons, List.sum_cons, sp, ite_self] at hz nn
  linarith

theorem permutedPrefixBase (I J : List ℕ) (x : ℕ) (h : 2 ≤ I.length) (p : J.Perm I)
    (reg : ∀ U, U <:+: I → 2 ≤ U.length → U.length < I.length → sA s U ≠ 0) :
    RegularAt (tabEval s) (sA genTable I * (phi genTable I J).1)
      ((numer s I J).1 * (phi s [x] [x]).1) := by
  rw [phi_val genTable h p, phi_single]
  simp only [ite_true, mul_one]
  rw [mul_comm (sA genTable I), div_mul_cancel₀ _ (genericChannelNonzero h)]
  exact numeratorValue s I J reg

private theorem sumSwap {α β : Type*} (U : List α) (V : List β) (f : α → β → K) :
    (U.map (fun i => (V.map (f i)).sum)).sum =
    (V.map (fun j => (U.map (fun i => f i j)).sum)).sum := by
  induction U with
  | nil => simp
  | cons i U ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

theorem collapsedChannel (I X : List ℕ) (x : ℕ) (hi : sA s I = 0)
    (hs : ∀ v ∈ X, sp s x v = (I.map fun u => sp s u v).sum) :
    sA s (I++X) = sA s (x::X) := by
  rw [DiskCorrectionContactCalculus.sA_append, hi, zero_add]
  unfold kdot
  rw [sumSwap I X, sA, add_comm]
  congr 1
  exact congrArg List.sum (List.map_congr_left (fun i hi => (hs i hi).symm))

end
end PionProjection.KLTResidue
