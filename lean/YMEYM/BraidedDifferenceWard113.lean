import YMEYM.BraidedPhaseDictionary111
import YMEYM.BraidedWardCoefficients104
import YMEYM.CayleyRowIdentity

/-! Actual finite-extension difference and the 095 coefficient-shift bridge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YMEYM.BraidedDifferenceWard113

open YMEYM.TruncatedPhase095 YMEYM.BraidedDynkin099
open YMEYM.BraidedExtension101 YMEYM.BraidedWardCoefficients104
open YMEYM.BraidedPhaseDictionary111 YMEYM.BraidedShuffleCoefficient102
open YMEYM.CayleyRowIdentity YMEYM.DiskPeriodBG

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Prefix Mandelstam sum, matching the 109 convention. -/
def pref (s : ℕ → ℕ → K) (i : ℕ) (P : List ℕ) : K :=
  (P.map (sp s i)).sum

/-- The actual difference, reduced only after subtracting the literal 101
finite extension. Its value is not assumed to vanish. -/
def difference (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L w : List ℕ) : R3 K :=
  reduce K (f w - g (phase s) a f L w)

theorem difference_anchor_last (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L V : List ℕ)
    (hL : L.Nodup) (hV : V.Perm (L.erase a)) :
    difference s a f L (V ++ [a]) = 0 := by
  rw [difference, g_ending_anchor (phase s) a f L V hL]
  simp [hV]

theorem insertionSum_sub (q : ℕ → ℕ → (R4 K)ˣ) (b : Bool)
    (i : ℕ) (f g₀ : List ℕ → R4 K) (P W : List ℕ) :
    insertionSum q b i (fun w => f w - g₀ w) P W =
      insertionSum q b i f P W - insertionSum q b i g₀ P W := by
  induction W generalizing P with
  | nil => simp [insertionSum, mul_sub]
  | cons x xs ih =>
      simp only [insertionSum, ih]
      ring

theorem difference_phase_ward (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L : List ℕ)
    (hL : L.Nodup) (ha : a ∈ L)
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum (phase s) true i f [] W = 0 ∧
      insertionSum (phase s) false i f [] W = 0) :
    ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum (phase s) true i
        (fun w => f w - g (phase s) a f L w) [] W = 0 ∧
      insertionSum (phase s) false i
        (fun w => f w - g (phase s) a f L w) [] W = 0 := by
  intro i hi hia W hW
  have hg := g_insertion_ward_all (phase s) (phase_symm s)
    a f L hL ha hWard i hi hia W hW
  have hf := hWard i hi hia W hW
  constructor
  · rw [insertionSum_sub, hf.1, hg.1, sub_self]
  · rw [insertionSum_sub, hf.2, hg.2, sub_self]

/-- Recursive insertion exactly enumerates the canonical 035 prefix cuts. -/
theorem insertionSum_eq_cuts (q : ℕ → ℕ → (R4 K)ˣ)
    (b : Bool) (i : ℕ) (F : List ℕ → R4 K) (P W : List ℕ) :
    insertionSum q b i F P W =
      ((cuts W).map fun p =>
        (qSignWord q b i (P ++ p.1) : R4 K) *
          F (P ++ p.1 ++ i :: p.2)).sum := by
  induction W generalizing P with
  | nil => simp [insertionSum, cuts_nil]
  | cons x xs ih =>
      rw [insertionSum, ih (P ++ [x])]
      simp only [cuts_cons, List.map_cons, List.sum_cons, List.map_map,
        List.nil_append, List.cons_append, List.append_assoc,
        List.append_nil]
      congr 1

theorem phase_sign_prefix (s : ℕ → ℕ → K)
    (b : Bool) (i : ℕ) (P : List ℕ) :
    ((qSignWord (phase s) b i P : (R4 K)ˣ) : R4 K) =
      q4 K (if b then pref s i P else -(pref s i P)) := by
  cases b with
  | true =>
      simp only [ite_true, qSignWord_pos]
      exact phase_word s i P
  | false =>
      simp only [qSignWord_neg]
      let u := qWord (phase s) i P
      have hu : (u : R4 K) = q4 K (pref s i P) := phase_word s i P
      have hmul : (u : R4 K) * q4 K (-(pref s i P)) = 1 := by
        rw [hu]
        exact q4_neg_mul K (pref s i P)
      have hInv : ((u⁻¹ : (R4 K)ˣ) : R4 K) =
          q4 K (-(pref s i P)) := by
        calc
          ((u⁻¹ : (R4 K)ˣ) : R4 K) =
              ((u⁻¹ : (R4 K)ˣ) : R4 K) * 1 := by simp
          _ = ((u⁻¹ : (R4 K)ˣ) : R4 K) *
              ((u : R4 K) * q4 K (-(pref s i P))) := by rw [hmul]
          _ = q4 K (-(pref s i P)) := by simp
      exact hInv

theorem sum_map_eq_fin {α M : Type*} [AddCommMonoid M]
    (xs : List α) (F : α → M) :
    (xs.map F).sum = ∑ j : Fin xs.length, F xs[j] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ]
      congr 1

/-- List-indexed form of the exact 095 half-sum and coefficient-shift
theorem. The odd equation loses exactly one order in the quotient. -/
theorem paired_phase_list {α : Type*} (xs : List α)
    (p : α → K) (F : α → R4 K)
    (hplus : (xs.map fun x => q4 K (p x) * F x).sum = 0)
    (hminus : (xs.map fun x => q4 K (-(p x)) * F x).sum = 0) :
    (xs.map fun x => C3 K (p x) * reduce K (F x)).sum = 0 ∧
    (xs.map fun x => S3 K (p x) * reduce K (F x)).sum = 0 := by
  let pp : Fin xs.length → K := fun j => p xs[j]
  let FF : Fin xs.length → R4 K := fun j => F xs[j]
  have hp : (∑ j, q4 K (pp j) * FF j) = 0 := by
    calc
      (∑ j, q4 K (pp j) * FF j) =
          (xs.map fun x => q4 K (p x) * F x).sum :=
            (sum_map_eq_fin xs (fun x => q4 K (p x) * F x)).symm
      _ = 0 := hplus
  have hm : (∑ j, q4 K (-(pp j)) * FF j) = 0 := by
    calc
      (∑ j, q4 K (-(pp j)) * FF j) =
          (xs.map fun x => q4 K (-(p x)) * F x).sum :=
            (sum_map_eq_fin xs (fun x => q4 K (-(p x)) * F x)).symm
      _ = 0 := hminus
  have hCS := paired_phase_sums_imply_CS3 K pp FF hp hm
  constructor
  · calc
      (xs.map fun x => C3 K (p x) * reduce K (F x)).sum =
          ∑ j, C3 K (pp j) * reduce K (FF j) :=
            sum_map_eq_fin xs (fun x => C3 K (p x) * reduce K (F x))
      _ = 0 := hCS.1
  · calc
      (xs.map fun x => S3 K (p x) * reduce K (F x)).sum =
          ∑ j, S3 K (pp j) * reduce K (FF j) :=
            sum_map_eq_fin xs (fun x => S3 K (p x) * reduce K (F x))
      _ = 0 := hCS.2

/-- The 109 input shape, derived from actual 101 extension and 095 shift.
No vanishing statement for the difference itself is assumed. -/
theorem difference_CS_ward (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L : List ℕ)
    (hL : L.Nodup) (ha : a ∈ L)
    (hWard : ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      insertionSum (phase s) true i f [] W = 0 ∧
      insertionSum (phase s) false i f [] W = 0) :
    ∀ i, i ∈ L → i ≠ a → ∀ W, W.Perm (L.erase i) →
      ((cuts W).map fun c => C3 K (pref s i c.1) *
        difference s a f L (c.1 ++ i :: c.2)).sum = 0 ∧
      ((cuts W).map fun c => S3 K (pref s i c.1) *
        difference s a f L (c.1 ++ i :: c.2)).sum = 0 := by
  intro i hi hia W hW
  let F : List ℕ → R4 K := fun w => f w - g (phase s) a f L w
  let pw : (List ℕ × List ℕ) → K := fun c => pref s i c.1
  let FW : (List ℕ × List ℕ) → R4 K :=
    fun c => F (c.1 ++ i :: c.2)
  have hR4 := difference_phase_ward s a f L hL ha hWard i hi hia W hW
  have hplus : ((cuts W).map fun c => q4 K (pw c) * FW c).sum = 0 := by
    simpa [insertionSum_eq_cuts, phase_sign_prefix, F, pw, FW]
      using hR4.1
  have hminus : ((cuts W).map fun c => q4 K (-(pw c)) * FW c).sum = 0 := by
    simpa [insertionSum_eq_cuts, phase_sign_prefix, F, pw, FW]
      using hR4.2
  have hCS := paired_phase_list (cuts W) pw FW hplus hminus
  simpa only [difference, F, pw, FW] using hCS

end
end YMEYM.BraidedDifferenceWard113
