import YMEYM.DeformedKLTNullspace107

/-! Finite-word preparation for fixed-last-letter uniqueness. -/
set_option autoImplicit false
namespace YMEYM.BraidedLastLetter109
noncomputable section
open DiskPeriodBG DiskLeadingInsertion CayleyRowIdentity TruncatedPhase095

variable {K : Type*} [Field K] [CharZero K]

/-- Symmetric-table weight of a letter against a word. -/
def pref (s : ℕ → ℕ → K) (i : ℕ) (W : List ℕ) : K :=
  (W.map fun j => sp s i j).sum

omit [CharZero K] in
theorem pref_append (s : ℕ → ℕ → K) (i : ℕ) (P C : List ℕ) :
    pref s i (P ++ C) = pref s i P + pref s i C := by
  simp [pref, List.map_append, List.sum_append]

omit [CharZero K] in
theorem pref_perm (s : ℕ → ℕ → K) (i : ℕ) {P C : List ℕ} (h : P.Perm C) :
    pref s i P = pref s i C := by
  exact (h.map (sp s i)).sum_eq

/-- This symmetric submultiset domain is independent of the order of the word. -/
def SubpermRegular (s : ℕ → ℕ → K) (B : List ℕ) : Prop :=
  ∀ U : List ℕ, U.Subperm B → 2 ≤ U.length → sA s U ≠ 0

omit [CharZero K] in
theorem subpermRegular_of_regular (s : ℕ → ℕ → K) (B : List ℕ)
    (hB : Regular s B) : SubpermRegular s B := by
  intro U hU hlen
  obtain ⟨V, hp, hs⟩ := hU
  have hV : sA s V ≠ 0 := hB V hs (by simpa [hp.length_eq] using hlen)
  rwa [← DiskLeadingDuality.sA_perm s hp]

omit [CharZero K] in
theorem regular_of_subpermRegular (s : ℕ → ℕ → K) (B A : List ℕ)
    (hB : SubpermRegular s B) (hA : A.Subperm B) : Regular s A := by
  intro U hU hlen
  exact hB U (hU.subperm.trans hA) hlen

omit [CharZero K] in
theorem subpermRegular_iff_regular (s : ℕ → ℕ → K) (B : List ℕ) :
    SubpermRegular s B ↔ Regular s B := by
  constructor
  · intro h
    exact regular_of_subpermRegular s B B h (List.Subperm.refl B)
  · exact subpermRegular_of_regular s B

omit [CharZero K] in
theorem sum_map_sub {α R : Type*} [AddCommGroup R] (l : List α) (f g : α → R) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel

omit [CharZero K] in
theorem cuts_append {α : Type*} (P Q : List α) :
    cuts (P ++ Q) =
      (cutsNE P).map (fun c => (c.1, c.2 ++ Q)) ++
      (cuts Q).map (fun c => (P ++ c.1, c.2)) := by
  induction P with
  | nil => simp [cutsNE_nil]
  | cons x xs ih =>
      simp only [List.cons_append, cuts_cons, cutsNE_cons, ih, List.map_append,
        List.map_cons, List.cons_append, List.map_map, Function.comp_def]

/-- The two prefix equations give the suffix-weight sine equation. The shift
is performed by the polynomial identity of 095, never by division by `z`. -/
theorem suffix_sine_of_prefix (s : ℕ → ℕ → K) (i : ℕ)
    (W : List ℕ) (f : List ℕ → R3 K)
    (hC : ((cuts W).map fun p => C3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum = 0)
    (hS : ((cuts W).map fun p => S3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum = 0) :
    ((cuts W).map fun p => S3 K (pref s i p.2) * f (p.1 ++ i :: p.2)).sum = 0 := by
  have heach : ∀ p ∈ cuts W,
      S3 K (pref s i p.2) * f (p.1 ++ i :: p.2) =
        S3 K (pref s i W) * (C3 K (pref s i p.1) * f (p.1 ++ i :: p.2)) -
        C3 K (pref s i W) * (S3 K (pref s i p.1) * f (p.1 ++ i :: p.2)) := by
    intro p hp
    have hd : pref s i p.2 = pref s i W - pref s i p.1 := by
      rw [← mem_cuts.mp hp, pref_append]
      ring
    rw [hd, S3_sub]
    ring
  calc
    _ = ((cuts W).map fun p =>
        S3 K (pref s i W) * (C3 K (pref s i p.1) * f (p.1 ++ i :: p.2)) -
        C3 K (pref s i W) * (S3 K (pref s i p.1) * f (p.1 ++ i :: p.2))).sum := by
      congr 1
      exact List.map_congr_left heach
    _ = S3 K (pref s i W) *
          ((cuts W).map fun p => C3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum -
        C3 K (pref s i W) *
          ((cuts W).map fun p => S3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← sum_map_sub]
    _ = 0 := by rw [hC, hS]; ring

omit [CharZero K] in
/-- The terminal `C3` coefficient is a unit, so the initial anchor-last
vanishing propagates across one final letter. -/
theorem cosine_end_resolution (s : ℕ → ℕ → K) (a x : ℕ) (W : List ℕ)
    (f : List ℕ → R3 K)
    (hC : ((cuts (W ++ [a])).map fun p =>
      C3 K (pref s x p.1) * f (p.1 ++ x :: p.2)).sum = 0)
    (hzero : ∀ p ∈ cuts W, f (p.1 ++ x :: (p.2 ++ [a])) = 0) :
    f (W ++ [a, x]) = 0 := by
  rw [cuts_concat, List.map_append, List.sum_append] at hC
  have hfirst : (((cuts W).map fun p =>
      C3 K (pref s x p.1) * f (p.1 ++ x :: (p.2 ++ [a]))).sum) = 0 := by
    apply DeformedKLT107.list_sum_map_eq_zero
    intro p hp
    rw [hzero p hp, mul_zero]
  simp only [List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton,
    hfirst, zero_add] at hC
  have hunit := C3_isUnit K (pref s x (W ++ [a]))
  have hf : f ((W ++ [a]) ++ [x]) = 0 :=
    (IsUnit.mul_right_eq_zero hunit).mp hC
  simpa [List.append_assoc] using hf

/-- Split a suffix-weight Ward sum at a fixed prefix and final letter. The
cuts before the prefix vanish by hypothesis; the cut after the final letter
has coefficient `S3 0 = 0`. -/
theorem suffix_after_prefix (s : ℕ → ℕ → K) (i x : ℕ) (P V : List ℕ)
    (f : List ℕ → R3 K)
    (hC : ((cuts (P ++ (V ++ [x]))).map fun p =>
      C3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum = 0)
    (hS : ((cuts (P ++ (V ++ [x]))).map fun p =>
      S3 K (pref s i p.1) * f (p.1 ++ i :: p.2)).sum = 0)
    (hbefore : ∀ p ∈ cutsNE P,
      f (p.1 ++ i :: (p.2 ++ (V ++ [x]))) = 0) :
    ((cuts V).map fun p =>
      S3 K (pref s i (p.2 ++ [x])) *
        f ((P ++ p.1) ++ i :: (p.2 ++ [x]))).sum = 0 := by
  have hs := suffix_sine_of_prefix s i (P ++ (V ++ [x])) f hC hS
  rw [cuts_append, List.map_append, List.sum_append] at hs
  simp only [List.map_map, Function.comp_def] at hs
  have hfirst : ((cutsNE P).map fun p =>
      S3 K (pref s i (p.2 ++ (V ++ [x]))) *
        f (p.1 ++ i :: (p.2 ++ (V ++ [x])))).sum = 0 := by
    apply DeformedKLT107.list_sum_map_eq_zero
    intro p hp
    rw [hbefore p hp, mul_zero]
  rw [hfirst, zero_add] at hs
  rw [cuts_concat, List.map_append, List.sum_append] at hs
  simp only [List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton] at hs
  have hlast : S3 K (pref s i ([] : List ℕ)) = 0 := by simp [pref, S3, sPoly]
  simp only [hlast, zero_mul, add_zero] at hs
  exact hs

end
end YMEYM.BraidedLastLetter109
