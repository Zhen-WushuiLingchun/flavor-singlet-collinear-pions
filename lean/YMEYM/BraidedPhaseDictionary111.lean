import YMEYM.TruncatedPhase095
import YMEYM.BraidedShuffleCoefficient102
import YMEYM.BraidedExtension101
import YMEYM.DiskPeriodBG

/-! The actual truncated exponential phase and its positional q-Dynkin coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YMEYM.BraidedPhaseDictionary111

open YMEYM.TruncatedPhase095 YMEYM.BraidedDynkin099
open YMEYM.BraidedShuffleCoefficient102 YMEYM.BraidedExtension101
open YMEYM.DiskPeriodBG

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local instance propDecidable111 (p : Prop) : Decidable p := Classical.propDecidable p

/-- The 095 truncated exponential as an actual unit, evaluated on the 029
sorted Mandelstam pair table. No condition on the values of momenta is used. -/
def phase (s : ℕ → ℕ → K) (i j : ℕ) : (R4 K)ˣ :=
  (q4_isUnit K (sp s i j)).unit

theorem phase_coe (s : ℕ → ℕ → K) (i j : ℕ) :
    (phase s i j : R4 K) = q4 K (sp s i j) := by
  exact IsUnit.unit_spec (q4_isUnit K (sp s i j))

theorem phase_symm (s : ℕ → ℕ → K) (i j : ℕ) :
    phase s i j = phase s j i := by
  apply Units.ext
  simp only [phase_coe, sp_comm]

theorem phase_pairs (s : ℕ → ℕ → K) (pairs : List (ℕ × ℕ)) :
    ((pairPhase (phase s) pairs : (R4 K)ˣ) : R4 K) =
      q4 K ((pairs.map fun p => sp s p.1 p.2).sum) := by
  induction pairs with
  | nil => simp [pairPhase, q4_zero]
  | cons p ps ih =>
      simp only [pairPhase, List.map_cons, List.prod_cons,
        List.sum_cons, Units.val_mul]
      have hi : ((List.map (fun p => phase s p.1 p.2) ps).prod : R4 K) =
          q4 K ((ps.map fun p => sp s p.1 p.2).sum) := by
        simpa only [pairPhase] using ih
      rw [phase_coe, hi, q4_add]

theorem phase_word (s : ℕ → ℕ → K) (i : ℕ) (w : List ℕ) :
    ((qWord (phase s) i w : (R4 K)ˣ) : R4 K) =
      q4 K ((w.map (sp s i)).sum) := by
  induction w with
  | nil => simp [qWord, q4_zero]
  | cons x xs ih =>
      simp only [qWord, List.map_cons, List.prod_cons,
        List.sum_cons, Units.val_mul]
      have hi : ((xs.map (phase s i)).prod : R4 K) =
          q4 K ((xs.map (sp s i)).sum) := by
        simpa only [qWord] using ih
      rw [phase_coe, hi, q4_add]

/-- The actual 029 region pairing is the exponent of the product of all
pair phases. Thus the 099 word phase is a finite bicharacter. -/
theorem phase_bicharacter (s : ℕ → ℕ → K) (A B : List ℕ) :
    (((A.map fun i => qWord (phase s) i B).prod : (R4 K)ˣ) : R4 K) =
      q4 K (kdot s A B) := by
  induction A with
  | nil => simp [kdot, q4_zero]
  | cons i Is ih =>
      simp only [List.map_cons, List.prod_cons, Units.val_mul]
      rw [phase_word, ih]
      change q4 K ((B.map (sp s i)).sum) * q4 K (kdot s Is B) =
        q4 K ((B.map (sp s i)).sum + kdot s Is B)
      rw [q4_add]

/-- The exact additive exponent in 096(F): anchor-right pairs, internal
right pairs, and cross pairs inverted by the input shuffle. -/
def exponent (s : ℕ → ℕ → K) (a : ℕ) (P U V : List ℕ) : K :=
  (V.map (sp s a)).sum +
    ((internalPairs V).map fun p => sp s p.1 p.2).sum +
    ((invertedCrossPairs P U).map fun p => sp s p.1 p.2).sum

/-- The inversion phase in 096(F), including the pairs internal to the
reversed output suffix. -/
def inversionExponent (s : ℕ → ℕ → K) (P U V : List ℕ) : K :=
  ((internalPairs V).map fun p => sp s p.1 p.2).sum +
    ((invertedCrossPairs P U).map fun p => sp s p.1 p.2).sum

theorem exponent_split (s : ℕ → ℕ → K) (a : ℕ)
    (P U V : List ℕ) :
    exponent s a P U V = (V.map (sp s a)).sum +
      inversionExponent s P U V := by
  simp only [exponent, inversionExponent, add_assoc]

theorem phase_reference (s : ℕ → ℕ → K) (a : ℕ)
    (P U V : List ℕ) :
    ((qWord (phase s) a V * pairPhase (phase s) (internalPairs V) *
      pairPhase (phase s) (invertedCrossPairs P U) : (R4 K)ˣ) : R4 K) =
      q4 K (exponent s a P U V) := by
  rw [Units.val_mul, Units.val_mul, phase_word, phase_pairs, phase_pairs]
  unfold exponent
  rw [q4_add, q4_add]

/-- The literal 099 polynomial coefficient, specialized to the actual 095
phase and with every contributing pair shown in a single additive exponent. -/
theorem Dq_coefficient_additive (s : ℕ → ℕ → K) (a : ℕ)
    (P U V : List ℕ) (hP : (P ++ [a]).Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    Dq (phase s) a P (U ++ [a] ++ V) =
      if IsListShuffle U V.reverse P then
        (-1 : R4 K) ^ V.length * q4 K (exponent s a P U V)
      else 0 := by
  classical
  rw [Dq_coefficient_literal_pairs (phase s) (phase_symm s) a P U V hP hUV]
  split_ifs with hs
  · rw [phase_reference]
  · rfl

/-- Formula 096(F) for the *actual* 101 finite extension. The sum is over
literal permutations of `L.erase a`; the predicate retains exactly the
positional shuffles and the exponent lists every contributing pair. -/
theorem g_coefficient_additive (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L U V : List ℕ)
    (hL : L.Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    g (phase s) a f L (U ++ [a] ++ V) =
      (((L.erase a).permutations').map fun P =>
        if IsListShuffle U V.reverse P then
          f (P ++ [a]) *
            ((-1 : R4 K) ^ V.length * q4 K (exponent s a P U V))
        else 0).sum := by
  classical
  rw [g, extension, sum_map_apply]
  apply congrArg List.sum
  apply List.map_congr_left
  intro P hPmem
  have hPerm : P.Perm (L.erase a) := List.mem_permutations'.mp hPmem
  have hPN : P.Nodup := hPerm.nodup_iff.mpr (hL.erase a)
  have haP : a ∉ P := by
    simpa only [hPerm.mem_iff] using hL.not_mem_erase
  have hPa : (P ++ [a]).Nodup := by
    have hC : (a :: P).Nodup := List.nodup_cons.mpr ⟨haP, hPN⟩
    have hp : (P ++ [a]).Perm (a :: P) := by
      simpa only [List.singleton_append] using
        (List.perm_append_comm (l₁ := P) (l₂ := [a]))
    exact hp.nodup_iff.mpr hC
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [Dq_coefficient_additive s a P U V hPa hUV]
  split_ifs <;> simp

/-- Exact 096(F) for the literal 101 extension and the 095 phase, with
the anchor factor outside the finite shuffle sum. Non-shuffles have zero
summand; a separate Ward assumption is neither needed nor used. -/
theorem g_coefficient_F (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L U V : List ℕ)
    (hL : L.Nodup) (hUV : (U ++ [a] ++ V).Nodup) :
    g (phase s) a f L (U ++ [a] ++ V) =
      ((-1 : R4 K) ^ V.length * q4 K ((V.map (sp s a)).sum)) *
        (((L.erase a).permutations').map fun P =>
          if IsListShuffle U V.reverse P then
            q4 K (inversionExponent s P U V) * f (P ++ [a])
          else 0).sum := by
  classical
  rw [g_coefficient_additive s a f L U V hL hUV]
  let c : R4 K := (-1 : R4 K) ^ V.length * q4 K ((V.map (sp s a)).sum)
  have hpoint (P : List ℕ) :
      (if IsListShuffle U V.reverse P then
        f (P ++ [a]) * ((-1 : R4 K) ^ V.length * q4 K (exponent s a P U V))
       else 0) =
      c * (if IsListShuffle U V.reverse P then
        q4 K (inversionExponent s P U V) * f (P ++ [a]) else 0) := by
    by_cases hs : IsListShuffle U V.reverse P
    · simp only [if_pos hs, c, exponent_split, q4_add]
      ring
    · simp [hs]
  have hsum (xs : List (List ℕ)) :
      (xs.map fun P => c *
        (if IsListShuffle U V.reverse P then
          q4 K (inversionExponent s P U V) * f (P ++ [a]) else 0)).sum =
      c * (xs.map fun P =>
        if IsListShuffle U V.reverse P then
          q4 K (inversionExponent s P U V) * f (P ++ [a]) else 0).sum := by
    induction xs with
    | nil => simp
    | cons P Ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih]
  calc
    (((L.erase a).permutations').map fun P =>
        if IsListShuffle U V.reverse P then
          f (P ++ [a]) *
            ((-1 : R4 K) ^ V.length * q4 K (exponent s a P U V))
        else 0).sum =
        (((L.erase a).permutations').map fun P => c *
          (if IsListShuffle U V.reverse P then
            q4 K (inversionExponent s P U V) * f (P ++ [a]) else 0)).sum := by
              congr 1
              apply List.map_congr_left
              intro P _
              exact hpoint P
    _ = c * _ := hsum _

/-- The same exact formula with a literal finite shuffle list: filter the
permutations of `L.erase a` by the positional `IsListShuffle` predicate. -/
theorem g_coefficient_F_filtered (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R4 K) (L U V : List ℕ)
    (hL : L.Nodup) (hUV : (U ++ [a] ++ V).Nodup) :
    g (phase s) a f L (U ++ [a] ++ V) =
      ((-1 : R4 K) ^ V.length * q4 K ((V.map (sp s a)).sum)) *
        (((L.erase a).permutations'.filter fun P =>
            IsListShuffle U V.reverse P).map fun P =>
          q4 K (inversionExponent s P U V) * f (P ++ [a])).sum := by
  classical
  rw [g_coefficient_F s a f L U V hL hUV]
  congr 1
  let xs := (L.erase a).permutations'
  have hfilter (ys : List (List ℕ)) :
      ((ys.filter fun P => IsListShuffle U V.reverse P).map fun P =>
        q4 K (inversionExponent s P U V) * f (P ++ [a])).sum =
      (ys.map fun P => if IsListShuffle U V.reverse P then
        q4 K (inversionExponent s P U V) * f (P ++ [a]) else 0).sum := by
    induction ys with
    | nil => simp
    | cons P Ps ih =>
        by_cases hs : IsListShuffle U V.reverse P <;> simp [hs, ih]
  exact (hfilter xs).symm

end
end YMEYM.BraidedPhaseDictionary111
