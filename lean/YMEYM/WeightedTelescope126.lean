import YMEYM.ActualBGFolded126
import YMEYM.PhaseMove126

/-! The 096(8) interior identity with the literal 111 inverse-pair phase. -/
set_option autoImplicit false
namespace YMEYM.ActualBGFolded126

open DiskKernelRows DiskPeriodBG BraidedPhaseDictionary111
open TruncatedPhase095

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

def weightedT (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R3 K) (U V : List ℕ) : R3 K :=
  (-1 : R3 K) ^ V.length *
    ((shuffles U V.reverse).map fun P =>
      q3 K (inversionExponent s P U V) * f (P ++ [a])).sum

def weightedR (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R3 K) (A : List ℕ) (x : ℕ)
    (V : List ℕ) : R3 K :=
  (-1 : R3 K) ^ V.length *
    ((shuffles A V.reverse).map fun P =>
      q3 K (inversionExponent s (P ++ [x]) A (x :: V)) *
      f (P ++ [x, a])).sum

omit [CharZero K] in
theorem weightedT_head (s : ℕ → ℕ → K) (a x : ℕ)
    (f : List ℕ → R3 K) (V : List ℕ) :
    weightedT s a f [] (x :: V) = -weightedR s a f [] x V := by
  simp only [weightedT, weightedR, List.length_cons, List.reverse_cons,
    shuffles_nil_left, List.map_singleton, List.sum_singleton]
  rw [pow_succ]
  simp only [List.append_assoc, List.singleton_append]
  ring

omit [CharZero K] in
theorem invertedCrossPairs_append_last_of_mem (A U : List ℕ) (x : ℕ)
    (h : ∀ z ∈ A, z ∈ U) :
    BraidedShuffleCoefficient102.invertedCrossPairs (A ++ [x]) U = [] := by
  induction A with
  | nil => simp [BraidedShuffleCoefficient102.invertedCrossPairs]
  | cons y A ih =>
      have hy : y ∈ U := h y (by simp)
      have htail : ∀ z ∈ A, z ∈ U := by
        intro z hz
        exact h z (by simp [hz])
      simpa [BraidedShuffleCoefficient102.invertedCrossPairs, hy] using
        ih htail

omit [CharZero K] in
theorem weightedT_tail (s : ℕ → ℕ → K) (a x : ℕ)
    (f : List ℕ → R3 K) (A : List ℕ) :
    weightedT s a f (A ++ [x]) [] = weightedR s a f A x [] := by
  simp only [weightedT, weightedR, List.length_nil, pow_zero, one_mul,
    List.reverse_nil, shuffles_nil_right, List.map_singleton,
    List.sum_singleton]
  have h0 : inversionExponent s (A ++ [x]) (A ++ [x]) [] = 0 := by
    have hc : BraidedShuffleCoefficient102.invertedCrossPairs
        (A ++ [x]) (A ++ [x]) = [] :=
      invertedCrossPairs_append_last_of_mem A (A ++ [x]) x
        (by intro z hz; simp [hz])
    simp [inversionExponent, hc,
      BraidedShuffleCoefficient102.internalPairs]
  have h1 : inversionExponent s (A ++ [x]) A [x] = 0 := by
    simp [inversionExponent, BraidedShuffleCoefficient102.internalPairs,
      invertedCrossPairs_append_last_of_mem]
  rw [h0, h1]
  simp [List.append_assoc]

omit [CharZero K] in
/-- The adjacent-cut phase is invariant under moving the terminal letter.
Consequently the signed shuffle splits into the two consecutive endpoint
sums, without declaring a cut-independent phase as a new assumption. -/
theorem weightedT_middle_eq_R_sub_R (s : ℕ → ℕ → K) (a : ℕ)
    (f : List ℕ → R3 K) (A B : List ℕ) (x y : ℕ)
    (hI : (A ++ [x, y] ++ B).Nodup) :
    weightedT s a f (A ++ [x]) (y :: B) =
      weightedR s a f A x (y :: B) -
        weightedR s a f (A ++ [x]) y B := by
  let F : List ℕ → R3 K := fun P =>
    q3 K (inversionExponent s P (A ++ [x]) (y :: B)) * f (P ++ [a])
  have hfirst :
      ((shuffles A (y :: B).reverse).map fun P => F (P ++ [x])).sum =
      ((shuffles A (y :: B).reverse).map fun P =>
        q3 K (inversionExponent s (P ++ [x]) A (x :: y :: B)) *
          f (P ++ [x, a])).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro P hP
    have hp : P.Perm (A ++ (y :: B).reverse) :=
      perm_of_mem_shuffles A (y :: B).reverse P hP
    have hn : (A ++ [x] ++ (y :: B)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using hI
    have hphase := inversionExponent_move_last s A (y :: B) P x hn hp
    simp only [F, hphase]
    congr 1
    simp [List.append_assoc]
  have hsecond :
      ((shuffles (A ++ [x]) B.reverse).map fun P => F (P ++ [y])).sum =
      ((shuffles (A ++ [x]) B.reverse).map fun P =>
        q3 K (inversionExponent s (P ++ [y]) (A ++ [x]) (y :: B)) *
          f (P ++ [y, a])).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro P _
    simp [F, List.append_assoc]
  have hsplit := signed_shuffle_last A B x y F
  rw [hfirst, hsecond] at hsplit
  simpa only [weightedT, weightedR, F, List.length_cons] using hsplit

theorem q3_neg_mul (w : K) : q3 K (-w) * q3 K w = 1 := by
  rw [← ActualBGGKK122.q3_add]
  have hz : q3 K 0 = 1 := by
    have h := congrArg (reduce K) (q4_zero (K := K))
    simpa only [reduce_q4_eq_q3, map_one] using h
  simpa only [neg_add_cancel] using hz

/-- 096 CUT-REDUCTION (9) with the actual 029 numerator and the concrete
029 shuffle generator, in `R3 = K[z]/(z³)`. -/
theorem actual_BG_weightedT_eq (s : ℕ → ℕ → K) (a : ℕ)
    (B L U V : List ℕ) (hL : L.Nodup) (ha : a ∈ L)
    (hBL : B.Perm L)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0)
    (hword : (U ++ [a] ++ V).Perm L) :
    weightedT s a (fun W => reduce K
      (DiskAmputatedWard110.actualF s B W)) U V =
      q3 K (-(V.map (sp s a)).sum) *
        reduce K (DiskAmputatedWard110.actualF s B (U ++ [a] ++ V)) := by
  let qV : K := (V.map (sp s a)).sum
  let f : List ℕ → R3 K := fun W =>
    reduce K (DiskAmputatedWard110.actualF s B W)
  have hGKK := actual_BG_GKK_shuffles s a B L U V
    hL ha hBL hproper hroot hword
  have hf : f (U ++ [a] ++ V) =
      q3 K qV * weightedT s a f U V := by
    simpa only [f, qV, weightedT] using hGKK.trans (by ring)
  calc
    weightedT s a f U V =
        (q3 K (-qV) * q3 K qV) * weightedT s a f U V := by
          rw [q3_neg_mul, one_mul]
    _ = q3 K (-qV) * f (U ++ [a] ++ V) := by rw [hf]; ring

end
end YMEYM.ActualBGFolded126
