import YMEYM.FiniteTelescope126

/-! The finite R3 folded-current telescope for the actual amputated BG row. -/
set_option autoImplicit false
namespace YMEYM.ActualBGFolded126
open DiskPeriodBG CayleyRowIdentity TruncatedPhase095
open DiskAmputatedWard110 BraidedDifferenceWard113

variable {K : Type*} [Field K] [CharZero K]
noncomputable section

def prefixQ (s : ℕ → ℕ → K) (a : ℕ) (A : List ℕ) : K :=
  (A.map (sp s a)).sum

omit [CharZero K] in
theorem prefixQ_append_singleton (s : ℕ → ℕ → K) (a x : ℕ)
    (A : List ℕ) :
    prefixQ s a (A ++ [x]) = prefixQ s a A + sp s a x := by
  simp [prefixQ, List.map_append, List.sum_append]

def foldPotential (s : ℕ → ℕ → K) (a : ℕ) (L : K)
    (A : List ℕ) : R3 K :=
  S3 K (prefixQ s a A) * q3 K (L - prefixQ s a A)

theorem foldPotential_step (s : ℕ → ℕ → K) (a x : ℕ)
    (L : K) (A : List ℕ) :
    foldPotential s a L (A ++ [x]) - foldPotential s a L A =
      S3 K (sp s a x) * q3 K
        (L - 2 * prefixQ s a A - sp s a x) := by
  change S3 K (prefixQ s a (A ++ [x])) *
      q3 K (L - prefixQ s a (A ++ [x])) -
      S3 K (prefixQ s a A) * q3 K (L - prefixQ s a A) = _
  rw [prefixQ_append_singleton]
  simpa only [sub_add_eq_sub_sub] using
    (folded_phase_step L (prefixQ s a A) (sp s a x))

/-- The entire finite weighted R3 identity (096(7) to 096(11)) before
using a Ward zero. It uses only the literal 111 phase and 029 shuffles. -/
theorem weighted_folded_telescope (s : ℕ → ℕ → K) (a : ℕ)
    (L : K) (f : List ℕ → R3 K) (I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ []) :
    ((cuts1 I).map fun c =>
      (S3 K (sp s a c.2.1) * q3 K
        (L - 2 * prefixQ s a c.1 - sp s a c.2.1)) *
        weightedR s a f c.1 c.2.1 c.2.2).sum =
    ((cuts I).map fun c =>
      foldPotential s a L c.1 * weightedT s a f c.1 c.2).sum := by
  have h := finite_fold_telescope
    (foldPotential s a L) (weightedT s a f) (weightedR s a f)
    (fun x V => weightedT_head s a x f V)
    (fun A B x y hn => weightedT_middle_eq_R_sub_R s a f A B x y hn)
    (fun A x => weightedT_tail s a x f A) I hI hne
  simpa only [foldL, foldR, List.nil_append,
    foldPotential_step] using h.symm

/-- The right side of the folded formula is the *actual* amputated BG sine
Ward row in `R3`, derived from both signs of 110 without root division. -/
theorem actual_BG_sine_R3_zero (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ)
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    ((cuts I).map fun c =>
      S3 K (prefixQ s a c.1) *
        reduce K (actualF s B (c.1 ++ [a] ++ c.2))).sum = 0 := by
  have hp : ((cuts I).map fun c =>
      q4 K (prefixQ s a c.1) *
        actualF s B (c.1 ++ [a] ++ c.2)).sum = 0 := by
    have h := actual_ward_plus s a B I hproper hroot
    simpa only [actualWard, if_true, prefixWeight, prefixQ,
      List.append_assoc, List.singleton_append] using h
  have hm : ((cuts I).map fun c =>
      q4 K (-(prefixQ s a c.1)) *
        actualF s B (c.1 ++ [a] ++ c.2)).sum = 0 := by
    have h := actual_ward_minus s a B I hproper hroot
    simpa only [actualWard, Bool.false_eq_true, if_false,
      prefixWeight, prefixQ, List.append_assoc,
      List.singleton_append] using h
  exact (paired_phase_list (cuts I)
    (fun c => prefixQ s a c.1)
    (fun c => actualF s B (c.1 ++ [a] ++ c.2)) hp hm).2

def actualFoldedR3Source (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K) : R3 K :=
  ((cuts1 I).map fun c =>
    (S3 K (sp s a c.2.1) * q3 K
      (L - 2 * prefixQ s a c.1 - sp s a c.2.1)) *
      weightedR s a (fun W => reduce K (actualF s B W))
        c.1 c.2.1 c.2.2).sum

/-- The actual BG finite folded-current source vanishes in `K[z]/(z³)`.
The constant `L` is arbitrary. The source is built from the 029 shuffles,
111 inverse-pair exponent, and actual 110 amputated BG numerator; it does
not assert the separate canonical 029 `K₃R₀+K₁R₂/6` dictionary. -/
theorem actual_BG_folded_R3_zero (s : ℕ → ℕ → K) (a : ℕ)
    (B I : List ℕ) (L : K)
    (hI : I.Nodup) (haI : a ∉ I) (hB : B.Perm (I ++ [a]))
    (hproper : DiskAmputatedSine085.ProperRegular s B)
    (hroot : sA s B = 0) :
    actualFoldedR3Source s a B I L = 0 := by
  by_cases hne : I = []
  · subst I
    simp [actualFoldedR3Source, cuts1_nil]
  have hL : (I ++ [a]).Nodup := by
    simp only [List.nodup_append, hI, List.nodup_singleton,
      true_and, List.mem_singleton]
    intro z hz y hy hzy
    subst y
    exact haI (hzy ▸ hz)
  have haL : a ∈ I ++ [a] := by simp
  let f : List ℕ → R3 K := fun W => reduce K (actualF s B W)
  have hpoint : ∀ c ∈ cuts I,
      weightedT s a f c.1 c.2 =
        q3 K (-prefixQ s a c.2) * f (c.1 ++ [a] ++ c.2) := by
    intro c hc
    have hcut : c.1 ++ c.2 = I := (mem_cuts.mp hc)
    have hword : (c.1 ++ [a] ++ c.2).Perm (I ++ [a]) := by
      have hmove : ([a] ++ c.2).Perm (c.2 ++ [a]) :=
        List.perm_append_comm
      have hh := List.Perm.append_left c.1 hmove
      rw [← hcut]
      simpa only [List.append_assoc] using hh
    exact actual_BG_weightedT_eq s a B (I ++ [a]) c.1 c.2
      hL haL hB hproper hroot hword
  have hsum : ((cuts I).map fun c =>
      foldPotential s a L c.1 * weightedT s a f c.1 c.2).sum =
      q3 K (L - prefixQ s a I) *
        ((cuts I).map fun c =>
          S3 K (prefixQ s a c.1) *
            f (c.1 ++ [a] ++ c.2)).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have hcut : c.1 ++ c.2 = I := (mem_cuts.mp hc)
    have hQ : prefixQ s a c.1 + prefixQ s a c.2 =
        prefixQ s a I := by
      rw [← hcut]
      simp [prefixQ, List.map_append, List.sum_append]
    have hphase : q3 K (L - prefixQ s a c.1) *
        q3 K (-prefixQ s a c.2) =
        q3 K (L - prefixQ s a I) := by
      have hargs : (L - prefixQ s a c.1) +
          (-prefixQ s a c.2) = L - prefixQ s a I := by
        linear_combination -hQ
      exact (ActualBGGKK122.q3_add
        (L - prefixQ s a c.1) (-prefixQ s a c.2)).symm.trans
          (congrArg (q3 K) hargs)
    calc
      foldPotential s a L c.1 * weightedT s a f c.1 c.2 =
          S3 K (prefixQ s a c.1) *
            (q3 K (L - prefixQ s a c.1) *
              q3 K (-prefixQ s a c.2)) *
              f (c.1 ++ [a] ++ c.2) := by
                rw [foldPotential, hpoint c hc]
                ring
      _ = q3 K (L - prefixQ s a I) *
            (S3 K (prefixQ s a c.1) *
              f (c.1 ++ [a] ++ c.2)) := by
              rw [hphase]
              ring
  calc
    actualFoldedR3Source s a B I L =
        ((cuts I).map fun c =>
          foldPotential s a L c.1 * weightedT s a f c.1 c.2).sum := by
            simpa only [actualFoldedR3Source, f] using
              weighted_folded_telescope s a L f I hI hne
    _ = q3 K (L - prefixQ s a I) *
        ((cuts I).map fun c =>
          S3 K (prefixQ s a c.1) *
            f (c.1 ++ [a] ++ c.2)).sum := hsum
    _ = 0 := by
      rw [show ((cuts I).map fun c =>
        S3 K (prefixQ s a c.1) * f (c.1 ++ [a] ++ c.2)).sum = 0 from
        actual_BG_sine_R3_zero s a B I hproper hroot]
      ring

end
end YMEYM.ActualBGFolded126
