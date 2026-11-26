/-
# Last-letter shuffle identities

All sums retain positional multiplicity, including for repeated letters.
-/
import YMEYM.CayleyShuffleCharacter

set_option autoImplicit false

namespace YMEYM.CayleyShuffleTail
open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity
  YMEYM.DiskKernelRows YMEYM.CayleyShuffleSplits YMEYM.CayleyShuffleReverse
  YMEYM.CayleyShuffleCharacter

section Combinatorics
variable {α M : Type*} [AddCommMonoid M]

theorem sum_shuffles_last (A B : List α) (x y : α) (G : List α → M) :
    ((shuffles (A ++ [x]) (B ++ [y])).map G).sum =
      ((shuffles A (B ++ [y])).map fun r => G (r ++ [x])).sum +
      ((shuffles (A ++ [x]) B).map fun r => G (r ++ [y])).sum := by
  induction A generalizing B G with
  | nil =>
    induction B generalizing G with
    | nil => simp [shuffles_cons_cons, add_comm]
    | cons b B ih =>
      have h := ih (fun r => G (b :: r))
      simp only [List.nil_append, List.cons_append, shuffles_cons_cons,
        shuffles_nil_left, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at h ⊢
      rw [h]
      abel
  | cons a A ihA =>
    induction B generalizing G with
    | nil =>
      have h := ihA [] (fun r => G (a :: r))
      simp only [List.nil_append, List.cons_append, shuffles_cons_cons,
        shuffles_nil_right, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at h ⊢
      rw [h]
      abel
    | cons b B ihB =>
      have h1 := ihA (b :: B) (fun r => G (a :: r))
      have h2 := ihB (fun r => G (b :: r))
      simp only [List.cons_append, shuffles_cons_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def] at h1 h2 ⊢
      rw [h1, h2]
      abel

end Combinatorics

section TailSum
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {M : Type*} [AddCommGroup M] [Module K M]

def tailSum (G : List V → M) (A : List V) (x : V) (C : List V) : M :=
  ((shuffles A C.reverse).map fun r => G (r ++ [x])).sum

theorem sum_neg_map {ι : Type*} (l : List ι) (f : ι → M) :
    (l.map fun i => -f i).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, add_comm]

theorem tailSum_eq (G : List V → M) (A : List V) (x : V) (C : List V) :
    tailSum G A x C = ((cuts C).map fun cv => (-1 : K)^cv.1.length •
      ((shuffles (A ++ x :: cv.1) cv.2.reverse).map G).sum).sum := by
  induction C generalizing A x with
  | nil => simp [tailSum, cuts_nil]
  | cons y C ih =>
    have hlast := sum_shuffles_last A C.reverse x y G
    have hi := ih (A ++ [x]) y
    simp only [cuts_cons, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, List.length_nil, pow_zero, one_smul, List.length_cons,
      pow_succ, mul_smul, neg_one_smul, smul_neg] 
    have hassoc : ∀ cv : List V × List V,
        A ++ x :: y :: cv.1 = (A ++ [x]) ++ y :: cv.1 := by
      intro cv; simp [List.append_assoc]
    simp only [hassoc, sum_neg_map, ← hi, ← sub_eq_add_neg]
    simpa only [tailSum, List.reverse_cons] using eq_sub_of_add_eq hlast.symm

end TailSum

section ActualTail
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

omit [AddCommGroup V] in
theorem tail_cut_perm (A : List V) (x : V) {C : List V} {cv : List V × List V}
    (hcv : cv ∈ cuts C) :
    ((A ++ x :: cv.1) ++ cv.2.reverse).Perm (A ++ x :: C) := by
  have h := (List.reverse_perm cv.2).append_left cv.1
  rw [mem_cuts.mp hcv] at h
  simpa [List.append_assoc] using (h.cons x).append_left A

theorem tail_primitive (hsymm : ∀ v w, B v w = B w v) (A : List V) (x : V) (C : List V)
    (hnull : ∀ v ∈ A ++ x :: C, B v v = 0) (hreg : SubwordReg B (A ++ x :: C)) :
    tailSum (lvec B) A x C = (-1 : K)^C.length • lvec B (A ++ x :: C) := by
  rw [tailSum_eq (K := K)]
  have hp : ∀ cv ∈ cuts C,
      (-1 : K)^cv.1.length • ((shuffles (A ++ x :: cv.1) cv.2.reverse).map (lvec B)).sum
      = if cv.2 = [] then (-1 : K)^cv.1.length • lvec B (A ++ x :: C) else 0 := by
    intro cv hcv
    by_cases hv : cv.2 = []
    · have hfirst : cv.1 = C := by simpa [hv] using mem_cuts.mp hcv
      simp [hv, hfirst]
    · rw [if_neg hv, shuffle_primitive B hsymm _ _ (by simp)
        (by simpa using hv) (fun v hv' => hnull v ((tail_cut_perm A x hcv).subset hv'))
        (hreg.mono B (tail_cut_perm A x hcv).subperm), smul_zero]
  rw [List.map_congr_left hp,
    sum_cuts_ite_nil_right C (fun cv => (-1 : K)^cv.1.length • lvec B (A ++ x :: C))]

theorem tail_character (hsymm : ∀ v w, B v w = B w v) (A : List V) (x : V) (C : List V)
    (hnull : ∀ v ∈ A ++ x :: C, B v v = 0) (hreg : SubwordReg B (A ++ x :: C)) :
    tailSum (u B) A x C = ((cuts C).map fun cv => (-1 : K)^cv.1.length *
      (eps K (A ++ x :: cv.1) cv.2 * u B (A ++ x :: cv.1) * u B cv.2)).sum := by
  rw [tailSum_eq (K := K)]
  refine congrArg List.sum (List.map_congr_left fun cv hcv => ?_)
  change (-1 : K)^cv.1.length * shSum (u B) (A ++ x :: cv.1) cv.2.reverse = _
  rw [shuffle_character B hsymm _ _
    (fun v hv => hnull v ((tail_cut_perm A x hcv).subset hv))
    (hreg.mono B (tail_cut_perm A x hcv).subperm), u_reverse,
    eps_of_length K rfl (by simp : cv.2.reverse.length = cv.2.length)]

end ActualTail
end YMEYM.CayleyShuffleTail
