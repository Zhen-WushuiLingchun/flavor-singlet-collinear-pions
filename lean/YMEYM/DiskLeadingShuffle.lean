import YMEYM.DiskShufflePrimitive
import YMEYM.DiskPeriodHomogeneity

/-! Actual leading BG currents obey the shuffle identity at every word length.
The proof is by recursion, using the commutator identity for primitive word
functions. No permutation relation is introduced as an input. -/

namespace YMEYM.DiskLeadingShuffle

open YMEYM.DiskShufflePrimitive YMEYM.CayleyRowIdentity
open YMEYM.CayleyShuffleSplits
open YMEYM.DiskKernelRows YMEYM.DiskPeriodBG YMEYM.DiskPeriodHomogeneity

variable {K : Type*} [Field K]

theorem cuts_eq_decomp (w : List ℕ) (hw : w ≠ []) :
    cuts w = ([], w) :: (decomp2 w ++ [(w, [])]) := by
  induction w using decomp2.induct with
  | case1 => exact (hw rfl).elim
  | case2 a => rfl
  | case3 a b t ih =>
    rw [cuts_cons, ih (by simp)]
    simp [decomp2, List.map_append]

theorem decomp_commutator (f g : List ℕ → K) (hf : f [] = 0) (hg : g [] = 0)
    (w : List ℕ) :
    ((decomp2 w).map fun ab => f ab.1 * g ab.2 - f ab.2 * g ab.1).sum =
      convolution f g w - convolution g f w := by
  by_cases hw : w = []
  · subst w; simp [decomp2, convolution, cutSum, cuts_nil, hf, hg]
  · simp only [convolution, cutSum, cuts_eq_decomp w hw, List.map_cons,
      List.sum_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil,
      hf, hg, zero_mul, mul_zero, zero_add, add_zero]
    rw [← sum_map_sub]
    congr 1
    apply List.map_congr_left
    intro ab _
    ring

theorem primitive_list_sum {ι : Type*} (l : List ι) (f : ι → List ℕ → K)
    (hf : ∀ i ∈ l, Primitive (f i)) :
    Primitive (fun w => (l.map fun i => f i w).sum) := by
  constructor
  · exact List.sum_eq_zero (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact (hf i hi).1)
  · intro u v hu hv
    induction l with
    | nil => simp [shuffleSum]
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, shuffleSum, sum_map_add]
      change shuffleSum (f i) u v + shuffleSum (fun w => (l.map fun j => f j w).sum) u v = 0
      rw [(hf i (by simp)).2 u v hu hv]
      exact zero_add _ |>.trans (ih (fun j hj => hf j (by simp [hj])))

theorem quad_fst_primitive (ph : List ℕ → List ℕ → K × K)
    (hph : ∀ A, Primitive (fun B => (ph A B).1)) (A : List ℕ) :
    Primitive (fun B => (quadPart ph A B).1) := by
  have h := primitive_list_sum (decomp2 A)
    (fun a w => convolution (fun b => (ph a.1 b).1) (fun b => (ph a.2 b).1) w -
      convolution (fun b => (ph a.2 b).1) (fun b => (ph a.1 b).1) w)
    (fun a _ => primitive_commutator _ _ (hph a.1) (hph a.2))
  convert h using 1
  funext B
  simp only [quadPart, fst_list_sum, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  exact decomp_commutator (fun b => (ph a.1 b).1) (fun b => (ph a.2 b).1)
    (hph a.1).1 (hph a.2).1 B

theorem phiFuel_leading_primitive (s : ℕ → ℕ → K) (fuel : ℕ) (A : List ℕ) :
    Primitive (fun B => (phiFuel s fuel A B).1) := by
  induction fuel generalizing A with
  | zero =>
    constructor
    · rfl
    · intro u v _ _; simp [shuffleSum, phiFuel]
  | succ fuel ih =>
    constructor
    · by_cases hA : A = []
      · subst A; simp [phiFuel, numerAux, quadPart, decomp2]
      · simp [phiFuel, List.length_eq_zero_iff, hA]
    · intro u v hu hv
      by_cases hp : (u ++ v).Perm A
      · have hlen : 2 ≤ A.length := by
          have he := hp.length_eq
          have hu' := List.length_pos_iff.mpr hu
          have hv' := List.length_pos_iff.mpr hv
          simp only [List.length_append] at he
          omega
        have heq : shuffleSum (fun B => (phiFuel s (fuel + 1) A B).1) u v =
            shuffleSum (fun B => (quadPart (phiFuel s fuel) A B).1) u v / sA s A := by
          simp only [shuffleSum, div_eq_mul_inv, ← List.sum_map_mul_right]
          congr 1
          apply List.map_congr_left
          intro B hB
          have hb := (perm_of_mem_shuffles u v B hB).trans hp
          have hgate : A.length = B.length ∧ B.Perm A := ⟨hb.length_eq.symm, hb⟩
          simp only [phiFuel, if_pos hgate,
            if_neg (show A.length ≠ 1 by omega), numerAux, div_eq_mul_inv]
        rw [heq, (quad_fst_primitive _ ih A).2 u v hu hv, zero_div]
      · apply List.sum_eq_zero
        intro z hz
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz
        have hn : ¬ B.Perm A := fun h => hp ((perm_of_mem_shuffles u v B hB).symm.trans h)
        simp [phiFuel, hn]

theorem phi_leading_shuffle (s : ℕ → ℕ → K) (A u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun B => (phi s A B).1).sum = 0 :=
  (phiFuel_leading_primitive s A.length A).2 u v hu hv

/-- The amputated numerator satisfies the same identity without division by
the root invariant. This covers the actual definition used by `Z0`. -/
theorem numer_leading_shuffle (s : ℕ → ℕ → K) (A u v : List ℕ)
    (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map fun B => (numer s A B).1).sum = 0 :=
  (quad_fst_primitive (phi s) (fun C => phiFuel_leading_primitive s C.length C) A).2 u v hu hv

/-- One-letter decoupling is a special case of the proved shuffle identity. -/
theorem phi_leading_singleton_shuffle (s : ℕ → ℕ → K) (A v : List ℕ)
    (i : ℕ) (hv : v ≠ []) :
    ((shuffles [i] v).map fun B => (phi s A B).1).sum = 0 :=
  phi_leading_shuffle s A [i] v (by simp) hv

end YMEYM.DiskLeadingShuffle
