import YMEYM.DiskKernelInverse

/-! All-length two-current KLT contraction, derived from actual BG insertion.
The prefix-gradient term is retained and becomes a singleton source.
Everything in this module concerns the explicit generic `Regular` domain. -/
set_option autoImplicit false
namespace YMEYM.DiskTwoCurrentRecursion

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskKernelRecursion
open DiskKernelInverse DiskWeightedInsertion DiskEndpointOperator
open DiskWordConvolution DiskShufflePrimitive DiskLeadingShuffle
open DiskInsertionMass DiskInsertionQuadratic DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits

variable {K : Type*} [Field K]

def pairCurrent (s : ℕ → ℕ → K) (E V B : List ℕ) : K :=
  convolution (fun W => (phi s E W).1) (fun W => (phi s V W).1) B

def pairKLT (s : ℕ → ℕ → K) (E V D : List ℕ) : K :=
  (D.permutations'.map fun C => pairCurrent s E V (1 :: C) * Srec s C D).sum

def leadingKLT (s : ℕ → ℕ → K) (E D : List ℕ) : K :=
  (D.permutations'.map fun C => (phi s E (1 :: C)).1 * Srec s C D).sum

theorem pairCurrent_decomp (s : ℕ → ℕ → K) (E V B : List ℕ) :
    pairCurrent s E V B = ((decomp2 B).map fun q =>
      (phi s E q.1).1 * (phi s V q.2).1).sum :=
  convolution_decomp _ _ (phiFuel_leading_primitive s E.length E).1
    (phiFuel_leading_primitive s V.length V).1 B

theorem endpoint_convolution_left (x : ℕ) (f : List ℕ → List ℕ → K)
    (g : List ℕ → K) (A B : List ℕ) :
    endpoint x (fun E => convolution (f E) g B) A =
      convolution (fun W => endpoint x (fun E => f E W) A) g B := by
  unfold convolution cutSum
  rw [endpoint_list_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  simpa only [mul_comm] using endpoint_mul x (g p.2) (fun E => f E p.1) A

theorem endpoint_convolution_right (x : ℕ) (f : List ℕ → K)
    (g : List ℕ → List ℕ → K) (A B : List ℕ) :
    endpoint x (fun V => convolution f (g V) B) A =
      convolution f (fun W => endpoint x (fun V => g V W) A) B := by
  unfold convolution cutSum
  rw [endpoint_list_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  exact endpoint_mul x (f p.1) (fun V => g V p.2) A

/-- The actual weighted product rule. The third term cannot be dropped. -/
theorem weighted_pairCurrent (s : ℕ → ℕ → K) (x : ℕ) (E V B : List ℕ)
    (hE : Regular s E) (hV : Regular s V) :
    weighted (sp s x) x (pairCurrent s E V) B =
      endpoint x (fun U => pairCurrent s U V B) E +
      endpoint x (fun W => pairCurrent s E W B) V +
      (E.map (sp s x)).sum * (phi s E B).1 * letter x V := by
  unfold pairCurrent
  have hg : Primitive (fun W => (phi s V W).1) :=
    phiFuel_leading_primitive s V.length V
  rw [weighted_convolution, convolution_insert_primitive x _ _
    hg]
  rw [funext (fun W => weighted_current s x E W hE),
    funext (fun W => weighted_current s x V W hV), gradient_current,
    current_singleton, endpoint_convolution_left, endpoint_convolution_right]

theorem weighted_anchor (s : ℕ → ℕ → K) (x : ℕ)
    (f : List ℕ → K) (B : List ℕ) :
    weighted (sp s x) x f (1 :: B) =
      ((cuts B).map fun p =>
        (sp s 1 x + (p.1.map fun i => sp s i x).sum) *
          f (1 :: (p.1 ++ x :: p.2))).sum := by
  rw [weighted, weighted_cuts, insert_cuts, ← List.sum_map_mul_left,
    ← CayleyRowIdentity.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  have he : (p.1.map (sp s x)).sum = (p.1.map fun i => sp s i x).sum := by
    congr 1
    exact List.map_congr_left (fun i _ => sp_comm s x i)
  rw [he, sp_comm s x 1]
  ring

theorem contraction_snoc (s : ℕ → ℕ → K) (f : List ℕ → K)
    (D : List ℕ) (x : ℕ) (hd : (D ++ [x]).Nodup) :
    ((D ++ [x]).permutations'.map fun C => f (1 :: C) * Srec s C (D ++ [x])).sum =
      (D.permutations'.map fun C =>
        weighted (sp s x) x f (1 :: C) * Srec s C D).sum := by
  rw [sum_permutations_snoc]
  congr 1
  apply List.map_congr_left
  intro C hC
  rw [weighted_anchor, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hCp : C.Perm D := List.mem_permutations'.mp hC
  have hpc : (p.1 ++ p.2).Perm D := (mem_cuts.mp hp) ▸ hCp
  have hin := inserted_perm x hpc
  rw [right_last s p.1 p.2 D x (hin.nodup_iff.mpr hd) hin, mem_cuts.mp hp]
  ring

theorem endpoint_pairKLT_left (s : ℕ → ℕ → K) (x : ℕ) (E V D : List ℕ) :
    endpoint x (fun U => pairKLT s U V D) E =
      (D.permutations'.map fun C =>
        endpoint x (fun U => pairCurrent s U V (1 :: C)) E * Srec s C D).sum := by
  unfold pairKLT
  rw [endpoint_list_sum]
  congr 1
  apply List.map_congr_left
  intro C _
  simpa only [mul_comm] using
    endpoint_mul x (Srec s C D) (fun U => pairCurrent s U V (1 :: C)) E

theorem endpoint_pairKLT_right (s : ℕ → ℕ → K) (x : ℕ) (E V D : List ℕ) :
    endpoint x (fun W => pairKLT s E W D) V =
      (D.permutations'.map fun C =>
        endpoint x (fun W => pairCurrent s E W (1 :: C)) V * Srec s C D).sum := by
  unfold pairKLT
  rw [endpoint_list_sum]
  congr 1
  apply List.map_congr_left
  intro C _
  simpa only [mul_comm] using
    endpoint_mul x (Srec s C D) (fun W => pairCurrent s E W (1 :: C)) V

/-- All cuts of both actual BG currents are retained. -/
theorem pairKLT_snoc (s : ℕ → ℕ → K) (x : ℕ) (E V D : List ℕ)
    (hd : (D ++ [x]).Nodup) (hE : Regular s E) (hV : Regular s V) :
    pairKLT s E V (D ++ [x]) =
      endpoint x (fun U => pairKLT s U V D) E +
      endpoint x (fun W => pairKLT s E W D) V +
      (E.map (sp s x)).sum * letter x V * leadingKLT s E D := by
  rw [pairKLT]
  rw [contraction_snoc s _ D x hd]
  simp_rw [weighted_pairCurrent s x E V _ hE hV]
  simp only [add_mul, CayleyRowIdentity.sum_map_add]
  rw [← endpoint_pairKLT_left, ← endpoint_pairKLT_right]
  unfold leadingKLT
  simp only [add_mul, CayleyRowIdentity.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  congr 1
  apply List.map_congr_left
  intro C _
  ring

theorem leadingKLT_anchor (s : ℕ → ℕ → K) (U D : List ℕ)
    (hd : D.Nodup) (h1 : 1 ∉ D) (hr : Regular s (1 :: U)) :
    leadingKLT s (1 :: U) D = if U = D then 1 else 0 := by
  by_cases hp : U.Perm D
  · exact inverse s U D hd h1 hp hr
  · have hne : U ≠ D := fun h => hp (h ▸ List.Perm.refl U)
    rw [if_neg hne]
    unfold leadingKLT
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ht
    have hCD : C.Perm D := List.mem_permutations'.mp hC
    have hn : ¬ (1 :: C).Perm (1 :: U) := by
      intro h
      exact hp (h.cons_inv.symm.trans hCD)
    rw [phi_zero_of_not_perm s hn]
    simp

end YMEYM.DiskTwoCurrentRecursion
