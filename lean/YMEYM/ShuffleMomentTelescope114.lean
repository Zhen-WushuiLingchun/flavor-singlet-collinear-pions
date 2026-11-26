import YMEYM.CayleyShuffleTail

/-! Literal finite-word version of 088 section 4, equation (8).
No group-like, primitive, current, or momentum assumption is used. -/
set_option autoImplicit false
namespace YMEYM.ShuffleMomentTelescope114
open YMEYM.CayleyRowIdentity YMEYM.DiskKernelRows YMEYM.CayleyShuffleTail
noncomputable section
variable {K α : Type*} [Field K]

/-- The scalar tail identity needs no additive structure on the letters. -/
theorem tailSum_eq_scalar (G : List α → K) (A : List α) (x : α) (C : List α) :
    tailSum G A x C = ((cuts C).map fun cv => (-1 : K)^cv.1.length *
      ((shuffles (A ++ x :: cv.1) cv.2.reverse).map G).sum).sum := by
  induction C generalizing A x with
  | nil => simp [tailSum, cuts_nil]
  | cons y C ih =>
    have hlast := sum_shuffles_last A C.reverse x y G
    have hi := ih (A ++ [x]) y
    simp only [cuts_cons, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, List.length_nil, pow_zero, one_mul, List.length_cons,
      pow_succ, mul_neg_one, neg_mul]
    have hassoc : ∀ cv : List α × List α,
        A ++ x :: y :: cv.1 = (A ++ [x]) ++ y :: cv.1 := by
      intro cv; simp [List.append_assoc]
    simp only [hassoc, sum_neg_map, ← hi, ← sub_eq_add_neg]
    simpa only [tailSum, List.reverse_cons] using eq_sub_of_add_eq hlast.symm

theorem prefix_telescope (H : List α → K) (P W : List α) :
    ((cuts1 W).map fun t => H (P ++ t.1 ++ [t.2.1]) - H (P ++ t.1)).sum =
      H (P ++ W) - H P := by
  induction W generalizing P with
  | nil => simp [cuts1_nil]
  | cons x W ih =>
    simp only [cuts1_cons, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, List.append_nil]
    have heq : (fun t : List α × α × List α =>
        H (P ++ (x :: t.1) ++ [t.2.1]) - H (P ++ (x :: t.1))) =
        (fun t => H ((P ++ [x]) ++ t.1 ++ [t.2.1]) - H ((P ++ [x]) ++ t.1)) := by
      funext t
      simp [List.append_assoc]
    rw [heq, ih]
    simp only [List.append_assoc, List.singleton_append]
    ring

/-- The row sum with a finite difference of any prefix potential. -/
def rowMoment (H G : List α → K) (W : List α) : K :=
  ((cuts1 W).map fun t => (-1 : K)^t.2.2.length *
    (H (t.1 ++ [t.2.1]) - H t.1) * tailSum G t.1 t.2.1 t.2.2).sum

/-- The same sum grouped by its final cut, preserving positional multiplicity. -/
theorem rowMoment_eq_cuts (H G : List α → K) (W : List α) :
    rowMoment H G W = ((cuts W).map fun pq =>
      (-1 : K)^pq.2.length * (H pq.1 - H []) *
        ((shuffles pq.1 pq.2.reverse).map G).sum).sum := by
  let F := fun (A : List α) (x : α) (C Q : List α) =>
    (-1 : K)^Q.length * (H (A ++ [x]) - H A) *
      ((shuffles (A ++ x :: C) Q.reverse).map G).sum
  have point : ∀ t ∈ cuts1 W,
      (-1 : K)^t.2.2.length * (H (t.1 ++ [t.2.1]) - H t.1) *
        tailSum G t.1 t.2.1 t.2.2 =
      ((cuts t.2.2).map fun cq => F t.1 t.2.1 cq.1 cq.2).sum := by
    intro t _
    rw [tailSum_eq_scalar, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro cq hcq
    have hc : cq.1.length + cq.2.length = t.2.2.length := by
      simpa using congrArg List.length (mem_cuts.mp hcq)
    have hs : (-1 : K)^t.2.2.length * (-1 : K)^cq.1.length =
        (-1 : K)^cq.2.length := by
      rw [← hc, pow_add]
      calc
        _ = ((-1 : K)^cq.1.length)^2 * (-1 : K)^cq.2.length := by ring
        _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    dsimp [F]
    calc
      _ = ((-1 : K)^t.2.2.length * (-1 : K)^cq.1.length) *
        (H (t.1 ++ [t.2.1]) - H t.1) *
        ((shuffles (t.1 ++ t.2.1 :: cq.1) cq.2.reverse).map G).sum := by ring
      _ = _ := by rw [hs]
  rw [rowMoment, List.map_congr_left point]
  change regroupL F W = _
  rw [regroupL_eq_regroupR, regroupR]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pq _
  have hterm : ∀ t ∈ cuts1 pq.1, F t.1 t.2.1 t.2.2 pq.2 =
      ((-1 : K)^pq.2.length * ((shuffles pq.1 pq.2.reverse).map G).sum) *
        (H (t.1 ++ [t.2.1]) - H t.1) := by
    intro t ht
    dsimp [F]
    rw [mem_cuts1.mp ht]
    ring
  rw [List.map_congr_left hterm, List.sum_map_mul_left]
  have ht := prefix_telescope H [] pq.1
  simp only [List.nil_append] at ht
  rw [ht]
  ring

/-- 088 equation (8), at every positive moment order. -/
theorem power_moment_eq_cuts (t : α → K) (G : List α → K)
    (k : ℕ) (hk : 0 < k) (W : List α) :
    rowMoment (fun A => (A.map t).sum ^ k) G W =
      ((cuts W).map fun pq => (-1 : K)^pq.2.length *
        (pq.1.map t).sum ^ k * ((shuffles pq.1 pq.2.reverse).map G).sum).sum := by
  rw [rowMoment_eq_cuts]
  simp [zero_pow (Nat.ne_of_gt hk)]

end
end YMEYM.ShuffleMomentTelescope114
