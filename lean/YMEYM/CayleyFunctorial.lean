import YMEYM.ChiralAction

/-!
# Functoriality of the actual Cayley recursion and of the literal source tree sum

For a ring homomorphism of fields `φ : K →+* K'`, the metric `G.map φ` and the letterwise map
`mapVec φ`, every actual object commutes with `φ`:

  `prop_map`, `vertex_map`, `curr_map`, `numer_map`, `amplitude_map`, `tBlock_map`, `Vphi_map`,
  `Vlist_map`, `treeSum_map`.

No hypothesis beyond the ring homomorphism is needed: `φ` preserves division in fields including
division by zero (`map_div₀`), so the recursion `curr = −numer / prop` is transported verbatim.
Field homomorphisms are injective. This transports the recursion through embeddings, including
the scaling embeddings below. Evaluation at a point is not a homomorphism from the entire fraction
field; such specialisation requires a separate regularity or localisation argument.
-/

set_option autoImplicit false

namespace YMEYM.CayleyFunctorial

open CayleyTrees ChiralAction

section Map

variable {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
variable {ι : Type*}

/-- Letterwise image of a momentum vector. -/
def mapVec (v : ι → K) : ι → K' := fun i => φ (v i)

theorem mapVec_add (u v : ι → K) : mapVec φ (u + v) = mapVec φ u + mapVec φ v := by
  funext i
  simp [mapVec]

theorem mapVec_zero : mapVec φ (0 : ι → K) = 0 := by
  funext i
  simp [mapVec]

theorem mapVec_sum (w : List (ι → K)) : (w.map (mapVec φ)).sum = mapVec φ w.sum := by
  induction w with
  | nil => simp [mapVec_zero]
  | cons v w ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, mapVec_add]

variable [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K)

theorem toBilin'_map (u v : ι → K) :
    Matrix.toBilin' (G.map φ) (mapVec φ u) (mapVec φ v) = φ (Matrix.toBilin' G u v) := by
  simp [Matrix.toBilin'_apply, mapVec, map_sum, map_mul]

theorem prop_map (w : List (ι → K)) :
    prop (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (prop (Matrix.toBilin' G) w) := by
  simp only [prop, total, mapVec_sum, toBilin'_map]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSum_map (p : List (List (ι → K))) :
    oddSum (p.map (List.map (mapVec φ))) = mapVec φ (oddSum p) := by
  rw [oddSum, oddSum, alt_map, ← List.map_flatten, mapVec_sum]

theorem vertex_map (p : List (List (ι → K))) :
    vertex (Matrix.toBilin' (G.map φ)) (p.map (List.map (mapVec φ))) =
      φ (vertex (Matrix.toBilin' G) p) := by
  simp only [vertex, List.length_map, oddSum_map, toBilin'_map, map_mul, map_pow, map_neg, map_one]

/-- **Simultaneous strong induction for the current and the numerator.** -/
theorem curr_numer_map : ∀ (n : ℕ) (w : List (ι → K)), w.length = n →
    curr (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (curr (Matrix.toBilin' G) w) ∧
    numer (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (numer (Matrix.toBilin' G) w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn
  have hnum : numer (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) =
      φ (numer (Matrix.toBilin' G) w) := by
    rw [numer_eq, numer_eq, oddSplits_map, List.map_map, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [vertex_map, map_mul, List.map_map, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun b hb => ?_
    simp only [Function.comp_apply]
    have hlt := length_lt_of_mem_oddSplits hp hb
    exact (ih b.length (by omega) b rfl).1
  refine ⟨?_, hnum⟩
  rw [curr_eq, curr_eq, List.length_map]
  split_ifs with h
  · rw [map_one]
  · rw [map_div₀, map_neg, hnum, prop_map]

theorem curr_map (w : List (ι → K)) :
    curr (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (curr (Matrix.toBilin' G) w) :=
  (curr_numer_map φ G _ w rfl).1

theorem numer_map (w : List (ι → K)) :
    numer (Matrix.toBilin' (G.map φ)) (w.map (mapVec φ)) = φ (numer (Matrix.toBilin' G) w) :=
  (curr_numer_map φ G _ w rfl).2

theorem amplitude_map (ks : List (ι → K)) :
    amplitude (Matrix.toBilin' (G.map φ)) (ks.map (mapVec φ)) =
      φ (amplitude (Matrix.toBilin' G) ks) := by
  unfold amplitude
  rw [← List.map_dropLast, numer_map]

theorem tBlock_map (P : ι → K) (b : List (ι → K)) :
    tBlock (Matrix.toBilin' (G.map φ)) (mapVec φ P) (b.map (mapVec φ)) =
      φ (tBlock (Matrix.toBilin' G) P b) := by
  simp only [tBlock, total, mapVec_sum, toBilin'_map, map_mul, map_ofNat]

omit [Fintype ι] [DecidableEq ι] in
theorem Vphi_map (n : ℕ) (t : Fin n → K) : Vphi n (fun i => φ (t i)) = φ (Vphi n t) := by
  unfold Vphi oddGapSum
  rw [map_mul, map_div₀, map_pow, map_neg, map_one, map_ofNat, map_sum]
  simp only [map_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem Vlist_map (ts : List K) : Vlist (ts.map φ) = φ (Vlist ts) := by
  have hgetD : ∀ i : ℕ, (ts.map φ).getD i 0 = φ (ts.getD i 0) := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[i]? <;> simp
  unfold Vlist
  rw [List.length_map]
  simp only [hgetD]
  exact Vphi_map φ _ _

theorem Vlist_blocks_map (P : ι → K) (p : List (List (ι → K))) :
    Vlist ((p.map (List.map (mapVec φ))).map (tBlock (Matrix.toBilin' (G.map φ)) (mapVec φ P))) =
      φ (Vlist (p.map (tBlock (Matrix.toBilin' G) P))) := by
  rw [← Vlist_map, List.map_map, List.map_map]
  congr 2
  funext b
  simp only [Function.comp_apply, tBlock_map]

theorem prod_curr_map (p : List (List (ι → K))) :
    ((p.map (List.map (mapVec φ))).map (curr (Matrix.toBilin' (G.map φ)))).prod =
      φ ((p.map (curr (Matrix.toBilin' G))).prod) := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 2
  funext b
  simp only [Function.comp_apply, curr_map]

/-- **Functoriality of the literal source tree sum.** -/
theorem treeSum_map (P : ι → K) (w : List (ι → K)) :
    treeSum (Matrix.toBilin' (G.map φ)) (mapVec φ P) (w.map (mapVec φ)) =
      φ (treeSum (Matrix.toBilin' G) P w) := by
  unfold treeSum
  rw [List.length_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← List.map_rotate, srcSplits_map, List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [List.length_map, Vlist_blocks_map, prod_curr_map, map_mul, map_mul, map_div₀, map_one,
    map_natCast]

end Map

end YMEYM.CayleyFunctorial
