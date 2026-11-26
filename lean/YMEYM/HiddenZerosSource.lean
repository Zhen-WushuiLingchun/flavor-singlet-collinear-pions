import YMEYM.HiddenZerosFrozen
import YMEYM.HiddenZerosSourceLocal
import YMEYM.GramTableDeterminacy256

namespace PionProjection.HiddenZeros

open YMEYM

theorem sourceRepresentationContract.{u,v} : SourceRepresentationContract.{u,v} := by
  intro K _ _ ι _ _ g im w symm unit _ _ mass regular a parity
  exact sourceSum_on_proper_channels g im w (-w.sum) symm unit mass regular a parity

private theorem leg_sum {K : Type*} [Field K] (r : ℕ) :
    -((List.finRange r).map (leg K r)).sum = src K r := by
  classical
  ext j
  change -(((List.finRange r).map (leg K r)).sum j) = -1
  congr 1
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp [leg, Finset.sum_apply, Pi.single_apply]

theorem transportContract.{u,v} : TransportContract.{u,v} := by
  intro K _ _ V _ _ B w _ mass
  dsimp only
  let r := w.length
  let s (i j : Fin r) := if i = j then 0 else 2 * B (w.get i) (w.get j)
  let U := List.finRange r
  have pair (i j : Fin r) :
      B (w.get i) (w.get j) = form r s (leg K r i) (leg K r j) := by
    simp only [form, leg, Matrix.toBilin'_single, gmat, Matrix.of_apply]
    by_cases eq : i = j
    · subst j
      simpa only [s, if_pos rfl, zero_div] using mass (w.get i) (List.get_mem ..)
    · simp [s, eq]
      <;> ring
  have gram : ∀ i ∈ (Set.univ : Set (Fin r)), ∀ j ∈ (Set.univ : Set (Fin r)),
      B (w.get i) (w.get j) = form r s (leg K r i) (leg K r j) :=
    fun i _ j _ => pair i j
  have word : U.map w.get = w := List.map_get_finRange w
  have root (i : Fin r) : B (w.get i) (-w.sum) = form r s (leg K r i) (src K r) := by
    rw [← leg_sum, ← (congrArg List.sum word), map_neg, map_neg, map_list_sum, map_list_sum,
      List.map_map, List.map_map]
    exact congrArg Neg.neg (congrArg List.sum (List.map_congr_left (fun j _ => pair i j)))
  constructor
  · have h := GramTableDeterminacy256.treeSum_gram B (form r s) w.get (leg K r) Set.univ
      gram (-w.sum) (src K r) (fun i _ => root i) U (fun _ _ => Set.mem_univ _)
    rwa [word] at h
  · change (∀ j < r, DiskSource.RegularWord (form r s) (vec K r (cyc r j))) ↔ _
    have part (j : ℕ) :
        DiskSource.RegularWord B (w.rotate j) ↔
        DiskSource.RegularWord (form r s) (vec K r (cyc r j)) := by
      have h := GramTableDeterminacy256.regularWord_gram B (form r s) w.get (leg K r) Set.univ
        gram (U.rotate j) (fun _ _ => Set.mem_univ _)
      rw [List.map_rotate, word] at h
      exact h
    exact ⟨fun h j hj => (part j).mpr (h j hj), fun h j hj => (part j).mp (h j hj)⟩

end PionProjection.HiddenZeros
