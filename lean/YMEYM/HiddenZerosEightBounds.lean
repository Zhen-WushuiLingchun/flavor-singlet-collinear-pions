import YMEYM.HiddenZerosEightVertices

namespace PionProjection.HiddenZeros.Eight
open YMEYM
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem regularChannel (s : Fin 8 → Fin 8 → K) (hr : Regular 8 s)
    (j n : ℕ) (hj : j < 8) (hn : n = 3 ∨ n = 5) :
    mass (form 8 s) (vec K 8 ((cyc 8 j).take n)) ≠ 0 := by
  have len : (vec K 8 (cyc 8 j)).length = 8 := by simp [vec,cyc]
  have H := hr j hj 0 n (by omega) (by omega) (by obtain rfl|rfl := hn <;> decide) (by omega)
  simpa only [DiskSource.subBlock, CayleyTrees.total, List.drop_zero, vec, List.map_take, mass] using H

theorem charge_eight (s : Fin 8 → Fin 8 → K) (i : Fin 8) :
    charge 8 s i = -(s i 0 + (s i 1 + (s i 2 + (s i 3 + (s i 4 + (s i 5 + (s i 6 + s i 7))))))) := by
  unfold charge
  rw [←sum_finRange_map]
  change -(s i 0 + (s i 1 + (s i 2 + (s i 3 + (s i 4 + (s i 5 + (s i 6 + (s i 7 + 0)))))))) = _
  simp only [add_zero]

theorem j3_mass (s : Fin 8 → Fin 8 → K) (a b c : Fin 8) :
    j3 (form 8 s) (leg K 8 a) (leg K 8 b) (leg K 8 c) =
    mass (form 8 s) [leg K 8 a,leg K 8 c] /
      mass (form 8 s) [leg K 8 a,leg K 8 b,leg K 8 c] := by
  simp only [j3, CayleyTrees.curr_three, mass, List.sum_cons, List.sum_nil, add_zero, add_assoc]

end
end PionProjection.HiddenZeros.Eight
