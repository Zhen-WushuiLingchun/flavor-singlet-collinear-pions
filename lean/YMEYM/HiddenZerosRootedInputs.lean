import YMEYM.HiddenZerosBase
import YMEYM.HiddenZerosSourceLocal
import YMEYM.SourceCutCyclic

/-! Put the local source in the actual Dyson–Maleev word rooted at the marked pion. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

noncomputable section

/-- The marked pion is the first letter and lies on a positive leg of the
alternating assignment. This is the full source sum before the re-rooting split. -/
theorem F_eq_marked_dm {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (s : Fin r → Fin r → K) (im : K) (him : im ^ 2 = -1)
    (i : Fin r) (table : IsTable r s) (reg : Regular r s) :
    F r s = dm r s im 0 (vec K r (cyc r i.val)) := by
  have symm : (gmat r s).IsSymm := by
    ext a b
    exact congrArg (· / 2) (table.1 b a)
  have mass (v : Fin r → K) (hv : v ∈ vec K r (cyc r i.val)) :
      form r s v v = 0 := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    simp [form_leg, table.2]
  have local_reg (j : ℕ) (_ : j < (vec K r (cyc r i.val)).length) :
      DiskSource.RegularWord (form r s) ((vec K r (cyc r i.val)).rotate j) := by
    have rotation : (vec K r (cyc r i.val)).rotate j =
        vec K r (cyc r ((i.val + j) % r)) := by
      unfold vec cyc
      rw [← List.map_rotate, List.rotate_rotate]
      have eq := List.rotate_mod (List.finRange r) (i.val+j)
      simpa using congrArg (List.map (leg K r)) eq.symm
    rw [rotation]
    have := i.isLt
    exact reg _ (Nat.mod_lt _ (by omega))
  have fourier := sourceSum_on_proper_channels (gmat r s) im (vec K r (cyc r i.val))
    (src K r) symm him mass local_reg 0 (by decide)
  have hcyc : vec K r (cyc r i.val) = (vec K r (List.finRange r)).rotate i.val := by
    exact List.map_rotate ..
  change ChiralAction.treeSum (form r s) (src K r) (vec K r (List.finRange r)) = _
  rw [← SourceCutCyclic.treeSum_rotate (form r s) (src K r) (vec K r (List.finRange r)) i.val, ← hcyc]
  exact fourier

/-- At four hard legs the source is the five-point polynomial seed.
The vanishing under a zero charge does not need H08 or any field extension. -/
theorem skinnyZero_four_of_charge {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Fin 4 → K) (i : Fin 4) (hz : charge 4 s i = 0) :
    F 4 s = 0 := by
  change ChiralAction.treeSum (form 4 s) (src K 4)
    [leg K 4 0, leg K 4 1, leg K 4 2, leg K 4 3] = 0
  rw [DiskSource.treeSum_four]
  have charge_id (j : Fin 4) : 2 * form 4 s (leg K 4 j) (src K 4) = charge 4 s j := by
    simpa [ChiralAction.tBlock, CayleyTrees.total] using tBlock_leg_eq_charge s j
  simp only [charge_id]
  fin_cases i
  · change charge 4 s 0 = 0 at hz
    simp [hz]
  · change charge 4 s 1 = 0 at hz
    simp [hz]
  · change charge 4 s 2 = 0 at hz
    simp [hz]
  · change charge 4 s 3 = 0 at hz
    simp [hz]

end
end PionProjection.HiddenZeros
