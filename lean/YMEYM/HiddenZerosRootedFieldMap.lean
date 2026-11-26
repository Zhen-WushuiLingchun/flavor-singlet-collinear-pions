import YMEYM.HiddenZerosBase

/-! Functoriality of the frozen table, regularity, source, and zero loci. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

open YMEYM

noncomputable section

variable {K L : Type*} [Field K] [Field L]
variable (φ : K →+* L) (r : ℕ) (s : Fin r → Fin r → K)

private theorem gram_map : (gmat r s).map φ = gmat r (fun a b => φ (s a b)) := by
  have two : φ (2 : K) = (2 : L) := by
    calc
      φ (2 : K) = φ (1 + 1) := congrArg φ (by norm_num)
      _ = 2 := by rw [map_add, map_one, one_add_one_eq_two]
  ext a b
  simp [gmat, map_div₀, two]

private theorem leg_map (a : Fin r) : CayleyFunctorial.mapVec φ (leg K r a) = leg L r a := by
  ext b
  by_cases e : a = b
  · subst b
    simp [CayleyFunctorial.mapVec, leg]
  · simp [CayleyFunctorial.mapVec, leg, Ne.symm e]

private theorem vec_map (w : List (Fin r)) :
    (vec K r w).map (CayleyFunctorial.mapVec φ) = vec L r w := by
  simp only [vec, List.map_map]
  exact List.map_congr_left (fun a _ => leg_map φ r a)

theorem table_map (table : IsTable r s) : IsTable r (fun a b => φ (s a b)) := by
  refine ⟨fun a b => congrArg φ (table.1 a b), fun a => ?_⟩
  simp [table.2]

theorem regular_map (reg : Regular r s) : Regular r (fun a b => φ (s a b)) := by
  intro j hj
  have local_reg := (GramTableDeterminacy256.regularWord_map_iff φ (gmat r s)
    (vec K r (cyc r j))).2 (reg j hj)
  simpa only [gram_map, vec_map, form] using local_reg

theorem form_factor_map : F r (fun a b => φ (s a b)) = φ (F r s) := by
  have src_map : CayleyFunctorial.mapVec φ (src K r) = src L r := by
    ext a
    simp [CayleyFunctorial.mapVec, src]
  simpa only [F, gram_map, src_map, vec_map, form] using
    CayleyFunctorial.treeSum_map φ (gmat r s) (src K r) (vec K r (List.finRange r))

private theorem charge_map (i : Fin r) : charge r (fun a b => φ (s a b)) i = φ (charge r s i) := by
  simp only [charge, map_neg, map_sum]

theorem skinny_map (i : Fin r) (h : Skinny r s i) : Skinny r (fun a b => φ (s a b)) i := by
  refine ⟨?_, fun j neq adj => ?_⟩
  · rw [charge_map, h.1, map_zero]
  · exact (congrArg φ (h.2 j neq adj)).trans (map_zero φ)

theorem rectangle_map (c a : ℕ) (h : Rectangle r s c a) :
    Rectangle r (fun x y => φ (s x y)) c a := by
  constructor
  · intro x hx
    rw [charge_map, h.1 x hx, map_zero]
  · intro x y hx hy
    exact (congrArg φ (h.2 x y hx hy)).trans (map_zero φ)

end
end PionProjection.HiddenZeros
