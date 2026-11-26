import YMEYM.DoubleSoftG1Word
import YMEYM.DoubleSoftG1Algebra

/-! Four families with identical endpoints and a linear relation on first coefficients. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM ChiralSoftRegular CayleyTwoJet CayleyCollinearInterpolation CayleyCollinearDomain
open scoped BigOperators

variable {K ι : Type*} [Field K]
local notation "Vₛ" => ι → PowerSeries K

private theorem familyJet_of_series {τ : Type*} (S : Submodule K (τ → K))
    (A : τ → PowerSeries K) (C : K) (hC : ∀ t, PowerSeries.constantCoeff (A t) = C)
    (hd : (fun t => PowerSeries.coeff 1 (A t)) ∈ S) :
    FamilyJet S (fun t => inclusion (A t)) C := by
  refine ⟨⟨_, hd⟩, fun t => ?_⟩
  simpa only [hC t] using jet_series (A t)

def cornerSlopes : Submodule K (Fin 4 → K) := slopeRelation ![1, -1, -1, 1]

private theorem mem_cornerSlopes {d : Fin 4 → K} :
    d ∈ cornerSlopes ↔ d 0 - d 1 - d 2 + d 3 = 0 := by
  rw [cornerSlopes, mem_slopeRelation]
  simp [Fin.sum_univ_four, sub_eq_add_neg]

/-- Order: original path, first soft axis, second soft axis, fully constant path. -/
def corners (x y z : Vₛ) (h0y : atZero y = atZero x) (h0z : atZero z = atZero x)
    (hd : first y + first z = first x) : Leaf (K := K) cornerSlopes ι where
  series := ![x,y,z,constVec (atZero x)]
  reference := x
  jet i := by
    apply familyJet_of_series
    · intro t
      fin_cases t
      · rfl
      · exact congrFun h0y i
      · exact congrFun h0z i
      · exact congrFun (zero_const (atZero x)) i
    · rw [mem_cornerSlopes]
      change first x i - first y i - first z i + first (constVec (atZero x)) i = 0
      rw [first_const, Pi.zero_apply]
      have h := congrFun hd i
      change first y i + first z i = first x i at h
      rw [← h]
      ring

theorem corner_jet {F : Fin 4 → LaurentSeries K} {C : K}
    (h : FamilyJet cornerSlopes F C) (h₁ : F 1 = 0) (h₂ : F 2 = 0)
    (h₃ : ∃ C', Jet (F 3) C' 0) : Jet (F 0) 0 0 := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨C', hC'⟩ := h₃
  have hz : Jet (0 : LaurentSeries K) (0 : K) 0 := by simpa using jet_constant (0 : K)
  have ht₁ := (hd 1).unique (show Jet (F 1) 0 0 by simpa only [h₁] using hz)
  have ht₂ := (hd 2).unique (show Jet (F 2) 0 0 by simpa only [h₂] using hz)
  have ht₃ := ((hd 3).unique hC').2
  have hn := mem_cornerSlopes.mp d.property
  have h0 : d.val 0 = 0 := by simpa only [ht₁.2, ht₂.2, ht₃, sub_zero, add_zero] using hn
  simpa only [ht₁.1, h0] using hd 0

variable [Fintype ι] [DecidableEq ι]

theorem constantPsi_zeroSlope (G : Matrix ι ι K) (P : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ)
    (D : PositionalDomain G P l M r) :
    ∃ C, Jet (psi G (constVec (atZero l)) (M.map fun x => constVec (atZero x))
      (constVec (atZero r)) 0) C 0 := by
  let S : Submodule K (Unit → K) := ⊥
  let L (x : Vₛ) : Leaf S ι :=
    ⟨fun _ => constVec (atZero x), x, fun i => by
      simpa only [constVec, constant, RingHom.comp_apply] using (FamilyJet.constant S (atZero x i))⟩
  have D' : PositionalDomain G P (L l).reference ((M.map L).map Leaf.reference) (L r).reference := by
    simpa only [L, List.map_map, Function.comp_def, List.map_id'] using D
  obtain ⟨C, d, hd⟩ := psiFamilyJet G P (L l) (M.map L) (L r) (fun _ => 0)
    (fun _ => by simpa using FamilyJet.zero S) D'
  have hzero : d.val = 0 := (Submodule.mem_bot K).1 d.property
  refine ⟨C, ?_⟩
  simpa only [L, List.map_map, Function.comp_def, hzero, Pi.zero_apply] using hd ()

end
end PionProjection.DoubleSoft.G1
