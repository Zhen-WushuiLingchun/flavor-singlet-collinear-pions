import YMEYM.DiskPionCommonPath
import YMEYM.DiskShiftFamily

/-! The actual canonical rows on the common pion path. -/
set_option autoImplicit false
namespace YMEYM.DiskPionWeights
noncomputable section
open CayleyTrees CayleyGramWords CayleyConservingPath DiskPionCommonPath CayleySoftRegular

def endpointParent (L : ℕ) : Fin L → ℚ :=
  ConservingParentPairing.endpointParent (basePoint (ι:=Fin L))

def tag (L a : ℕ) : Option (Label (Fin L)) :=
  if 1 ≤ a ∧ a ≤ L+3-2 then some (label L a)
  else if a = L+3-1 ∨ a = L+3 then some Label.half else none

def lifted (L : ℕ) : Option (Label (Fin L)) → Option (Fin L) → LaurentSeries ℚ
  | none => 0
  | some a => momentum a
def lowered (L : ℕ) : Option (Label (Fin L)) → Fin L → ℚ
  | none => 0
  | some a => leaf a

theorem leg_path (L a : ℕ) :
    DiskSource.endpointLegN (LaurentSeries ℚ) (path L) parent (L+3) a = lifted L (tag L a) := by
  simp only [DiskSource.endpointLegN,tag]
  split_ifs <;> rfl

theorem leg_endpoint (L a : ℕ) :
    DiskSource.endpointLegN ℚ (endpoint L) (endpointParent L) (L+3) a = lowered L (tag L a) := by
  simp only [DiskSource.endpointLegN,tag]
  split_ifs
  · rfl
  · exact (half_endpoint (ι:=Fin L)).symm
  · rfl

theorem pair (L : ℕ) (i j : Fin L) (a b : Option (Label (Fin L))) :
    CayleySoftRegular.Specializes (metric i j (lifted L a) (lifted L b))
      (CayleyGramFamily.metric i j (lowered L a) (lowered L b)) := by
  cases a <;> cases b
  · simpa [lifted,lowered] using (specializes_zero (K:=ℚ))
  · simpa [lifted,lowered] using (specializes_zero (K:=ℚ))
  · simpa [lifted,lowered] using (specializes_zero (K:=ℚ))
  · exact pair_specializes i j _ _

theorem mandelstam_limit (L : ℕ) (i j : Fin L) (a b : ℕ) :
    CayleySoftRegular.Specializes (DiskSource.mandelstam (metric i j) (path L) parent (L+3) a b)
      (DiskSource.mandelstam (CayleyGramFamily.metric i j) (endpoint L) (endpointParent L) (L+3) a b) := by
  simp only [DiskSource.mandelstam,leg_path,leg_endpoint]
  exact specializes_mul DiskShiftFamily.specializes_two (pair L i j _ _)

theorem K1_limit (L : ℕ) (i j : Fin L) (r : List ℕ) :
    CayleySoftRegular.Specializes
      (DiskKernelRows.K1row (L+3) (DiskSource.mandelstam (metric i j) (path L) parent (L+3)) r)
      (DiskKernelRows.K1row (L+3)
        (DiskSource.mandelstam (CayleyGramFamily.metric i j) (endpoint L) (endpointParent L) (L+3)) r) :=
  DiskShiftFamily.K1row_specializes _ _ _ (mandelstam_limit L i j) r

theorem K3_limit (L : ℕ) (i j : Fin L) (r : List ℕ) :
    CayleySoftRegular.Specializes
      (DiskKernelRows.K3row (L+3) (DiskSource.mandelstam (metric i j) (path L) parent (L+3)) r)
      (DiskKernelRows.K3row (L+3)
        (DiskSource.mandelstam (CayleyGramFamily.metric i j) (endpoint L) (endpointParent L) (L+3)) r) :=
  DiskShiftFamily.K3row_specializes _ _ _ (mandelstam_limit L i j) r

end
end YMEYM.DiskPionWeights
