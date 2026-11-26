import YMEYM.DiskCorrectionInsertionClosed
import YMEYM.DiskCorrectionCollapse
import YMEYM.DiskKernelInverse

/-!
An exact last-column elimination for the actual second-order BG period.
The corrected-current term shortens by one letter; its remainder and the
amputated endpoint boundary use only leading BG currents.  All identities
stay on the off-shell `Regular` domain.  No singular specialization or
polynomial representative is asserted here.
-/
set_option autoImplicit false
namespace YMEYM.DiskPeriodElimination

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskKernelRecursion
open DiskKernelInverse DiskCorrectionInsertionClosed DiskCorrectionCollapse
open DiskContactMass CayleyRowIdentity

variable {K : Type*} [Field K]

/-- The second-order BG current contracted with the positive recursive KLT
kernel, indexed by the actual permutations of the column word. -/
def correctionKLT (s : ℕ → ℕ → K) (β δ : List ℕ) : K :=
  (δ.permutations'.map fun γ => (phi s (1 :: β) (1 :: γ)).2 * Srec s γ δ).sum

/-- The explicit leading-current contact left by the anchored insertion. -/
def contactKLT (s : ℕ → ℕ → K) (x : ℕ) (U D : List ℕ) : K :=
  (D.permutations'.map fun C => rightContact s x (1 :: U) (1 :: C) * Srec s C D).sum

/-- The leading-current boundary obtained by amputating the last disk leg. -/
def boundaryKLT (s : ℕ → ℕ → K) (x : ℕ) (β δ : List ℕ) : K :=
  (δ.permutations'.map fun γ => cubicBoundary s x (1 :: β) (1 :: γ) * Srec s γ δ).sum

/-- Actual corrected-current KLT elimination.  The only corrected current on
the right has a shorter first word.  The contact is an explicit product of
leading currents, not an assumed correction or polynomiality interface. -/
theorem correctionKLT_snoc (s : ℕ → ℕ → K) (U D : List ℕ) (b x : ℕ)
    (hd : (D ++ [x]).Nodup) (h1 : 1 ∉ D ++ [x])
    (hr : Regular s (1 :: (U ++ [b]))) :
    correctionKLT s (U ++ [b]) (D ++ [x]) =
      if b = x then correctionKLT s U D - contactKLT s x U D else 0 := by
  have hx : x ≠ 1 := by
    intro he
    subst x
    exact h1 (by simp)
  unfold correctionKLT
  rw [sum_permutations_snoc]
  have inner : ∀ C ∈ D.permutations',
      ((cuts C).map fun p =>
        (phi s (1 :: (U ++ [b])) (1 :: (p.1 ++ x :: p.2))).2 *
          Srec s (p.1 ++ x :: p.2) (D ++ [x])).sum =
      (if b = x then
        (phi s (1 :: U) (1 :: C)).2 - rightContact s x (1 :: U) (1 :: C)
       else 0) * Srec s C D := by
    intro C hC
    have hCp : C.Perm D := List.mem_permutations'.mp hC
    calc
      _ = ((cuts C).map fun p =>
          ((sp s 1 x + (p.1.map fun i => sp s i x).sum) *
            (phi s (1 :: (U ++ [b])) (1 :: (p.1 ++ x :: p.2))).2) *
            Srec s C D).sum := by
        congr 1
        apply List.map_congr_left
        intro p hpC
        have hpc : (p.1 ++ p.2).Perm D := (mem_cuts.mp hpC) ▸ hCp
        have hin := inserted_perm x hpc
        rw [right_last s p.1 p.2 D x (hin.nodup_iff.mpr hd) hin,
          mem_cuts.mp hpC]
        ring
      _ = (((cuts C).map fun p =>
          (sp s 1 x + (p.1.map fun i => sp s i x).sum) *
            (phi s (1 :: (U ++ [b])) (1 :: (p.1 ++ x :: p.2))).2).sum) *
          Srec s C D := by rw [List.sum_map_mul_right]
      _ = _ := by rw [anchored_correction_insertion s x b U C hx hr]
  have he : ((D.permutations').map fun C =>
      ((cuts C).map fun p =>
        (phi s (1 :: (U ++ [b])) (1 :: (p.1 ++ x :: p.2))).2 *
          Srec s (p.1 ++ x :: p.2) (D ++ [x])).sum).sum =
      ((D.permutations').map fun C =>
        (if b = x then
          (phi s (1 :: U) (1 :: C)).2 - rightContact s x (1 :: U) (1 :: C)
         else 0) * Srec s C D).sum := by
    congr 1
    exact List.map_congr_left inner
  rw [he]
  by_cases hb : b = x
  · simp only [hb, ite_true, sub_mul, CayleyShuffleSplits.sum_map_sub]
    rfl
  · simp [hb]

/-- Amputated disk boundary plus the signed oriented kernel, in the basis
defined by component 029.  This is equality of actual rational expressions. -/
theorem P2BG_eq_correction_sub_boundary (s : ℕ → ℕ → K) (n : ℕ)
    (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    P2BG n s β δ = correctionKLT s β δ - boundaryKLT s (n - 1) β δ := by
  rw [P2BG_boundary s n hn β δ hβ]
  have hpδ : δ.Perm (hardLabels n) := List.mem_permutations'.mp hδ
  have hs := (hpδ.permutations'.map fun γ =>
    ((phi s (1 :: β) (1 :: γ)).2 -
      cubicBoundary s (n - 1) (1 :: β) (1 :: γ)) * Srec s γ δ).sum_eq
  change (((hardLabels n).permutations').map fun γ =>
    ((phi s (1 :: β) (1 :: γ)).2 -
      cubicBoundary s (n - 1) (1 :: β) (1 :: γ)) * Srec s γ δ).sum = _
  rw [← hs]
  simp only [sub_mul, CayleyShuffleSplits.sum_map_sub]
  rfl

/-- All-length last-column elimination for the literal `P2BG = Z2*Smat`.
The shorter corrected current is isolated; every remaining term is built
from the actual leading recursion.  This statement intentionally keeps the
regular off-shell hypothesis and the endpoint remainder visible. -/
theorem P2BG_last_column (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (U D : List ℕ) (b x : ℕ)
    (hβ : U ++ [b] ∈ columns n) (hδ : D ++ [x] ∈ columns n)
    (hr : Regular s (1 :: (U ++ [b]))) :
    P2BG n s (U ++ [b]) (D ++ [x]) =
      (if b = x then correctionKLT s U D - contactKLT s x U D else 0) -
        boundaryKLT s (n - 1) (U ++ [b]) (D ++ [x]) := by
  have hd : (D ++ [x]).Nodup :=
    (List.mem_permutations'.mp hδ).nodup_iff.mpr List.nodup_range'
  have h1 : 1 ∉ D ++ [x] := by
    intro h
    have hh := (List.mem_permutations'.mp hδ).mem_iff.mp h
    have hrange := List.mem_range'_1.mp hh
    omega
  rw [P2BG_eq_correction_sub_boundary s n hn _ _ hβ hδ,
    correctionKLT_snoc s U D b x hd h1 hr]

end YMEYM.DiskPeriodElimination
