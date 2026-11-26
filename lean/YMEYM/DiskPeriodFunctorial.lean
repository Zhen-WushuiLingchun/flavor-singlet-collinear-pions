import YMEYM.DiskPeriodHomogeneity

/-! Field embeddings commute with the actual BG recursion. This is not
substitution into a rational function at a singular point. -/
set_option autoImplicit false
namespace YMEYM.DiskPeriodFunctorial
open DiskPeriodBG DiskPeriodHomogeneity DiskKernelRows
variable {K L : Type*} [Field K] [Field L]
variable (f : K →+* L) (s : ℕ → ℕ → K)

def mapTable : ℕ → ℕ → L := fun i j => f (s i j)
def mapCurrent (ph : List ℕ → List ℕ → K × K) : List ℕ → List ℕ → L × L :=
  fun A B => (f (ph A B).1, f (ph A B).2)

theorem sp_map (i j : ℕ) : sp (mapTable f s) i j = f (sp s i j) := by
  simp only [sp, mapTable]; split <;> rfl

theorem sA_map (A : List ℕ) : sA (mapTable f s) A = f (sA s A) := by
  induction A with
  | nil => simp [sA]
  | cons i A ih => simp only [sA, sp_map, ih, map_add, map_list_sum, List.map_map, Function.comp_def]

theorem kdot_map (A B : List ℕ) : kdot (mapTable f s) A B = f (kdot s A B) := by
  simp only [kdot, sp_map, map_list_sum, List.map_map, Function.comp_def]

theorem numerAux_map (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    numerAux (mapTable f s) (mapCurrent f ph) A B =
      (f (numerAux s ph A B).1, f (numerAux s ph A B).2) := by
  apply Prod.ext
  all_goals
    simp only [numerAux, quadPart, cubPart, quartPart, mapCurrent, fst_list_sum,
      snd_list_sum, map_list_sum, List.map_map, Function.comp_def,
      map_add, map_sub, map_mul, kdot_map]

theorem phiFuel_map (n : ℕ) (A B : List ℕ) :
    phiFuel (mapTable f s) n A B = mapCurrent f (phiFuel s n) A B := by
  induction n generalizing A B with
  | zero => simp [phiFuel, mapCurrent]
  | succ n ih =>
    rw [phiFuel, mapCurrent, phiFuel]
    split
    · split
      · simp
      · have hfun : phiFuel (mapTable f s) n = mapCurrent f (phiFuel s n) := by
          funext U W; exact ih U W
        rw [hfun, numerAux_map, sA_map]
        simp only [map_div₀]
    · simp

theorem phi_map (A B : List ℕ) :
    phi (mapTable f s) A B = mapCurrent f (phi s) A B :=
  phiFuel_map f s A.length A B

theorem numer_map (A B : List ℕ) :
    numer (mapTable f s) A B = (f (numer s A B).1, f (numer s A B).2) := by
  have hfun : phi (mapTable f s) = mapCurrent f (phi s) := by
    funext U W; exact phi_map f s U W
  simp only [numer, hfun, numerAux_map]

theorem SrecAux_map (A B : List ℕ) : SrecAux (mapTable f s) A B = f (SrecAux s A B) := by
  induction A generalizing B with
  | nil => simp [SrecAux]
  | cons j A ih =>
    simp only [SrecAux]
    split
    · simp only [sp_map, ih, map_mul, map_add, map_list_sum, List.map_map, Function.comp_def]
    · simp

theorem P2BG_map (n : ℕ) (A B : List ℕ) : P2BG n (mapTable f s) A B = f (P2BG n s A B) := by
  simp only [P2BG, Z2, numer_map, Smat, Srec, SrecAux_map,
    map_list_sum, List.map_map, Function.comp_def, map_mul, map_neg]

end YMEYM.DiskPeriodFunctorial
