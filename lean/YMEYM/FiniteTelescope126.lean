import YMEYM.PhaseAlgebra126

/-! A finite cut-by-cut summation-by-parts identity. -/
set_option autoImplicit false
namespace YMEYM.ActualBGFolded126
open YMEYM.CayleyRowIdentity

variable {R : Type*} [CommRing R]

def foldL (H : List ℕ → R) (T : List ℕ → List ℕ → R)
    (P I : List ℕ) : R :=
  ((cuts I).map fun c => H (P ++ c.1) * T (P ++ c.1) c.2).sum

def foldR (H : List ℕ → R)
    (RR : List ℕ → ℕ → List ℕ → R) (P I : List ℕ) : R :=
  ((cuts1 I).map fun c =>
    (H (P ++ c.1 ++ [c.2.1]) - H (P ++ c.1)) *
      RR (P ++ c.1) c.2.1 c.2.2).sum

theorem foldL_nil (H : List ℕ → R) (T : List ℕ → List ℕ → R)
    (P : List ℕ) : foldL H T P [] = H P * T P [] := by
  simp [foldL, cuts_nil]

theorem foldR_nil (H : List ℕ → R)
    (RR : List ℕ → ℕ → List ℕ → R) (P : List ℕ) :
    foldR H RR P [] = 0 := by
  simp [foldR, cuts1_nil]

theorem foldL_cons (H : List ℕ → R) (T : List ℕ → List ℕ → R)
    (P I : List ℕ) (x : ℕ) :
    foldL H T P (x :: I) = H P * T P (x :: I) +
      foldL H T (P ++ [x]) I := by
  simp only [foldL, cuts_cons, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.append_nil]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp [List.append_assoc]

theorem foldR_cons (H : List ℕ → R)
    (RR : List ℕ → ℕ → List ℕ → R) (P I : List ℕ) (x : ℕ) :
    foldR H RR P (x :: I) =
      (H (P ++ [x]) - H P) * RR P x I +
        foldR H RR (P ++ [x]) I := by
  simp only [foldR, cuts1_cons, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.append_nil]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp [List.append_assoc]

/-- The interior recurrence, with a carried endpoint term. -/
theorem fold_aux (H : List ℕ → R)
    (T : List ℕ → List ℕ → R)
    (RR : List ℕ → ℕ → List ℕ → R)
    (hmid : ∀ A B : List ℕ, ∀ x y : ℕ,
      (A ++ [x, y] ++ B).Nodup →
      T (A ++ [x]) (y :: B) =
        RR A x (y :: B) - RR (A ++ [x]) y B)
    (htail : ∀ (A : List ℕ) (x : ℕ),
      T (A ++ [x]) [] = RR A x [])
    (A : List ℕ) (x : ℕ) (I : List ℕ)
    (hn : (A ++ [x] ++ I).Nodup) :
    foldL H T (A ++ [x]) I =
      foldR H RR (A ++ [x]) I +
        H (A ++ [x]) * RR A x I := by
  induction I generalizing A x with
  | nil =>
      simp only [foldL_nil, foldR_nil, htail, zero_add]
  | cons y B ih =>
      have hn' : ((A ++ [x]) ++ [y] ++ B).Nodup := by
        simpa [List.append_assoc] using hn
      have hrec := ih (A ++ [x]) y hn'
      rw [foldL_cons, foldR_cons,
        hmid A B x y (by simpa [List.append_assoc] using hn)]
      rw [hrec]
      simp only [List.append_assoc]
      ring

/-- The full finite cut telescope, including both endpoint cuts. -/
theorem finite_fold_telescope (H : List ℕ → R)
    (T : List ℕ → List ℕ → R)
    (RR : List ℕ → ℕ → List ℕ → R)
    (hhead : ∀ (x : ℕ) (I : List ℕ),
      T [] (x :: I) = -RR [] x I)
    (hmid : ∀ A B : List ℕ, ∀ x y : ℕ,
      (A ++ [x, y] ++ B).Nodup →
      T (A ++ [x]) (y :: B) =
        RR A x (y :: B) - RR (A ++ [x]) y B)
    (htail : ∀ (A : List ℕ) (x : ℕ),
      T (A ++ [x]) [] = RR A x [])
    (I : List ℕ) (hI : I.Nodup) (hne : I ≠ []) :
    foldL H T [] I = foldR H RR [] I := by
  cases I with
  | nil => exact (hne rfl).elim
  | cons x B =>
      have hn : ([] ++ [x] ++ B).Nodup := by simpa using hI
      have hrec := fold_aux H T RR hmid htail [] x B hn
      rw [foldL_cons, foldR_cons, hhead, hrec]
      simp only [List.nil_append]
      ring

end YMEYM.ActualBGFolded126
