import YMEYM.BGCommonDenominator20261008
import Mathlib.Algebra.MvPolynomial.Funext

/-! Field-hom transport of the literal finite BG fuel recursion. The field
inverse (including zero) is transported, never evaluated through a pole. -/
noncomputable section
namespace YMEYM.BGFieldTransport20261008
set_option autoImplicit false
set_option maxHeartbeats 8000000
open DiskPeriodBG ChiralSoftRegular CayleySoftRegular
open MvPolynomial
variable {K L : Type*} [Field K] [Field L]

def pairMap (f : K →+* L) (a : K × K) : L × L := (f a.1,f a.2)

theorem pairMap_sum (f : K →+* L) (l : List (K × K)) :
    pairMap f l.sum = (l.map (pairMap f)).sum := by
  induction l with
  | nil => simp [pairMap]
  | cons a l ih =>
    simp only [List.sum_cons,List.map_cons]
    calc
      pairMap f (a+l.sum) = pairMap f a + pairMap f l.sum := by
        ext <;> simp [pairMap]
      _ = _ := by rw [ih]

theorem sp_map (f : K →+* L) (s : ℕ → ℕ → K) (i j : ℕ) :
    sp (fun a b => f (s a b)) i j = f (sp s i j) := by
  unfold sp
  split <;> rfl

theorem sA_map (f : K →+* L) (s : ℕ → ℕ → K) (A : List ℕ) :
    sA (fun a b => f (s a b)) A = f (sA s A) := by
  induction A with
  | nil => simp [sA]
  | cons a A ih => simp only [sA,map_add,map_list_sum,List.map_map,
      Function.comp_def,sp_map,ih]

theorem kdot_map (f : K →+* L) (s : ℕ → ℕ → K) (A B : List ℕ) :
    kdot (fun a b => f (s a b)) A B = f (kdot s A B) := by
  simp only [kdot,map_list_sum,List.map_map,Function.comp_def,sp_map]

theorem quadPart_map (f : K →+* L) (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quadPart (fun U V => pairMap f (ph U V)) A B = pairMap f (quadPart ph A B) := by
  simp only [quadPart,pairMap_sum,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  congr 1
  apply List.map_congr_left
  intro b _
  simp [pairMap,map_mul,map_sub,map_add]

theorem cubPart_map (f : K →+* L) (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    cubPart (fun a b => f (s a b)) (fun U V => pairMap f (ph U V)) A B =
      f (cubPart s ph A B) := by
  simp only [cubPart,map_list_sum,List.map_map,Function.comp_def,pairMap,
    kdot_map,map_mul,map_add,map_sub]

theorem quartPart_map (f : K →+* L) (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quartPart (fun U V => pairMap f (ph U V)) A B = f (quartPart ph A B) := by
  simp only [quartPart,map_list_sum,List.map_map,Function.comp_def,pairMap,map_mul,map_add,map_sub]

theorem numerAux_map (f : K →+* L) (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    numerAux (fun a b => f (s a b)) (fun U V => pairMap f (ph U V)) A B =
      pairMap f (numerAux s ph A B) := by
  unfold numerAux
  rw [quadPart_map,cubPart_map,quartPart_map]
  simp only [pairMap,map_add]

theorem phiFuel_map (f : K →+* L) (s : ℕ → ℕ → K) (n : ℕ) (A B : List ℕ) :
    phiFuel (fun a b => f (s a b)) n A B = pairMap f (phiFuel s n A B) := by
  induction n generalizing A B with
  | zero => simp [phiFuel,pairMap]
  | succ n ih =>
    have he : phiFuel (fun a b => f (s a b)) n =
        fun U V => pairMap f (phiFuel s n U V) := by funext U V; exact ih U V
    rw [phiFuel,phiFuel]
    split_ifs
    · simp [pairMap]
    · rw [he,numerAux_map,sA_map]
      simp [pairMap]
    · simp [pairMap]

theorem phi_map (f : K →+* L) (s : ℕ → ℕ → K) (A B : List ℕ) :
    phi (fun a b => f (s a b)) A B = pairMap f (phi s A B) := phiFuel_map f s A.length A B

theorem numer_map (f : K →+* L) (s : ℕ → ℕ → K) (A B : List ℕ) :
    numer (fun a b => f (s a b)) A B = pairMap f (numer s A B) := by
  rw [numer,numer]
  have he : phi (fun a b => f (s a b)) = fun U V => pairMap f (phi s U V) := by
    funext U V; exact phi_map f s U V
  rw [he,numerAux_map]

def constantLaurent : ℂ →+* LaurentSeries ℂ :=
  (inclusion (K:=ℂ)).comp PowerSeries.C

theorem constantLaurent_injective : Function.Injective constantLaurent := by
  intro a b he
  have hf : inclusion (PowerSeries.C a) = inclusion (PowerSeries.C b) := he
  have h := HahnSeries.ofPowerSeries_injective hf
  simpa using congrArg PowerSeries.constantCoeff h

theorem polynomial_eq_of_regular_eval {σ : Type*} (P Q D : MvPolynomial σ ℂ)
    (hD : D ≠ 0) (he : ∀ x, eval x D ≠ 0 → eval x P = eval x Q) : P = Q := by
  have hz : (P-Q)*D=0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hd : eval x D=0
    · simp [hd]
    · simp [he x hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hD)

end YMEYM.BGFieldTransport20261008
