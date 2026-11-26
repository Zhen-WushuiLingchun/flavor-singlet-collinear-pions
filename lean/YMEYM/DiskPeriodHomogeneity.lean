import YMEYM.DiskPeriodBG

/-! Homogeneity of the actual BG recursion, not a polynomial-family hypothesis. -/
set_option autoImplicit false
namespace YMEYM.DiskPeriodHomogeneity
open DiskPeriodBG DiskKernelRows
variable {K : Type*} [Field K]
variable (c : K) (hc : c ≠ 0) (s : ℕ → ℕ → K)

def scaleTable : ℕ → ℕ → K := fun i j => c * s i j

theorem sp_scale (i j : ℕ) : sp (scaleTable c s) i j = c * sp s i j := by
  simp only [sp, scaleTable]; split <;> rfl

theorem sA_scale (A : List ℕ) : sA (scaleTable c s) A = c * sA s A := by
  induction A with
  | nil => simp [sA]
  | cons i A ih =>
    simp only [sA, sp_scale, ih, List.sum_map_mul_left, mul_add]

theorem kdot_scale (A B : List ℕ) : kdot (scaleTable c s) A B = c * kdot s A B := by
  simp only [kdot, sp_scale, List.sum_map_mul_left]

include hc in
theorem scale_mul (a b : ℤ) (x y : K) :
    (c ^ a * x) * (c ^ b * y) = c ^ (a+b) * (x*y) := by
  rw [zpow_add₀ hc]; ring

theorem scale_add (a : ℤ) (x y : K) :
    c ^ a * x + c ^ a * y = c ^ a * (x+y) := by ring

theorem scale_sub (a : ℤ) (x y : K) :
    c ^ a * x - c ^ a * y = c ^ a * (x-y) := by ring

def scaledCurrent (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) : K × K :=
  (c ^ (1-(A.length:ℤ)) * (ph A B).1, c ^ (3-(A.length:ℤ)) * (ph A B).2)

theorem fst_list_sum (l : List (K × K)) : l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa using congrArg (x.1 + ·) ih

theorem snd_list_sum (l : List (K × K)) : l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa using congrArg (x.2 + ·) ih

include hc in
theorem quad_scale (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quadPart (scaledCurrent c ph) A B =
      (c ^ (2-(A.length:ℤ)) * (quadPart ph A B).1,
       c ^ (4-(A.length:ℤ)) * (quadPart ph A B).2) := by
  unfold quadPart
  apply Prod.ext
  all_goals
    simp only [fst_list_sum, snd_list_sum, List.map_map, Function.comp_def]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hlen := congrArg List.length (decomp2_spec A a ha).2.2
    simp only [List.length_append] at hlen
    simp only [scaledCurrent, scale_mul c hc]
    have h2 : (1-(a.1.length:ℤ))+(1-(a.2.length:ℤ)) = 2-(A.length:ℤ) := by omega
    have h4 : (1-(a.1.length:ℤ))+(3-(a.2.length:ℤ)) = 4-(A.length:ℤ) := by omega
    have h4' : (3-(a.1.length:ℤ))+(1-(a.2.length:ℤ)) = 4-(A.length:ℤ) := by omega
    simp only [h2,h4,h4']
    ring
include hc in
theorem cub_scale (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    cubPart (scaleTable c s) (scaledCurrent c ph) A B = c ^ (4-(A.length:ℤ)) * cubPart s ph A B := by
  unfold cubPart
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have hlen := congrArg List.length (decomp3_spec ha).2.2.2
  simp only [List.length_append] at hlen
  simp only [scaledCurrent, scale_mul c hc]
  have he : (1-(a.1.length:ℤ))+(1-(a.2.1.length:ℤ))+(1-(a.2.2.length:ℤ)) = 3-(A.length:ℤ) := by omega
  simp only [he]
  simp only [scale_add, scale_sub]
  have hk : ∀ U W, kdot (scaleTable c s) U W = c ^ (1:ℤ) * kdot s U W := by
    intro U W; rw [kdot_scale]; simp
  simp only [hk, scale_mul c hc]
  have he' : (1:ℤ)+(3-(A.length:ℤ)) = 4-(A.length:ℤ) := by omega
  rw [he']
  ring

include hc in
theorem quart_scale (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    quartPart (scaledCurrent c ph) A B = c ^ (4-(A.length:ℤ)) * quartPart ph A B := by
  unfold quartPart
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have hlen := congrArg List.length (decomp4_spec ha).2.2.2.2
  simp only [List.length_append] at hlen
  simp only [scaledCurrent, scale_mul c hc]
  have he : (1-(a.1.length:ℤ))+(1-(a.2.1.length:ℤ))+(1-(a.2.2.1.length:ℤ))+(1-(a.2.2.2.length:ℤ)) = 4-(A.length:ℤ) := by omega
  simp only [he]
  ring

include hc in
theorem numerAux_scale (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    numerAux (scaleTable c s) (scaledCurrent c ph) A B =
      (c ^ (2-(A.length:ℤ)) * (numerAux s ph A B).1,
       c ^ (4-(A.length:ℤ)) * (numerAux s ph A B).2) := by
  simp only [numerAux, quad_scale c hc, cub_scale c hc, quart_scale c hc]
  apply Prod.ext
  · rfl
  · dsimp; ring

include hc in
theorem scale_div (a : ℤ) (x y : K) :
    (c ^ a * x) / (c * y) = c ^ (a-1) * (x/y) := by
  rw [zpow_sub₀ hc]
  simp only [zpow_one]
  rw [mul_div_mul_comm]

include hc in
theorem phiFuel_scale (f : ℕ) (A B : List ℕ) :
    phiFuel (scaleTable c s) f A B = scaledCurrent c (phiFuel s f) A B := by
  induction f generalizing A B with
  | zero => simp [phiFuel, scaledCurrent]
  | succ f ih =>
    rw [phiFuel, scaledCurrent, phiFuel]
    split
    · rename_i hab
      split
      · rename_i h1
        simp [h1]
      · have hfun : phiFuel (scaleTable c s) f = scaledCurrent c (phiFuel s f) := by
          funext U W; exact ih U W
        rw [hfun, numerAux_scale c hc s, sA_scale]
        dsimp
        rw [scale_div c hc, scale_div c hc]
        congr 2 <;> congr 1 <;> omega
    · simp

include hc in
theorem phi_scale (A B : List ℕ) :
    phi (scaleTable c s) A B = scaledCurrent c (phi s) A B :=
  phiFuel_scale c hc s A.length A B

include hc in
theorem numer_scale (A B : List ℕ) :
    numer (scaleTable c s) A B =
      (c ^ (2-(A.length:ℤ)) * (numer s A B).1,
       c ^ (4-(A.length:ℤ)) * (numer s A B).2) := by
  have hfun : phi (scaleTable c s) = scaledCurrent c (phi s) := by
    funext U W; exact phi_scale c hc s U W
  simp only [numer, hfun, numerAux_scale c hc]

theorem SrecAux_scale (A B : List ℕ) :
    SrecAux (scaleTable c s) A B = c ^ A.length * SrecAux s A B := by
  induction A generalizing B with
  | nil => simp [SrecAux]
  | cons j A ih =>
    simp only [SrecAux]
    split
    · simp only [sp_scale, List.sum_map_mul_left, ih, List.length_cons, pow_succ]
      ring
    · simp

theorem Smat_scale (n : ℕ) (A B : List ℕ) :
    Smat n (scaleTable c s) A B = c ^ A.length * Smat n s A B := by
  simp only [Smat, Srec, SrecAux_scale, List.length_reverse]
  ring

include hc in
theorem Z2_scale (n : ℕ) (A B : List ℕ) :
    Z2 n (scaleTable c s) A B = c ^ (2-(A.length:ℤ)) * Z2 n s A B := by
  simp only [Z2, numer_scale c hc, List.length_cons, List.length_append,
    List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  congr 2; ring

include hc in
theorem P2BG_scale (n : ℕ) (A B : List ℕ)
    (hA : A.length = n-3) :
    P2BG n (scaleTable c s) A B = c ^ 2 * P2BG n s A B := by
  rw [P2BG, P2BG, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro W hW
  have hWlen : W.length = A.length := by
    have hp := List.mem_permutations'.mp hW
    have hl := hp.length_eq
    simp only [hardLabels, List.length_range'] at hl
    omega
  rw [Z2_scale c hc, Smat_scale, hWlen]
  have he : (2-(A.length:ℤ))+(A.length:ℤ) = 2 := by omega
  have hpow : c ^ A.length = c ^ (A.length:ℤ) := (zpow_natCast c A.length).symm
  rw [hpow, scale_mul c hc, he]
  simp

include hc in
theorem Z0_scale (n : ℕ) (A B : List ℕ) :
    Z0 n (scaleTable c s) A B = c ^ (-(A.length:ℤ)) * Z0 n s A B := by
  simp only [Z0, numer_scale c hc, List.length_cons, List.length_append,
    List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  congr 2; ring

include hc in
theorem ZS_scale (n : ℕ) (A B : List ℕ) (hA : A.length = n-3) :
    ZS n (scaleTable c s) A B = ZS n s A B := by
  rw [ZS, ZS]
  apply congrArg List.sum
  apply List.map_congr_left
  intro W hW
  have hWlen : W.length = A.length := by
    have hl := (List.mem_permutations'.mp hW).length_eq
    simp only [hardLabels, List.length_range'] at hl
    omega
  rw [Z0_scale c hc, Smat_scale, hWlen]
  have hpow : c ^ A.length = c ^ (A.length:ℤ) := (zpow_natCast c A.length).symm
  rw [hpow, scale_mul c hc]
  simp

end YMEYM.DiskPeriodHomogeneity
