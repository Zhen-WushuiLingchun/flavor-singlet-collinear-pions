import YMEYM.HardCutRowReduction234
import YMEYM.ActualPeriodRegular138
import YMEYM.ActualPeriodReconstruction137
import YMEYM.DiskAmputatedSine085
import YMEYM.DiskTwoCurrentLinear

/-!
# 240 — the T-domain factorisation (234 `TDomainFactorisation`, Task N N2(b)) for `|T| = 3`

Target Z1: 234 `TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 s₀ a₁ a₂ a₃) c` at the actual cut
table `s₀ = s0 G q Q n`, for every contracted word `c`. **Z1 is proved here for every duplicate-free
three-letter block of hard labels** (`tDomainFactorisation_three`): interior (`1 ∉ T`) and anchored
(`1 ∈ T`) blocks, cyclic segments included, under `4 ≤ n`, a symmetric metric, null hard legs and
the endpoint cut `B₀(K_T, K_T) = 0` (or the literal 229 series cut,
`tDomainFactorisation_three_of_series_cut`). No genericity hypothesis is used, and the support
hypothesis `K₁(col c' σ) ≠ 0` of the 234 `Prop` is not used.

* Part I (namespace `BlockAlgebra`): the block algebra of the explicit 081 recursion.
* Part II (this namespace): A–D as at the first checkpoint (the table-language objects and the
  named `Prop` `TDomainTableFactorisation`, the dictionary, the formal obstruction that 137/138 are
  inapplicable at the cut, the reduction `TDomainFactorisation ↔ TDomainTableFactorisation`); E–F the
  081 bridge `actualPeriod K n s β δ = Pv (sp s) (n - 1) β δ`; G the lower letter map `lowG`; H–J
  the row identities `interior_row`, `anchored_row`, `tableFactorisation_three`, Z1, and the
  234 T3 corollary `nonCyclicCutVanishing_three_of_rows` (what remains of D2 at `|T| = 3`).

Only `|T| = 3` is treated (Z2 for general odd `|T|` and Z4 are not attempted). Theorem 1 remains
OPEN. Author-side development, not accepted. No paper statement is proved.
-/

set_option autoImplicit false

namespace YMEYM.TDomainFactorisation240.BlockAlgebra

/-! ## Part I. Block algebra of the explicit 081 recursion (namespace `BlockAlgebra`)

Pure commutative-ring algebra of the division-free 079/081 recursion (`linearRec`, the first-word
boundary sum `Bv`, the common-suffix correction `Cv`, the period `Pv = Cv - Bv`). No kinematics, no
genericity and no BG residue appears. For a symmetric table `t` on the cut hyperplane of a
three-letter block, the `nb`-weighted sum of the period over the fillings of the block in the column
word factorises through the collapsed table `ctab`, up to the diagonal term: `P_fact` (block away
from the anchor, six fillings) and `AP` (block containing the anchor `1`, two fillings). -/

noncomputable section

open DiskTwoCurrentLinear DiskEndpointOperator DiskShufflePrimitive DiskWordConvolution

variable {K : Type*} [CommRing K]

/-! ### A. The explicit recursion -/

/-- Sum over the splits `β = U ++ V` with `V ≠ []`. -/
def splitSum : (List ℕ → List ℕ → K) → List ℕ → K
  | _, [] => 0
  | f, a :: β => f [] (a :: β) + splitSum (fun U V => f (a :: U) V) β

/-- The pair sum `Σ_{i ∈ V} t i y`. -/
def kd (t : ℕ → ℕ → K) (y : ℕ) (V : List ℕ) : K := (V.map fun i => t i y).sum

/-- The first-word boundary sum (081 `DiskBoundaryRepresentative.representative`). -/
def Bv (t : ℕ → ℕ → K) (y : ℕ) (β δ : List ℕ) : K :=
  splitSum (fun U V => kd t y V * linearRec t U V δ) β

/-- The common-suffix correction (081 `DiskCorrectionRepresentative.aux`). -/
def Caux (t : ℕ → ℕ → K) : List ℕ → List ℕ → K
  | _, [] => 0
  | β, x :: D =>
      match β.reverse with
      | [] => 0
      | b :: R => if b = x then Caux t R.reverse D - Bv t x R.reverse D.reverse else 0

/-- The correction (081 `DiskCorrectionRepresentative.representative`). -/
def Cv (t : ℕ → ℕ → K) (β δ : List ℕ) : K := Caux t β δ.reverse

/-- The period (081 `DiskActualPeriodRepresentative.representative`, `e = n - 1`). -/
def Pv (t : ℕ → ℕ → K) (e : ℕ) (β δ : List ℕ) : K := Cv t β δ - Bv t e β δ

theorem splitSum_nil (f : List ℕ → List ℕ → K) : splitSum f [] = 0 := rfl

theorem splitSum_cons (f : List ℕ → List ℕ → K) (a : ℕ) (β : List ℕ) :
    splitSum f (a :: β) = f [] (a :: β) + splitSum (fun U V => f (a :: U) V) β := rfl

theorem splitSum_append (X Y : List ℕ) : ∀ f : List ℕ → List ℕ → K,
    splitSum f (X ++ Y) =
      splitSum (fun U V => f U (V ++ Y)) X + splitSum (fun U V => f (X ++ U) V) Y := by
  induction X with
  | nil => intro f; simp [splitSum_nil]
  | cons a X ih =>
    intro f
    rw [List.cons_append, splitSum_cons, ih, splitSum_cons]
    simp only [List.cons_append]
    ring

theorem splitSum_map (g : ℕ → ℕ) (X : List ℕ) : ∀ f : List ℕ → List ℕ → K,
    splitSum f (X.map g) = splitSum (fun U V => f (U.map g) (V.map g)) X := by
  induction X with
  | nil => intro f; rfl
  | cons a X ih =>
    intro f
    rw [List.map_cons, splitSum_cons, ih, splitSum_cons]
    simp only [List.map_cons, List.map_nil]

theorem splitSum_congr (X : List ℕ) : ∀ f f' : List ℕ → List ℕ → K,
    (∀ U V, U ++ V = X → V ≠ [] → f U V = f' U V) → splitSum f X = splitSum f' X := by
  induction X with
  | nil => intro f f' _; rfl
  | cons a X ih =>
    intro f f' h
    rw [splitSum_cons, splitSum_cons, h [] (a :: X) rfl (List.cons_ne_nil _ _)]
    congr 1
    exact ih _ _ fun U V hUV hV => h (a :: U) V (by rw [List.cons_append, hUV]) hV

theorem splitSum_add (X : List ℕ) : ∀ f f' : List ℕ → List ℕ → K,
    splitSum (fun U V => f U V + f' U V) X = splitSum f X + splitSum f' X := by
  induction X with
  | nil => intro f f'; simp [splitSum_nil]
  | cons a X ih =>
    intro f f'
    rw [splitSum_cons, splitSum_cons, splitSum_cons, ih (fun U V => f (a :: U) V)
      (fun U V => f' (a :: U) V)]
    ring

theorem splitSum_mul (c : K) (X : List ℕ) : ∀ f : List ℕ → List ℕ → K,
    splitSum (fun U V => c * f U V) X = c * splitSum f X := by
  induction X with
  | nil => intro f; simp [splitSum_nil]
  | cons a X ih =>
    intro f
    rw [splitSum_cons, splitSum_cons, ih (fun U V => f (a :: U) V)]
    ring

theorem splitSum_zero (X : List ℕ) : splitSum (fun _ _ => (0 : K)) X = 0 := by
  have h := splitSum_mul (0 : K) X (fun _ _ => (0 : K))
  simpa using h

theorem kd_append (t : ℕ → ℕ → K) (y : ℕ) (A B : List ℕ) :
    kd t y (A ++ B) = kd t y A + kd t y B := by
  simp [kd, List.map_append, List.sum_append]

theorem kd_cons (t : ℕ → ℕ → K) (y a : ℕ) (A : List ℕ) :
    kd t y (a :: A) = t a y + kd t y A := by
  simp [kd]

theorem kd_nil (t : ℕ → ℕ → K) (y : ℕ) : kd t y [] = 0 := by
  simp [kd]

theorem Cv_nil_col (t : ℕ → ℕ → K) (β : List ℕ) : Cv t β [] = 0 := by
  simp [Cv, Caux]

theorem Cv_nil_row (t : ℕ → ℕ → K) (δ : List ℕ) : Cv t [] δ = 0 := by
  cases δ using List.reverseRecOn with
  | nil => simp [Cv, Caux]
  | append_singleton D x => simp [Cv, Caux]

theorem Cv_snoc (t : ℕ → ℕ → K) (U D : List ℕ) (b x : ℕ) :
    Cv t (U ++ [b]) (D ++ [x]) = if b = x then Cv t U D - Bv t x U D else 0 := by
  simp [Cv, Caux, List.reverse_append]

/-! ### B. The explicit last-letter recursion of `linearRec` -/

/-- The weight of the singleton source term. -/
def wt (t : ℕ → ℕ → K) (x : ℕ) (U : List ℕ) : K := ((1 :: U).map (t x)).sum

theorem L_snoc (t : ℕ → ℕ → K) (U V D : List ℕ) (x : ℕ) :
    linearRec t U V (D ++ [x]) =
      (if U.getLast? = some x then linearRec t U.dropLast V D else 0) +
      (if V.getLast? = some x then linearRec t U V.dropLast D else 0) -
      (if V.head? = some x then linearRec t U V.tail D else 0) +
      (if V = [x] ∧ U = D then wt t x U else 0) := by
  rw [linearRec_snoc]
  have h1 : convolution (fun W => linearRec t W V D) (letter x) U =
      (if U.getLast? = some x then linearRec t U.dropLast V D else 0) := by
    cases U using List.reverseRecOn with
    | nil => simp [convolution_nil, letter]
    | append_singleton U a =>
      rw [convolution_letter_right]
      simp
  have h2 : endpoint x (fun W => linearRec t U W D) V =
      (if V.getLast? = some x then linearRec t U V.dropLast D else 0) -
      (if V.head? = some x then linearRec t U V.tail D else 0) := by
    unfold endpoint
    congr 1
    · cases V using List.reverseRecOn with
      | nil => simp [convolution_nil, letter]
      | append_singleton V a =>
        rw [convolution_letter_right]
        simp
    · cases V with
      | nil => simp [convolution_nil, letter]
      | cons a V =>
        rw [convolution_letter_left]
        simp
  have h3 : ((1 :: U).map (t x)).sum * letter x V * (if U = D then 1 else 0) =
      (if V = [x] ∧ U = D then wt t x U else 0) := by
    unfold letter wt
    by_cases hV : V = [x] <;> by_cases hU : U = D <;> simp [hV, hU]
  rw [h1, h2, h3]
  ring

theorem L_nil_V (t : ℕ → ℕ → K) (D : List ℕ) : ∀ U : List ℕ, linearRec t U [] D = 0 := by
  induction D using List.reverseRecOn with
  | nil => intro U; rfl
  | append_singleton D x ih =>
    intro U
    rw [L_snoc]
    simp [ih]

theorem gl_cons_snoc (b a : ℕ) (W : List ℕ) : (b :: (W ++ [a])).getLast? = some a := by
  rw [← List.cons_append]
  exact List.getLast?_concat

theorem dl_cons_snoc (b a : ℕ) (W : List ℕ) : (b :: (W ++ [a])).dropLast = b :: W := by
  rw [← List.cons_append, List.dropLast_concat]

theorem getLast_ne_of_not_mem {r : ℕ} {V : List ℕ} (h : r ∉ V) : V.getLast? ≠ some r :=
  fun e => h (List.mem_of_getLast? e)

theorem head_ne_of_not_mem {r : ℕ} {V : List ℕ} (h : r ∉ V) : V.head? ≠ some r :=
  fun e => h (List.mem_of_head? e)

theorem single_ne_of_not_mem {r : ℕ} {V : List ℕ} (h : r ∉ V) : V ≠ [r] := by
  rintro rfl
  exact h List.mem_cons_self

theorem peel_zero (t : ℕ → ℕ → K) {U V D : List ℕ} {r : ℕ} (hU : U.getLast? ≠ some r)
    (hV1 : V.getLast? ≠ some r) (hV2 : V.head? ≠ some r) (hV3 : V ≠ [r]) :
    linearRec t U V (D ++ [r]) = 0 := by
  rw [L_snoc]
  simp [hU, hV1, hV2, hV3]

theorem peel_U (t : ℕ → ℕ → K) (U V D : List ℕ) (a r : ℕ) (hr : r ∉ V) :
    linearRec t (U ++ [a]) V (D ++ [r]) = if a = r then linearRec t U V D else 0 := by
  rw [L_snoc]
  simp [getLast_ne_of_not_mem hr, head_ne_of_not_mem hr, single_ne_of_not_mem hr]

theorem peel_Vr (t : ℕ → ℕ → K) (U V D : List ℕ) (a r : ℕ) (hU : U.getLast? ≠ some r)
    (hV : V.head? ≠ some r) (hne : V ≠ []) :
    linearRec t U (V ++ [a]) (D ++ [r]) = if a = r then linearRec t U V D else 0 := by
  rw [L_snoc]
  obtain ⟨b, W, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons] at hV
  simp [hU, hV, gl_cons_snoc, dl_cons_snoc]

theorem peel_Vl (t : ℕ → ℕ → K) (U V D : List ℕ) (a r : ℕ) (hU : U.getLast? ≠ some r)
    (hV : V.getLast? ≠ some r) (hne : V ≠ []) :
    linearRec t U (a :: V) (D ++ [r]) = -(if a = r then linearRec t U V D else 0) := by
  rw [L_snoc]
  obtain ⟨W, b, rfl⟩ : ∃ W b, V = W ++ [b] :=
    ⟨V.dropLast, V.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  simp only [List.getLast?_concat, Option.some.injEq] at hV
  simp [hU, hV, gl_cons_snoc, dl_cons_snoc]

theorem peel_V2 (t : ℕ → ℕ → K) (U M D : List ℕ) (a b r : ℕ) (hU : U.getLast? ≠ some r) :
    linearRec t U (a :: (M ++ [b])) (D ++ [r]) =
      (if b = r then linearRec t U (a :: M) D else 0) -
        (if a = r then linearRec t U (M ++ [b]) D else 0) := by
  rw [L_snoc]
  simp [hU, gl_cons_snoc, dl_cons_snoc]

theorem peel_V1 (t : ℕ → ℕ → K) (U D : List ℕ) (a r : ℕ) (hU : U.getLast? ≠ some r) :
    linearRec t U [a] (D ++ [r]) = if a = r ∧ U = D then wt t r U else 0 := by
  rw [L_snoc]
  simp [hU, L_nil_V]

theorem peel_UVl (t : ℕ → ℕ → K) (U V D : List ℕ) (a b r : ℕ) (hV : V.getLast? ≠ some r)
    (hne : V ≠ []) :
    linearRec t (U ++ [a]) (b :: V) (D ++ [r]) =
      (if a = r then linearRec t U (b :: V) D else 0) -
        (if b = r then linearRec t (U ++ [a]) V D else 0) := by
  rw [L_snoc]
  obtain ⟨W, c, rfl⟩ : ∃ W c, V = W ++ [c] :=
    ⟨V.dropLast, V.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  simp only [List.getLast?_concat, Option.some.injEq] at hV
  simp [hV, gl_cons_snoc, dl_cons_snoc]

theorem peel_UV2 (t : ℕ → ℕ → K) (U M D : List ℕ) (a b c r : ℕ) :
    linearRec t (U ++ [a]) (b :: (M ++ [c])) (D ++ [r]) =
      (if a = r then linearRec t U (b :: (M ++ [c])) D else 0) +
        (if c = r then linearRec t (U ++ [a]) (b :: M) D else 0) -
        (if b = r then linearRec t (U ++ [a]) (M ++ [c]) D else 0) := by
  rw [L_snoc]
  simp [gl_cons_snoc, dl_cons_snoc]

theorem peel_UV1 (t : ℕ → ℕ → K) (U D : List ℕ) (a b r : ℕ) :
    linearRec t (U ++ [a]) [b] (D ++ [r]) =
      (if a = r then linearRec t U [b] D else 0) +
        (if b = r ∧ U ++ [a] = D then wt t r (U ++ [a]) else 0) := by
  rw [L_snoc]
  simp [L_nil_V]

/-! ### C. The six fillings of a three-letter block -/

/-- The block numerator weight `-t τ₀ τ₂` (240 `blockNumer3` at `t = sp s`). -/
def nb (t : ℕ → ℕ → K) (τ : List ℕ) : K := -t (τ.getD 0 0) (τ.getD 2 0)

/-- The weighted sum over the six fillings `τ` of the block `{x, y, z}`. -/
def S6 (t : ℕ → ℕ → K) (x y z : ℕ) (F : List ℕ → K) : K :=
  ([x, y, z].permutations'.map fun τ => F τ * nb t τ).sum

theorem S6_eq (t : ℕ → ℕ → K) (x y z : ℕ) (F : List ℕ → K) :
    S6 t x y z F =
      F [x, y, z] * -t x z + F [y, x, z] * -t y z + F [y, z, x] * -t y x +
        F [x, z, y] * -t x y + F [z, x, y] * -t z y + F [z, y, x] * -t z x := by
  simp [S6, nb, List.permutations', List.permutations'Aux]
  ring

theorem S6_add (t : ℕ → ℕ → K) (x y z : ℕ) (F G : List ℕ → K) :
    S6 t x y z (fun τ => F τ + G τ) = S6 t x y z F + S6 t x y z G := by
  simp only [S6_eq]
  ring

theorem S6_sub (t : ℕ → ℕ → K) (x y z : ℕ) (F G : List ℕ → K) :
    S6 t x y z (fun τ => F τ - G τ) = S6 t x y z F - S6 t x y z G := by
  simp only [S6_eq]
  ring

theorem S6_mul (t : ℕ → ℕ → K) (x y z : ℕ) (c : K) (F : List ℕ → K) :
    S6 t x y z (fun τ => c * F τ) = c * S6 t x y z F := by
  simp only [S6_eq]
  ring

theorem S6_ite (t : ℕ → ℕ → K) (x y z : ℕ) (P : Prop) [Decidable P] (F : List ℕ → K) :
    S6 t x y z (fun τ => if P then F τ else 0) = if P then S6 t x y z F else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false, S6_eq]
    ring

theorem S6_const (t : ℕ → ℕ → K) (x y z : ℕ) (hts : ∀ a b, t a b = t b a)
    (htT : t x y + t x z + t y z = 0) (c : K) : S6 t x y z (fun _ => c) = 0 := by
  rw [S6_eq, hts y x, hts z y, hts z x]
  linear_combination (-2 * c) * htT

theorem S6_splitSum (t : ℕ → ℕ → K) (x y z : ℕ) (X : List ℕ) :
    ∀ F : List ℕ → List ℕ → List ℕ → K,
      S6 t x y z (fun τ => splitSum (F τ) X) = splitSum (fun U V => S6 t x y z fun τ => F τ U V) X := by
  induction X with
  | nil => intro F; simp only [splitSum_nil, S6_eq]; ring
  | cons a X ih =>
    intro F
    simp only [splitSum_cons]
    rw [S6_add, ih (fun τ U V => F τ (a :: U) V)]


/-! ### D. Block expansion and the collapsed table -/

/-- The expansion of one lower letter: the block `σ` at the marker `κ`, `[g i]` elsewhere. -/
def ex (g : ℕ → ℕ) (κ : ℕ) (σ : List ℕ) (i : ℕ) : List ℕ := if i = κ then σ else [g i]

/-- The expansion of a lower word. -/
def E (g : ℕ → ℕ) (κ : ℕ) (σ W : List ℕ) : List ℕ := W.flatMap (ex g κ σ)

/-- The collapsed table: `Σ_{u ∈ ex i} Σ_{v ∈ ex j} t u v`. -/
def ctab (t : ℕ → ℕ → K) (g : ℕ → ℕ) (κ : ℕ) (σ : List ℕ) (i j : ℕ) : K :=
  ((ex g κ σ i).map fun u => ((ex g κ σ j).map fun v => t u v).sum).sum

/-- The letter map `g` is injective off the marker `κ`, avoids the block letters there,
and fixes the anchor `1 ≠ κ`. -/
structure Good (g : ℕ → ℕ) (κ x y z : ℕ) : Prop where
  one : g 1 = 1
  one_ne : 1 ≠ κ
  inj : ∀ i j, i ≠ κ → j ≠ κ → g i = g j → i = j
  nx : ∀ i, i ≠ κ → g i ≠ x
  ny : ∀ i, i ≠ κ → g i ≠ y
  nz : ∀ i, i ≠ κ → g i ≠ z

section
variable {g : ℕ → ℕ} {κ : ℕ} {σ : List ℕ}

theorem E_nil : E g κ σ [] = [] := rfl

theorem E_cons (a : ℕ) (W : List ℕ) : E g κ σ (a :: W) = ex g κ σ a ++ E g κ σ W := by
  simp [E]

theorem E_append (A B : List ℕ) : E g κ σ (A ++ B) = E g κ σ A ++ E g κ σ B := by
  simp [E]

theorem E_cons_ne {a : ℕ} (ha : a ≠ κ) (W : List ℕ) : E g κ σ (a :: W) = g a :: E g κ σ W := by
  simp [E, ex, ha]

theorem E_cons_k (W : List ℕ) : E g κ σ (κ :: W) = σ ++ E g κ σ W := by
  simp [E, ex]

theorem E_snoc_ne {a : ℕ} (ha : a ≠ κ) (W : List ℕ) : E g κ σ (W ++ [a]) = E g κ σ W ++ [g a] := by
  simp [E, ex, ha]

theorem E_snoc_k (W : List ℕ) : E g κ σ (W ++ [κ]) = E g κ σ W ++ σ := by
  simp [E, ex]

theorem E_free {W : List ℕ} (h : κ ∉ W) : E g κ σ W = W.map g := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have ha : a ≠ κ := fun e => h (e ▸ List.mem_cons_self)
    rw [E_cons_ne ha, ih (fun hm => h (List.mem_cons_of_mem _ hm)), List.map_cons]

theorem E_eq_nil_iff (hσ : σ ≠ []) {W : List ℕ} : E g κ σ W = [] ↔ W = [] := by
  cases W with
  | nil => simp [E]
  | cons a W =>
    simp only [E_cons, List.append_eq_nil_iff, reduceCtorEq, iff_false, not_and]
    intro h
    unfold ex at h
    split_ifs at h <;> simp_all

end

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

namespace Good

theorem ne_block (G : Good g κ x y z) {i : ℕ} (hi : i ≠ κ) : g i ∉ [x, y, z] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨G.nx i hi, G.ny i hi, G.nz i hi⟩


theorem free_block (G : Good g κ x y z) {W : List ℕ} (hW : κ ∉ W) {r : ℕ}
    (hr : r ∈ [x, y, z]) : r ∉ W.map g := by
  intro h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact G.ne_block (fun e => hW (e ▸ ha)) hr


theorem map_inj (G : Good g κ x y z) {A B : List ℕ} (hA : κ ∉ A) (hB : κ ∉ B) :
    A.map g = B.map g ↔ A = B := by
  constructor
  · intro h
    induction A generalizing B with
    | nil => cases B with
      | nil => rfl
      | cons b B => simp at h
    | cons a A ih =>
      cases B with
      | nil => simp at h
      | cons b B =>
        simp only [List.map_cons, List.cons.injEq] at h
        have ha : a ≠ κ := fun e => hA (e ▸ List.mem_cons_self)
        have hb : b ≠ κ := fun e => hB (e ▸ List.mem_cons_self)
        rw [G.inj a b ha hb h.1, ih (fun m => hA (List.mem_cons_of_mem _ m))
          (fun m => hB (List.mem_cons_of_mem _ m)) h.2]
  · rintro rfl
    rfl


theorem map_getLast (G : Good g κ x y z) {A : List ℕ} (hA : κ ∉ A) {a : ℕ} (ha : a ≠ κ) :
    (A.map g).getLast? = some (g a) ↔ A.getLast? = some a := by
  rw [List.getLast?_map]
  cases h : A.getLast? with
  | none => simp
  | some b =>
    have hb : b ≠ κ := fun e => hA (e ▸ List.mem_of_getLast? h)
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩


theorem map_head (G : Good g κ x y z) {A : List ℕ} (hA : κ ∉ A) {a : ℕ} (ha : a ≠ κ) :
    (A.map g).head? = some (g a) ↔ A.head? = some a := by
  rw [List.head?_map]
  cases h : A.head? with
  | none => simp
  | some b =>
    have hb : b ≠ κ := fun e => hA (e ▸ List.mem_of_head? h)
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩


theorem map_single (G : Good g κ x y z) {A : List ℕ} (hA : κ ∉ A) {a : ℕ} (ha : a ≠ κ) :
    A.map g = [g a] ↔ A = [a] := by
  have h := G.map_inj hA (B := [a]) (by simpa using ha.symm)
  simpa using h


theorem E_getLast (G : Good g κ x y z) {U : List ℕ} {a : ℕ} (ha : a ≠ κ) :
    (E g κ [x, y, z] U).getLast? = some (g a) ↔ U.getLast? = some a := by
  cases U using List.reverseRecOn with
  | nil => simp [E]
  | append_singleton U b =>
    by_cases hb : b = κ
    · subst hb
      rw [E_snoc_k]
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or, Option.some.injEq, List.getLast?_concat]
      exact ⟨fun e => absurd e.symm (G.nz a ha), fun e => absurd e.symm ha⟩
    · rw [E_snoc_ne hb]
      simp only [List.getLast?_concat, Option.some.injEq]
      exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩


theorem E_dropLast {U : List ℕ} {a : ℕ} (ha : a ≠ κ) (h : U.getLast? = some a) :
    (E g κ [x, y, z] U).dropLast = E g κ [x, y, z] U.dropLast := by
  obtain ⟨W, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [E_snoc_ne ha, List.dropLast_concat, List.dropLast_concat]


theorem E_head (G : Good g κ x y z) {V : List ℕ} {a : ℕ} (ha : a ≠ κ) :
    (E g κ [x, y, z] V).head? = some (g a) ↔ V.head? = some a := by
  cases V with
  | nil => simp [E]
  | cons b W =>
    by_cases hb : b = κ
    · subst hb
      rw [E_cons_k]
      simp only [List.cons_append, List.head?_cons, Option.some.injEq]
      exact ⟨fun e => absurd e.symm (G.nx a ha), fun e => absurd e.symm ha⟩
    · rw [E_cons_ne hb]
      simp only [List.head?_cons, Option.some.injEq]
      exact ⟨G.inj b a hb ha, fun e => e ▸ rfl⟩


theorem E_tail {V : List ℕ} {a : ℕ} (ha : a ≠ κ) (h : V.head? = some a) :
    (E g κ [x, y, z] V).tail = E g κ [x, y, z] V.tail := by
  obtain ⟨W, rfl⟩ := List.head?_eq_some_iff.mp h
  rw [E_cons_ne ha]
  rfl


theorem E_single (G : Good g κ x y z) {V : List ℕ} {a : ℕ} (ha : a ≠ κ) :
    E g κ [x, y, z] V = [g a] ↔ V = [a] := by
  cases V with
  | nil => simp [E]
  | cons b W =>
    by_cases hb : b = κ
    · subst hb
      rw [E_cons_k]
      constructor
      · intro h
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1.symm (G.nx a ha)
      · intro h
        simp only [List.cons.injEq] at h
        exact absurd h.1.symm ha
    · rw [E_cons_ne hb]
      simp only [List.cons.injEq]
      rw [E_eq_nil_iff (List.cons_ne_nil _ _)]
      exact ⟨fun h => ⟨G.inj b a hb ha h.1, h.2⟩, fun h => ⟨h.1 ▸ rfl, h.2⟩⟩


/-- Injectivity of the block expansion; a marker in the source forces equal fillings. -/
theorem E_inj (G : Good g κ x y z) {σ τ : List ℕ} (hσ : σ.length = 3) (hτ : τ.length = 3)
    (hσT : ∀ a ∈ σ, a ∈ [x, y, z]) (hτT : ∀ a ∈ τ, a ∈ [x, y, z]) :
    ∀ A B : List ℕ, E g κ σ A = E g κ τ B → A = B ∧ (κ ∈ A → σ = τ) := by
  have hσ0 : σ ≠ [] := by rintro rfl; simp at hσ
  have hτ0 : τ ≠ [] := by rintro rfl; simp at hτ
  intro A
  induction A with
  | nil =>
    intro B h
    rw [E_nil] at h
    have hB := (E_eq_nil_iff hτ0).mp h.symm
    exact ⟨hB.symm, fun m => absurd m List.not_mem_nil⟩
  | cons a A ih =>
    intro B h
    cases B with
    | nil =>
      rw [E_nil, E_eq_nil_iff hσ0] at h
      exact absurd h (List.cons_ne_nil _ _)
    | cons b B =>
      by_cases ha : a = κ <;> by_cases hb : b = κ
      · subst ha; subst hb
        rw [E_cons_k, E_cons_k] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hσ, hτ])
        obtain ⟨h3, -⟩ := ih B h2
        exact ⟨by rw [h3], fun _ => h1⟩
      · subst ha
        rw [E_cons_k, E_cons_ne hb] at h
        obtain ⟨c, σ', rfl⟩ := List.exists_cons_of_ne_nil hσ0
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hσT c List.mem_cons_self) (G.ne_block hb)
      · subst hb
        rw [E_cons_ne ha, E_cons_k] at h
        obtain ⟨c, τ', rfl⟩ := List.exists_cons_of_ne_nil hτ0
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hτT c List.mem_cons_self) (G.ne_block ha)
      · rw [E_cons_ne ha, E_cons_ne hb] at h
        simp only [List.cons.injEq] at h
        have hab := G.inj a b ha hb h.1
        obtain ⟨h3, h4⟩ := ih B h.2
        refine ⟨by rw [hab, h3], fun m => ?_⟩
        rcases List.mem_cons.mp m with e | m
        · exact absurd e.symm ha
        · exact h4 m

end Good

end

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

theorem ctab_free (t : ℕ → ℕ → K) (σ : List ℕ) {i j : ℕ} (hi : i ≠ κ) (hj : j ≠ κ) :
    ctab t g κ σ i j = t (g i) (g j) := by
  simp [ctab, ex, hi, hj]

theorem ctab_k_left (t : ℕ → ℕ → K) {j : ℕ} (hj : j ≠ κ) :
    ctab t g κ [x, y, z] κ j = t x (g j) + t y (g j) + t z (g j) := by
  simp [ctab, ex, hj]
  ring

theorem ctab_k_right (t : ℕ → ℕ → K) {i : ℕ} (hi : i ≠ κ) :
    ctab t g κ [x, y, z] i κ = t (g i) x + t (g i) y + t (g i) z := by
  simp [ctab, ex, hi]
  ring

theorem wt_free (t : ℕ → ℕ → K) (σ : List ℕ) (G : Good g κ x y z) {U : List ℕ} (hU : κ ∉ U)
    {a : ℕ} (ha : a ≠ κ) : wt (ctab t g κ σ) a U = wt t (g a) (U.map g) := by
  unfold wt
  simp only [List.map_cons, List.sum_cons, List.map_map]
  rw [ctab_free t σ ha G.one_ne, G.one]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro u hu
  exact ctab_free t σ ha (fun e => hU (e ▸ hu))

theorem kd_free (t : ℕ → ℕ → K) (σ : List ℕ) {V : List ℕ} (hV : κ ∉ V) {a : ℕ} (ha : a ≠ κ) :
    kd (ctab t g κ σ) a V = kd t (g a) (V.map g) := by
  unfold kd
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro u hu
  exact ctab_free t σ (fun e => hV (e ▸ hu)) ha

theorem kd_k (t : ℕ → ℕ → K) {V : List ℕ} (hV : κ ∉ V) :
    kd (ctab t g κ [x, y, z]) κ V = kd t x (V.map g) + kd t y (V.map g) + kd t z (V.map g) := by
  induction V with
  | nil => simp [kd]
  | cons a V ih =>
    have ha : a ≠ κ := fun e => hV (e ▸ List.mem_cons_self)
    rw [List.map_cons, kd_cons, kd_cons, kd_cons, kd_cons, ctab_k_right t ha,
      ih (fun m => hV (List.mem_cons_of_mem _ m))]
    ring

/-- Off the marker the collapsed recursion is the relabelled recursion. -/
theorem L_free (t : ℕ → ℕ → K) (σ : List ℕ) (G : Good g κ x y z) (D : List ℕ) :
    ∀ U V : List ℕ, κ ∉ D → κ ∉ U → κ ∉ V →
      linearRec (ctab t g κ σ) U V D = linearRec t (U.map g) (V.map g) (D.map g) := by
  induction D using List.reverseRecOn with
  | nil => intro U V _ _ _; rfl
  | append_singleton D a ih =>
    intro U V hD hU hV
    have ha : a ≠ κ := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : κ ∉ D := fun m => hD (List.mem_append_left _ m)
    rw [List.map_append, List.map_singleton, L_snoc, L_snoc]
    have e1 : (if U.getLast? = some a then linearRec (ctab t g κ σ) U.dropLast V D else 0) =
        (if (U.map g).getLast? = some (g a) then
          linearRec t (U.map g).dropLast (V.map g) (D.map g) else 0) := by
      by_cases h : U.getLast? = some a
      · rw [ite_eq_left h, ite_eq_left ((G.map_getLast hU ha).mpr h), ← List.map_dropLast,
          ih _ _ hD' (fun m => hU (List.dropLast_subset _ m)) hV]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((G.map_getLast hU ha).mp h'))]
    have e2 : (if V.getLast? = some a then linearRec (ctab t g κ σ) U V.dropLast D else 0) =
        (if (V.map g).getLast? = some (g a) then
          linearRec t (U.map g) (V.map g).dropLast (D.map g) else 0) := by
      by_cases h : V.getLast? = some a
      · rw [ite_eq_left h, ite_eq_left ((G.map_getLast hV ha).mpr h), ← List.map_dropLast,
          ih _ _ hD' hU (fun m => hV (List.dropLast_subset _ m))]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((G.map_getLast hV ha).mp h'))]
    have e3 : (if V.head? = some a then linearRec (ctab t g κ σ) U V.tail D else 0) =
        (if (V.map g).head? = some (g a) then
          linearRec t (U.map g) (V.map g).tail (D.map g) else 0) := by
      by_cases h : V.head? = some a
      · rw [ite_eq_left h, ite_eq_left ((G.map_head hV ha).mpr h), ← List.map_tail,
          ih _ _ hD' hU (fun m => hV (List.mem_of_mem_tail m))]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((G.map_head hV ha).mp h'))]
    have e4 : (if V = [a] ∧ U = D then wt (ctab t g κ σ) a U else 0) =
        (if V.map g = [g a] ∧ U.map g = D.map g then wt t (g a) (U.map g) else 0) := by
      simp only [G.map_single hV ha, G.map_inj hU hD', wt_free t σ G hU ha]
    rw [e1, e2, e3, e4]

theorem Bv_free (t : ℕ → ℕ → K) (σ : List ℕ) (G : Good g κ x y z) {U D : List ℕ} (hU : κ ∉ U)
    (hD : κ ∉ D) {a : ℕ} (ha : a ≠ κ) :
    Bv (ctab t g κ σ) a U D = Bv t (g a) (U.map g) (D.map g) := by
  unfold Bv
  rw [splitSum_map]
  apply splitSum_congr
  intro A B hAB _
  have hA : κ ∉ A := fun m => hU (hAB ▸ List.mem_append_left _ m)
  have hB : κ ∉ B := fun m => hU (hAB ▸ List.mem_append_right _ m)
  rw [kd_free t σ hB ha, L_free t σ G D A B hD hA hB]

theorem Bv_free_k (t : ℕ → ℕ → K) (G : Good g κ x y z) {U D : List ℕ} (hU : κ ∉ U)
    (hD : κ ∉ D) :
    Bv (ctab t g κ [x, y, z]) κ U D =
      Bv t x (U.map g) (D.map g) + Bv t y (U.map g) (D.map g) + Bv t z (U.map g) (D.map g) := by
  unfold Bv
  rw [splitSum_map, splitSum_map, splitSum_map, ← splitSum_add, ← splitSum_add]
  apply splitSum_congr
  intro A B hAB _
  have hA : κ ∉ A := fun m => hU (hAB ▸ List.mem_append_left _ m)
  have hB : κ ∉ B := fun m => hU (hAB ▸ List.mem_append_right _ m)
  rw [kd_k t hB, L_free t [x, y, z] G D A B hD hA hB]
  ring

theorem Cv_free (t : ℕ → ℕ → K) (σ : List ℕ) (G : Good g κ x y z) (D : List ℕ) :
    ∀ U : List ℕ, κ ∉ U → κ ∉ D → Cv (ctab t g κ σ) U D = Cv t (U.map g) (D.map g) := by
  induction D using List.reverseRecOn with
  | nil => intro U _ _; rw [Cv_nil_col, List.map_nil, Cv_nil_col]
  | append_singleton D a ih =>
    intro U hU hD
    have ha : a ≠ κ := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : κ ∉ D := fun m => hD (List.mem_append_left _ m)
    cases U using List.reverseRecOn with
    | nil => rw [Cv_nil_row, List.map_nil, Cv_nil_row]
    | append_singleton U b =>
      have hb : b ≠ κ := fun e => hU (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hU' : κ ∉ U := fun m => hU (List.mem_append_left _ m)
      rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, Cv_snoc,
        Cv_snoc]
      by_cases hba : b = a
      · subst hba
        rw [ite_eq_left rfl, ite_eq_left rfl, ih U hU' hD', Bv_free t σ G hU' hD' hb]
      · rw [ite_eq_right hba, ite_eq_right (fun e => hba (G.inj b a hb ha e))]

end


/-! ### E. Three-letter peeling in closed form -/

theorem getLast_cons_ne_nil {a : ℕ} {B : List ℕ} (hB : B ≠ []) : (a :: B).getLast? = B.getLast? := by
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  exact List.getLast?_cons_cons

theorem head_append_ne_nil {B : List ℕ} (hB : B ≠ []) (l : List ℕ) : (B ++ l).head? = B.head? := by
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  rfl

theorem snoc_inj {A B : List ℕ} {a b : ℕ} : A ++ [a] = B ++ [b] ↔ A = B ∧ a = b := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this
      omega)
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem wt_snoc (t : ℕ → ℕ → K) (r a : ℕ) (A : List ℕ) : wt t r (A ++ [a]) = wt t r A + t r a := by
  simp [wt]
  ring

theorem peel_V2s (t : ℕ → ℕ → K) (U D : List ℕ) (a b r : ℕ) (hU : U.getLast? ≠ some r) :
    linearRec t U [a, b] (D ++ [r]) =
      (if b = r then linearRec t U [a] D else 0) - (if a = r then linearRec t U [b] D else 0) := by
  have h := peel_V2 t U [] D a b r hU
  simpa using h

theorem peel_V3s (t : ℕ → ℕ → K) (U D : List ℕ) (a b c r : ℕ) (hU : U.getLast? ≠ some r) :
    linearRec t U [a, b, c] (D ++ [r]) =
      (if c = r then linearRec t U [a, b] D else 0) -
        (if a = r then linearRec t U [b, c] D else 0) := by
  have h := peel_V2 t U [b] D a c r hU
  simpa using h

theorem peel_UV2s (t : ℕ → ℕ → K) (U D : List ℕ) (a b c r : ℕ) :
    linearRec t (U ++ [a]) [b, c] (D ++ [r]) =
      (if a = r then linearRec t U [b, c] D else 0) +
        (if c = r then linearRec t (U ++ [a]) [b] D else 0) -
        (if b = r then linearRec t (U ++ [a]) [c] D else 0) := by
  have h := peel_UV2 t U [] D a b c r
  simpa using h

section
variable (t : ℕ → ℕ → K) (x y z p q r : ℕ)

theorem cfA1 (A B DL : List ℕ) (hp : p ∉ B) (hq : q ∉ B) (hr : r ∉ B) :
    linearRec t (A ++ [x, y, z]) B (DL ++ [p, q, r]) =
      if z = r then (if y = q then (if x = p then linearRec t A B DL else 0) else 0) else 0 := by
  have e1 : A ++ [x, y, z] = A ++ [x] ++ [y] ++ [z] := by simp
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e1, e2, peel_U _ _ _ _ _ _ hr, peel_U _ _ _ _ _ _ hq, peel_U _ _ _ _ _ _ hp]

theorem cfB2 (A B DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) (hrA : r ∉ A) (hB : B ≠ [])
    (hpB : p ∉ B) (hqB : q ∉ B) (hrB : r ∉ B) :
    linearRec t A (B ++ [x, y, z]) (DL ++ [p, q, r]) =
      if z = r then (if y = q then (if x = p then linearRec t A B DL else 0) else 0) else 0 := by
  have e1 : B ++ [x, y, z] = B ++ [x] ++ [y] ++ [z] := by simp
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e1, e2, peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hrA)
      (by rw [head_append_ne_nil (by simp) , head_append_ne_nil hB]; exact head_ne_of_not_mem hrB)
      (by simp),
    peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hqA)
      (by rw [head_append_ne_nil hB]; exact head_ne_of_not_mem hqB) (by simp),
    peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hpA) (head_ne_of_not_mem hpB) hB]

theorem cfB3 (A B DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) (hrA : r ∉ A) (hB : B ≠ [])
    (hpB : p ∉ B) (hqB : q ∉ B) (hrB : r ∉ B) :
    linearRec t A (x :: y :: z :: B) (DL ++ [p, q, r]) =
      -(if x = r then -(if y = q then -(if z = p then linearRec t A B DL else 0) else 0) else 0) := by
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e2, peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hrA)
      (by rw [getLast_cons_ne_nil (by simp), getLast_cons_ne_nil hB]; exact getLast_ne_of_not_mem hrB)
      (by simp),
    peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hqA)
      (by rw [getLast_cons_ne_nil hB]; exact getLast_ne_of_not_mem hqB) (by simp),
    peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hpA) (getLast_ne_of_not_mem hpB) hB]

theorem cfB4 (A DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) (hrA : r ∉ A) :
    linearRec t A [x, y, z] (DL ++ [p, q, r]) =
      (if z = r then
        (if y = q then (if x = p ∧ A = DL then wt t p A else 0) else 0) -
          (if x = q then (if y = p ∧ A = DL then wt t p A else 0) else 0) else 0) -
      (if x = r then
        (if z = q then (if y = p ∧ A = DL then wt t p A else 0) else 0) -
          (if y = q then (if z = p ∧ A = DL then wt t p A else 0) else 0) else 0) := by
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e2, peel_V3s _ _ _ _ _ _ _ (getLast_ne_of_not_mem hrA),
    peel_V2s _ _ _ _ _ _ (getLast_ne_of_not_mem hqA),
    peel_V2s _ _ _ _ _ _ (getLast_ne_of_not_mem hqA),
    peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA), peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA),
    peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA)]

theorem cfC1 (A B DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) (hB : B ≠ [])
    (hpB : p ∉ B) (hqB : q ∉ B) (hrB : r ∉ B) :
    linearRec t (A ++ [x]) (y :: z :: B) (DL ++ [p, q, r]) =
      (if x = r then -(if y = q then -(if z = p then linearRec t A B DL else 0) else 0) else 0) -
      (if y = r then
        (if x = q then -(if z = p then linearRec t A B DL else 0) else 0) -
          (if z = q then (if x = p then linearRec t A B DL else 0) else 0) else 0) := by
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e2, peel_UVl _ _ _ _ _ _ _ (by rw [getLast_cons_ne_nil hB]; exact getLast_ne_of_not_mem hrB)
      (by simp),
    peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hqA)
      (by rw [getLast_cons_ne_nil hB]; exact getLast_ne_of_not_mem hqB) (by simp),
    peel_UVl _ _ _ _ _ _ _ (getLast_ne_of_not_mem hqB) hB,
    peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hpA) (getLast_ne_of_not_mem hpB) hB,
    peel_U _ _ _ _ _ _ hpB]

theorem cfC1e (A DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) :
    linearRec t (A ++ [x]) [y, z] (DL ++ [p, q, r]) =
      (if x = r then
        (if z = q then (if y = p ∧ A = DL then wt t p A else 0) else 0) -
          (if y = q then (if z = p ∧ A = DL then wt t p A else 0) else 0) else 0) +
      (if z = r then
        (if x = q then (if y = p ∧ A = DL then wt t p A else 0) else 0) +
          (if y = q ∧ A = DL ∧ x = p then wt t q A + t q x else 0) else 0) -
      (if y = r then
        (if x = q then (if z = p ∧ A = DL then wt t p A else 0) else 0) +
          (if z = q ∧ A = DL ∧ x = p then wt t q A + t q x else 0) else 0) := by
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e2, peel_UV2s, peel_V2s _ _ _ _ _ _ (getLast_ne_of_not_mem hqA), peel_UV1, peel_UV1,
    peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA), peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA)]
  simp only [snoc_inj, wt_snoc]

theorem cfC2 (A B DL : List ℕ) (hpA : p ∉ A) (hqA : q ∉ A) (hB : B ≠ [])
    (hpB : p ∉ B) (hqB : q ∉ B) (hrB : r ∉ B) :
    linearRec t (A ++ [x, y]) (z :: B) (DL ++ [p, q, r]) =
      (if y = r then
        (if x = q then -(if z = p then linearRec t A B DL else 0) else 0) -
          (if z = q then (if x = p then linearRec t A B DL else 0) else 0) else 0) -
      (if z = r then (if y = q then (if x = p then linearRec t A B DL else 0) else 0) else 0) := by
  have e1 : A ++ [x, y] = A ++ [x] ++ [y] := by simp
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e1, e2, peel_UVl _ _ _ _ _ _ _ (getLast_ne_of_not_mem hrB) hB,
    peel_UVl _ _ _ _ _ _ _ (getLast_ne_of_not_mem hqB) hB,
    peel_Vl _ _ _ _ _ _ (getLast_ne_of_not_mem hpA) (getLast_ne_of_not_mem hpB) hB,
    peel_U _ _ _ _ _ _ hqB, peel_U _ _ _ _ _ _ hpB]

theorem cfC2e (A DL : List ℕ) (hpA : p ∉ A) :
    linearRec t (A ++ [x, y]) [z] (DL ++ [p, q, r]) =
      (if y = r then
        (if x = q then (if z = p ∧ A = DL then wt t p A else 0) else 0) +
          (if z = q ∧ A = DL ∧ x = p then wt t q A + t q x else 0) else 0) +
      (if z = r ∧ (A = DL ∧ x = p) ∧ y = q then wt t r A + t r x + t r y else 0) := by
  have e1 : A ++ [x, y] = A ++ [x] ++ [y] := by simp
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  rw [e1, e2, peel_UV1, peel_UV1, peel_V1 _ _ _ _ _ (getLast_ne_of_not_mem hpA)]
  simp only [snoc_inj, wt_snoc]

/-- Three common-suffix peels of the correction (boundary letters are the column letters). -/
theorem cfCv (A DL : List ℕ) :
    Cv t (A ++ [x, y, z]) (DL ++ [p, q, r]) =
      if z = r then
        (if y = q then
          (if x = p then Cv t A DL - Bv t p A DL else 0) - Bv t q (A ++ [x]) (DL ++ [p])
        else 0) - Bv t r (A ++ [x, y]) (DL ++ [p, q])
      else 0 := by
  have e1 : A ++ [x, y, z] = A ++ [x] ++ [y] ++ [z] := by simp
  have e2 : DL ++ [p, q, r] = DL ++ [p] ++ [q] ++ [r] := by simp
  have e3 : A ++ [x, y] = A ++ [x] ++ [y] := by simp
  have e4 : DL ++ [p, q] = DL ++ [p] ++ [q] := by simp
  rw [e1, e2, e3, e4, Cv_snoc, Cv_snoc, Cv_snoc]

end

/-! ### F. Sums over the six fillings; transport of the weights -/

theorem S6_congr (t : ℕ → ℕ → K) (x y z : ℕ) (F F' : List ℕ → K)
    (h : ∀ τ ∈ [x, y, z].permutations', F τ = F' τ) : S6 t x y z F = S6 t x y z F' := by
  unfold S6
  congr 1
  exact List.map_congr_left fun τ hτ => by rw [h τ hτ]

theorem S6_zero (t : ℕ → ℕ → K) (x y z : ℕ) (F : List ℕ → K)
    (h : ∀ τ ∈ [x, y, z].permutations', F τ = 0) : S6 t x y z F = 0 := by
  rw [S6_congr t x y z F (fun _ => 0) h]
  simp [S6]

theorem S6_single (t : ℕ → ℕ → K) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (c : K) : S6 t x y z (fun τ => if τ = [x, y, z] then c else 0) = nb t [x, y, z] * c := by
  rw [S6_eq]
  simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
  ring

theorem perm_three_last {x y z : ℕ} {τ : List ℕ} (hτ : τ ∈ [x, y, z].permutations') :
    ∃ τ' r, τ = τ' ++ [r] ∧ r ∈ [x, y, z] := by
  have hp := List.mem_permutations'.mp hτ
  have hne : τ ≠ [] := by
    rintro rfl
    simpa using hp.length_eq
  exact ⟨τ.dropLast, τ.getLast hne, (List.dropLast_append_getLast hne).symm,
    hp.subset (List.getLast_mem hne)⟩

theorem not_mem_mid {a : ℕ} {A B : List ℕ} (h : (A ++ a :: B).Nodup) : a ∉ A ∧ a ∉ B := by
  have h' := List.perm_middle.nodup_iff.mp h
  rw [List.nodup_cons, List.mem_append, not_or] at h'
  exact h'.1

theorem mem_dropLast_of {U : List ℕ} {a k : ℕ} (h : U.getLast? = some a) (hne : k ≠ a)
    (hk : k ∈ U) : k ∈ U.dropLast := by
  obtain ⟨W, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [List.dropLast_concat]
  rcases List.mem_append.mp hk with h1 | h1
  · exact h1
  · exact absurd (List.mem_singleton.mp h1) hne

theorem mem_tail_of {V : List ℕ} {a k : ℕ} (h : V.head? = some a) (hne : k ≠ a) (hk : k ∈ V) :
    k ∈ V.tail := by
  obtain ⟨W, rfl⟩ := List.head?_eq_some_iff.mp h
  rcases List.mem_cons.mp hk with h1 | h1
  · exact absurd h1 hne
  · exact h1

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

theorem E_mid (σ : List ℕ) {A B : List ℕ} (hA : κ ∉ A) (hB : κ ∉ B) :
    E g κ σ (A ++ κ :: B) = A.map g ++ (σ ++ B.map g) := by
  rw [E_append, E_cons_k, E_free hA, E_free hB]

theorem E_snoc_k_free (τ : List ℕ) {D : List ℕ} (hD : κ ∉ D) :
    E g κ τ (D ++ [κ]) = D.map g ++ τ := by
  rw [E_snoc_k, E_free hD]

theorem sum_E_map (σ : List ℕ) (f : ℕ → K) (U : List ℕ) :
    ((E g κ σ U).map f).sum = (U.map fun u => ((ex g κ σ u).map f).sum).sum := by
  induction U with
  | nil => simp [E]
  | cons u U ih => rw [E_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem ctab_left_free (t : ℕ → ℕ → K) (σ : List ℕ) {a : ℕ} (ha : a ≠ κ) (u : ℕ) :
    ctab t g κ σ a u = ((ex g κ σ u).map (t (g a))).sum := by
  simp [ctab, ex, ha]

theorem ctab_right_free (t : ℕ → ℕ → K) (σ : List ℕ) {a : ℕ} (ha : a ≠ κ) (u : ℕ) :
    ctab t g κ σ u a = ((ex g κ σ u).map fun v => t v (g a)).sum := by
  simp [ctab, ex, ha]

theorem wt_E (t : ℕ → ℕ → K) (σ : List ℕ) (G : Good g κ x y z) {a : ℕ} (ha : a ≠ κ)
    (U : List ℕ) : wt (ctab t g κ σ) a U = wt t (g a) (E g κ σ U) := by
  unfold wt
  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ctab_free t σ ha G.one_ne, G.one,
    sum_E_map]
  congr 1
  congr 1
  exact List.map_congr_left fun u _ => ctab_left_free t σ ha u

theorem kd_E (t : ℕ → ℕ → K) (σ : List ℕ) {a : ℕ} (ha : a ≠ κ) (V : List ℕ) :
    kd (ctab t g κ σ) a V = kd t (g a) (E g κ σ V) := by
  unfold kd
  rw [sum_E_map]
  congr 1
  exact List.map_congr_left fun u _ => ctab_right_free t σ ha u

theorem sum_ctab_k (t : ℕ → ℕ → K) {U : List ℕ} (hU : κ ∉ U) :
    (U.map (ctab t g κ [x, y, z] κ)).sum =
      ((U.map g).map (t x)).sum + ((U.map g).map (t y)).sum + ((U.map g).map (t z)).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
    have ha : a ≠ κ := fun e => hU (e ▸ List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, ctab_k_left t ha,
      ih (fun m => hU (List.mem_cons_of_mem _ m))]
    ring

theorem wt_k (t : ℕ → ℕ → K) (G : Good g κ x y z) {U : List ℕ} (hU : κ ∉ U) :
    wt (ctab t g κ [x, y, z]) κ U = wt t x (U.map g) + wt t y (U.map g) + wt t z (U.map g) := by
  unfold wt
  simp only [List.map_cons, List.sum_cons, ctab_k_left t G.one_ne, G.one, sum_ctab_k t hU]
  ring

namespace Good

theorem getLast_E_ne (G : Good g κ x y z) {W : List ℕ} {b : ℕ} (hb : b ≠ κ) (A : List ℕ)
    {r : ℕ} (hr : r ∈ [x, y, z]) : (A ++ (W ++ [b]).map g).getLast? ≠ some r := by
  rw [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast?_concat]
  intro h
  exact G.ne_block hb (Option.some.inj h ▸ hr)


theorem head_E_ne (G : Good g κ x y z) {W : List ℕ} {b : ℕ} (hb : b ≠ κ) (A : List ℕ)
    {r : ℕ} (hr : r ∈ [x, y, z]) : ((b :: W).map g ++ A).head? ≠ some r := by
  rw [List.map_cons, List.cons_append, List.head?_cons]
  intro h
  exact G.ne_block hb (Option.some.inj h ▸ hr)

end Good

end

/-! ### G. One recursion step off the marker -/

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

/-- One step of the recursion off the marker, uniformly in the filling `τ`. -/
theorem L_step (t : ℕ → ℕ → K) (G : Good g κ x y z) {a : ℕ} (ha : a ≠ κ) (U V D : List ℕ)
    (hk : κ ∈ U ++ V) {τ : List ℕ} (hτ : τ ∈ [x, y, z].permutations') :
    linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V) (E g κ τ (D ++ [a])) =
      (if U.getLast? = some a then
          linearRec t (E g κ [x, y, z] U.dropLast) (E g κ [x, y, z] V) (E g κ τ D) else 0) +
        (if V.getLast? = some a then
          linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.dropLast) (E g κ τ D) else 0) -
        (if V.head? = some a then
          linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.tail) (E g κ τ D) else 0) +
        (if V = [a] ∧ U = D then
          (if τ = [x, y, z] then wt (ctab t g κ [x, y, z]) a U else 0) else 0) := by
  have hp := List.mem_permutations'.mp hτ
  rw [E_snoc_ne ha, L_snoc]
  have e1 : (if (E g κ [x, y, z] U).getLast? = some (g a) then
      linearRec t (E g κ [x, y, z] U).dropLast (E g κ [x, y, z] V) (E g κ τ D) else 0) =
      (if U.getLast? = some a then
        linearRec t (E g κ [x, y, z] U.dropLast) (E g κ [x, y, z] V) (E g κ τ D) else 0) := by
    by_cases h : U.getLast? = some a
    · rw [if_pos ((G.E_getLast ha).mpr h), if_pos h, Good.E_dropLast ha h]
    · rw [if_neg (fun h' => h ((G.E_getLast ha).mp h')), if_neg h]
  have e2 : (if (E g κ [x, y, z] V).getLast? = some (g a) then
      linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V).dropLast (E g κ τ D) else 0) =
      (if V.getLast? = some a then
        linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.dropLast) (E g κ τ D) else 0) := by
    by_cases h : V.getLast? = some a
    · rw [if_pos ((G.E_getLast ha).mpr h), if_pos h, Good.E_dropLast ha h]
    · rw [if_neg (fun h' => h ((G.E_getLast ha).mp h')), if_neg h]
  have e3 : (if (E g κ [x, y, z] V).head? = some (g a) then
      linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V).tail (E g κ τ D) else 0) =
      (if V.head? = some a then
        linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.tail) (E g κ τ D) else 0) := by
    by_cases h : V.head? = some a
    · rw [if_pos ((G.E_head ha).mpr h), if_pos h, Good.E_tail ha h]
    · rw [if_neg (fun h' => h ((G.E_head ha).mp h')), if_neg h]
  have hiff : (E g κ [x, y, z] V = [g a] ∧ E g κ [x, y, z] U = E g κ τ D) ↔
      (V = [a] ∧ U = D ∧ τ = [x, y, z]) := by
    constructor
    · rintro ⟨hV, hU⟩
      have hV' := (G.E_single ha).mp hV
      have hkU : κ ∈ U := by
        rcases List.mem_append.mp hk with h | h
        · exact h
        · rw [hV'] at h
          exact absurd (List.mem_singleton.mp h) (Ne.symm ha)
      obtain ⟨h1, h2⟩ := G.E_inj (σ := [x, y, z]) (τ := τ) rfl (by simpa using hp.length_eq)
        (fun b hb => hb) (fun b hb => hp.subset hb) U D hU
      exact ⟨hV', h1, (h2 hkU).symm⟩
    · rintro ⟨hV, rfl, rfl⟩
      exact ⟨(G.E_single ha).mpr hV, rfl⟩
  have e4 : (if E g κ [x, y, z] V = [g a] ∧ E g κ [x, y, z] U = E g κ τ D then
      wt t (g a) (E g κ [x, y, z] U) else 0) =
      (if V = [a] ∧ U = D then
        (if τ = [x, y, z] then wt (ctab t g κ [x, y, z]) a U else 0) else 0) := by
    by_cases hc : V = [a] ∧ U = D ∧ τ = [x, y, z]
    · rw [if_pos (hiff.mpr hc), if_pos ⟨hc.1, hc.2.1⟩, if_pos hc.2.2, wt_E t _ G ha]
    · rw [if_neg (fun h => hc (hiff.mp h))]
      by_cases h1 : V = [a] ∧ U = D
      · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1.1, h1.2, h2⟩)]
      · rw [if_neg h1]
  rw [e1, e2, e3, e4]

end

/-! ### H. The block factorisation of `linearRec` (block in the first or the second word) -/

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

namespace Good

theorem E_getLast_ne (G : Good g κ x y z) {U : List ℕ} {b : ℕ} (hb : b ≠ κ)
    (h : U.getLast? = some b) {r : ℕ} (hr : r ∈ [x, y, z]) :
    (E g κ [x, y, z] U).getLast? ≠ some r := by
  rw [(G.E_getLast hb).mpr h]
  intro e
  exact G.ne_block hb (Option.some.inj e ▸ hr)


theorem E_head_ne (G : Good g κ x y z) {V : List ℕ} {b : ℕ} (hb : b ≠ κ)
    (h : V.head? = some b) {r : ℕ} (hr : r ∈ [x, y, z]) :
    (E g κ [x, y, z] V).head? ≠ some r := by
  rw [(G.E_head hb).mpr h]
  intro e
  exact G.ne_block hb (Option.some.inj e ▸ hr)


theorem E_single_ne (G : Good g κ x y z) {V : List ℕ} {b : ℕ} (hb : b ≠ κ)
    (h : V.head? = some b) {r : ℕ} (hr : r ∈ [x, y, z]) : E g κ [x, y, z] V ≠ [r] := by
  intro e
  have e' := congrArg List.head? e
  rw [List.head?_cons] at e'
  exact G.E_head_ne hb h hr e'

end Good

/-- The last filling letter is peeled against the block at the end of the column word. -/
theorem L_end (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t x y + t x z + t y z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (G : Good g κ x y z) (D U V : List ℕ)
    (hD : κ ∉ D) (hUV : (U ++ V).Nodup) (hk : κ ∈ U ++ V) :
    S6 t x y z (fun τ =>
        linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V) (E g κ τ (D ++ [κ]))) =
      nb t [x, y, z] * linearRec (ctab t g κ [x, y, z]) U V (D ++ [κ]) := by
  simp only [E_snoc_k_free _ hD]
  have hxb : x ∈ [x, y, z] := by simp
  have hyb : y ∈ [x, y, z] := by simp
  have hzb : z ∈ [x, y, z] := by simp
  rcases List.mem_append.mp hk with hkU | hkV
  · obtain ⟨U₀, U₁, rfl⟩ := List.append_of_mem hkU
    have e : U₀ ++ κ :: U₁ ++ V = U₀ ++ κ :: (U₁ ++ V) := by simp
    obtain ⟨hU₀, hU₁V⟩ := not_mem_mid (e ▸ hUV)
    have hU₁ : κ ∉ U₁ := fun m => hU₁V (List.mem_append_left _ m)
    have hV : κ ∉ V := fun m => hU₁V (List.mem_append_right _ m)
    have hxV := G.free_block hV hxb
    have hyV := G.free_block hV hyb
    have hzV := G.free_block hV hzb
    rw [E_free hV]
    cases U₁ using List.reverseRecOn with
    | nil =>
      rw [E_mid _ hU₀ hU₁]
      simp only [List.map_nil, List.append_nil, S6_eq]
      rw [cfA1 t x y z x y z _ _ _ hxV hyV hzV, cfA1 t x y z y x z _ _ _ hyV hxV hzV,
        cfA1 t x y z y z x _ _ _ hyV hzV hxV, cfA1 t x y z x z y _ _ _ hxV hzV hyV,
        cfA1 t x y z z x y _ _ _ hzV hxV hyV, cfA1 t x y z z y x _ _ _ hzV hyV hxV,
        peel_U _ _ _ _ _ _ hV, if_pos rfl, L_free t _ G D U₀ V hD hU₀ hV]
      simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
      try ring
    | append_singleton W b _ =>
      have hb : b ≠ κ := fun e => hU₁ (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hlast : (U₀ ++ κ :: (W ++ [b])).getLast? = some b := by
        rw [show U₀ ++ κ :: (W ++ [b]) = (U₀ ++ κ :: W) ++ [b] by simp, List.getLast?_concat]
      rw [S6_zero, peel_zero _ (fun e => hb (Option.some.inj (hlast.symm.trans e)))
        (getLast_ne_of_not_mem hV) (head_ne_of_not_mem hV) (single_ne_of_not_mem hV), mul_zero]
      intro τ hτ
      obtain ⟨τ', r, rfl, hr⟩ := perm_three_last hτ
      rw [← List.append_assoc]
      exact peel_zero _ (G.E_getLast_ne hb hlast hr) (getLast_ne_of_not_mem (G.free_block hV hr))
        (head_ne_of_not_mem (G.free_block hV hr)) (single_ne_of_not_mem (G.free_block hV hr))
  · obtain ⟨V₀, V₁, rfl⟩ := List.append_of_mem hkV
    have hU : κ ∉ U := (not_mem_mid (List.append_assoc U V₀ (κ :: V₁) ▸ hUV)).1 ∘
      List.mem_append_left _
    have hU0 := (not_mem_mid (List.append_assoc U V₀ (κ :: V₁) ▸ hUV)).1
    have hV₀ : κ ∉ V₀ := fun m => hU0 (List.mem_append_right _ m)
    have hV₁ : κ ∉ V₁ := (not_mem_mid (List.append_assoc U V₀ (κ :: V₁) ▸ hUV)).2
    have hxU := G.free_block hU hxb
    have hyU := G.free_block hU hyb
    have hzU := G.free_block hU hzb
    have hUl : U.getLast? ≠ some κ := getLast_ne_of_not_mem hU
    rw [E_free hU]
    cases V₀ with
    | nil =>
      cases V₁ using List.reverseRecOn with
      | nil =>
        simp only [List.nil_append, E_cons_k, E_nil, List.append_nil, S6_eq]
        rw [cfB4 t x y z x y z _ _ hxU hyU hzU, cfB4 t x y z y x z _ _ hyU hxU hzU,
          cfB4 t x y z y z x _ _ hyU hzU hxU, cfB4 t x y z x z y _ _ hxU hzU hyU,
          cfB4 t x y z z x y _ _ hzU hxU hyU, cfB4 t x y z z y x _ _ hzU hyU hxU,
          peel_V1 _ _ _ _ _ hUl, wt_k t G hU]
        by_cases hUD : U = D
        · subst hUD
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
          linear_combination (wt t y (U.map g)) * htT + (wt t y (U.map g)) * hts y x -
            (wt t z (U.map g)) * hts z x
        · have hne : U.map g ≠ D.map g := fun e => hUD ((G.map_inj hU hD).mp e)
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb, hUD, hne]
      | append_singleton W b _ =>
        have hb : b ≠ κ := fun e => hV₁ (e ▸ List.mem_append_right _ List.mem_cons_self)
        have hW : κ ∉ W := fun m => hV₁ (List.mem_append_left _ m)
        have hWb : κ ∉ W ++ [b] := hV₁
        have hB : (W ++ [b]).map g ≠ [] := by simp
        have hxB := G.free_block hWb hxb
        have hyB := G.free_block hWb hyb
        have hzB := G.free_block hWb hzb
        have e1 : E g κ [x, y, z] ([] ++ κ :: (W ++ [b])) = x :: y :: z :: (W ++ [b]).map g := by
          rw [List.nil_append, E_cons_k, E_free hWb]
          rfl
        rw [e1, List.nil_append]
        simp only [S6_eq]
        rw [cfB3 t x y z x y z _ _ _ hxU hyU hzU hB hxB hyB hzB,
          cfB3 t x y z y x z _ _ _ hyU hxU hzU hB hyB hxB hzB,
          cfB3 t x y z y z x _ _ _ hyU hzU hxU hB hyB hzB hxB,
          cfB3 t x y z x z y _ _ _ hxU hzU hyU hB hxB hzB hyB,
          cfB3 t x y z z x y _ _ _ hzU hxU hyU hB hzB hxB hyB,
          cfB3 t x y z z y x _ _ _ hzU hyU hxU hB hzB hyB hxB,
          peel_Vl _ _ _ _ _ _ hUl (getLast_ne_of_not_mem hWb) (by simp), if_pos rfl,
          L_free t _ G D U (W ++ [b]) hD hU hWb]
        simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
        linear_combination (linearRec t (U.map g) (W.map g ++ [g b]) (D.map g)) * hts z x
    | cons v V₀ =>
      have hv : v ≠ κ := fun e => hV₀ (e ▸ List.mem_cons_self)
      cases V₁ using List.reverseRecOn with
      | nil =>
        have hB : (v :: V₀).map g ≠ [] := by simp
        have hxB := G.free_block hV₀ hxb
        have hyB := G.free_block hV₀ hyb
        have hzB := G.free_block hV₀ hzb
        rw [E_mid _ hV₀ hV₁]
        simp only [List.map_nil, List.append_nil, S6_eq]
        rw [cfB2 t x y z x y z _ _ _ hxU hyU hzU hB hxB hyB hzB,
          cfB2 t x y z y x z _ _ _ hyU hxU hzU hB hyB hxB hzB,
          cfB2 t x y z y z x _ _ _ hyU hzU hxU hB hyB hzB hxB,
          cfB2 t x y z x z y _ _ _ hxU hzU hyU hB hxB hzB hyB,
          cfB2 t x y z z x y _ _ _ hzU hxU hyU hB hzB hxB hyB,
          cfB2 t x y z z y x _ _ _ hzU hyU hxU hB hzB hyB hxB,
          peel_Vr _ _ _ _ _ _ hUl (by simpa using hv) (by simp), if_pos rfl,
          L_free t _ G D U (v :: V₀) hD hU hV₀]
        simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
        try ring
      | append_singleton W b _ =>
        have hb : b ≠ κ := fun e => hV₁ (e ▸ List.mem_append_right _ List.mem_cons_self)
        have hlast : (v :: V₀ ++ κ :: (W ++ [b])).getLast? = some b := by
          rw [show v :: V₀ ++ κ :: (W ++ [b]) = (v :: V₀ ++ κ :: W) ++ [b] by simp,
            List.getLast?_concat]
        have hhead : (v :: V₀ ++ κ :: (W ++ [b])).head? = some v := rfl
        have hsing : v :: V₀ ++ κ :: (W ++ [b]) ≠ [κ] := by
          intro e
          have e' := congrArg List.head? e
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at e'
          exact hv e'
        rw [S6_zero, peel_zero _ hUl (fun e => hb (Option.some.inj (hlast.symm.trans e)))
          (fun e => hv (Option.some.inj (hhead.symm.trans e))) hsing, mul_zero]
        intro τ hτ
        obtain ⟨τ', r, rfl, hr⟩ := perm_three_last hτ
        rw [← List.append_assoc]
        exact peel_zero _ (getLast_ne_of_not_mem (G.free_block hU hr)) (G.E_getLast_ne hb hlast hr)
          (G.E_head_ne hv hhead hr) (G.E_single_ne hv hhead hr)

/-- **L-fact.** For a symmetric table on the cut hyperplane of the block, the weighted sum of
`linearRec` over the six fillings of the block of the column word factorises through the
collapsed table, when the block of the row word lies inside one of its two words. -/
theorem L_fact (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t x y + t x z + t y z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (G : Good g κ x y z) (D : List ℕ) :
    ∀ U V : List ℕ, D.Nodup → κ ∈ D → (U ++ V).Nodup → κ ∈ U ++ V →
      S6 t x y z (fun τ =>
          linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V) (E g κ τ D)) =
        nb t [x, y, z] * linearRec (ctab t g κ [x, y, z]) U V D := by
  induction D using List.reverseRecOn with
  | nil => intro U V _ h; exact absurd h List.not_mem_nil
  | append_singleton D a ih =>
    intro U V hD hkD hUV hk
    by_cases ha : a = κ
    · subst ha
      exact L_end t hts htT hxy hxz hyz G D U V (not_mem_mid hD).1 hUV hk
    · have hkD' : κ ∈ D := by
        rcases List.mem_append.mp hkD with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm ha
      have hDn : D.Nodup := hD.sublist (List.sublist_append_left _ _)
      rw [S6_congr t x y z _ _ fun τ hτ => L_step t G ha U V D hk hτ,
        S6_add, S6_sub, S6_add, S6_ite, S6_ite, S6_ite, S6_ite, S6_single t hxy hxz hyz, L_snoc]
      have i1 : (if U.getLast? = some a then S6 t x y z (fun τ =>
          linearRec t (E g κ [x, y, z] U.dropLast) (E g κ [x, y, z] V) (E g κ τ D)) else 0) =
          nb t [x, y, z] * (if U.getLast? = some a then
            linearRec (ctab t g κ [x, y, z]) U.dropLast V D else 0) := by
        by_cases h : U.getLast? = some a
        · rw [if_pos h, if_pos h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.dropLast_sublist U).append (List.Sublist.refl V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ (mem_dropLast_of h (Ne.symm ha) h1)
          · exact List.mem_append_right _ h1
        · rw [if_neg h, if_neg h, mul_zero]
      have i2 : (if V.getLast? = some a then S6 t x y z (fun τ =>
          linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.dropLast) (E g κ τ D)) else 0) =
          nb t [x, y, z] * (if V.getLast? = some a then
            linearRec (ctab t g κ [x, y, z]) U V.dropLast D else 0) := by
        by_cases h : V.getLast? = some a
        · rw [if_pos h, if_pos h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.Sublist.refl U).append (List.dropLast_sublist V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (mem_dropLast_of h (Ne.symm ha) h1)
        · rw [if_neg h, if_neg h, mul_zero]
      have i3 : (if V.head? = some a then S6 t x y z (fun τ =>
          linearRec t (E g κ [x, y, z] U) (E g κ [x, y, z] V.tail) (E g κ τ D)) else 0) =
          nb t [x, y, z] * (if V.head? = some a then
            linearRec (ctab t g κ [x, y, z]) U V.tail D else 0) := by
        by_cases h : V.head? = some a
        · rw [if_pos h, if_pos h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.Sublist.refl U).append (List.tail_sublist V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (mem_tail_of h (Ne.symm ha) h1)
        · rw [if_neg h, if_neg h, mul_zero]
      have i4 : (if V = [a] ∧ U = D then nb t [x, y, z] * wt (ctab t g κ [x, y, z]) a U else 0) =
          nb t [x, y, z] * (if V = [a] ∧ U = D then wt (ctab t g κ [x, y, z]) a U else 0) := by
        split_ifs <;> simp
      rw [i1, i2, i3, i4]
      ring

end

/-! ### I. Splits straddling the block of the row word -/

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

theorem LS1_step (t : ℕ → ℕ → K) (G : Good g κ x y z) {a : ℕ} (ha : a ≠ κ) (U₀ V₁ D : List ℕ)
    (hV₁ : κ ∉ V₁) (τ : List ℕ) :
    linearRec t (U₀.map g ++ [x]) (y :: z :: V₁.map g) (E g κ τ (D ++ [a])) =
      if V₁.getLast? = some a then
        linearRec t (U₀.map g ++ [x]) (y :: z :: V₁.dropLast.map g) (E g κ τ D) else 0 := by
  rw [E_snoc_ne ha, L_snoc, List.getLast?_concat]
  have hxa : x ≠ g a := fun e => G.nx a ha e.symm
  have hya : y ≠ g a := fun e => G.ny a ha e.symm
  have hza : z ≠ g a := fun e => G.nz a ha e.symm
  cases V₁ using List.reverseRecOn with
  | nil => simp [hxa, hya, hza]
  | append_singleton W b _ =>
    have hb : b ≠ κ := fun e => hV₁ (e ▸ List.mem_append_right _ List.mem_cons_self)
    have e1 : y :: z :: (W ++ [b]).map g = (y :: z :: W.map g) ++ [g b] := by simp
    simp only [e1, List.getLast?_concat, List.dropLast_concat]
    by_cases hba : b = a
    · subst hba
      simp [hxa, hya]
    · have hgb : g b ≠ g a := fun e => hba (G.inj b a hb ha e)
      simp [hxa, hya, hba, hgb]

theorem LS2_step (t : ℕ → ℕ → K) (G : Good g κ x y z) {a : ℕ} (ha : a ≠ κ) (U₀ V₁ D : List ℕ)
    (hV₁ : κ ∉ V₁) (τ : List ℕ) :
    linearRec t (U₀.map g ++ [x, y]) (z :: V₁.map g) (E g κ τ (D ++ [a])) =
      if V₁.getLast? = some a then
        linearRec t (U₀.map g ++ [x, y]) (z :: V₁.dropLast.map g) (E g κ τ D) else 0 := by
  have eU : U₀.map g ++ [x, y] = (U₀.map g ++ [x]) ++ [y] := by simp
  rw [E_snoc_ne ha, L_snoc, eU, List.getLast?_concat]
  have hya : y ≠ g a := fun e => G.ny a ha e.symm
  have hza : z ≠ g a := fun e => G.nz a ha e.symm
  cases V₁ using List.reverseRecOn with
  | nil => simp [hya, hza]
  | append_singleton W b _ =>
    have hb : b ≠ κ := fun e => hV₁ (e ▸ List.mem_append_right _ List.mem_cons_self)
    have e1 : z :: (W ++ [b]).map g = (z :: W.map g) ++ [g b] := by simp
    simp only [e1, List.getLast?_concat, List.dropLast_concat]
    by_cases hba : b = a
    · subst hba
      simp [hya, hza]
    · have hgb : g b ≠ g a := fun e => hba (G.inj b a hb ha e)
      simp [hya, hza, hba, hgb]

/-- **Straddle 1.** The split `(…σ₁ | σ₂σ₃…)` of the row word contributes zero on the cut. -/
theorem L_straddle1 (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a)
    (htT : t x y + t x z + t y z = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (G : Good g κ x y z) (U₀ : List ℕ) (hU₀ : κ ∉ U₀) (D : List ℕ) :
    ∀ V₁ : List ℕ, D.Nodup → κ ∈ D → κ ∉ V₁ →
      S6 t x y z (fun τ => linearRec t (U₀.map g ++ [x]) (y :: z :: V₁.map g) (E g κ τ D)) = 0 := by
  have hxb : x ∈ [x, y, z] := by simp
  have hyb : y ∈ [x, y, z] := by simp
  have hzb : z ∈ [x, y, z] := by simp
  have hxA := G.free_block hU₀ hxb
  have hyA := G.free_block hU₀ hyb
  have hzA := G.free_block hU₀ hzb
  induction D using List.reverseRecOn with
  | nil => intro V₁ _ h; exact absurd h List.not_mem_nil
  | append_singleton D a ih =>
    intro V₁ hD hkD hV₁
    by_cases ha : a = κ
    · rw [ha] at hD ⊢
      have hD' := (not_mem_mid hD).1
      simp only [E_snoc_k_free _ hD']
      cases V₁ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, S6_eq]
        rw [cfC1e t x y z x y z _ _ hxA hyA, cfC1e t x y z y x z _ _ hyA hxA,
          cfC1e t x y z y z x _ _ hyA hzA, cfC1e t x y z x z y _ _ hxA hzA,
          cfC1e t x y z z x y _ _ hzA hxA, cfC1e t x y z z y x _ _ hzA hyA]
        by_cases hUD : U₀ = D
        · subst hUD
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
          linear_combination (wt t z (U₀.map g) - wt t y (U₀.map g)) * htT +
            (-wt t y (U₀.map g) - t x z) * hts y x + wt t z (U₀.map g) * hts z y +
            (wt t z (U₀.map g) + t x y) * hts z x
        · have hne : U₀.map g ≠ D.map g := fun e => hUD ((G.map_inj hU₀ hD').mp e)
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb, hne]
      | append_singleton W b _ =>
        have hWb : κ ∉ W ++ [b] := hV₁
        have hB : (W ++ [b]).map g ≠ [] := by simp
        have hxB := G.free_block hWb hxb
        have hyB := G.free_block hWb hyb
        have hzB := G.free_block hWb hzb
        simp only [S6_eq]
        rw [cfC1 t x y z x y z _ _ _ hxA hyA hB hxB hyB hzB,
          cfC1 t x y z y x z _ _ _ hyA hxA hB hyB hxB hzB,
          cfC1 t x y z y z x _ _ _ hyA hzA hB hyB hzB hxB,
          cfC1 t x y z x z y _ _ _ hxA hzA hB hxB hzB hyB,
          cfC1 t x y z z x y _ _ _ hzA hxA hB hzB hxB hyB,
          cfC1 t x y z z y x _ _ _ hzA hyA hB hzB hyB hxB]
        simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
        linear_combination (-linearRec t (U₀.map g) (W.map g ++ [g b]) (D.map g)) * htT +
          (-linearRec t (U₀.map g) (W.map g ++ [g b]) (D.map g)) * hts z x +
          (-linearRec t (U₀.map g) (W.map g ++ [g b]) (D.map g)) * hts z y
    · have hkD' : κ ∈ D := by
        rcases List.mem_append.mp hkD with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm ha
      have hDn : D.Nodup := hD.sublist (List.sublist_append_left _ _)
      rw [S6_congr t x y z _ _ fun τ _ => LS1_step t G ha U₀ V₁ D hV₁ τ, S6_ite]
      split_ifs
      · exact ih _ hDn hkD' (fun m => hV₁ (List.dropLast_subset _ m))
      · rfl

/-- **Straddle 2.** The split `(…σ₁σ₂ | σ₃…)` of the row word contributes zero on the cut. -/
theorem L_straddle2 (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a)
    (htT : t x y + t x z + t y z = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (G : Good g κ x y z) (U₀ : List ℕ) (hU₀ : κ ∉ U₀) (D : List ℕ) :
    ∀ V₁ : List ℕ, D.Nodup → κ ∈ D → κ ∉ V₁ →
      S6 t x y z (fun τ => linearRec t (U₀.map g ++ [x, y]) (z :: V₁.map g) (E g κ τ D)) = 0 := by
  have hxb : x ∈ [x, y, z] := by simp
  have hyb : y ∈ [x, y, z] := by simp
  have hzb : z ∈ [x, y, z] := by simp
  have hxA := G.free_block hU₀ hxb
  have hyA := G.free_block hU₀ hyb
  have hzA := G.free_block hU₀ hzb
  induction D using List.reverseRecOn with
  | nil => intro V₁ _ h; exact absurd h List.not_mem_nil
  | append_singleton D a ih =>
    intro V₁ hD hkD hV₁
    by_cases ha : a = κ
    · rw [ha] at hD ⊢
      have hD' := (not_mem_mid hD).1
      simp only [E_snoc_k_free _ hD']
      cases V₁ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, S6_eq]
        rw [cfC2e t x y z x y z _ _ hxA, cfC2e t x y z y x z _ _ hyA,
          cfC2e t x y z y z x _ _ hyA, cfC2e t x y z x z y _ _ hxA,
          cfC2e t x y z z x y _ _ hzA, cfC2e t x y z z y x _ _ hzA]
        by_cases hUD : U₀ = D
        · subst hUD
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
          linear_combination (-wt t z (U₀.map g) - t x z) * htT +
            (-wt t z (U₀.map g) - t x z) * hts z y - (t x y + t x z) * hts z x
        · have hne : U₀.map g ≠ D.map g := fun e => hUD ((G.map_inj hU₀ hD').mp e)
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb, hne]
      | append_singleton W b _ =>
        have hWb : κ ∉ W ++ [b] := hV₁
        have hB : (W ++ [b]).map g ≠ [] := by simp
        have hxB := G.free_block hWb hxb
        have hyB := G.free_block hWb hyb
        have hzB := G.free_block hWb hzb
        simp only [S6_eq]
        rw [cfC2 t x y z x y z _ _ _ hxA hyA hB hxB hyB hzB,
          cfC2 t x y z y x z _ _ _ hyA hxA hB hyB hxB hzB,
          cfC2 t x y z y z x _ _ _ hyA hzA hB hyB hzB hxB,
          cfC2 t x y z x z y _ _ _ hxA hzA hB hxB hzB hyB,
          cfC2 t x y z z x y _ _ _ hzA hxA hB hzB hxB hyB,
          cfC2 t x y z z y x _ _ _ hzA hyA hB hzB hyB hxB]
        simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
        linear_combination (linearRec t (U₀.map g) (W.map g ++ [g b]) (D.map g)) * htT +
          (linearRec t (U₀.map g) (W.map g ++ [g b]) (D.map g)) * hts z y
    · have hkD' : κ ∈ D := by
        rcases List.mem_append.mp hkD with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm ha
      have hDn : D.Nodup := hD.sublist (List.sublist_append_left _ _)
      rw [S6_congr t x y z _ _ fun τ _ => LS2_step t G ha U₀ V₁ D hV₁ τ, S6_ite]
      split_ifs
      · exact ih _ hDn hkD' (fun m => hV₁ (List.dropLast_subset _ m))
      · rfl

end

/-! ### J. The boundary sum -/

theorem splitSum_block (f : List ℕ → List ℕ → K) (x y z : ℕ) (A B : List ℕ) :
    splitSum f (A ++ ([x, y, z] ++ B)) =
      splitSum (fun U V => f U (V ++ ([x, y, z] ++ B))) A + f A ([x, y, z] ++ B) +
        f (A ++ [x]) (y :: z :: B) + f (A ++ [x, y]) (z :: B) +
        splitSum (fun U V => f (A ++ ([x, y, z] ++ U)) V) B := by
  simp only [splitSum_append, List.cons_append, List.nil_append, splitSum_cons, List.append_nil]
  ring

theorem splitSum_mid (h : List ℕ → List ℕ → K) (A B : List ℕ) (k : ℕ) :
    splitSum h (A ++ k :: B) =
      splitSum (fun U V => h U (V ++ k :: B)) A + h A (k :: B) +
        splitSum (fun U V => h (A ++ k :: U) V) B := by
  simp only [splitSum_append, splitSum_cons, List.append_nil]
  ring

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

/-- **B-fact.** The first-word boundary sum factorises through the collapsed table. -/
theorem B_fact (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t x y + t x z + t y z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (G : Good g κ x y z) (β δ : List ℕ)
    (hβ : β.Nodup) (hkβ : κ ∈ β) (hδ : δ.Nodup) (hkδ : κ ∈ δ) {e : ℕ} (he : e ≠ κ) :
    S6 t x y z (fun τ => Bv t (g e) (E g κ [x, y, z] β) (E g κ τ δ)) =
      nb t [x, y, z] * Bv (ctab t g κ [x, y, z]) e β δ := by
  obtain ⟨B₀, B₁, rfl⟩ := List.append_of_mem hkβ
  obtain ⟨hB₀, hB₁⟩ := not_mem_mid hβ
  rw [E_mid _ hB₀ hB₁]
  unfold Bv
  simp only [splitSum_block]
  rw [S6_add, S6_add, S6_add, S6_add, S6_splitSum, S6_splitSum, splitSum_mid, splitSum_map,
    splitSum_map]
  have t1 : splitSum (fun U V => S6 t x y z fun τ =>
      kd t (g e) (V.map g ++ ([x, y, z] ++ B₁.map g)) *
        linearRec t (U.map g) (V.map g ++ ([x, y, z] ++ B₁.map g)) (E g κ τ δ)) B₀ =
      nb t [x, y, z] * splitSum (fun U V => kd (ctab t g κ [x, y, z]) e (V ++ κ :: B₁) *
        linearRec (ctab t g κ [x, y, z]) U (V ++ κ :: B₁) δ) B₀ := by
    rw [← splitSum_mul]
    apply splitSum_congr
    intro U V hUV _
    have hU : κ ∉ U := fun m => hB₀ (hUV ▸ List.mem_append_left _ m)
    have hV : κ ∉ V := fun m => hB₀ (hUV ▸ List.mem_append_right _ m)
    have hw : U ++ (V ++ κ :: B₁) = B₀ ++ κ :: B₁ := by rw [← hUV, List.append_assoc]
    rw [S6_mul, ← E_free (σ := [x, y, z]) hU, ← E_mid [x, y, z] hV hB₁,
      L_fact t hts htT hxy hxz hyz G δ U (V ++ κ :: B₁) hδ hkδ (hw ▸ hβ) (by simp),
      kd_E t _ he]
    ring
  have t2 : (S6 t x y z fun τ => kd t (g e) ([x, y, z] ++ B₁.map g) *
      linearRec t (B₀.map g) ([x, y, z] ++ B₁.map g) (E g κ τ δ)) =
      nb t [x, y, z] * (kd (ctab t g κ [x, y, z]) e (κ :: B₁) *
        linearRec (ctab t g κ [x, y, z]) B₀ (κ :: B₁) δ) := by
    rw [S6_mul, ← E_free (σ := [x, y, z]) hB₁, ← E_cons_k, ← E_free (σ := [x, y, z]) hB₀,
      L_fact t hts htT hxy hxz hyz G δ B₀ (κ :: B₁) hδ hkδ hβ (by simp), kd_E t _ he]
    ring
  have t3 : (S6 t x y z fun τ => kd t (g e) (y :: z :: B₁.map g) *
      linearRec t (B₀.map g ++ [x]) (y :: z :: B₁.map g) (E g κ τ δ)) = 0 := by
    rw [S6_mul, L_straddle1 t hts htT hxy hxz hyz G B₀ hB₀ δ B₁ hδ hkδ hB₁, mul_zero]
  have t4 : (S6 t x y z fun τ => kd t (g e) (z :: B₁.map g) *
      linearRec t (B₀.map g ++ [x, y]) (z :: B₁.map g) (E g κ τ δ)) = 0 := by
    rw [S6_mul, L_straddle2 t hts htT hxy hxz hyz G B₀ hB₀ δ B₁ hδ hkδ hB₁, mul_zero]
  have t5 : splitSum (fun U V => S6 t x y z fun τ =>
      kd t (g e) (V.map g) *
        linearRec t (B₀.map g ++ ([x, y, z] ++ U.map g)) (V.map g) (E g κ τ δ)) B₁ =
      nb t [x, y, z] * splitSum (fun U V => kd (ctab t g κ [x, y, z]) e V *
        linearRec (ctab t g κ [x, y, z]) (B₀ ++ κ :: U) V δ) B₁ := by
    rw [← splitSum_mul]
    apply splitSum_congr
    intro U V hUV _
    have hU : κ ∉ U := fun m => hB₁ (hUV ▸ List.mem_append_left _ m)
    have hV : κ ∉ V := fun m => hB₁ (hUV ▸ List.mem_append_right _ m)
    have hw : B₀ ++ κ :: U ++ V = B₀ ++ κ :: B₁ := by rw [← hUV]; simp
    rw [S6_mul, ← E_mid [x, y, z] hB₀ hU, ← E_free (σ := [x, y, z]) hV,
      L_fact t hts htT hxy hxz hyz G δ (B₀ ++ κ :: U) V hδ hkδ (hw ▸ hβ) (by simp),
      kd_E t _ he]
    ring
  rw [t1, t2, t3, t4, t5]
  ring

end

/-! ### K. The partial block (the source of `e₃`), the correction and the period -/

section
variable (t : ℕ → ℕ → K)

theorem PB2 (x y : ℕ) (A DL : List ℕ) (hxA : x ∉ A) :
    Bv t y (A ++ [x]) (DL ++ [x]) =
      Bv t y A DL + t x y * splitSum (fun U V => linearRec t U V DL) A +
        (if A = DL then t x y * wt t x A else 0) := by
  unfold Bv
  simp only [splitSum_append, splitSum_cons, splitSum_nil, List.append_nil, add_zero, kd_cons,
    kd_nil, peel_V1 t A DL x x (getLast_ne_of_not_mem hxA)]
  have h1 : splitSum (fun U V => kd t y (V ++ [x]) * linearRec t U (V ++ [x]) (DL ++ [x])) A =
      splitSum (fun U V => kd t y V * linearRec t U V DL) A +
        t x y * splitSum (fun U V => linearRec t U V DL) A := by
    rw [← splitSum_mul, ← splitSum_add]
    apply splitSum_congr
    intro U V hUV hV
    have hxU : x ∉ U := fun m => hxA (hUV ▸ List.mem_append_left _ m)
    have hxV : x ∉ V := fun m => hxA (hUV ▸ List.mem_append_right _ m)
    rw [kd_append, kd_cons, kd_nil, add_zero,
      peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hxU) (head_ne_of_not_mem hxV) hV, if_pos rfl]
    ring
  rw [h1]
  by_cases h : A = DL <;> simp [h]

theorem PB3 (x y z : ℕ) (A DL : List ℕ) (hxA : x ∉ A) (hyA : y ∉ A) (hxy : x ≠ y) :
    Bv t z (A ++ [x, y]) (DL ++ [x, y]) =
      Bv t z A DL + (t x z + t y z) * splitSum (fun U V => linearRec t U V DL) A +
        (if A = DL then (t x z + t y z) * wt t x A + t y z * (wt t y A + t y x) else 0) := by
  have eD : DL ++ [x, y] = (DL ++ [x]) ++ [y] := by simp
  unfold Bv
  simp only [splitSum_append, splitSum_cons, splitSum_nil, List.append_nil, add_zero, kd_cons,
    kd_nil]
  rw [eD, peel_V2s t A (DL ++ [x]) x y y (getLast_ne_of_not_mem hyA), if_pos rfl,
    if_neg hxy, sub_zero, peel_V1 t A DL x x (getLast_ne_of_not_mem hxA), peel_UV1, if_neg hxy]
  have h1 : splitSum (fun U V => kd t z (V ++ [x, y]) *
      linearRec t U (V ++ [x, y]) ((DL ++ [x]) ++ [y])) A =
      splitSum (fun U V => kd t z V * linearRec t U V DL) A +
        (t x z + t y z) * splitSum (fun U V => linearRec t U V DL) A := by
    rw [← splitSum_mul, ← splitSum_add]
    apply splitSum_congr
    intro U V hUV hV
    have hxU : x ∉ U := fun m => hxA (hUV ▸ List.mem_append_left _ m)
    have hxV : x ∉ V := fun m => hxA (hUV ▸ List.mem_append_right _ m)
    have hyU : y ∉ U := fun m => hyA (hUV ▸ List.mem_append_left _ m)
    have hyV : y ∉ V := fun m => hyA (hUV ▸ List.mem_append_right _ m)
    have eV : V ++ [x, y] = (V ++ [x]) ++ [y] := by simp
    rw [eV, peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hyU)
        (by rw [head_append_ne_nil hV]; exact head_ne_of_not_mem hyV) (by simp), if_pos rfl,
      peel_Vr _ _ _ _ _ _ (getLast_ne_of_not_mem hxU) (head_ne_of_not_mem hxV) hV, if_pos rfl,
      kd_append, kd_append, kd_cons, kd_cons, kd_nil]
    ring
  rw [h1]
  by_cases h : A = DL
  · subst h
    simp [wt_snoc] <;> ring
  · have h' : ¬(A ++ [x] = DL ++ [x]) := fun e => h (snoc_inj.mp e).1
    simp [h, h']

theorem PB4 (x y z : ℕ) (A DL : List ℕ) (hxA : x ∉ A) (hyA : y ∉ A) (hxy : x ≠ y) :
    Bv t z (A ++ [x, y]) (DL ++ [y, x]) = if A = DL then -(t x z * wt t y A) else 0 := by
  have eD : DL ++ [y, x] = (DL ++ [y]) ++ [x] := by simp
  unfold Bv
  simp only [splitSum_append, splitSum_cons, splitSum_nil, List.append_nil, add_zero, kd_cons,
    kd_nil]
  rw [eD, peel_V2s t A (DL ++ [y]) x y x (getLast_ne_of_not_mem hxA), if_neg (Ne.symm hxy),
    if_pos rfl, zero_sub, peel_V1 t A DL y y (getLast_ne_of_not_mem hyA), peel_UV1, if_pos rfl,
    peel_V1 t A DL y y (getLast_ne_of_not_mem hyA)]
  have h1 : splitSum (fun U V => kd t z (V ++ [x, y]) *
      linearRec t U (V ++ [x, y]) ((DL ++ [y]) ++ [x])) A = 0 := by
    rw [← splitSum_zero A]
    apply splitSum_congr
    intro U V hUV hV
    have hxU : x ∉ U := fun m => hxA (hUV ▸ List.mem_append_left _ m)
    have hxV : x ∉ V := fun m => hxA (hUV ▸ List.mem_append_right _ m)
    have hl : (V ++ [x, y]).getLast? ≠ some x := by
      rw [show V ++ [x, y] = (V ++ [x]) ++ [y] by simp, List.getLast?_concat]
      exact fun e => hxy (Option.some.inj e).symm
    have hh : (V ++ [x, y]).head? ≠ some x := by
      rw [head_append_ne_nil hV]; exact head_ne_of_not_mem hxV
    have hs : V ++ [x, y] ≠ [x] := by
      intro e
      have := congrArg List.length e
      simp at this
    rw [peel_zero _ (getLast_ne_of_not_mem hxU) hl hh hs, mul_zero]
  rw [h1]
  by_cases h : A = DL <;> simp [h, hxy, Ne.symm hxy] <;> ring

end

section
variable {g : ℕ → ℕ} {κ x y z : ℕ}

/-- **C-fact.** The common-suffix correction factorises through the collapsed table, up to the
diagonal term `t x y * t y z * t x z` on the diagonal row. -/
theorem C_fact (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t x y + t x z + t y z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (G : Good g κ x y z) (δ : List ℕ) :
    ∀ β : List ℕ, β.Nodup → κ ∈ β → δ.Nodup → κ ∈ δ →
      S6 t x y z (fun τ => Cv t (E g κ [x, y, z] β) (E g κ τ δ)) =
        nb t [x, y, z] * Cv (ctab t g κ [x, y, z]) β δ +
          if β = δ then t x y * t y z * t x z else 0 := by
  have hxb : x ∈ [x, y, z] := by simp
  have hyb : y ∈ [x, y, z] := by simp
  induction δ using List.reverseRecOn with
  | nil => intro β _ _ _ h; exact absurd h List.not_mem_nil
  | append_singleton δ d ih =>
    intro β hβ hkβ hδ hkδ
    cases β using List.reverseRecOn with
    | nil => exact absurd hkβ List.not_mem_nil
    | append_singleton β b _ =>
      by_cases hb : b = κ <;> by_cases hd : d = κ
      · rw [hb] at hβ ⊢
        rw [hd] at hδ ⊢
        have hβ' := (not_mem_mid hβ).1
        have hδ' := (not_mem_mid hδ).1
        have hxA := G.free_block hβ' hxb
        have hyA := G.free_block hβ' hyb
        simp only [E_snoc_k_free _ hδ', E_snoc_k_free _ hβ', S6_eq, cfCv]
        rw [PB2 t x y _ _ hxA, PB3 t x y z _ _ hxA hyA hxy, PB4 t x y z _ _ hxA hyA hxy,
          Cv_snoc, if_pos rfl, Cv_free t _ G δ β hβ' hδ', Bv_free_k t G hβ' hδ']
        by_cases hβδ : β = δ
        · subst hβδ
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb]
          linear_combination (t x z * (splitSum (fun U V => linearRec t U V (β.map g)) (β.map g) +
            wt t x (β.map g))) * htT + (t x z * t y z) * hts y x
        · have hne : β.map g ≠ δ.map g := fun e => hβδ ((G.map_inj hβ' hδ').mp e)
          have hne2 : β ++ [κ] ≠ δ ++ [κ] := fun e => hβδ (snoc_inj.mp e).1
          simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, nb, hne, hne2]
          linear_combination (-(t x z * splitSum (fun U V => linearRec t U V (δ.map g))
            (β.map g))) * htT
      · rw [hb] at hβ ⊢
        have hβ' := (not_mem_mid hβ).1
        rw [S6_zero, Cv_snoc, if_neg (fun e => hd e.symm)]
        · have hne : β ++ [κ] ≠ δ ++ [d] := fun e => hd (snoc_inj.mp e).2.symm
          simp [hne]
        · intro τ _
          rw [E_snoc_k_free _ hβ', E_snoc_ne hd,
            show β.map g ++ [x, y, z] = (β.map g ++ [x, y]) ++ [z] by simp, Cv_snoc,
            if_neg (fun e => G.nz d hd e.symm)]
      · rw [hd] at hδ ⊢
        have hδ' := (not_mem_mid hδ).1
        rw [S6_zero, Cv_snoc, if_neg hb]
        · have hne : β ++ [b] ≠ δ ++ [κ] := fun e => hb (snoc_inj.mp e).2
          simp [hne]
        · intro τ hτ
          obtain ⟨τ', r, rfl, hr⟩ := perm_three_last hτ
          rw [E_snoc_ne hb, E_snoc_k_free _ hδ', ← List.append_assoc, Cv_snoc,
            if_neg (show g b ≠ r from fun e => G.ne_block hb (e ▸ hr))]
      · have hβn : β.Nodup := hβ.sublist (List.sublist_append_left _ _)
        have hδn : δ.Nodup := hδ.sublist (List.sublist_append_left _ _)
        have hkβ' : κ ∈ β := by
          rcases List.mem_append.mp hkβ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hb
        have hkδ' : κ ∈ δ := by
          rcases List.mem_append.mp hkδ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hd
        simp only [E_snoc_ne hb, E_snoc_ne hd, Cv_snoc]
        by_cases hbd : b = d
        · subst hbd
          simp only [eq_self_iff_true, ↓reduceIte]
          rw [S6_sub, ih β hβn hkβ' hδn hkδ', B_fact t hts htT hxy hxz hyz G β δ hβn hkβ' hδn hkδ' hb]
          have hs : (β ++ [b] = δ ++ [b]) ↔ β = δ := by
            rw [snoc_inj]
            simp
          simp only [hs]
          ring
        · have hg : g b ≠ g d := fun e => hbd (G.inj b d hb hd e)
          have hne : β ++ [b] ≠ δ ++ [d] := fun e => hbd (snoc_inj.mp e).2
          simp [hg, hbd, hne, S6_eq]

/-- **P-fact.** The explicit 081 period factorises through the collapsed table, up to the
diagonal term. -/
theorem P_fact (t : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t x y + t x z + t y z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (G : Good g κ x y z) (β δ : List ℕ)
    (hβ : β.Nodup) (hkβ : κ ∈ β) (hδ : δ.Nodup) (hkδ : κ ∈ δ) {e : ℕ} (he : e ≠ κ) :
    S6 t x y z (fun τ => Pv t (g e) (E g κ [x, y, z] β) (E g κ τ δ)) =
      nb t [x, y, z] * Pv (ctab t g κ [x, y, z]) e β δ +
        if β = δ then t x y * t y z * t x z else 0 := by
  unfold Pv
  rw [S6_sub, C_fact t hts htT hxy hxz hyz G δ β hβ hkβ hδ hkδ,
    B_fact t hts htT hxy hxz hyz G β δ hβ hkβ hδ hkδ he]
  ring

end

/-! ### L. Congruence in the table and symmetric products -/

section
variable (t t' : ℕ → ℕ → K) (P : ℕ → Prop)

theorem wt_congr (hP : ∀ a b, P a → P b → t a b = t' a b) (h1 : P 1) {r : ℕ} (hr : P r)
    {U : List ℕ} (hU : ∀ a ∈ U, P a) : wt t r U = wt t' r U := by
  unfold wt
  congr 1
  apply List.map_congr_left
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hP _ _ hr h1
  · exact hP _ _ hr (hU u hu)

theorem L_congr (hP : ∀ a b, P a → P b → t a b = t' a b) (h1 : P 1) (D : List ℕ) :
    ∀ U V : List ℕ, (∀ a ∈ D, P a) → (∀ a ∈ U, P a) →
      linearRec t U V D = linearRec t' U V D := by
  induction D using List.reverseRecOn with
  | nil => intro U V _ _; rfl
  | append_singleton D x ih =>
    intro U V hD hU
    have hD' : ∀ a ∈ D, P a := fun a ha => hD a (List.mem_append_left _ ha)
    have hx : P x := hD x (List.mem_append_right _ List.mem_cons_self)
    have hUd : ∀ a ∈ U.dropLast, P a := fun a ha => hU a (List.dropLast_subset _ ha)
    rw [L_snoc, L_snoc, ih U.dropLast V hD' hUd, ih U V.dropLast hD' hU, ih U V.tail hD' hU,
      wt_congr t t' P hP h1 hx hU]

theorem Bv_congr (hP : ∀ a b, P a → P b → t a b = t' a b) (h1 : P 1) {y : ℕ} (hy : P y)
    (β δ : List ℕ) (hβ : ∀ a ∈ β, P a) (hδ : ∀ a ∈ δ, P a) : Bv t y β δ = Bv t' y β δ := by
  unfold Bv
  apply splitSum_congr
  intro U V hUV _
  have hU : ∀ a ∈ U, P a := fun a ha => hβ a (hUV ▸ List.mem_append_left _ ha)
  have hV : ∀ a ∈ V, P a := fun a ha => hβ a (hUV ▸ List.mem_append_right _ ha)
  have hk : kd t y V = kd t' y V := by
    unfold kd
    congr 1
    exact List.map_congr_left fun i hi => hP _ _ (hV i hi) hy
  rw [hk, L_congr t t' P hP h1 δ U V hδ hU]

theorem Cv_congr (hP : ∀ a b, P a → P b → t a b = t' a b) (h1 : P 1) (δ : List ℕ) :
    ∀ β : List ℕ, (∀ a ∈ β, P a) → (∀ a ∈ δ, P a) → Cv t β δ = Cv t' β δ := by
  induction δ using List.reverseRecOn with
  | nil => intro β _ _; rw [Cv_nil_col, Cv_nil_col]
  | append_singleton δ d ih =>
    intro β hβ hδ
    cases β using List.reverseRecOn with
    | nil => rw [Cv_nil_row, Cv_nil_row]
    | append_singleton β b _ =>
      have hβ' : ∀ a ∈ β, P a := fun a ha => hβ a (List.mem_append_left _ ha)
      have hδ' : ∀ a ∈ δ, P a := fun a ha => hδ a (List.mem_append_left _ ha)
      have hd : P d := hδ d (List.mem_append_right _ List.mem_cons_self)
      rw [Cv_snoc, Cv_snoc, ih β hβ' hδ', Bv_congr t t' P hP h1 hd β δ hβ' hδ']

theorem Pv_congr (hP : ∀ a b, P a → P b → t a b = t' a b) (h1 : P 1) {e : ℕ} (he : P e)
    (β δ : List ℕ) (hβ : ∀ a ∈ β, P a) (hδ : ∀ a ∈ δ, P a) : Pv t e β δ = Pv t' e β δ := by
  unfold Pv
  rw [Cv_congr t t' P hP h1 δ β hβ hδ, Bv_congr t t' P hP h1 he β δ hβ hδ]

end

/-- The product over the three pairs of a symmetric table does not depend on the ordering. -/
theorem e3_perm (t : ℕ → ℕ → K) (ht : ∀ a b, t a b = t b a) {x y z a b c : ℕ}
    (h : [x, y, z] ∈ [a, b, c].permutations') :
    t a b * t b c * t c a = t x y * t y z * t x z := by
  simp only [List.permutations', List.permutations'Aux, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;>
  first
    | ring1
    | (rw [ht b a] <;> ring1)
    | (rw [ht c b] <;> ring1)
    | (rw [ht a c] <;> ring1)
    | (rw [ht b a, ht c b] <;> ring1)
    | (rw [ht b a, ht a c] <;> ring1)
    | (rw [ht c b, ht a c] <;> ring1)
    | (rw [ht b a, ht c b, ht a c] <;> ring1)

/-! ### M. The anchored block `{1, y, z}`: small values -/

/-- `linearRec` vanishes unless the two current words exhaust the column word. -/
theorem L_len (t : ℕ → ℕ → K) (D : List ℕ) :
    ∀ U V : List ℕ, U.length + V.length ≠ D.length → linearRec t U V D = 0 := by
  induction D using List.reverseRecOn with
  | nil => intro U V _; rfl
  | append_singleton D x ih =>
    intro U V h
    simp only [List.length_append, List.length_singleton] at h
    rw [L_snoc]
    have h1 : (if U.getLast? = some x then linearRec t U.dropLast V D else 0) = 0 := by
      split_ifs with hU
      · have hne : U ≠ [] := by
          rintro rfl
          simp at hU
        have := List.length_pos_iff.mpr hne
        exact ih _ _ (by rw [List.length_dropLast]; omega)
      · rfl
    have h2 : (if V.getLast? = some x then linearRec t U V.dropLast D else 0) = 0 := by
      split_ifs with hV
      · have hne : V ≠ [] := by
          rintro rfl
          simp at hV
        have := List.length_pos_iff.mpr hne
        exact ih _ _ (by rw [List.length_dropLast]; omega)
      · rfl
    have h3 : (if V.head? = some x then linearRec t U V.tail D else 0) = 0 := by
      split_ifs with hV
      · have hne : V ≠ [] := by
          rintro rfl
          simp at hV
        have := List.length_pos_iff.mpr hne
        exact ih _ _ (by rw [List.length_tail]; omega)
      · rfl
    have h4 : (if V = [x] ∧ U = D then wt t x U else 0) = 0 := by
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp at h
      · rfl
    rw [h1, h2, h3, h4]
    ring

theorem lr_one (t : ℕ → ℕ → K) (a b : ℕ) :
    linearRec t [] [a] [b] = if a = b then t b 1 else 0 := by
  show linearRec t [] [a] ([] ++ [b]) = _
  rw [L_snoc]
  by_cases h : a = b
  · subst h
    simp [wt, L_nil_V]
  · simp [h, L_nil_V]

theorem lr_a (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) : linearRec t [] [y, z] [y, z] = t y 1 := by
  show linearRec t [] [y, z] ([y] ++ [z]) = _
  rw [L_snoc]
  simp [hyz, lr_one]

theorem lr_b (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) :
    linearRec t [] [y, z] [z, y] = -t z 1 := by
  show linearRec t [] [y, z] ([z] ++ [y]) = _
  rw [L_snoc]
  simp [hyz, Ne.symm hyz, lr_one]

theorem lr_c (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) :
    linearRec t [y] [z] [y, z] = t z 1 + t z y := by
  show linearRec t [y] [z] ([y] ++ [z]) = _
  rw [L_snoc]
  simp [hyz, L_nil_V, wt]

theorem lr_d (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) : linearRec t [y] [z] [z, y] = t z 1 := by
  show linearRec t [y] [z] ([z] ++ [y]) = _
  rw [L_snoc]
  simp [hyz, Ne.symm hyz, L_nil_V, lr_one]

theorem Cv_one (t : ℕ → ℕ → K) (a b : ℕ) : Cv t [a] [b] = 0 := by
  show Cv t ([] ++ [a]) ([] ++ [b]) = 0
  rw [Cv_snoc, Cv_nil_row]
  simp [Bv, splitSum_nil]

theorem Cv_yz (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) :
    Cv t [y, z] [y, z] = -(t y z * t y 1) := by
  show Cv t ([y] ++ [z]) ([y] ++ [z]) = _
  rw [Cv_snoc, if_pos rfl, Cv_one]
  simp [Bv, splitSum_cons, splitSum_nil, kd, lr_one]

theorem Cv_zy (t : ℕ → ℕ → K) {y z : ℕ} (hyz : y ≠ z) : Cv t [y, z] [z, y] = 0 := by
  show Cv t ([y] ++ [z]) ([z] ++ [y]) = _
  rw [Cv_snoc, if_neg (Ne.symm hyz)]

/-- The two fillings `1 :: π` of an anchored block `{1, y, z}`, weighted by `nb t (1 :: π)`. -/
def A2 (t : ℕ → ℕ → K) (y z : ℕ) (F : List ℕ → K) : K :=
  F [y, z] * nb t [1, y, z] + F [z, y] * nb t [1, z, y]

/-! ### N. The anchored recursion -/

section
variable {g : ℕ → ℕ} {y z : ℕ}

theorem an_map_inj (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) {A : List ℕ} :
    ∀ {B : List ℕ}, 1 ∉ A → 1 ∉ B → A.map g = B.map g → A = B := by
  induction A with
  | nil =>
    intro B _ _ h
    cases B with
    | nil => rfl
    | cons b B => simp at h
  | cons a A ih =>
    intro B hA hB h
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hg a b (fun e => hA (e ▸ List.mem_cons_self)) (fun e => hB (e ▸ List.mem_cons_self)) h.1,
        ih (fun m => hA (List.mem_cons_of_mem _ m)) (fun m => hB (List.mem_cons_of_mem _ m)) h.2]

theorem an_t1 (t : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgz : ∀ i, i ≠ 1 → g i ≠ z) {U : List ℕ} (hU : 1 ∉ U) {d : ℕ} (hd : d ≠ 1)
    (W D : List ℕ) :
    (if (y :: z :: U.map g).getLast? = some (g d) then
        linearRec t (y :: z :: U.map g).dropLast W D else 0) =
      if U.getLast? = some d then linearRec t (y :: z :: U.dropLast.map g) W D else 0 := by
  cases U using List.reverseRecOn with
  | nil =>
    have h : (y :: z :: List.map g []).getLast? ≠ some (g d) := by
      simpa using fun e => hgz d hd e.symm
    rw [if_neg h, if_neg (by simp)]
  | append_singleton U u _ =>
    have hu : u ≠ 1 := fun e => hU (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hiff : g u = g d ↔ u = d := ⟨hg u d hu hd, fun e => e ▸ rfl⟩
    rw [show y :: z :: (U ++ [u]).map g = (y :: z :: U.map g) ++ [g u] by simp,
      List.getLast?_concat, List.dropLast_concat, List.getLast?_concat, List.dropLast_concat]
    simp only [Option.some.injEq, hiff]

theorem an_t2 (t : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    {V : List ℕ} (hV : 1 ∉ V) {d : ℕ} (hd : d ≠ 1) (U D : List ℕ) :
    (if (V.map g).getLast? = some (g d) then linearRec t U (V.map g).dropLast D else 0) =
      if V.getLast? = some d then linearRec t U (V.dropLast.map g) D else 0 := by
  cases V using List.reverseRecOn with
  | nil => simp
  | append_singleton V v _ =>
    have hv : v ≠ 1 := fun e => hV (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hiff : g v = g d ↔ v = d := ⟨hg v d hv hd, fun e => e ▸ rfl⟩
    rw [List.map_append, List.map_singleton, List.getLast?_concat, List.dropLast_concat,
      List.getLast?_concat, List.dropLast_concat]
    simp only [Option.some.injEq, hiff]

theorem an_t3 (t : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    {V : List ℕ} (hV : 1 ∉ V) {d : ℕ} (hd : d ≠ 1) (U D : List ℕ) :
    (if (V.map g).head? = some (g d) then linearRec t U (V.map g).tail D else 0) =
      if V.head? = some d then linearRec t U (V.tail.map g) D else 0 := by
  cases V with
  | nil => simp
  | cons v V =>
    have hv : v ≠ 1 := fun e => hV (e ▸ List.mem_cons_self)
    have hiff : g v = g d ↔ v = d := ⟨hg v d hv hd, fun e => e ▸ rfl⟩
    simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.some.injEq, hiff]

theorem an_t4 (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) {U V D π : List ℕ}
    (hU : 1 ∉ U) (hV : 1 ∉ V) (hD : 1 ∉ D) {d : ℕ} (hd : d ≠ 1) (hπ : π.length = 2) (w : K) :
    (if V.map g = [g d] ∧ y :: z :: U.map g = π ++ D.map g then w else 0) =
      if π = [y, z] then (if V = [d] ∧ U = D then w else 0) else 0 := by
  have h1 : V.map g = [g d] ↔ V = [d] := by
    constructor
    · intro h
      exact an_map_inj hg hV (by simp only [List.mem_singleton]; exact fun e => hd e.symm)
        (by simpa using h)
    · rintro rfl
      rfl
  have h2 : y :: z :: U.map g = π ++ D.map g ↔ π = [y, z] ∧ U = D := by
    constructor
    · intro h
      have h' : [y, z] ++ U.map g = π ++ D.map g := h
      obtain ⟨e1, e2⟩ := List.append_inj h' (by simp [hπ])
      exact ⟨e1.symm, an_map_inj hg hU hD e2⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [h1, h2]
  by_cases hp : π = [y, z] <;> simp [hp]

theorem an_wt (t c : ℕ → ℕ → K) (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) {U : List ℕ} (hU : 1 ∉ U)
    {d : ℕ} (hd : d ≠ 1) : wt t (g d) (y :: z :: U.map g) = wt c d U := by
  unfold wt
  simp only [List.map_cons, List.sum_cons, List.map_map]
  rw [hc1 d hd]
  have hs : (U.map (c d)).sum = (U.map (t (g d) ∘ g)).sum := by
    congr 1
    exact List.map_congr_left fun u hu => hc d u hd (fun e => hU (e ▸ hu))
  rw [hs]
  ring

theorem an_kd (t c : ℕ → ℕ → K) (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    {V : List ℕ} (hV : 1 ∉ V) {e : ℕ} (he : e ≠ 1) : kd t (g e) (V.map g) = kd c e V := by
  unfold kd
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hv
  exact (hc v e (fun h => hV (h ▸ hv)) he).symm

/-- **Anchored recursion.** With the row block `y z` right after the anchor, the upper
recursion against a column starting with a filling `π` of `{y, z}` is the collapsed lower
recursion when `π = [y, z]` and vanishes otherwise. -/
theorem AL (t c : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgz : ∀ i, i ≠ 1 → g i ≠ z)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) {π : List ℕ}
    (hπ : π.length = 2) (D : List ℕ) :
    ∀ U V : List ℕ, 1 ∉ U → 1 ∉ V → 1 ∉ D →
      linearRec t (y :: z :: U.map g) (V.map g) (π ++ D.map g) =
        if π = [y, z] then linearRec c U V D else 0 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro U V _ _ _
    have h0 : linearRec c U V [] = 0 := rfl
    rw [h0, ite_self, List.map_nil, List.append_nil]
    by_cases hV : V = []
    · rw [hV, List.map_nil, L_nil_V]
    · have := List.length_pos_iff.mpr hV
      exact L_len t π _ _ (by
        simp only [List.length_cons, List.length_map, hπ]
        omega)
  | append_singleton D d ih =>
    intro U V hU hV hD
    have hd : d ≠ 1 := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    have hU1 : 1 ∉ U.dropLast := fun h => hU (List.dropLast_subset _ h)
    have hV1 : 1 ∉ V.dropLast := fun h => hV (List.dropLast_subset _ h)
    have hV2 : 1 ∉ V.tail := fun h => hV (List.mem_of_mem_tail h)
    rw [List.map_append, List.map_singleton, ← List.append_assoc, L_snoc, L_snoc,
      an_t1 t hg hgz hU hd, an_t2 t hg hV hd, an_t3 t hg hV hd,
      an_t4 hg hU hV hD' hd hπ, an_wt t c hc hc1 hU hd,
      ih _ _ hU1 hV hD', ih _ _ hU hV1 hD', ih _ _ hU hV2 hD']
    split_ifs <;> ring

/-- **Anchored straddle reduction.** A current word `S ++ B` whose head `S` is made of block
letters peels against `π ++ D` only letter by letter, down to `S` against `π`. -/
theorem AS (t : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j) {P S π : List ℕ}
    (hP : ∀ i, i ≠ 1 → g i ∉ P) (hS : ∀ i, i ≠ 1 → g i ∉ S) (hSne : S ≠ [])
    (hlen : P.length + S.length = π.length) (D : List ℕ) :
    ∀ B : List ℕ, 1 ∉ B → 1 ∉ D →
      linearRec t P (S ++ B.map g) (π ++ D.map g) = if B = D then linearRec t P S π else 0 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro B hB _
    rw [List.map_nil, List.append_nil]
    by_cases hB0 : B = []
    · rw [hB0, List.map_nil, List.append_nil, if_pos rfl]
    · rw [if_neg hB0]
      have := List.length_pos_iff.mpr hB0
      exact L_len t π _ _ (by simp only [List.length_append, List.length_map]; omega)
  | append_singleton D d ih =>
    intro B hB hD
    have hd : d ≠ 1 := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    rw [List.map_append, List.map_singleton, ← List.append_assoc, L_snoc]
    have h1 : P.getLast? ≠ some (g d) := fun e => hP d hd (List.mem_of_getLast? e)
    have h3 : (S ++ B.map g).head? ≠ some (g d) := by
      rw [head_append_ne_nil hSne]
      exact fun e => hS d hd (List.mem_of_head? e)
    have h4 : ¬(S ++ B.map g = [g d] ∧ P = π ++ D.map g) := by
      rintro ⟨e, -⟩
      apply hS d hd
      have : (S ++ B.map g).head? = some (g d) := by rw [e]; rfl
      rw [head_append_ne_nil hSne] at this
      exact List.mem_of_head? this
    rw [if_neg h1, if_neg h3, if_neg h4]
    cases B using List.reverseRecOn with
    | nil =>
      have h2 : (S ++ List.map g []).getLast? ≠ some (g d) := by
        rw [List.map_nil, List.append_nil]
        exact fun e => hS d hd (List.mem_of_getLast? e)
      rw [if_neg h2, if_neg (by simp)]
      ring
    | append_singleton B b _ =>
      have hb : b ≠ 1 := fun e => hB (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hB' : 1 ∉ B := fun h => hB (List.mem_append_left _ h)
      rw [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast?_concat,
        List.dropLast_concat, ih B hB' hD']
      by_cases hbd : b = d
      · subst hbd
        by_cases hBD : B = D
        · subst hBD
          simp
        · simp [hBD, snoc_inj]
      · have : g b ≠ g d := fun e => hbd (hg b d hb hd e)
        rw [if_neg (by simpa using this), if_neg (by rw [snoc_inj]; exact fun h => hbd h.2)]
        ring

theorem Bv_anch (t c : ℕ → ℕ → K) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgy : ∀ i, i ≠ 1 → g i ≠ y) (hgz : ∀ i, i ≠ 1 → g i ≠ z)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) {π : List ℕ}
    (hπ : π.length = 2) {B D : List ℕ} (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    Bv t (g e) (y :: z :: B.map g) (π ++ D.map g) =
      kd t (g e) (y :: z :: B.map g) * (if B = D then linearRec t [] [y, z] π else 0) +
        (kd t (g e) (z :: B.map g) * (if B = D then linearRec t [y] [z] π else 0) +
          if π = [y, z] then Bv c e B D else 0) := by
  have hS2 : ∀ i, i ≠ 1 → g i ∉ [y, z] := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hgy i hi, hgz i hi⟩
  have hS1 : ∀ i, i ≠ 1 → g i ∉ [z] := fun i hi => by
    simp only [List.mem_singleton]
    exact hgz i hi
  have hP1 : ∀ i, i ≠ 1 → g i ∉ [y] := fun i hi => by
    simp only [List.mem_singleton]
    exact hgy i hi
  have h1 := AS t hg (P := []) (S := [y, z]) (π := π) (fun _ _ => List.not_mem_nil)
    hS2 (by simp) (by simp [hπ]) D B hB hD
  have h2 := AS t hg (P := [y]) (S := [z]) (π := π) hP1 hS1 (by simp) (by simp [hπ]) D B hB hD
  simp only [List.cons_append, List.nil_append] at h1 h2
  have hreg : splitSum (fun U V => kd t (g e) (V.map g) *
      linearRec t (y :: z :: U.map g) (V.map g) (π ++ D.map g)) B =
      if π = [y, z] then Bv c e B D else 0 := by
    by_cases hp : π = [y, z]
    · rw [if_pos hp]
      unfold Bv
      apply splitSum_congr
      intro U V hUV _
      have hU : 1 ∉ U := fun h => hB (hUV ▸ List.mem_append_left _ h)
      have hV : 1 ∉ V := fun h => hB (hUV ▸ List.mem_append_right _ h)
      beta_reduce
      rw [AL t c hg hgz hc hc1 hπ D U V hU hV hD, if_pos hp, an_kd t c hc hV he]
    · rw [if_neg hp]
      refine (splitSum_congr B _ (fun _ _ => (0 : K)) ?_).trans (splitSum_zero B)
      intro U V hUV _
      have hU : 1 ∉ U := fun h => hB (hUV ▸ List.mem_append_left _ h)
      have hV : 1 ∉ V := fun h => hB (hUV ▸ List.mem_append_right _ h)
      beta_reduce
      rw [AL t c hg hgz hc hc1 hπ D U V hU hV hD, if_neg hp, mul_zero]
  unfold Bv
  simp only [splitSum_cons, splitSum_map]
  rw [h1, h2]
  unfold Bv at hreg
  rw [hreg]

/-- **Anchored boundary factorisation.** -/
theorem AB (t c : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t 1 y + t 1 z + t y z = 0)
    (hyz : y ≠ z) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgy : ∀ i, i ≠ 1 → g i ≠ y) (hgz : ∀ i, i ≠ 1 → g i ≠ z)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) {B D : List ℕ}
    (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    A2 t y z (fun π => Bv t (g e) (y :: z :: B.map g) (π ++ D.map g)) =
      nb t [1, y, z] * Bv c e B D := by
  have hne : ([z, y] : List ℕ) ≠ [y, z] := by simp [Ne.symm hyz]
  simp only [A2]
  rw [Bv_anch t c hg hgy hgz hc hc1 (π := [y, z]) rfl hB hD he,
    Bv_anch t c hg hgy hgz hc hc1 (π := [z, y]) rfl hB hD he,
    lr_a t hyz, lr_b t hyz, lr_c t hyz, lr_d t hyz, if_pos rfl, if_neg hne]
  simp only [nb, List.getD_cons_zero, List.getD_cons_succ]
  rw [hts y 1, hts z 1, hts z y]
  split_ifs
  · linear_combination (-(kd t (g e) (z :: B.map g)) * t 1 z) * htT
  · ring

theorem Cv_snoc_ne (t : ℕ → ℕ → K) (X Y : List ℕ) {a b : ℕ} (h : a ≠ b) :
    Cv t (X ++ [a]) (Y ++ [b]) = 0 := by
  rw [Cv_snoc, if_neg h]

/-- **Anchored correction factorisation.** -/
theorem AC (t c : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t 1 y + t 1 z + t y z = 0)
    (hyz : y ≠ z) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgy : ∀ i, i ≠ 1 → g i ≠ y) (hgz : ∀ i, i ≠ 1 → g i ≠ z)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) (D : List ℕ) :
    ∀ B : List ℕ, 1 ∉ B → 1 ∉ D →
      A2 t y z (fun π => Cv t (y :: z :: B.map g) (π ++ D.map g)) =
        nb t [1, y, z] * Cv c B D + if B = D then t 1 y * t y z * t 1 z else 0 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro B hB _
    simp only [A2]
    rw [Cv_nil_col]
    cases B using List.reverseRecOn with
    | nil =>
      simp only [List.map_nil, List.append_nil]
      rw [Cv_yz t hyz, Cv_zy t hyz]
      simp only [↓reduceIte, nb, List.getD_cons_zero, List.getD_cons_succ]
      rw [hts y 1]
      ring
    | append_singleton B b _ =>
      have hb : b ≠ 1 := fun e => hB (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hz : ∀ p q : ℕ, q ∈ [y, z] → Cv t (y :: z :: (B ++ [b]).map g) ([p, q] ++ List.map g []) = 0 := by
        intro p q hq
        rw [show y :: z :: (B ++ [b]).map g = (y :: z :: B.map g) ++ [g b] by simp,
          show [p, q] ++ List.map g [] = [p] ++ [q] by simp]
        apply Cv_snoc_ne
        intro e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hgy b hb e
        · exact hgz b hb e
      rw [hz y z (by simp), hz z y (by simp), if_neg (by simp)]
      ring
  | append_singleton D d ih =>
    intro B hB hD
    have hd : d ≠ 1 := fun e => hD (e ▸ List.mem_append_right _ List.mem_cons_self)
    have hD' : 1 ∉ D := fun h => hD (List.mem_append_left _ h)
    simp only [A2]
    cases B using List.reverseRecOn with
    | nil =>
      have hz : ∀ π : List ℕ, Cv t (y :: z :: List.map g []) (π ++ (D ++ [d]).map g) = 0 := by
        intro π
        rw [show y :: z :: List.map g [] = [y] ++ [z] by simp,
          show π ++ (D ++ [d]).map g = (π ++ D.map g) ++ [g d] by simp]
        exact Cv_snoc_ne t _ _ (fun e => hgz d hd e.symm)
      rw [hz, hz, Cv_nil_row, if_neg (by simp)]
      ring
    | append_singleton B b _ =>
      have hb : b ≠ 1 := fun e => hB (e ▸ List.mem_append_right _ List.mem_cons_self)
      have hB' : 1 ∉ B := fun h => hB (List.mem_append_left _ h)
      have hiff : g b = g d ↔ b = d := ⟨hg b d hb hd, fun e => e ▸ rfl⟩
      have hs : ∀ π : List ℕ, Cv t (y :: z :: (B ++ [b]).map g) (π ++ (D ++ [d]).map g) =
          if b = d then Cv t (y :: z :: B.map g) (π ++ D.map g) -
            Bv t (g d) (y :: z :: B.map g) (π ++ D.map g) else 0 := by
        intro π
        rw [show y :: z :: (B ++ [b]).map g = (y :: z :: B.map g) ++ [g b] by simp,
          show π ++ (D ++ [d]).map g = (π ++ D.map g) ++ [g d] by simp, Cv_snoc]
        simp only [hiff]
      rw [hs, hs, Cv_snoc]
      by_cases hbd : b = d
      · subst hbd
        have hi := ih B hB' hD'
        have hb2 := AB t c hts htT hyz hg hgy hgz hc hc1 hB' hD' hb
        simp only [A2] at hi hb2
        simp only [eq_self_iff_true, ↓reduceIte, snoc_inj, and_true]
        linear_combination hi - hb2
      · simp [hbd, snoc_inj]

/-- **Anchored period factorisation.** -/
theorem AP (t c : ℕ → ℕ → K) (hts : ∀ a b, t a b = t b a) (htT : t 1 y + t 1 z + t y z = 0)
    (hyz : y ≠ z) (hg : ∀ i j, i ≠ 1 → j ≠ 1 → g i = g j → i = j)
    (hgy : ∀ i, i ≠ 1 → g i ≠ y) (hgz : ∀ i, i ≠ 1 → g i ≠ z)
    (hc : ∀ i j, i ≠ 1 → j ≠ 1 → c i j = t (g i) (g j))
    (hc1 : ∀ i, i ≠ 1 → c i 1 = t (g i) 1 + t (g i) y + t (g i) z) {B D : List ℕ}
    (hB : 1 ∉ B) (hD : 1 ∉ D) {e : ℕ} (he : e ≠ 1) :
    A2 t y z (fun π => Pv t (g e) (y :: z :: B.map g) (π ++ D.map g)) =
      nb t [1, y, z] * Pv c e B D + if B = D then t 1 y * t y z * t 1 z else 0 := by
  have hC := AC t c hts htT hyz hg hgy hgz hc hc1 D B hB hD
  have hB2 := AB t c hts htT hyz hg hgy hgz hc hc1 hB hD he
  simp only [A2, Pv] at hC hB2 ⊢
  linear_combination hC - hB2

end

end
end YMEYM.TDomainFactorisation240.BlockAlgebra

/-! ## Part II. The T-domain factorisation -/

namespace YMEYM.TDomainFactorisation240

noncomputable section

open DiskKernelRows HardCutResidueFormula229 HardCutRowReduction234
open DiskActualPeriodSpecialization (actualPeriod)

/-! ### A. Table-language objects and the named `Prop` -/

section

variable {K : Type*} [Field K]

/-- The original labels whose endpoint momenta add up to the lower leg `i` of the Z-factorised
configuration of 234: the block `T` for the marker `0` of `lowerWord`, `[u]` for a surviving
letter `u`, `[n − 1]` and `[n]` for the two half-parents, `[]` otherwise. -/
def lowPre (n : ℕ) (T : List ℕ) (i : ℕ) : List ℕ :=
  if 1 ≤ i ∧ i ≤ lowerN n T - 2 then
    (if (lowerWord n T).getD (i - 1) 0 = 0 then T else [(lowerWord n T).getD (i - 1) 0])
  else if i = lowerN n T - 1 then [n - 1]
  else if i = lowerN n T then [n]
  else []

/-- The lower Mandelstam table as a linear substitution of an arbitrary table `s`:
`lowTable n T s i j = Σ_{u ∈ lowPre i} Σ_{v ∈ lowPre j} s u v`. -/
def lowTable (n : ℕ) (T : List ℕ) (s : ℕ → ℕ → K) (i j : ℕ) : K :=
  ((lowPre n T i).map fun u => ((lowPre n T j).map fun v => s u v).sum).sum

/-- The three-leg Cayley numerator in table language, `N(abc) = − s_{ac}`. -/
def blockNumer3 (s : ℕ → ℕ → K) (τ : List ℕ) : K :=
  -DiskPeriodBG.sp s (τ.getD 0 0) (τ.getD 2 0)

end

section

variable {K : Type*} [Field K] [CharZero K]

/-- **The named `Prop`** (proved for every three-letter block at every symmetric table on the cut
hyperplane, `tableFactorisation_three`, section J). Z1 in the period's own language: for every contracted word `c'`, every block ordering
`σ` with `K₁(c'[σ]) ≠ 0`,
`Σ_τ P(c'[σ], c[τ]) · N₃(τ) = N₃(σ) · P_low(low c', low c) + [c' = c] · e₃`,
with `P = actualPeriod K n s`, `P_low = actualPeriod K n' (lowTable n T s)`, `N₃ = blockNumer3 s`,
`e₃ = s a₁ a₂ · s a₂ a₃ · s a₃ a₁` (234 `e3`). -/
def TDomainTableFactorisation (n : ℕ) (s : ℕ → ℕ → K) (a₁ a₂ a₃ : ℕ)
    (c : List ℕ × List ℕ) : Prop :=
  ∀ c' ∈ cwords n [a₁, a₂, a₃], ∀ σ ∈ blockPerms n [a₁, a₂, a₃] c',
    K1row n s (col c' σ) ≠ 0 →
    ∑ τ ∈ blockPerms n [a₁, a₂, a₃] c,
        actualPeriod K n s (col c' σ) (col c τ) * blockNumer3 s τ =
      blockNumer3 s σ * actualPeriod K (lowerN n [a₁, a₂, a₃]) (lowTable n [a₁, a₂, a₃] s)
          (low n [a₁, a₂, a₃] c') (low n [a₁, a₂, a₃] c) +
        if c' = c then e3 s a₁ a₂ a₃ else 0

end

/-! ### B. The dictionary (proved) -/

section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A bilinear form on a sum of two list sums. -/
theorem bilin_list_sum_right (B : LinearMap.BilinForm K V) (x : V) (g : ℕ → V) (m : List ℕ) :
    B x (m.map g).sum = (m.map fun v => B x (g v)).sum := by
  induction m with
  | nil => simp
  | cons a m ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

theorem bilin_list_sum (B : LinearMap.BilinForm K V) (f g : ℕ → V) (l m : List ℕ) :
    B (l.map f).sum (m.map g).sum = (l.map fun u => (m.map fun v => B (f u) (g v)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih,
      bilin_list_sum_right]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- On the hard labels the endpoint leg `k₀ i` is `atZero (q i)`. -/
theorem k0_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n - 2) : k0 q Q n i = ChiralSoftRegular.atZero (q i) := by
  rw [k0_apply]
  simp only [DiskShiftFamily.legS, hi, and_self, ↓reduceIte]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- On the hard labels the 029 endpoint leg of `s₀` is `k₀ i`. -/
theorem endpointLeg_hard (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n - 2) :
    DiskSource.endpointLegN K (fun j => ChiralSoftRegular.atZero (q j))
      (ChiralSoftRegular.atZero Q) n i = k0 q Q n i := by
  rw [k0_hard q Q hi]
  simp only [DiskSource.endpointLegN, hi, and_self, ↓reduceIte]

omit [CharZero K] in
/-- `s₀ i j = 2 B₀(k₀ i, k₀ j)` on hard labels. -/
theorem s0_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n i j : ℕ} (hi : 1 ≤ i ∧ i ≤ n - 2) (hj : 1 ≤ j ∧ j ≤ n - 2) :
    s0 G q Q n i j = 2 * Matrix.toBilin' G (k0 q Q n i) (k0 q Q n j) := by
  unfold s0 DiskSource.mandelstam
  rw [endpointLeg_hard q Q hi, endpointLeg_hard q Q hj]

omit [CharZero K] in
/-- `s₀` is symmetric for a symmetric metric. -/
theorem s0_symm (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v) (a b : ℕ) :
    s0 G q Q n a b = s0 G q Q n b a := by
  unfold s0 DiskSource.mandelstam
  rw [hsymm]

omit [CharZero K] in
/-- `sp s₀ i j = 2 B₀(k₀ i, k₀ j)` on hard labels, for a symmetric metric. -/
theorem sp_s0_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n i j : ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hi : 1 ≤ i ∧ i ≤ n - 2) (hj : 1 ≤ j ∧ j ≤ n - 2) :
    DiskPeriodBG.sp (s0 G q Q n) i j = 2 * Matrix.toBilin' G (k0 q Q n i) (k0 q Q n j) := by
  unfold DiskPeriodBG.sp
  split_ifs
  · exact s0_hard G q Q hi hj
  · rw [s0_hard G q Q hj hi, hsymm]

omit [CharZero K] in
/-- **Three-leg block numerator.** For a block ordering `τ` of `[a₁, a₂, a₃]` (hard labels, null
legs, symmetric metric), the Cayley numerator of the endpoint legs is `− sp s₀ τ₀ τ₂`. -/
theorem numer_block (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n a₁ a₂ a₃ : ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2) {τ : List ℕ} (hτ : τ.Perm [a₁, a₂, a₃]) :
    CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      blockNumer3 (s0 G q Q n) τ := by
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp (by simpa using hτ.length_eq)
  have hx : 1 ≤ x ∧ x ≤ n - 2 := hTb x (hτ.subset (by simp))
  have hz : 1 ≤ z ∧ z ≤ n - 2 := hTb z (hτ.subset (by simp))
  have hxx : Matrix.toBilin' G (k0 q Q n x) (k0 q Q n x) = 0 := by
    rw [k0_hard q Q hx]; exact hKnull x hx.1 hx.2
  have hzz : Matrix.toBilin' G (k0 q Q n z) (k0 q Q n z) = 0 := by
    rw [k0_hard q Q hz]; exact hKnull z hz.1 hz.2
  have hzx := hsymm (k0 q Q n z) (k0 q Q n x)
  simp only [List.map_cons, List.map_nil, CayleyTrees.numer_three, blockNumer3,
    List.getD_cons_zero, List.getD_cons_succ, sp_s0_hard G q Q hsymm hx hz, map_add,
    LinearMap.add_apply, hxx, hzz, hzx]
  ring

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The lower endpoint leg of the Z-factorised configuration is the sum of the original endpoint
legs over `lowPre`. -/
theorem lowerLeg_eq_sum (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) {n : ℕ}
    {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (i : ℕ) :
    DiskSource.endpointLegN K (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T) i =
      ((lowPre n T i).map (DiskSource.endpointLegN K (fun j => ChiralSoftRegular.atZero (q j))
        (ChiralSoftRegular.atZero Q) n)).sum := by
  have hlen := lowerWord_length (n := n) hT hTnd hTb
  have h3 := three_le_lowerN (n := n) hT hTnd hTb
  by_cases hi : 1 ≤ i ∧ i ≤ lowerN n T - 2
  · have hlt : i - 1 < (lowerWord n T).length := by omega
    have hlegs : (lowerLegs q Q n T).length = (lowerWord n T).length := by
      rw [lowerLegs, List.length_map]
    have hcond : 1 ≤ i ∧ i ≤ (lowerLegs q Q n T).length := ⟨hi.1, by omega⟩
    set u := (lowerWord n T)[i - 1] with hu
    have hgetD : (lowerWord n T).getD (i - 1) 0 = u := List.getD_eq_getElem _ _ hlt
    have hmem : u ∈ lowerWord n T := List.getElem_mem hlt
    have hL : DiskSource.endpointLegN K (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T) i =
        if u = 0 then (T.map (k0 q Q n)).sum else k0 q Q n u := by
      simp only [DiskSource.endpointLegN, hi, and_self, ↓reduceIte, DiskShiftFamily.kOfList,
        hcond]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [lowerLegs, List.getElem_map, ← hu]
    rw [hL]
    simp only [lowPre, hi, and_self, ↓reduceIte, hgetD]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte]
      congr 1
      exact List.map_congr_left fun t ht => (endpointLeg_hard q Q (hTb t ht)).symm
    · simp only [h0, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      have hu' := (mem_lowerWord hT hTb).mp hmem
      rcases hu' with hu0 | ⟨hstd, _⟩
      · exact absurd hu0 h0
      · exact (endpointLeg_hard q Q (mem_stdWord_iff.mp hstd)).symm
  · have hLHS : DiskSource.endpointLegN K (DiskShiftFamily.kOfList (lowerLegs q Q n T))
        (ChiralSoftRegular.atZero Q) (lowerN n T) i =
        if i = lowerN n T - 1 ∨ i = lowerN n T then (1 / 2 : K) • ChiralSoftRegular.atZero Q
        else 0 := by
      unfold DiskSource.endpointLegN
      simp only [hi, ↓reduceIte]
    have hpre : lowPre n T i =
        if i = lowerN n T - 1 then [n - 1] else if i = lowerN n T then [n] else [] := by
      unfold lowPre
      simp only [hi, ↓reduceIte]
    rw [hLHS, hpre]
    by_cases hi1 : i = lowerN n T - 1
    · subst hi1
      have hn1 : ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
      simp only [true_or, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      unfold DiskSource.endpointLegN
      simp only [hn1, ↓reduceIte, true_or]
    · by_cases hi2 : i = lowerN n T
      · subst hi2
        have hn1 : ¬(1 ≤ n ∧ n ≤ n - 2) := by omega
        simp only [hi1, or_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        unfold DiskSource.endpointLegN
        simp only [hn1, ↓reduceIte, or_true]
      · simp only [hi1, hi2, or_self, ↓reduceIte, List.map_nil, List.sum_nil]

omit [CharZero K] in
/-- **The lower table is a linear substitution of `s₀`.** -/
theorem sLow_eq_lowTable (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    sLow G q Q n T = lowTable n T (s0 G q Q n) := by
  funext i j
  unfold sLow DiskSource.mandelstam lowTable s0 DiskSource.mandelstam
  rw [lowerLeg_eq_sum q Q hn4 hT hTnd hTb i, lowerLeg_eq_sum q Q hn4 hT hTnd hTb j,
    bilin_list_sum, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro u _
  rw [← List.sum_map_mul_left]

/-- **`perLow` is the actual period at `lowTable n T s₀`.** -/
theorem perLow_eq (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (c' c : List ℕ × List ℕ) :
    perLow G q Q n T c' c =
      actualPeriod K (lowerN n T) (lowTable n T (s0 G q Q n)) (low n T c') (low n T c) := by
  rw [perLow, sLow_eq_lowTable G q Q hn4 hT hTnd hTb]

end

/-! ### C. The obstruction at the cut table (proved) -/

section

variable {K : Type*} [Field K]

/-- `sA` only reads the table on pairs of letters of the word. -/
theorem sA_congr (s t : ℕ → ℕ → K) (L : List ℕ) (h : ∀ a ∈ L, ∀ b ∈ L, s a b = t a b) :
    DiskPeriodBG.sA s L = DiskPeriodBG.sA t L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [DiskPeriodBG.sA]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro b hb
      simp only [DiskPeriodBG.sp]
      split_ifs
      · exact h a (by simp) b (by simp [hb])
      · exact h b (by simp [hb]) a (by simp)
    · exact ih fun x hx y hy => h x (by simp [hx]) y (by simp [hy])

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The mass of a word of vectors: `B(Σ v, Σ v) = Σ_l B(v l, v l) + sA (2 B(v ·, v ·))`. -/
theorem sA_two_bilin (B : LinearMap.BilinForm K V) (hsymm : ∀ x y, B x y = B y x)
    (v : ℕ → V) (L : List ℕ) :
    B (L.map v).sum (L.map v).sum =
      (L.map fun l => B (v l) (v l)).sum +
        DiskPeriodBG.sA (fun i j => 2 * B (v i) (v j)) L := by
  induction L with
  | nil => simp [DiskPeriodBG.sA]
  | cons a L ih =>
    have hsp : ∀ b, DiskPeriodBG.sp (fun i j => 2 * B (v i) (v j)) a b = 2 * B (v a) (v b) := by
      intro b
      simp only [DiskPeriodBG.sp]
      split_ifs
      · rfl
      · rw [hsymm]
    simp only [List.map_cons, List.sum_cons, DiskPeriodBG.sA, hsp, map_add, LinearMap.add_apply,
      ih, bilin_list_sum_right, List.sum_map_mul_left]
    rw [hsymm (L.map v).sum (v a), bilin_list_sum_right]
    ring

/-- **Obstruction lemma.** If a word `W` (duplicate-free) contains every letter of a
duplicate-free `T` with `2 ≤ |T|` and `sA s T = 0`, then `W` is not 138-`Regular`: the letters of
`T`, in their order in `W`, form a sublist of zero mass. -/
theorem not_regular_of_sublist_null (s : ℕ → ℕ → K) {T W : List ℕ} (hT2 : 2 ≤ T.length)
    (hTnd : T.Nodup) (hWnd : W.Nodup) (hsub : ∀ t ∈ T, t ∈ W)
    (hmass : DiskPeriodBG.sA s T = 0) : ¬ DiskLeadingInsertion.Regular s W := by
  intro hr
  have hUsub : (W.filter fun x => decide (x ∈ T)).Sublist W := List.filter_sublist
  have hUnd : (W.filter fun x => decide (x ∈ T)).Nodup := hWnd.filter _
  have hperm : (W.filter fun x => decide (x ∈ T)).Perm T := by
    rw [List.perm_ext_iff_of_nodup hUnd hTnd]
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  have hlen : 2 ≤ (W.filter fun x => decide (x ∈ T)).length := by
    rw [hperm.length_eq]; exact hT2
  exact hr _ hUsub hlen (by rw [DiskLeadingDuality.sA_perm s hperm, hmass])

/-- The same obstruction for 137's `ProperRegular` of the full domain word. -/
theorem not_properRegular_of_sublist_null (s : ℕ → ℕ → K) {T W : List ℕ} (x : ℕ)
    (hT2 : 2 ≤ T.length) (hTnd : T.Nodup) (hWnd : W.Nodup) (hsub : ∀ t ∈ T, t ∈ W)
    (hmass : DiskPeriodBG.sA s T = 0) : ¬ DiskAmputatedSine085.ProperRegular s (W ++ [x]) := by
  intro hr
  exact not_regular_of_sublist_null s hT2 hTnd hWnd hsub hmass
    (hr W (List.sublist_append_left W [x]) (by simp))

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **Block mass at the endpoint.** On null hard legs with a symmetric metric,
`sA s₀ T = B₀(K_T, K_T)` with `K_T = Σ_{t ∈ T} k₀ t`. -/
theorem sA_s0_block (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    DiskPeriodBG.sA (s0 G q Q n) T =
      Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum := by
  rw [sA_congr (s0 G q Q n) (fun i j => 2 * Matrix.toBilin' G (k0 q Q n i) (k0 q Q n j)) T
    (fun a ha b hb => s0_hard G q Q (hTb a ha) (hTb b hb)),
    sA_two_bilin (Matrix.toBilin' G) hsymm (k0 q Q n) T]
  have hz : (T.map fun l => Matrix.toBilin' G (k0 q Q n l) (k0 q Q n l)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    rw [k0_hard q Q (hTb l hl)]
    exact hKnull l (hTb l hl).1 (hTb l hl).2
  rw [hz, zero_add]

omit [CharZero K] in
/-- **The block is on the cut at the endpoint**, from 229's literal path hypothesis
`hcut : seriesMetric G (Σ q_T) (Σ q_T) = X · U`. -/
theorem sA_s0_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    {n : ℕ} {T : List ℕ} (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U) :
    DiskPeriodBG.sA (s0 G q Q n) T = 0 := by
  rw [sA_s0_block G q Q hsymm hKnull hTb, map_k0_hard q Q n hTb, ChiralSoftRegular.zero_sum,
    ← ChiralSoftRegular.metric_zero, hcut]
  simp

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- Every letter of a hard block lies in every row word `1 :: r`. -/
theorem block_sub_row {n : ℕ} {T r : List ℕ} (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hr : r ∈ columns n) : ∀ t ∈ T, t ∈ 1 :: r := by
  intro t ht
  have h := hTb t ht
  by_cases h1 : t = 1
  · simp [h1]
  · apply List.mem_cons_of_mem
    have hp := List.mem_permutations'.mp hr
    apply hp.symm.subset
    simp only [hardLabels, List.mem_range'_1]
    omega

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem row_word_nodup {n : ℕ} {r : List ℕ} (hr : r ∈ columns n) : (1 :: r).Nodup := by
  refine List.nodup_cons.mpr ⟨DiskActualPeriodRepresentative.row_no_anchor n r hr,
    DiskActualPeriodRepresentative.column_nodup n r hr⟩

omit [CharZero K] in
/-- **138 is inapplicable on every row at the cut table.** -/
theorem not_regular_row_at_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ} (hT2 : 2 ≤ T.length) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (r : List ℕ) (hr : r ∈ columns n) :
    ¬ DiskLeadingInsertion.Regular (s0 G q Q n) (1 :: r) :=
  not_regular_of_sublist_null (s0 G q Q n) hT2 hTnd (row_word_nodup hr) (block_sub_row hTb hr)
    (sA_s0_cut G q Q hsymm hKnull hTb U hcut)

omit [CharZero K] in
/-- **137 is inapplicable on every row at the cut table.** -/
theorem not_properRegular_row_at_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) {n : ℕ} {T : List ℕ} (hT2 : 2 ≤ T.length) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G (T.map q).sum (T.map q).sum = PowerSeries.X * U)
    (r : List ℕ) (hr : r ∈ columns n) :
    ¬ DiskAmputatedSine085.ProperRegular (s0 G q Q n) (1 :: r ++ [n - 1]) :=
  not_properRegular_of_sublist_null (s0 G q Q n) (n - 1) hT2 hTnd (row_word_nodup hr)
    (block_sub_row hTb hr) (sA_s0_cut G q Q hsymm hKnull hTb U hcut)

end

/-! ### D. The reductions (proved) -/

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Z1 is exactly the named table `Prop` at the cut table.** Under `4 ≤ n`, a duplicate-free
hard block, a symmetric metric and null hard legs, 234 `TDomainFactorisation` with the diagonal
constant `e3 s₀ a₁ a₂ a₃` is equivalent to `TDomainTableFactorisation n s₀ a₁ a₂ a₃ c`. -/
theorem tDomainFactorisation_three_iff_table (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (c : List ℕ × List ℕ) :
    TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c ↔
      TDomainTableFactorisation n (s0 G q Q n) a₁ a₂ a₃ c := by
  have hN : ∀ c'' : List ℕ × List ℕ, ∀ τ ∈ blockPerms n [a₁, a₂, a₃] c'',
      CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
        blockNumer3 (s0 G q Q n) τ := fun c'' τ hτ =>
    numer_block G q Q hsymm hKnull hTb (mem_blockPerms.mp hτ).1
  have hsum : ∀ β : List ℕ, ∑ τ ∈ blockPerms n [a₁, a₂, a₃] c,
      actualPeriod K n (s0 G q Q n) β (col c τ) *
        CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) =
      ∑ τ ∈ blockPerms n [a₁, a₂, a₃] c,
        actualPeriod K n (s0 G q Q n) β (col c τ) * blockNumer3 (s0 G q Q n) τ := fun β =>
    Finset.sum_congr rfl fun τ hτ => by rw [hN c τ hτ]
  unfold TDomainFactorisation TDomainTableFactorisation
  apply forall₂_congr
  intro c' _
  apply forall₂_congr
  intro σ hσ
  rw [hsum, hN c' σ hσ, perLow_eq G q Q hn4 (by simp) hTnd hTb]

/-- **The hand-back reduction of Z1.** The named table `Prop` at the cut table implies 234
`TDomainFactorisation` for the three-letter block. -/
theorem tDomainFactorisation_three_of_table (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (c : List ℕ × List ℕ) (h : TDomainTableFactorisation n (s0 G q Q n) a₁ a₂ a₃ c) :
    TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c :=
  (tDomainFactorisation_three_iff_table G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull c).mpr h

/-- **Kinematics-free sufficient condition.** If the named table `Prop` holds at every symmetric
table on the cut hyperplane `sA s [a₁, a₂, a₃] = 0`, then Z1 holds at the 229 cut (literal path
hypothesis `hcut`). -/
theorem tDomainFactorisation_three_of_cut_tables (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G ([a₁, a₂, a₃].map q).sum ([a₁, a₂, a₃].map q).sum =
      PowerSeries.X * U)
    (c : List ℕ × List ℕ)
    (h : ∀ s : ℕ → ℕ → K, (∀ a b, s a b = s b a) → DiskPeriodBG.sA s [a₁, a₂, a₃] = 0 →
      TDomainTableFactorisation n s a₁ a₂ a₃ c) :
    TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c :=
  tDomainFactorisation_three_of_table G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull c
    (h (s0 G q Q n) (s0_symm G q Q n hsymm) (sA_s0_cut G q Q hsymm hKnull hTb U hcut))

end

/-! ### E. Bridge to the explicit 081 polynomial (proved) -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- On legal basis words, for **every** multiplicity (including the pinned `n = 6` branch of
`family`), the actual period is the evaluation of the explicit division-free 081 polynomial
`representative n β δ = CorrRep β δ − BoundRep (n − 1) β δ`. -/
theorem actualPeriod_eq_representative (n : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) :
    actualPeriod K n s β δ =
      MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
        (DiskActualPeriodRepresentative.representative n β δ) := by
  have hfam : DiskActualPeriodFamily.family n β δ =
      DiskActualPeriodRepresentative.representative n β δ := by
    by_cases h : n = 6
    · subst h
      simp only [DiskActualPeriodFamily.family, ↓reduceIte]
      rw [← DiskActualPeriodFamily.representative_six_pin,
        DiskActualPeriodFamily.colSix_idxSix_of_mem β hβ,
        DiskActualPeriodFamily.colSix_idxSix_of_mem δ hδ]
    · simp only [DiskActualPeriodFamily.family, h, ↓reduceIte]
  unfold actualPeriod DiskShiftFamily.P2of
  rw [hfam]

end

/-! ### F. The 081 period is the explicit recursion `Pv` at the table `sp s` (proved) -/

section

variable {K : Type*} [Field K] [CharZero K]

open BlockAlgebra

theorem eval_pairPolynomial (s : ℕ → ℕ → K) (i j : ℕ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
      (DiskKernelUniversal.pairPolynomial i j) = DiskPeriodBG.sp s i j := by
  unfold DiskKernelUniversal.pairPolynomial DiskPeriodBG.sp
  split_ifs <;> simp

theorem eval_linearRec (s : ℕ → ℕ → K) (U V D : List ℕ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
      (DiskTwoCurrentLinear.linearRec DiskKernelUniversal.pairPolynomial U V D) =
      DiskTwoCurrentLinear.linearRec (DiskPeriodBG.sp s) U V D := by
  rw [DiskTwoCurrentLinear.linearRec_map]
  congr 1
  funext i j
  exact eval_pairPolynomial s i j

omit [CharZero K] in
/-- The first-word deconcatenations of `a :: β` as a split sum over `β`. -/
theorem decomp2_sum (β : List ℕ) : ∀ (a : ℕ) (G : List ℕ → List ℕ → K),
    ((DiskPeriodBG.decomp2 (a :: β)).map fun p => G p.1 p.2).sum =
      splitSum (fun U V => G (a :: U) V) β := by
  induction β with
  | nil => intro a G; simp [DiskPeriodBG.decomp2, splitSum_nil]
  | cons b β ih =>
    intro a G
    simp only [DiskPeriodBG.decomp2, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, splitSum_cons]
    congr 1
    exact ih b (fun P V => G (a :: P) V)

theorem eval_boundary (s : ℕ → ℕ → K) (x : ℕ) (β δ : List ℕ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
      (DiskBoundaryRepresentative.representative x β δ) = Bv (DiskPeriodBG.sp s) x β δ := by
  unfold DiskBoundaryRepresentative.representative Bv
  have h := decomp2_sum β 1 (fun P V => kd (DiskPeriodBG.sp s) x V *
      DiskTwoCurrentLinear.linearRec (DiskPeriodBG.sp s) P.tail V δ)
  simp only [List.tail_cons] at h
  rw [map_list_sum, List.map_map, ← h]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, map_mul, DiskBoundaryRepresentative.kdotPoly,
    DiskTwoCurrentPolynomial.representative, eval_linearRec, map_list_sum, List.map_map, kd]
  congr 2
  apply List.map_congr_left
  intro i _
  exact eval_pairPolynomial s i x

theorem eval_correction (s : ℕ → ℕ → K) (δ : List ℕ) : ∀ β : List ℕ,
    MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2)
      (DiskCorrectionRepresentative.representative β δ) = Cv (DiskPeriodBG.sp s) β δ := by
  induction δ using List.reverseRecOn with
  | nil =>
    intro β
    rw [DiskCorrectionRepresentative.representative_nil_col, map_zero, Cv_nil_col]
  | append_singleton δ d ih =>
    intro β
    cases β using List.reverseRecOn with
    | nil => rw [DiskCorrectionRepresentative.representative_nil_row, map_zero, Cv_nil_row]
    | append_singleton β b _ =>
      rw [DiskCorrectionRepresentative.representative_snoc, Cv_snoc]
      split_ifs
      · rw [map_sub, ih, eval_boundary]
      · exact map_zero _

/-- **The actual period is the explicit recursion.** On legal basis words, 083 `actualPeriod`
equals `Pv (sp s) (n − 1)`: the common-suffix correction minus the first-word boundary sum with the
079 two-current recursion, at the sorted-pair table `sp s`. -/
theorem actualPeriod_eq_Pv (n : ℕ) (s : ℕ → ℕ → K) (β δ : List ℕ) (hβ : β ∈ columns n)
    (hδ : δ ∈ columns n) : actualPeriod K n s β δ = Pv (DiskPeriodBG.sp s) (n - 1) β δ := by
  rw [actualPeriod_eq_representative n s β δ hβ hδ]
  unfold DiskActualPeriodRepresentative.representative Pv
  rw [map_sub, eval_correction, eval_boundary]

end

/-! ### G. The lower letter map of the Z-factorised configuration (proved) -/

section

open BlockAlgebra

/-- The lower letter map: lower label `i ↦` the upper label it stands for (the `lowerWord` letter
at position `i − 1` for `1 ≤ i ≤ n' − 2`, the half-parent `n − 1` for `i = n' − 1`, and an injective
padding `i + 2n` elsewhere; the padding is never read on basis words). -/
def lowG (n : ℕ) (T : List ℕ) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ lowerN n T - 2 then (lowerWord n T).getD (i - 1) 0
  else if i = lowerN n T - 1 then n - 1 else i + 2 * n

/-- The lower label of the contracted leg `K_T` (234 `relab n T 0`). -/
def lowK (n : ℕ) (T : List ℕ) : ℕ := relab n T 0

variable {n : ℕ} {T : List ℕ}

theorem zero_mem_lowerWord (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    0 ∈ lowerWord n T :=
  (mem_lowerWord hT hTb).mpr (Or.inl rfl)

theorem lowK_eq (hn4 : 4 ≤ n) (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    lowK n T = (lowerWord n T).idxOf 0 + 1 :=
  relab_of_mem hn4 (zero_mem_lowerWord hT hTb)

theorem lowK_le (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) : lowK n T ≤ lowerN n T - 2 := by
  have h1 := List.idxOf_lt_length_of_mem (zero_mem_lowerWord (n := n) hT hTb)
  rw [lowerWord_length hT hTnd hTb] at h1
  rw [lowK_eq hn4 hT hTb]
  omega

theorem two_le_lowK (hn4 : 4 ≤ n) (hT : T ≠ []) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (h1 : 1 ∉ T) : 2 ≤ lowK n T := by
  rw [lowK_eq hn4 hT hTb, lowerWord_eq_cons (by omega) hTb, lowHead_of_not_mem h1,
    List.idxOf_cons]
  have e : ((1 : ℕ) == 0) = false := rfl
  rw [e, if_neg (by decide)]
  omega

theorem lowG_range (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ lowerN n T - 2) :
    ∃ h : i - 1 < (lowerWord n T).length, lowG n T i = (lowerWord n T)[i - 1] := by
  have hlen := lowerWord_length hT hTnd hTb
  have h : i - 1 < (lowerWord n T).length := by omega
  refine ⟨h, ?_⟩
  simp only [lowG, hi, and_self, ↓reduceIte]
  exact List.getD_eq_getElem _ _ h

theorem relab_lowG (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ lowerN n T - 2) :
    lowG n T i ∈ lowerWord n T ∧ relab n T (lowG n T i) = i := by
  obtain ⟨h, e⟩ := lowG_range hT hTnd hTb hi
  rw [e]
  refine ⟨List.getElem_mem h, ?_⟩
  rw [relab_of_mem hn4 (List.getElem_mem h), (lowerWord_nodup n T).idxOf_getElem]
  omega

theorem lowG_relab (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {u : ℕ} (hu : u ∈ lowerWord n T) :
    lowG n T (relab n T u) = u := by
  have hlt := List.idxOf_lt_length_of_mem hu
  have hlen := lowerWord_length hT hTnd hTb
  rw [relab_of_mem hn4 hu]
  have hg : lowG n T ((lowerWord n T).idxOf u + 1) =
      (lowerWord n T).getD ((lowerWord n T).idxOf u) 0 := by
    have hr : 1 ≤ (lowerWord n T).idxOf u + 1 ∧ (lowerWord n T).idxOf u + 1 ≤ lowerN n T - 2 := by
      omega
    simp only [lowG, hr, and_self, ↓reduceIte, Nat.add_sub_cancel]
  rw [hg, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem lowG_half (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) :
    lowG n T (lowerN n T - 1) = n - 1 := by
  have h3 := three_le_lowerN hT hTnd hTb
  have hr : ¬(1 ≤ lowerN n T - 1 ∧ lowerN n T - 1 ≤ lowerN n T - 2) := by omega
  rw [lowG, if_neg hr, if_pos rfl]

theorem lowG_cases (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (i : ℕ) (hi : i ≠ lowK n T) :
    (lowG n T i ∈ lowerWord n T ∧ lowG n T i ≠ 0 ∧ relab n T (lowG n T i) = i) ∨
      (lowG n T i = n - 1 ∧ i = lowerN n T - 1) ∨ lowG n T i = i + 2 * n := by
  by_cases hr : 1 ≤ i ∧ i ≤ lowerN n T - 2
  · obtain ⟨hm, hrel⟩ := relab_lowG hn4 hT hTnd hTb hr
    refine Or.inl ⟨hm, fun h0 => hi ?_, hrel⟩
    rw [h0] at hrel
    exact hrel.symm
  · by_cases hh : i = lowerN n T - 1
    · exact Or.inr (Or.inl ⟨by rw [lowG, if_neg hr, if_pos hh], hh⟩)
    · exact Or.inr (Or.inr (by rw [lowG, if_neg hr, if_neg hh]))

theorem lowG_ne_block (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (i : ℕ) (hi : i ≠ lowK n T) {a : ℕ} (ha : a ∈ T) :
    lowG n T i ≠ a := by
  have hab := (hTb a ha).2
  rcases lowG_cases hn4 hT hTnd hTb i hi with ⟨hm, h0, _⟩ | ⟨hg, _⟩ | hg
  · intro e
    rcases (mem_lowerWord hT hTb).mp hm with h | ⟨_, hnT⟩
    · exact h0 h
    · exact hnT (e ▸ ha)
  · omega
  · omega

theorem good_low (hn4 : 4 ≤ n) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (h1 : 1 ∉ T) {x y z : ℕ} (hσ : [x, y, z].Perm T) : Good (lowG n T) (lowK n T) x y z := by
  have hT : T ≠ [] := by
    rintro rfl
    simpa using hσ.length_eq
  have h3 := three_le_lowerN hT hTnd hTb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr : 1 ≤ 1 ∧ 1 ≤ lowerN n T - 2 := by omega
    simp only [lowG, hr, and_self, ↓reduceIte, Nat.sub_self]
    rw [lowerWord_eq_cons (by omega) hTb, lowHead_of_not_mem h1]
    rfl
  · have := two_le_lowK hn4 hT hTb h1
    omega
  · intro i j hi hj hij
    rcases lowG_cases hn4 hT hTnd hTb i hi with ⟨hmi, _, hri⟩ | ⟨hgi, hii⟩ | hgi <;>
      rcases lowG_cases hn4 hT hTnd hTb j hj with ⟨hmj, _, hrj⟩ | ⟨hgj, hjj⟩ | hgj
    · rw [← hri, ← hrj, hij]
    · have := le_of_mem_lowerWord hmi
      omega
    · have := le_of_mem_lowerWord hmi
      omega
    · have := le_of_mem_lowerWord hmj
      omega
    · omega
    · omega
    · have := le_of_mem_lowerWord hmj
      omega
    · omega
    · omega
  · exact fun i hi => lowG_ne_block hn4 hT hTnd hTb i hi (hσ.subset (by simp))
  · exact fun i hi => lowG_ne_block hn4 hT hTnd hTb i hi (hσ.subset (by simp))
  · exact fun i hi => lowG_ne_block hn4 hT hTnd hTb i hi (hσ.subset (by simp))

/-- The column of an interior contracted word. -/
theorem col_interior (L R τ : List ℕ) : col (1 :: L, R ++ [n - 1]) τ = L ++ τ ++ R := by
  have e : (1 :: L) ++ τ ++ (R ++ [n - 1]) = 1 :: (L ++ τ ++ R ++ [n - 1]) := by simp
  show ((1 :: L) ++ τ ++ (R ++ [n - 1])).tail.dropLast = L ++ τ ++ R
  rw [e, List.tail_cons, List.dropLast_concat]

/-- **Interior contracted words.** For `1 ∉ T` a contracted word is `(1 :: L, R ++ [n − 1])`, its
lower word `1 :: L ++ 0 :: R` is a permutation of `lowerWord n T`, and `low` relabels it. -/
theorem interior_decomp (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) :
    ∃ L R : List ℕ, c = (1 :: L, R ++ [n - 1]) ∧ (1 :: (L ++ 0 :: R)).Perm (lowerWord n T) ∧
      low n T c = (L ++ 0 :: R).map (relab n T) := by
  obtain ⟨R, Y, hc2, hY, hp⟩ := cwords_decomp hn4 hT hTnd hTb hc
  have hlow := low_eq_of_decomp hn4 hTb hc2 hY
  rw [lowHead_of_not_mem h1] at hY hp
  rcases c with ⟨L₁, R₂⟩
  simp only at hc2 hY hlow
  cases L₁ with
  | nil => simp at hY
  | cons a L =>
    simp only [List.cons_append, List.cons.injEq] at hY
    obtain ⟨rfl, rfl⟩ := hY
    exact ⟨L, R, by rw [hc2], hp, hlow⟩

/-- Every permutation of an interior block fills an interior contracted word. -/
theorem blockPerms_interior (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) : blockPerms n T c = T.permutations'.toFinset := by
  obtain ⟨L, R, rfl, -, -⟩ := interior_decomp hn4 hT hTnd hTb h1 hc
  obtain ⟨τ₀, hτ₀, hv⟩ := mem_cwords.mp hc
  have hcol := (validSplit_col hv).1
  rw [col_interior] at hcol
  unfold blockPerms
  refine Finset.filter_true_of_mem fun τ hτ => ?_
  have hτp : τ.Perm T := List.mem_permutations'.mp (List.mem_toFinset.mp hτ)
  have hτ₀p : τ₀.Perm T := List.mem_permutations'.mp hτ₀
  refine ⟨L ++ τ ++ R, ?_, by simp⟩
  exact List.mem_permutations'.mpr (((hτp.trans hτ₀p.symm).append_left L).append_right R |>.trans
    (List.mem_permutations'.mp hcol))

/-- **The upper column is the expansion of the lower column.** -/
theorem E_low (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (h1 : 1 ∉ T) {c : List ℕ × List ℕ} (hc : c ∈ cwords n T) (σ : List ℕ) :
    E (lowG n T) (lowK n T) σ (low n T c) = col c σ ∧ lowK n T ∈ low n T c := by
  obtain ⟨L, R, rfl, hp, hlow⟩ := interior_decomp hn4 hT hTnd hTb h1 hc
  have hnd : (1 :: (L ++ 0 :: R)).Nodup := hp.nodup_iff.mpr (lowerWord_nodup n T)
  obtain ⟨h0L, h0R⟩ := not_mem_mid (List.nodup_cons.mp hnd).2
  have hLw : ∀ u ∈ L, u ∈ lowerWord n T := fun u hu => hp.subset (by simp [hu])
  have hRw : ∀ u ∈ R, u ∈ lowerWord n T := fun u hu => hp.subset (by simp [hu])
  have h0w := zero_mem_lowerWord (n := n) hT hTb
  have hkL : lowK n T ∉ L.map (relab n T) := by
    intro hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
    exact h0L (relab_injOn hn4 (hLw u hu) h0w e ▸ hu)
  have hkR : lowK n T ∉ R.map (relab n T) := by
    intro hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
    exact h0R (relab_injOn hn4 (hRw u hu) h0w e ▸ hu)
  rw [hlow, List.map_append, List.map_cons, show relab n T 0 = lowK n T from rfl]
  refine ⟨?_, by simp⟩
  rw [E_mid σ hkL hkR, List.map_map, List.map_map, col_interior]
  have eL : L.map (lowG n T ∘ relab n T) = L := by
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun u hu => lowG_relab hn4 hT hTnd hTb (hLw u hu)
  have eR : R.map (lowG n T ∘ relab n T) = R := by
    conv_rhs => rw [← List.map_id R]
    exact List.map_congr_left fun u hu => lowG_relab hn4 hT hTnd hTb (hRw u hu)
  rw [eL, eR, List.append_assoc]

/-- On the lower letters `1 … n' − 1`, `lowPre` is the block expansion of the lower letter map. -/
theorem lowPre_eq_ex (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ lowerN n T - 1) :
    lowPre n T i = ex (lowG n T) (lowK n T) T i := by
  have hk2 := lowK_le hn4 hT hTnd hTb
  by_cases hr : 1 ≤ i ∧ i ≤ lowerN n T - 2
  · have hg : lowG n T i = (lowerWord n T).getD (i - 1) 0 := by
      simp only [lowG, hr, and_self, ↓reduceIte]
    have hiff : lowG n T i = 0 ↔ i = lowK n T := by
      constructor
      · intro h0
        have := (relab_lowG hn4 hT hTnd hTb hr).2
        rw [h0] at this
        exact this.symm
      · intro hk
        have h0w := zero_mem_lowerWord (n := n) hT hTb
        rw [hg, hk, lowK_eq hn4 hT hTb, Nat.add_sub_cancel,
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h0w), List.getElem_idxOf]
    rw [lowPre, if_pos hr, ← hg, ex]
    by_cases hk : i = lowK n T
    · rw [if_pos (hiff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
  · have hh : i = lowerN n T - 1 := by omega
    have hk : i ≠ lowK n T := by omega
    rw [lowPre, if_neg hr, if_pos hh, ex, if_neg hk, lowG, if_neg hr, if_pos hh]

end

/-! ### H. The interior factorisation (proved) -/

section

open BlockAlgebra

variable {K : Type*} [Field K]

theorem sp_symm (s : ℕ → ℕ → K) (a b : ℕ) : DiskPeriodBG.sp s a b = DiskPeriodBG.sp s b a := by
  unfold DiskPeriodBG.sp
  split_ifs with h1 h2 h2
  · have e : a = b := le_antisymm h1 h2
    subst e
    rfl
  · rfl
  · rfl
  · omega

theorem sp_of_symm (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a) : DiskPeriodBG.sp s = s := by
  funext a b
  unfold DiskPeriodBG.sp
  split_ifs
  · rfl
  · exact hs b a

theorem dsum_perm (f : ℕ → ℕ → K) {l₁ l₁' l₂ l₂' : List ℕ} (h₁ : l₁.Perm l₁')
    (h₂ : l₂.Perm l₂') :
    (l₁.map fun u => (l₂.map fun v => f u v).sum).sum =
      (l₁'.map fun u => (l₂'.map fun v => f u v).sum).sum := by
  rw [(h₁.map _).sum_eq]
  congr 1
  exact List.map_congr_left fun u _ => (h₂.map _).sum_eq

theorem lowTable_symm (n : ℕ) (T : List ℕ) (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a)
    (i j : ℕ) : lowTable n T s i j = lowTable n T s j i := by
  unfold lowTable
  rw [list_sum_comm]
  congr 1
  apply List.map_congr_left
  intro v _
  congr 1
  apply List.map_congr_left
  intro u _
  exact hs u v

theorem ex_perm (g : ℕ → ℕ) (κ : ℕ) {σ T : List ℕ} (hσ : σ.Perm T) (i : ℕ) :
    (ex g κ σ i).Perm (ex g κ T i) := by
  unfold ex
  split_ifs
  · exact hσ
  · exact List.Perm.refl _

variable {n : ℕ} {T : List ℕ}

/-- On the lower letters the collapsed table is the 234 lower table. -/
theorem ctab_eq_lowTable (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a)
    {σ : List ℕ} (hσ : σ.Perm T) {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ lowerN n T - 1)
    (hj : 1 ≤ j ∧ j ≤ lowerN n T - 1) :
    ctab (DiskPeriodBG.sp s) (lowG n T) (lowK n T) σ i j =
      DiskPeriodBG.sp (lowTable n T s) i j := by
  rw [sp_of_symm (lowTable n T s) (lowTable_symm n T s hs), sp_of_symm s hs]
  unfold ctab lowTable
  rw [lowPre_eq_ex hn4 hT hTnd hTb hi, lowPre_eq_ex hn4 hT hTnd hTb hj]
  exact dsum_perm s (ex_perm _ _ hσ i) (ex_perm _ _ hσ j)

theorem mem_columns_bounds {m : ℕ} {r : List ℕ} (hr : r ∈ columns m) {a : ℕ} (ha : a ∈ r) :
    1 ≤ a ∧ a ≤ m - 1 := by
  have hp := List.mem_permutations'.mp hr
  have h := hp.subset ha
  simp only [hardLabels, List.mem_range'_1] at h
  omega

theorem perms_nodup {T : List ℕ} (hTnd : T.Nodup) : T.permutations'.Nodup :=
  (List.permutations_perm_permutations' T).nodup_iff.mp (List.nodup_permutations T hTnd)

variable [CharZero K]

/-- **The interior row identity.** For an interior three-letter block `T` (`1 ∉ T`), a symmetric
table `s` on the cut hyperplane of the row block `[x, y, z]` (a permutation of `T`), and contracted
words `c'`, `c`, the period contraction of the row `col c' [x, y, z]` against the block columns of
`c` factorises through the lower configuration, up to the diagonal term. -/
theorem interior_row (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ T) (s : ℕ → ℕ → K)
    (hs : ∀ a b, s a b = s b a) {x y z : ℕ} (hσ : [x, y, z].Perm T)
    (hsT : DiskPeriodBG.sp s x y + DiskPeriodBG.sp s x z + DiskPeriodBG.sp s y z = 0)
    {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T) :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n s (col c' [x, y, z]) (col c τ) * blockNumer3 s τ =
      blockNumer3 s [x, y, z] *
          actualPeriod K (lowerN n T) (lowTable n T s) (low n T c') (low n T c) +
        if c' = c then
          DiskPeriodBG.sp s x y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s x z else 0 := by
  have hnd : [x, y, z].Nodup := hσ.nodup_iff.mpr hTnd
  have hxy : x ≠ y := by
    intro e
    subst e
    simp at hnd
  have hxz : x ≠ z := by
    intro e
    subst e
    simp at hnd
  have hyz : y ≠ z := by
    intro e
    subst e
    simp at hnd
  have G := good_low hn4 hTnd hTb h1 hσ
  have h3 := three_le_lowerN hT hTnd hTb
  have hk2 := lowK_le hn4 hT hTnd hTb
  obtain ⟨hE', hk'⟩ := E_low hn4 hT hTnd hTb h1 hc' [x, y, z]
  have hk := (E_low hn4 hT hTnd hTb h1 hc [x, y, z]).2
  have hl' := low_mem_columns hn4 hT hTnd hTb hc'
  have hl := low_mem_columns hn4 hT hTnd hTb hc
  have hge : lowG n T (lowerN n T - 1) = n - 1 := lowG_half hT hTnd hTb
  have hek : lowerN n T - 1 ≠ lowK n T := by omega
  have hbp := blockPerms_interior hn4 hT hTnd hTb h1 hc
  have hcol : ∀ τ, τ.Perm T → col c τ ∈ columns n := fun τ hτ =>
    (validSplit_col (mem_blockPerms.mp (by
      rw [hbp]; exact List.mem_toFinset.mpr (List.mem_permutations'.mpr hτ))).2).1
  have hcol' : col c' [x, y, z] ∈ columns n :=
    (validSplit_col (mem_blockPerms.mp (by
      rw [blockPerms_interior hn4 hT hTnd hTb h1 hc']
      exact List.mem_toFinset.mpr (List.mem_permutations'.mpr hσ))).2).1
  rw [hbp, List.sum_toFinset _ (perms_nodup hTnd), ← ((hσ.permutations').map _).sum_eq]
  have hL : ([x, y, z].permutations'.map fun τ =>
      actualPeriod K n s (col c' [x, y, z]) (col c τ) * blockNumer3 s τ).sum =
      S6 (DiskPeriodBG.sp s) x y z (fun τ => Pv (DiskPeriodBG.sp s) (lowG n T (lowerN n T - 1))
        (E (lowG n T) (lowK n T) [x, y, z] (low n T c')) (E (lowG n T) (lowK n T) τ (low n T c))) := by
    unfold S6
    congr 1
    apply List.map_congr_left
    intro τ hτ
    have hτp : τ.Perm T := (List.mem_permutations'.mp hτ).trans hσ
    dsimp only
    rw [hge, hE', (E_low hn4 hT hTnd hTb h1 hc τ).1,
      actualPeriod_eq_Pv n s _ _ hcol' (hcol τ hτp)]
    rfl
  have hP : ∀ a b, (1 ≤ a ∧ a ≤ lowerN n T - 1) → (1 ≤ b ∧ b ≤ lowerN n T - 1) →
      ctab (DiskPeriodBG.sp s) (lowG n T) (lowK n T) [x, y, z] a b =
        DiskPeriodBG.sp (lowTable n T s) a b := fun a b ha hb =>
    ctab_eq_lowTable hn4 hT hTnd hTb s hs hσ ha hb
  have hR : actualPeriod K (lowerN n T) (lowTable n T s) (low n T c') (low n T c) =
      Pv (ctab (DiskPeriodBG.sp s) (lowG n T) (lowK n T) [x, y, z]) (lowerN n T - 1)
        (low n T c') (low n T c) := by
    rw [actualPeriod_eq_Pv _ _ _ _ hl' hl]
    exact (Pv_congr _ _ (fun i => 1 ≤ i ∧ i ≤ lowerN n T - 1) hP ⟨le_refl 1, by omega⟩
      ⟨by omega, le_refl _⟩ _ _ (fun a ha => mem_columns_bounds hl' ha)
      (fun a ha => mem_columns_bounds hl ha)).symm
  have hdiag : (if c' = c then
      DiskPeriodBG.sp s x y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s x z else 0) =
      if low n T c' = low n T c then
        DiskPeriodBG.sp s x y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s x z else 0 := by
    by_cases h : c' = c
    · subst h
      simp
    · have h' : low n T c' ≠ low n T c := fun e => h (low_injOn hn4 hT hTnd hTb hc' hc e)
      simp [h, h']
  rw [hL, P_fact (DiskPeriodBG.sp s) (sp_symm s) hsT hxy hxz hyz G (low n T c') (low n T c)
    (DiskActualPeriodRepresentative.column_nodup _ _ hl') hk'
    (DiskActualPeriodRepresentative.column_nodup _ _ hl) hk hek, hR, hdiag]
  rfl

end

/-! ### I. Z1 for an interior block (proved) -/

section

open BlockAlgebra

variable {K : Type*} [Field K] [CharZero K]

theorem sA_three (s : ℕ → ℕ → K) (x y z : ℕ) :
    DiskPeriodBG.sA s [x, y, z] =
      DiskPeriodBG.sp s x y + DiskPeriodBG.sp s x z + DiskPeriodBG.sp s y z := by
  simp only [DiskPeriodBG.sA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem e3_eq_of_perm (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a) {a₁ a₂ a₃ x y z : ℕ}
    (hσ : [x, y, z].Perm [a₁, a₂, a₃]) :
    e3 s a₁ a₂ a₃ =
      DiskPeriodBG.sp s x y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s x z := by
  rw [← e3_perm (DiskPeriodBG.sp s) (sp_symm s) (List.mem_permutations'.mpr hσ), e3,
    sp_of_symm s hs]

/-- **The named table `Prop` holds for an interior block**, at every symmetric table on the cut
hyperplane `sA s [a₁, a₂, a₃] = 0` and every contracted word `c` (no kinematics, no genericity; the
support hypothesis `K₁ ≠ 0` of the `Prop` is not used). -/
theorem tableFactorisation_interior (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ [a₁, a₂, a₃]) (s : ℕ → ℕ → K)
    (hs : ∀ a b, s a b = s b a) (hsA : DiskPeriodBG.sA s [a₁, a₂, a₃] = 0)
    (c : List ℕ × List ℕ) (hc : c ∈ cwords n [a₁, a₂, a₃]) :
    TDomainTableFactorisation n s a₁ a₂ a₃ c := by
  intro c' hc' σ hσ _
  have hσp := (mem_blockPerms.mp hσ).1
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, σ = [x, y, z] :=
    List.length_eq_three.mp (by simpa using hσp.length_eq)
  have hsT : DiskPeriodBG.sp s x y + DiskPeriodBG.sp s x z + DiskPeriodBG.sp s y z = 0 := by
    rw [← sA_three, DiskLeadingDuality.sA_perm s hσp, hsA]
  rw [interior_row hn4 (by simp) hTnd hTb h1 s hs hσp hsT hc' hc, e3_eq_of_perm s hs hσp]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Z1, interior block (`1 ∉ T`).** Under `4 ≤ n`, a duplicate-free block of hard labels, a
symmetric metric, null hard legs and the cut `B₀(K_T, K_T) = 0` at the endpoint, 234's
`TDomainFactorisation` holds on every contracted word with the diagonal constant `e3 s₀ a₁ a₂ a₃`. -/
theorem tDomainFactorisation_three_interior (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∉ [a₁, a₂, a₃])
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c := by
  intro c hc
  refine tDomainFactorisation_three_of_table G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull c
    (tableFactorisation_interior n a₁ a₂ a₃ hn4 hTnd hTb h1 (s0 G q Q n)
      (s0_symm G q Q n hsymm) ?_ c hc)
  rw [sA_s0_block G q Q hsymm hKnull hTb, hTcut]

end

/-! ### J. Z1 for an anchored block (proved) -/

section

open BlockAlgebra

variable {K : Type*} [Field K]

variable {n : ℕ} {T : List ℕ}

theorem lowK_anch (hn4 : 4 ≤ n) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T) :
    lowK n T = 1 := by
  have h := relab_lowHead hn4 hTb (n := n) (T := T)
  rw [lowHead_of_mem h1] at h
  exact h

theorem lowG_inj (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (i j : ℕ) (hi : i ≠ lowK n T) (hj : j ≠ lowK n T)
    (hij : lowG n T i = lowG n T j) : i = j := by
  rcases lowG_cases hn4 hT hTnd hTb i hi with ⟨hmi, _, hri⟩ | ⟨hgi, hii⟩ | hgi <;>
    rcases lowG_cases hn4 hT hTnd hTb j hj with ⟨hmj, _, hrj⟩ | ⟨hgj, hjj⟩ | hgj
  · rw [← hri, ← hrj, hij]
  · have := le_of_mem_lowerWord hmi
    omega
  · have := le_of_mem_lowerWord hmi
    omega
  · have := le_of_mem_lowerWord hmj
    omega
  · omega
  · omega
  · have := le_of_mem_lowerWord hmj
    omega
  · omega
  · omega

/-- **Anchored contracted words.** For `1 ∈ T` a contracted word is `([], R ++ [n − 1])`, its
lower word `0 :: R` is a permutation of `lowerWord n T`, and `low` relabels `R`. -/
theorem anch_decomp (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) :
    ∃ R : List ℕ, c = ([], R ++ [n - 1]) ∧ (0 :: R).Perm (lowerWord n T) ∧
      low n T c = R.map (relab n T) := by
  obtain ⟨R, Y, hc2, hY, hp⟩ := cwords_decomp hn4 hT hTnd hTb hc
  have hlow := low_eq_of_decomp hn4 hTb hc2 hY
  rw [lowHead_of_mem h1] at hY hp
  rcases c with ⟨L₁, R₂⟩
  simp only at hc2 hY hlow
  cases L₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, true_and] at hY
    rw [← hY] at hp hlow
    exact ⟨R, by rw [hc2], hp, hlow⟩
  | cons a L =>
    simp only [List.cons_append, List.cons.injEq] at hY
    obtain ⟨rfl, rfl⟩ := hY
    have hnd := hp.nodup_iff.mpr (lowerWord_nodup n T)
    exact absurd (List.mem_append_right L List.mem_cons_self) (List.nodup_cons.mp hnd).1

/-- The column of an anchored contracted word. -/
theorem col_anch (R π : List ℕ) : col ([], R ++ [n - 1]) (1 :: π) = π ++ R := by
  show (([] : List ℕ) ++ (1 :: π) ++ (R ++ [n - 1])).tail.dropLast = π ++ R
  rw [show ([] : List ℕ) ++ (1 :: π) ++ (R ++ [n - 1]) = 1 :: ((π ++ R) ++ [n - 1]) by simp,
    List.tail_cons, List.dropLast_concat]

/-- A filling of an anchored contracted word starts with the anchor. -/
theorem anch_shape {R τ : List ℕ} (hv : ValidSplit n ([], R ++ [n - 1]) τ) (hτ : τ.length = 3) :
    ∃ y z, τ = [1, y, z] := by
  obtain ⟨r, -, hw⟩ := hv
  obtain ⟨a, y, z, rfl⟩ := List.length_eq_three.mp hτ
  have h := congrArg List.head? hw
  simp at h
  exact ⟨y, z, by rw [h]⟩

/-- The two fillings of an anchored contracted word. -/
theorem blockPerms_anch {R : List ℕ} {y z : ℕ} (hσ : [1, y, z].Perm T)
    (hc : ([], R ++ [n - 1]) ∈ cwords n T) :
    blockPerms n T ([], R ++ [n - 1]) = {[1, y, z], [1, z, y]} := by
  obtain ⟨τ₀, hτ₀, hv₀⟩ := mem_cwords.mp hc
  have hτ₀p : τ₀.Perm T := List.mem_permutations'.mp hτ₀
  obtain ⟨y₀, z₀, rfl⟩ := anch_shape hv₀ (by rw [hτ₀p.length_eq, ← hσ.length_eq]; rfl)
  have hcol₀ := (validSplit_col hv₀).1
  rw [col_anch] at hcol₀
  have hπ₀ : [y₀, z₀].Perm [y, z] := (hτ₀p.trans hσ.symm).cons_inv
  have hvalid : ∀ π : List ℕ, π.Perm [y, z] → ValidSplit n ([], R ++ [n - 1]) (1 :: π) := by
    intro π hπ
    refine ⟨π ++ R, ?_, by simp⟩
    exact List.mem_permutations'.mpr (((hπ.trans hπ₀.symm).append_right R).trans
      (List.mem_permutations'.mp hcol₀))
  ext τ
  rw [mem_blockPerms, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hτ, hv⟩
    obtain ⟨a, b, rfl⟩ := anch_shape hv (by rw [hτ.length_eq, ← hσ.length_eq]; rfl)
    have hab : [a, b].Perm [y, z] := (hτ.trans hσ.symm).cons_inv
    have hm := List.mem_permutations'.mpr hab
    simp [List.permutations', List.permutations'Aux] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hσ, hvalid [y, z] (List.Perm.refl _)⟩
    · exact ⟨(List.Perm.cons 1 (List.Perm.swap y z [])).trans hσ,
        hvalid [z, y] (List.Perm.swap y z [])⟩

/-- **The upper tail is the image of the lower column.** -/
theorem anch_low (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ T) {c : List ℕ × List ℕ}
    (hc : c ∈ cwords n T) :
    ∃ R : List ℕ, c = ([], R ++ [n - 1]) ∧ R = (low n T c).map (lowG n T) ∧
      1 ∉ low n T c := by
  obtain ⟨R, rfl, hp, hlow⟩ := anch_decomp hn4 hT hTnd hTb h1 hc
  have hnd : (0 :: R).Nodup := hp.nodup_iff.mpr (lowerWord_nodup n T)
  have h0R : 0 ∉ R := (List.nodup_cons.mp hnd).1
  have hRw : ∀ u ∈ R, u ∈ lowerWord n T := fun u hu => hp.subset (List.mem_cons_of_mem _ hu)
  have h0w := zero_mem_lowerWord (n := n) hT hTb
  refine ⟨R, rfl, ?_, ?_⟩
  · rw [hlow, List.map_map]
    conv_lhs => rw [← List.map_id R]
    exact List.map_congr_left fun u hu => (lowG_relab hn4 hT hTnd hTb (hRw u hu)).symm
  · rw [hlow]
    intro hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
    have e' : relab n T u = relab n T 0 := e.trans (lowK_anch hn4 hTb h1).symm
    exact h0R (relab_injOn hn4 (hRw u hu) h0w e' ▸ hu)

variable [CharZero K]

/-- **The anchored row identity.** For an anchored three-letter block `T ∋ 1`, a symmetric table
`s` on the cut hyperplane of `T = {1, y, z}`, and contracted words `c'`, `c`, the period contraction
of the row `col c' [1, y, z]` against the two block columns of `c` factorises through the lower
configuration, up to the diagonal term. -/
theorem anchored_row (hn4 : 4 ≤ n) (hT : T ≠ []) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a)
    {y z : ℕ} (hσ : [1, y, z].Perm T)
    (hsT : DiskPeriodBG.sp s 1 y + DiskPeriodBG.sp s 1 z + DiskPeriodBG.sp s y z = 0)
    {c' c : List ℕ × List ℕ} (hc' : c' ∈ cwords n T) (hc : c ∈ cwords n T) :
    ∑ τ ∈ blockPerms n T c, actualPeriod K n s (col c' [1, y, z]) (col c τ) * blockNumer3 s τ =
      blockNumer3 s [1, y, z] *
          actualPeriod K (lowerN n T) (lowTable n T s) (low n T c') (low n T c) +
        if c' = c then
          DiskPeriodBG.sp s 1 y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s 1 z else 0 := by
  have h1 : 1 ∈ T := hσ.subset (by simp)
  have hnd : [1, y, z].Nodup := hσ.nodup_iff.mpr hTnd
  have hyz : y ≠ z := by
    intro e
    subst e
    simp at hnd
  have hk1 := lowK_anch hn4 hTb h1
  have h3 := three_le_lowerN hT hTnd hTb
  have hl' := low_mem_columns hn4 hT hTnd hTb hc'
  have hl := low_mem_columns hn4 hT hTnd hTb hc
  have hdiag : (if c' = c then
      DiskPeriodBG.sp s 1 y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s 1 z else 0) =
      if low n T c' = low n T c then
        DiskPeriodBG.sp s 1 y * DiskPeriodBG.sp s y z * DiskPeriodBG.sp s 1 z else 0 := by
    by_cases h : c' = c
    · subst h
      simp
    · have h' : low n T c' ≠ low n T c := fun e => h (low_injOn hn4 hT hTnd hTb hc' hc e)
      simp [h, h']
  have hP : ∀ a b, (1 ≤ a ∧ a ≤ lowerN n T - 1) → (1 ≤ b ∧ b ≤ lowerN n T - 1) →
      ctab (DiskPeriodBG.sp s) (lowG n T) 1 [1, y, z] a b =
        DiskPeriodBG.sp (lowTable n T s) a b := fun a b ha hb => by
    have := ctab_eq_lowTable hn4 hT hTnd hTb s hs hσ ha hb
    rwa [hk1] at this
  have hR : actualPeriod K (lowerN n T) (lowTable n T s) (low n T c') (low n T c) =
      Pv (ctab (DiskPeriodBG.sp s) (lowG n T) 1 [1, y, z]) (lowerN n T - 1)
        (low n T c') (low n T c) := by
    rw [actualPeriod_eq_Pv _ _ _ _ hl' hl]
    exact (Pv_congr _ _ (fun i => 1 ≤ i ∧ i ≤ lowerN n T - 1) hP ⟨le_refl 1, by omega⟩
      ⟨by omega, le_refl _⟩ _ _ (fun a ha => mem_columns_bounds hl' ha)
      (fun a ha => mem_columns_bounds hl ha)).symm
  have hg : ∀ i j, i ≠ 1 → j ≠ 1 → lowG n T i = lowG n T j → i = j := fun i j hi hj =>
    lowG_inj hn4 hT hTnd hTb i j (by rw [hk1]; exact hi) (by rw [hk1]; exact hj)
  have hgy : ∀ i, i ≠ 1 → lowG n T i ≠ y := fun i hi =>
    lowG_ne_block hn4 hT hTnd hTb i (by rw [hk1]; exact hi) (hσ.subset (by simp))
  have hgz : ∀ i, i ≠ 1 → lowG n T i ≠ z := fun i hi =>
    lowG_ne_block hn4 hT hTnd hTb i (by rw [hk1]; exact hi) (hσ.subset (by simp))
  have hcf : ∀ i j, i ≠ 1 → j ≠ 1 →
      ctab (DiskPeriodBG.sp s) (lowG n T) 1 [1, y, z] i j =
        DiskPeriodBG.sp s (lowG n T i) (lowG n T j) := fun i j hi hj =>
    ctab_free (DiskPeriodBG.sp s) [1, y, z] hi hj
  have hc1 : ∀ i, i ≠ 1 → ctab (DiskPeriodBG.sp s) (lowG n T) 1 [1, y, z] i 1 =
      DiskPeriodBG.sp s (lowG n T i) 1 + DiskPeriodBG.sp s (lowG n T i) y +
        DiskPeriodBG.sp s (lowG n T i) z := fun i hi =>
    ctab_k_right (DiskPeriodBG.sp s) hi
  have he : lowerN n T - 1 ≠ 1 := by omega
  obtain ⟨R', hc'e, hR', hB⟩ := anch_low hn4 hT hTnd hTb h1 hc'
  obtain ⟨R, hce, hRR, hD⟩ := anch_low hn4 hT hTnd hTb h1 hc
  have key := AP (DiskPeriodBG.sp s) (ctab (DiskPeriodBG.sp s) (lowG n T) 1 [1, y, z])
    (sp_symm s) hsT hyz hg hgy hgz hcf hc1 hB hD he
  simp only [A2] at key
  rw [lowG_half hT hTnd hTb, ← hR', ← hRR] at key
  have hbp := blockPerms_anch hσ (hce ▸ hc)
  have hbp' := blockPerms_anch hσ (hc'e ▸ hc')
  have hm' : col c' [1, y, z] ∈ columns n := (validSplit_col (mem_blockPerms.mp (by
    rw [hc'e, hbp']; simp)).2).1
  have hmA : col c [1, y, z] ∈ columns n := (validSplit_col (mem_blockPerms.mp (by
    rw [hce, hbp]; simp)).2).1
  have hmB : col c [1, z, y] ∈ columns n := (validSplit_col (mem_blockPerms.mp (by
    rw [hce, hbp]; simp)).2).1
  have hne : ([1, y, z] : List ℕ) ≠ [1, z, y] := by simp [hyz]
  rw [hce, hbp, Finset.sum_pair hne, ← hce, actualPeriod_eq_Pv n s _ _ hm' hmA,
    actualPeriod_eq_Pv n s _ _ hm' hmB, hR, hdiag, hc'e, hce, col_anch, col_anch, col_anch]
  rw [← hc'e, ← hce]
  simp only [List.cons_append, List.nil_append] at key ⊢
  rw [show blockNumer3 s [1, y, z] = nb (DiskPeriodBG.sp s) [1, y, z] from rfl,
    show blockNumer3 s [1, z, y] = nb (DiskPeriodBG.sp s) [1, z, y] from rfl]
  linear_combination key

/-- **The named table `Prop` holds for an anchored block** (`1 ∈ T`), at every symmetric table on
the cut hyperplane and every contracted word. -/
theorem tableFactorisation_anchored (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2) (h1 : 1 ∈ [a₁, a₂, a₃]) (s : ℕ → ℕ → K)
    (hs : ∀ a b, s a b = s b a) (hsA : DiskPeriodBG.sA s [a₁, a₂, a₃] = 0)
    (c : List ℕ × List ℕ) (hc : c ∈ cwords n [a₁, a₂, a₃]) :
    TDomainTableFactorisation n s a₁ a₂ a₃ c := by
  intro c' hc' σ hσ _
  obtain ⟨hσp, hv⟩ := mem_blockPerms.mp hσ
  obtain ⟨R', hc'e, -, -⟩ := anch_decomp hn4 (by simp) hTnd hTb h1 hc'
  rw [hc'e] at hv
  obtain ⟨y, z, rfl⟩ := anch_shape hv (by rw [hσp.length_eq]; rfl)
  have hsT : DiskPeriodBG.sp s 1 y + DiskPeriodBG.sp s 1 z + DiskPeriodBG.sp s y z = 0 := by
    rw [← sA_three, DiskLeadingDuality.sA_perm s hσp, hsA]
  rw [anchored_row hn4 (by simp) hTnd hTb s hs hσp hsT hc' hc, e3_eq_of_perm s hs hσp]

/-- **The named table `Prop` for every three-letter block** (interior or anchored). -/
theorem tableFactorisation_three (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2) (s : ℕ → ℕ → K)
    (hs : ∀ a b, s a b = s b a) (hsA : DiskPeriodBG.sA s [a₁, a₂, a₃] = 0)
    (c : List ℕ × List ℕ) (hc : c ∈ cwords n [a₁, a₂, a₃]) :
    TDomainTableFactorisation n s a₁ a₂ a₃ c := by
  by_cases h1 : 1 ∈ [a₁, a₂, a₃]
  · exact tableFactorisation_anchored n a₁ a₂ a₃ hn4 hTnd hTb h1 s hs hsA c hc
  · exact tableFactorisation_interior n a₁ a₂ a₃ hn4 hTnd hTb h1 s hs hsA c hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Z1 (N2(b) at `|T| = 3`).** Under `4 ≤ n`, a duplicate-free block of hard labels, a symmetric
metric, null hard legs and the cut `B₀(K_T, K_T) = 0` at the endpoint, 234's
`TDomainFactorisation` holds on every contracted word with the diagonal constant
`e3 s₀ a₁ a₂ a₃`, for interior (`1 ∉ T`) and anchored (`1 ∈ T`) blocks alike. -/
theorem tDomainFactorisation_three (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0) :
    ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c := by
  intro c hc
  refine tDomainFactorisation_three_of_table G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull c
    (tableFactorisation_three n a₁ a₂ a₃ hn4 hTnd hTb (s0 G q Q n)
      (s0_symm G q Q n hsymm) ?_ c hc)
  rw [sA_s0_block G q Q hsymm hKnull hTb, hTcut]

end

section

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Z1 at the literal 229 cut path.** The same conclusion with the cut stated as the 229 series
hypothesis `B(Σ_T q, Σ_T q) = X · U` instead of the endpoint bilinear cut. -/
theorem tDomainFactorisation_three_of_series_cut (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (U : PowerSeries K)
    (hcut : ChiralSoftRegular.seriesMetric G ([a₁, a₂, a₃].map q).sum ([a₁, a₂, a₃].map q).sum =
      PowerSeries.X * U) :
    ∀ c ∈ cwords n [a₁, a₂, a₃],
      TDomainFactorisation G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c := fun c hc =>
  tDomainFactorisation_three_of_cut_tables G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull U hcut c
    fun s hs hsA => tableFactorisation_three n a₁ a₂ a₃ hn4 hTnd hTb s hs hsA c hc

/-- **What remains of 234 T3 (the D2 bridge) at `|T| = 3`.** With N2(b) discharged by
`tDomainFactorisation_three`, the 229 `NonCyclicCutVanishing` of a three-letter block follows from the
three remaining 234 row `Prop`s (N2(a), N3, N4 with `b = e3 s₀ a₁ a₂ a₃`) on every contracted word. -/
theorem nonCyclicCutVanishing_three_of_rows (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n a₁ a₂ a₃ : ℕ) (hn4 : 4 ≤ n) (hTnd : [a₁, a₂, a₃].Nodup)
    (hTb : ∀ i ∈ [a₁, a₂, a₃], 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G ([a₁, a₂, a₃].map (k0 q Q n)).sum
      ([a₁, a₂, a₃].map (k0 q Q n)).sum = 0)
    (h : ∀ c ∈ cwords n [a₁, a₂, a₃], OffDomainRowZero G q Q n [a₁, a₂, a₃] c ∧
      HardLeadingRowZero G q Q n [a₁, a₂, a₃] c ∧
      HardCutRowZero G q Q n [a₁, a₂, a₃] (e3 (s0 G q Q n) a₁ a₂ a₃) c) :
    NonCyclicCutVanishing G q Q n [a₁, a₂, a₃] :=
  nonCyclicCutVanishing_of_rows_three G q Q n a₁ a₂ a₃ hn4 fun c hc =>
    ⟨(h c hc).1, tDomainFactorisation_three G q Q n a₁ a₂ a₃ hn4 hTnd hTb hsymm hKnull hTcut c hc,
      (h c hc).2.1, (h c hc).2.2⟩

end

end

end YMEYM.TDomainFactorisation240
