import YMEYM.TensorGenerators275

/-!
# Component 282 (1/3): deconcatenation sums, vertex identities, master identities

Auxiliary layer for the gauge covariance of the literal flat Berends–Giele currents of component 275
(`YMEYM.TensorGenerators275`, frozen, imported, not modified).

* `sum2 u f`, `sum3 u f` are the list sums over the 275 deconcatenations `splits2 u`, `splits3 u`
  (definitional repackaging); `can4 u f` is the canonical nested four-block sum.  Reindexing lemmas
  (`sum2_assoc`, `sum2_comm`, the three- and four-block forms) express every iterated deconcatenation sum
  in a canonical form.
* Pointwise vertex identities for the 275 vertices `bin`, `tri` (abstract vectors, symmetric metric).
* Two master identities for **arbitrary** word functions `J : List ℕ → σ → K`, `Om : List ℕ → K`
  (no recursion, no on-shell or transversality hypothesis, symmetric metric only):
  `linNumerWith_gaugeVarWith` (covariance) and `dot_mom_numerWith` (Lorenz).
  The physical hypotheses of the later theorems only enter through the residual terms of these identities.
-/

set_option autoImplicit false

namespace YMEYM.TensorWardYM282

open YMEYM.TensorGenerators275

/-! ## Deconcatenation sums -/

section Sums

variable {M : Type*} [AddCommGroup M]

/-- Sum of `f x y` over the two-block deconcatenations `u = x ++ y` (275 `splits2`, CAS order). -/
def sum2 (u : List ℕ) (f : List ℕ → List ℕ → M) : M :=
  ((splits2 u).map fun xy => f xy.1 xy.2).sum

/-- Sum of `f x y z` over the three-block deconcatenations `u = x ++ y ++ z` (275 `splits3`). -/
def sum3 (u : List ℕ) (f : List ℕ → List ℕ → List ℕ → M) : M :=
  ((splits3 u).map fun xyz => f xyz.1 xyz.2.1 xyz.2.2).sum

/-- Canonical nested four-block sum `Σ_{u = a r} Σ_{r = b s} Σ_{s = c d} f a b c d` (auxiliary). -/
def can4 (u : List ℕ) (f : List ℕ → List ℕ → List ℕ → List ℕ → M) : M :=
  sum2 u fun a r => sum2 r fun b s => sum2 s fun c d => f a b c d

theorem sum2_nil (f : List ℕ → List ℕ → M) : sum2 [] f = 0 := rfl

theorem sum2_singleton (i : ℕ) (f : List ℕ → List ℕ → M) : sum2 [i] f = 0 := rfl

theorem splits2_cons (a : ℕ) {u : List ℕ} (hu : u ≠ []) :
    splits2 (a :: u) = ([a], u) :: (splits2 u).map fun xy => (a :: xy.1, xy.2) := by
  obtain ⟨m, hm⟩ : ∃ m, u.length = m + 1 :=
    ⟨u.length - 1, by have := List.length_pos_of_ne_nil hu; omega⟩
  unfold splits2
  rw [List.length_cons, Nat.add_sub_cancel, hm, Nat.add_sub_cancel, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem sum2_cons (a : ℕ) {u : List ℕ} (hu : u ≠ []) (f : List ℕ → List ℕ → M) :
    sum2 (a :: u) f = f [a] u + sum2 u fun x y => f (a :: x) y := by
  simp only [sum2, splits2_cons a hu, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]

theorem sum2_congr {u : List ℕ} {f g : List ℕ → List ℕ → M}
    (h : ∀ x y, x ++ y = u → x ≠ [] → y ≠ [] → f x y = g x y) : sum2 u f = sum2 u g := by
  unfold sum2
  congr 1
  apply List.map_congr_left
  intro xy hxy
  obtain ⟨h1, h2, h3⟩ := mem_splits2.1 hxy
  exact h _ _ h1 h2 h3

theorem sum3_congr {u : List ℕ} {f g : List ℕ → List ℕ → List ℕ → M}
    (h : ∀ x y z, x ++ y ++ z = u → x ≠ [] → y ≠ [] → z ≠ [] → f x y z = g x y z) :
    sum3 u f = sum3 u g := by
  unfold sum3
  congr 1
  apply List.map_congr_left
  intro xyz hxyz
  obtain ⟨h1, h2, h3, h4⟩ := mem_splits3.1 hxyz
  exact h _ _ _ h1 h2 h3 h4

theorem list_sum_map_sub {ι : Type*} (l : List ι) (f g : ι → M) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem list_sum_map_zero {ι : Type*} (l : List ι) : (l.map fun _ => (0 : M)).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]

theorem sum2_add (u : List ℕ) (f g : List ℕ → List ℕ → M) :
    (sum2 u fun x y => f x y + g x y) = sum2 u f + sum2 u g := List.sum_map_add

theorem sum2_sub (u : List ℕ) (f g : List ℕ → List ℕ → M) :
    (sum2 u fun x y => f x y - g x y) = sum2 u f - sum2 u g := list_sum_map_sub _ _ _

theorem sum2_zero (u : List ℕ) : (sum2 u fun _ _ => (0 : M)) = 0 := list_sum_map_zero _

theorem sum3_add (u : List ℕ) (f g : List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun x y z => f x y z + g x y z) = sum3 u f + sum3 u g := List.sum_map_add

theorem sum3_sub (u : List ℕ) (f g : List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun x y z => f x y z - g x y z) = sum3 u f - sum3 u g := list_sum_map_sub _ _ _

theorem sum3_zero (u : List ℕ) : (sum3 u fun _ _ _ => (0 : M)) = 0 := list_sum_map_zero _

theorem sum3_eq_zero {u : List ℕ} {f : List ℕ → List ℕ → List ℕ → M} (h : ∀ x y z, f x y z = 0) :
    sum3 u f = 0 := by
  rw [show f = fun _ _ _ => 0 from funext fun x => funext fun y => funext fun z => h x y z, sum3_zero]

theorem can4_add (u : List ℕ) (f g : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (can4 u fun a b c d => f a b c d + g a b c d) = can4 u f + can4 u g := by
  simp only [can4, sum2_add]

theorem can4_sub (u : List ℕ) (f g : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (can4 u fun a b c d => f a b c d - g a b c d) = can4 u f - can4 u g := by
  simp only [can4, sum2_sub]

theorem can4_eq_zero {u : List ℕ} {f : List ℕ → List ℕ → List ℕ → List ℕ → M}
    (h : ∀ a b c d, f a b c d = 0) : can4 u f = 0 := by
  simp only [can4, h, sum2_zero]

/-- Additive maps commute with deconcatenation sums. -/
theorem sum2_map_hom {N : Type*} [AddCommGroup N] (φ : M →+ N) (u : List ℕ)
    (f : List ℕ → List ℕ → M) : φ (sum2 u f) = sum2 u fun x y => φ (f x y) := by
  simp only [sum2, map_list_sum, List.map_map, Function.comp_def]

theorem sum3_map_hom {N : Type*} [AddCommGroup N] (φ : M →+ N) (u : List ℕ)
    (f : List ℕ → List ℕ → List ℕ → M) : φ (sum3 u f) = sum3 u fun x y z => φ (f x y z) := by
  simp only [sum3, map_list_sum, List.map_map, Function.comp_def]

theorem list_sum_map_flatMap {α β : Type*} (L : List α) (g : α → List β) (F : β → M) :
    ((L.flatMap g).map F).sum = (L.map fun a => ((g a).map F).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

/-- A three-block sum is the iterated two-block sum over the second block (definition of `splits3`). -/
theorem sum3_eq (u : List ℕ) (f : List ℕ → List ℕ → List ℕ → M) :
    sum3 u f = sum2 u fun x r => sum2 r fun y z => f x y z := by
  unfold sum3 sum2 splits3
  rw [list_sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- Associativity of deconcatenation: `(ab)c ↔ a(bc)`. -/
theorem sum2_assoc (u : List ℕ) (H : List ℕ → List ℕ → List ℕ → M) :
    (sum2 u fun x y => sum2 x fun a b => H a b y) = sum2 u fun a r => sum2 r fun b c => H a b c := by
  induction u generalizing H with
  | nil => rfl
  | cons a t ih =>
    rcases eq_or_ne t [] with rfl | ht
    · rfl
    · have h1 : (sum2 t fun x y => sum2 (a :: x) fun a' b => H a' b y) =
          sum2 t fun x y => H [a] x y + sum2 x fun b c => H (a :: b) c y := by
        apply sum2_congr
        intro x y _ hx _
        rw [sum2_cons a hx]
      simp only [sum2_cons a ht, sum2_singleton, zero_add]
      rw [h1, sum2_add, ih (fun b c y => H (a :: b) c y)]

theorem list_sum_map_comm {α β : Type*} (L1 : List α) (L2 : List β) (f : α → β → M) :
    (L1.map fun i => (L2.map fun j => f i j).sum).sum = (L2.map fun j => (L1.map fun i => f i j).sum).sum := by
  induction L1 with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (list_sum_map_zero L2).symm
  | cons a L1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (List.sum_map_add).symm

/-- Two independent deconcatenation sums commute. -/
theorem sum2_comm (x r : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum2 r fun y z => sum2 x fun a b => F a b y z) = sum2 x fun a b => sum2 r fun y z => F a b y z :=
  list_sum_map_comm _ _ _

theorem three_prefix (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → M) :
    (sum2 u fun x y => sum2 x fun a b => F a b y) = sum3 u F := by
  rw [sum2_assoc, sum3_eq]

theorem three_suffix (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → M) :
    (sum2 u fun x y => sum2 y fun b c => F x b c) = sum3 u F := (sum3_eq u F).symm

theorem four_suffix (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum2 u fun x y => sum3 y fun b c d => F x b c d) = can4 u F := by
  simp only [sum3_eq, can4]

theorem four_z (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun x y z => sum2 z fun c d => F x y c d) = can4 u F := by
  rw [sum3_eq]; rfl

theorem four_y (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun x y z => sum2 y fun b c => F x b c z) = can4 u F := by
  rw [sum3_eq]
  unfold can4
  congr 1
  funext x r
  exact sum2_assoc r fun b c z => F x b c z

theorem four_x (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun x y z => sum2 x fun a b => F a b y z) = can4 u F := by
  rw [sum3_eq]
  have h1 : (sum2 u fun x r => sum2 r fun y z => sum2 x fun a b => F a b y z) =
      sum2 u fun x r => sum2 x fun a b => sum2 r fun y z => F a b y z := by
    congr 1
    funext x r
    exact sum2_comm x r F
  rw [h1, sum2_assoc u fun a b r => sum2 r fun y z => F a b y z]
  rfl

theorem four_prefix (u : List ℕ) (F : List ℕ → List ℕ → List ℕ → List ℕ → M) :
    (sum2 u fun x y => sum3 x fun a b c => F a b c y) = can4 u F := by
  simp only [sum3_eq]
  rw [sum2_assoc u fun a r y => sum2 r fun b c => F a b c y]
  unfold can4
  congr 1
  funext a s
  exact sum2_assoc s fun b c y => F a b c y

end Sums

/-! ## Linearity of the 275 vertices -/

section Vertices

variable {K σ : Type*} [Field K] [Fintype σ]

theorem bin_add_left (G : Matrix σ σ K) (a a' b pa pb : σ → K) :
    bin G (a + a') b pa pb = bin G a b pa pb + bin G a' b pa pb := by
  simp only [bin, dot_add_left]; module

theorem bin_add_right (G : Matrix σ σ K) (a b b' pa pb : σ → K) :
    bin G a (b + b') pa pb = bin G a b pa pb + bin G a b' pa pb := by
  simp only [bin, dot_add_left, dot_add_right]; module

theorem tri_add_1 (G : Matrix σ σ K) (a a' b c : σ → K) :
    tri G (a + a') b c = tri G a b c + tri G a' b c := by
  simp only [tri, dot_add_left]; module

theorem tri_add_2 (G : Matrix σ σ K) (a b b' c : σ → K) :
    tri G a (b + b') c = tri G a b c + tri G a b' c := by
  simp only [tri, dot_add_left, dot_add_right]; module

theorem tri_add_3 (G : Matrix σ σ K) (a b c c' : σ → K) :
    tri G a b (c + c') = tri G a b c + tri G a b c' := by
  simp only [tri, dot_add_right]; module

/-- `bin` as an additive map in its first argument. -/
def binL (G : Matrix σ σ K) (b pa pb : σ → K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun a => bin G a b pa pb) fun a a' => bin_add_left G a a' b pa pb

/-- `bin` as an additive map in its second argument. -/
def binR (G : Matrix σ σ K) (a pa pb : σ → K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun b => bin G a b pa pb) fun b b' => bin_add_right G a b b' pa pb

def tri1 (G : Matrix σ σ K) (b c : σ → K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun a => tri G a b c) fun a a' => tri_add_1 G a a' b c

def tri2 (G : Matrix σ σ K) (a c : σ → K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun b => tri G a b c) fun b b' => tri_add_2 G a b b' c

def tri3 (G : Matrix σ σ K) (a b : σ → K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun c => tri G a b c) fun c c' => tri_add_3 G a b c c'

/-- `dot G a ·` as an additive map. -/
def dotR (G : Matrix σ σ K) (a : σ → K) : (σ → K) →+ K :=
  AddMonoidHom.mk' (fun b => dot G a b) fun b b' => dot_add_right G a b b'

/-- `c • ·` as an additive map. -/
def smulR (c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun v => c • v) fun v v' => smul_add c v v'

/-- `· • v` as an additive map on scalars. -/
def smulL (v : σ → K) : K →+ (σ → K) :=
  AddMonoidHom.mk' (fun c => c • v) fun c c' => add_smul c c' v

theorem bin_sub_left (G : Matrix σ σ K) (a a' b pa pb : σ → K) :
    bin G (a - a') b pa pb = bin G a b pa pb - bin G a' b pa pb := map_sub (binL G b pa pb) a a'

theorem bin_sub_right (G : Matrix σ σ K) (a b b' pa pb : σ → K) :
    bin G a (b - b') pa pb = bin G a b pa pb - bin G a b' pa pb := map_sub (binR G a pa pb) b b'

theorem bin_zero_left (G : Matrix σ σ K) (b pa pb : σ → K) : bin G 0 b pa pb = 0 :=
  map_zero (binL G b pa pb)

theorem bin_zero_right (G : Matrix σ σ K) (a pa pb : σ → K) : bin G a 0 pa pb = 0 :=
  map_zero (binR G a pa pb)

theorem tri_sub_1 (G : Matrix σ σ K) (a a' b c : σ → K) :
    tri G (a - a') b c = tri G a b c - tri G a' b c := map_sub (tri1 G b c) a a'

theorem tri_sub_2 (G : Matrix σ σ K) (a b b' c : σ → K) :
    tri G a (b - b') c = tri G a b c - tri G a b' c := map_sub (tri2 G a c) b b'

theorem tri_sub_3 (G : Matrix σ σ K) (a b c c' : σ → K) :
    tri G a b (c - c') = tri G a b c - tri G a b c' := map_sub (tri3 G a b) c c'

theorem tri_zero_1 (G : Matrix σ σ K) (b c : σ → K) : tri G 0 b c = 0 := map_zero (tri1 G b c)

theorem tri_zero_2 (G : Matrix σ σ K) (a c : σ → K) : tri G a 0 c = 0 := map_zero (tri2 G a c)

theorem tri_zero_3 (G : Matrix σ σ K) (a b : σ → K) : tri G a b 0 = 0 := map_zero (tri3 G a b)

theorem bin_sum2_left (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (b pa pb : σ → K) :
    bin G (sum2 u f) b pa pb = sum2 u fun x y => bin G (f x y) b pa pb :=
  sum2_map_hom (binL G b pa pb) u f

theorem bin_sum2_right (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (a pa pb : σ → K) :
    bin G a (sum2 u f) pa pb = sum2 u fun x y => bin G a (f x y) pa pb :=
  sum2_map_hom (binR G a pa pb) u f

theorem tri_sum2_1 (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (b c : σ → K) :
    tri G (sum2 u f) b c = sum2 u fun x y => tri G (f x y) b c :=
  sum2_map_hom (tri1 G b c) u f

theorem tri_sum2_2 (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (a c : σ → K) :
    tri G a (sum2 u f) c = sum2 u fun x y => tri G a (f x y) c :=
  sum2_map_hom (tri2 G a c) u f

theorem tri_sum2_3 (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (a b : σ → K) :
    tri G a b (sum2 u f) = sum2 u fun x y => tri G a b (f x y) :=
  sum2_map_hom (tri3 G a b) u f

theorem dot_sum2_right (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) (a : σ → K) :
    dot G a (sum2 u f) = sum2 u fun x y => dot G a (f x y) :=
  sum2_map_hom (dotR G a) u f

theorem dot_sum3_right (G : Matrix σ σ K) (u : List ℕ) (f : List ℕ → List ℕ → List ℕ → σ → K)
    (a : σ → K) : dot G a (sum3 u f) = sum3 u fun x y z => dot G a (f x y z) :=
  sum3_map_hom (dotR G a) u f

omit [Fintype σ] in
theorem smul_sum2 (c : K) (u : List ℕ) (f : List ℕ → List ℕ → σ → K) :
    c • sum2 u f = sum2 u fun x y => c • f x y :=
  sum2_map_hom (smulR c) u f

omit [Fintype σ] in
theorem smul_sum3 (c : K) (u : List ℕ) (f : List ℕ → List ℕ → List ℕ → σ → K) :
    c • sum3 u f = sum3 u fun x y z => c • f x y z :=
  sum3_map_hom (smulR c) u f

omit [Fintype σ] in
theorem sum2_smul (u : List ℕ) (f : List ℕ → List ℕ → K) (v : σ → K) :
    sum2 u f • v = sum2 u fun x y => f x y • v :=
  sum2_map_hom (smulL v) u f

end Vertices

/-! ## Pointwise vertex identities (abstract vectors) -/

section Pointwise

variable {K σ : Type*} [Field K] [Fintype σ] {G : Matrix σ σ K}

/-- (I2) The two-block gauge vertex identity. -/
theorem cov2_pointwise (hG : G.IsSymm) (Jx Jy Kx Ky : σ → K) (Ox Oy : K) :
    bin G (Ox • Kx) Jy Kx Ky + bin G Jx (Oy • Ky) Kx Ky =
      (dot G Ky Jx * Oy - Ox * dot G Kx Jy) • (Kx + Ky)
        - dot G (Kx + Ky) (Kx + Ky) • (Oy • Jx - Ox • Jy)
        + (dot G Kx Kx + dot G Ky Ky) • (Oy • Jx - Ox • Jy) := by
  simp only [bin, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  simp only [dot_comm hG]
  module

/-- (I3) The three-block cancellation of the covariance identity. -/
theorem cov3_pointwise (hG : G.IsSymm) (A B C Ka Kb Kc : σ → K) (Oa Ob Oc : K) :
    (tri G (Oa • Ka) B C + tri G A (Ob • Kb) C + tri G A B (Oc • Kc))
      - bin G (Ob • A - Oa • B) C (Ka + Kb) Kc
      - bin G A (Oc • B - Ob • C) Ka (Kb + Kc)
      + Oc • bin G A B Ka Kb
      + (dot G Kc B * Oc - Ob * dot G Kb C) • A
      - Oa • bin G B C Kb Kc
      - (dot G Kb A * Ob - Oa * dot G Ka B) • C = 0 := by
  simp only [bin, tri, dot_add_right, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  simp only [dot_comm hG]
  module

/-- (I4) The four-block cancellation of the covariance identity (no symmetry needed). -/
theorem cov4_pointwise (A B C D : σ → K) (Oa Ob Oc Od : K) :
    Od • tri G A B C - Oa • tri G B C D
      - (tri G (Ob • A - Oa • B) C D + tri G A (Oc • B - Ob • C) D + tri G A B (Od • C - Oc • D)) = 0 := by
  simp only [tri, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  module

/-- (L2) The two-block Lorenz identity. -/
theorem lor2_pointwise (hG : G.IsSymm) (Jx Jy Kx Ky : σ → K) :
    dot G (Kx + Ky) (bin G Jx Jy Kx Ky) =
      dot G Jy (dot G Kx Kx • Jx) - dot G Jx (dot G Ky Ky • Jy)
        + 2 * dot G Jx Ky * dot G Ky Jy - 2 * dot G Jy Kx * dot G Kx Jx := by
  simp only [bin, dot_add_left, dot_add_right, dot_sub_right, dot_smul_right]
  simp only [dot_comm hG]
  ring

/-- (L3) The three-block Lorenz identity. -/
theorem lor3_pointwise (hG : G.IsSymm) (A B C Ka Kb Kc : σ → K) :
    dot G (Ka + Kb + Kc) (tri G A B C) + dot G C (bin G A B Ka Kb) - dot G A (bin G B C Kb Kc)
      - (-(dot G A B * dot G Kc C) - dot G B C * dot G Ka A + 2 * dot G A C * dot G Kb B) = 0 := by
  simp only [bin, tri, dot_add_left, dot_add_right, dot_sub_right, dot_smul_right]
  simp only [dot_comm hG]
  ring

/-- (L4) The four-block Lorenz identity. -/
theorem lor4_pointwise (hG : G.IsSymm) (A B C D : σ → K) :
    dot G D (tri G A B C) - dot G A (tri G B C D) = 0 := by
  simp only [tri, dot_sub_right, dot_smul_right]
  simp only [dot_comm hG]
  ring

end Pointwise

/-! ## Generic gauge objects and the master identities -/

section Master

variable {K σ : Type*} [Field K] [Fintype σ]

/-- `ΩNum_u = Σ_{u = xy} ((K_y · J_x) Ω_y − Ω_x (K_x · J_y))` for arbitrary word functions `J`, `Om`. -/
def omegaNumWith (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K) (Om : List ℕ → K)
    (u : List ℕ) : K :=
  sum2 u fun x y => dot G (mom p y) (J x) * Om y - Om x * dot G (mom p x) (J y)

omit [Fintype σ] in
/-- The correction `Σ_{u = xy} (Ω_y J_x − Ω_x J_y)` for arbitrary word functions. -/
def gaugeCorrWith (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) : σ → K :=
  sum2 u fun x y => Om y • J x - Om x • J y

omit [Fintype σ] in
/-- The gauge variation `Ω_v K_v − Σ_{v = xy} (Ω_y J_x − Ω_x J_y)`. -/
def gaugeVarWith (p : ℕ → σ → K) (J : List ℕ → σ → K) (Om : List ℕ → K) (v : List ℕ) : σ → K :=
  Om v • mom p v - gaugeCorrWith J Om v

/-- The linearisation of `numerWith G p · u` at `J` in the direction `D`. -/
def linNumerWith (G : Matrix σ σ K) (p : ℕ → σ → K) (J Dv : List ℕ → σ → K) (u : List ℕ) : σ → K :=
  (sum2 u fun x y => bin G (Dv x) (J y) (mom p x) (mom p y) + bin G (J x) (Dv y) (mom p x) (mom p y))
    + sum3 u fun x y z => tri G (Dv x) (J y) (J z) + tri G (J x) (Dv y) (J z) + tri G (J x) (J y) (Dv z)

variable (G : Matrix σ σ K) (p : ℕ → σ → K)

theorem numerWith_eq_sums (J : List ℕ → σ → K) (w : List ℕ) :
    numerWith G p J w =
      (sum2 w fun x y => bin G (J x) (J y) (mom p x) (mom p y)) + sum3 w fun x y z => tri G (J x) (J y) (J z) :=
  rfl

/-- Piece P1: the two-block leading terms. -/
theorem covP1 {G : Matrix σ σ K} (hG : G.IsSymm) (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => bin G (Om x • mom p x) (J y) (mom p x) (mom p y)
        + bin G (J x) (Om y • mom p y) (mom p x) (mom p y)) =
      omegaNumWith G p J Om u • mom p u - dot G (mom p u) (mom p u) • gaugeCorrWith J Om u
        + sum2 u fun x y => (dot G (mom p x) (mom p x) + dot G (mom p y) (mom p y)) • (Om y • J x - Om x • J y) := by
  have h1 : (sum2 u fun x y => bin G (Om x • mom p x) (J y) (mom p x) (mom p y)
        + bin G (J x) (Om y • mom p y) (mom p x) (mom p y)) =
      sum2 u fun x y => ((dot G (mom p y) (J x) * Om y - Om x * dot G (mom p x) (J y)) • mom p u
        - dot G (mom p u) (mom p u) • (Om y • J x - Om x • J y))
        + (dot G (mom p x) (mom p x) + dot G (mom p y) (mom p y)) • (Om y • J x - Om x • J y) := by
    apply sum2_congr
    intro x y hxy _ _
    rw [cov2_pointwise hG, ← hxy, mom_append]
  rw [h1, sum2_add, sum2_sub, ← sum2_smul, ← smul_sum2]
  rfl

/-- Piece P2. -/
theorem covP2 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => bin G (gaugeCorrWith J Om x) (J y) (mom p x) (mom p y)) =
      sum3 u fun a b c => bin G (Om b • J a - Om a • J b) (J c) (mom p a + mom p b) (mom p c) := by
  rw [← three_prefix]
  apply sum2_congr
  intro x y _ _ _
  rw [gaugeCorrWith, bin_sum2_left]
  apply sum2_congr
  intro a b hab _ _
  rw [← hab, mom_append]

/-- Piece P3. -/
theorem covP3 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => bin G (J x) (gaugeCorrWith J Om y) (mom p x) (mom p y)) =
      sum3 u fun a b c => bin G (J a) (Om c • J b - Om b • J c) (mom p a) (mom p b + mom p c) := by
  rw [← three_suffix]
  apply sum2_congr
  intro x y _ _ _
  rw [gaugeCorrWith, bin_sum2_right]
  apply sum2_congr
  intro b c hbc _ _
  rw [← hbc, mom_append]

/-- Piece P5 (four-block correction terms). -/
theorem covP5 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum3 u fun x y z => tri G (gaugeCorrWith J Om x) (J y) (J z) + tri G (J x) (gaugeCorrWith J Om y) (J z)
        + tri G (J x) (J y) (gaugeCorrWith J Om z)) =
      can4 u fun a b c d => tri G (Om b • J a - Om a • J b) (J c) (J d)
        + tri G (J a) (Om c • J b - Om b • J c) (J d) + tri G (J a) (J b) (Om d • J c - Om c • J d) := by
  rw [sum3_add, sum3_add, can4_add, can4_add]
  simp only [gaugeCorrWith, tri_sum2_1, tri_sum2_2, tri_sum2_3]
  rw [four_x, four_y, four_z]

/-- Piece Q1. -/
theorem covQ1 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => Om y • numerWith G p J x) =
      (sum3 u fun a b c => Om c • bin G (J a) (J b) (mom p a) (mom p b))
        + can4 u fun a b c d => Om d • tri G (J a) (J b) (J c) := by
  simp only [numerWith_eq_sums, smul_add, smul_sum2, smul_sum3]
  rw [sum2_add, three_prefix, four_prefix]

/-- Piece Q3. -/
theorem covQ3 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => Om x • numerWith G p J y) =
      (sum3 u fun a b c => Om a • bin G (J b) (J c) (mom p b) (mom p c))
        + can4 u fun a b c d => Om a • tri G (J b) (J c) (J d) := by
  simp only [numerWith_eq_sums, smul_add, smul_sum2, smul_sum3]
  rw [sum2_add, three_suffix, four_suffix]

/-- Piece Q2. -/
theorem covQ2 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => omegaNumWith G p J Om y • J x) =
      sum3 u fun a b c => (dot G (mom p c) (J b) * Om c - Om b * dot G (mom p b) (J c)) • J a := by
  simp only [omegaNumWith, sum2_smul]
  rw [three_suffix]

/-- Piece Q4. -/
theorem covQ4 (J : List ℕ → σ → K) (Om : List ℕ → K) (u : List ℕ) :
    (sum2 u fun x y => omegaNumWith G p J Om x • J y) =
      sum3 u fun a b c => (dot G (mom p b) (J a) * Om b - Om a * dot G (mom p a) (J b)) • J c := by
  simp only [omegaNumWith, sum2_smul]
  rw [three_prefix]

/-- **Master covariance identity** (arbitrary word functions `J`, `Om`; symmetric metric only). -/
theorem linNumerWith_gaugeVarWith {G : Matrix σ σ K} (hG : G.IsSymm) (J : List ℕ → σ → K)
    (Om : List ℕ → K) (u : List ℕ) :
    linNumerWith G p J (gaugeVarWith p J Om) u =
      omegaNumWith G p J Om u • mom p u - dot G (mom p u) (mom p u) • gaugeCorrWith J Om u
        + sum2 u fun x y =>
            Om y • (dot G (mom p x) (mom p x) • J x - numerWith G p J x)
              + (dot G (mom p y) (mom p y) * Om y - omegaNumWith G p J Om y) • J x
              - Om x • (dot G (mom p y) (mom p y) • J y - numerWith G p J y)
              - (dot G (mom p x) (mom p x) * Om x - omegaNumWith G p J Om x) • J y := by
  -- split the linearisation into the leading and correction pieces
  have hS2 : (sum2 u fun x y => bin G (gaugeVarWith p J Om x) (J y) (mom p x) (mom p y)
        + bin G (J x) (gaugeVarWith p J Om y) (mom p x) (mom p y)) =
      (sum2 u fun x y => bin G (Om x • mom p x) (J y) (mom p x) (mom p y)
        + bin G (J x) (Om y • mom p y) (mom p x) (mom p y))
      - (sum2 u fun x y => bin G (gaugeCorrWith J Om x) (J y) (mom p x) (mom p y))
      - (sum2 u fun x y => bin G (J x) (gaugeCorrWith J Om y) (mom p x) (mom p y)) := by
    rw [← sum2_sub, ← sum2_sub]
    apply sum2_congr
    intro x y _ _ _
    simp only [gaugeVarWith, bin_sub_left, bin_sub_right]
    abel
  have hS3 : (sum3 u fun x y z => tri G (gaugeVarWith p J Om x) (J y) (J z)
        + tri G (J x) (gaugeVarWith p J Om y) (J z) + tri G (J x) (J y) (gaugeVarWith p J Om z)) =
      (sum3 u fun x y z => tri G (Om x • mom p x) (J y) (J z) + tri G (J x) (Om y • mom p y) (J z)
        + tri G (J x) (J y) (Om z • mom p z))
      - (sum3 u fun x y z => tri G (gaugeCorrWith J Om x) (J y) (J z)
        + tri G (J x) (gaugeCorrWith J Om y) (J z) + tri G (J x) (J y) (gaugeCorrWith J Om z)) := by
    rw [← sum3_sub]
    apply sum3_congr
    intro x y z _ _ _ _
    simp only [gaugeVarWith, tri_sub_1, tri_sub_2, tri_sub_3]
    abel
  have hR : (sum2 u fun x y =>
            Om y • (dot G (mom p x) (mom p x) • J x - numerWith G p J x)
              + (dot G (mom p y) (mom p y) * Om y - omegaNumWith G p J Om y) • J x
              - Om x • (dot G (mom p y) (mom p y) • J y - numerWith G p J y)
              - (dot G (mom p x) (mom p x) * Om x - omegaNumWith G p J Om x) • J y) =
      (sum2 u fun x y => (dot G (mom p x) (mom p x) + dot G (mom p y) (mom p y)) • (Om y • J x - Om x • J y))
        - (sum2 u fun x y => Om y • numerWith G p J x)
        - (sum2 u fun x y => omegaNumWith G p J Om y • J x)
        + (sum2 u fun x y => Om x • numerWith G p J y)
        + (sum2 u fun x y => omegaNumWith G p J Om x • J y) := by
    rw [← sum2_sub, ← sum2_sub, ← sum2_add, ← sum2_add]
    apply sum2_congr
    intro x y _ _ _
    module
  have e3 : (sum3 u fun x y z => tri G (Om x • mom p x) (J y) (J z) + tri G (J x) (Om y • mom p y) (J z)
        + tri G (J x) (J y) (Om z • mom p z))
      - (sum3 u fun a b c => bin G (Om b • J a - Om a • J b) (J c) (mom p a + mom p b) (mom p c))
      - (sum3 u fun a b c => bin G (J a) (Om c • J b - Om b • J c) (mom p a) (mom p b + mom p c))
      + (sum3 u fun a b c => Om c • bin G (J a) (J b) (mom p a) (mom p b))
      + (sum3 u fun a b c => (dot G (mom p c) (J b) * Om c - Om b * dot G (mom p b) (J c)) • J a)
      - (sum3 u fun a b c => Om a • bin G (J b) (J c) (mom p b) (mom p c))
      - (sum3 u fun a b c => (dot G (mom p b) (J a) * Om b - Om a * dot G (mom p a) (J b)) • J c) = 0 := by
    rw [← sum3_sub, ← sum3_sub, ← sum3_add, ← sum3_add, ← sum3_sub, ← sum3_sub]
    exact sum3_eq_zero fun a b c =>
      cov3_pointwise hG (J a) (J b) (J c) (mom p a) (mom p b) (mom p c) (Om a) (Om b) (Om c)
  have e4 : (can4 u fun a b c d => Om d • tri G (J a) (J b) (J c))
      - (can4 u fun a b c d => Om a • tri G (J b) (J c) (J d))
      - (can4 u fun a b c d => tri G (Om b • J a - Om a • J b) (J c) (J d)
        + tri G (J a) (Om c • J b - Om b • J c) (J d) + tri G (J a) (J b) (Om d • J c - Om c • J d)) = 0 := by
    rw [← can4_sub, ← can4_sub]
    exact can4_eq_zero fun a b c d => cov4_pointwise (J a) (J b) (J c) (J d) (Om a) (Om b) (Om c) (Om d)
  rw [linNumerWith, hS2, hS3, hR, covP1 p hG, covP2, covP3, covP5, covQ1, covQ2, covQ3, covQ4]
  linear_combination (norm := module) e3 + e4

/-- Piece L-Q1. -/
theorem lorQ1 (J : List ℕ → σ → K) (u : List ℕ) :
    (sum2 u fun x y => dot G (J y) (numerWith G p J x)) =
      (sum3 u fun a b c => dot G (J c) (bin G (J a) (J b) (mom p a) (mom p b)))
        + can4 u fun a b c d => dot G (J d) (tri G (J a) (J b) (J c)) := by
  simp only [numerWith_eq_sums, dot_add_right, dot_sum2_right, dot_sum3_right]
  rw [sum2_add, three_prefix, four_prefix]

/-- Piece L-Q3. -/
theorem lorQ3 (J : List ℕ → σ → K) (u : List ℕ) :
    (sum2 u fun x y => dot G (J x) (numerWith G p J y)) =
      (sum3 u fun a b c => dot G (J a) (bin G (J b) (J c) (mom p b) (mom p c)))
        + can4 u fun a b c d => dot G (J a) (tri G (J b) (J c) (J d)) := by
  simp only [numerWith_eq_sums, dot_add_right, dot_sum2_right, dot_sum3_right]
  rw [sum2_add, three_suffix, four_suffix]

/-- **Master Lorenz identity** (arbitrary word function `J`; symmetric metric only). -/
theorem dot_mom_numerWith {G : Matrix σ σ K} (hG : G.IsSymm) (J : List ℕ → σ → K) (u : List ℕ) :
    dot G (mom p u) (numerWith G p J u) =
      (sum2 u fun x y => dot G (J y) (dot G (mom p x) (mom p x) • J x - numerWith G p J x)
          - dot G (J x) (dot G (mom p y) (mom p y) • J y - numerWith G p J y)
          + 2 * dot G (J x) (mom p y) * dot G (mom p y) (J y)
          - 2 * dot G (J y) (mom p x) * dot G (mom p x) (J x))
        + sum3 u fun a b c => -(dot G (J a) (J b) * dot G (mom p c) (J c))
          - dot G (J b) (J c) * dot G (mom p a) (J a) + 2 * dot G (J a) (J c) * dot G (mom p b) (J b) := by
  have h2 : (sum2 u fun x y => dot G (mom p u) (bin G (J x) (J y) (mom p x) (mom p y))) =
      (sum2 u fun x y => dot G (J y) (dot G (mom p x) (mom p x) • J x - numerWith G p J x)
          - dot G (J x) (dot G (mom p y) (mom p y) • J y - numerWith G p J y)
          + 2 * dot G (J x) (mom p y) * dot G (mom p y) (J y)
          - 2 * dot G (J y) (mom p x) * dot G (mom p x) (J x))
        + (sum2 u fun x y => dot G (J y) (numerWith G p J x))
        - (sum2 u fun x y => dot G (J x) (numerWith G p J y)) := by
    rw [← sum2_add, ← sum2_sub]
    apply sum2_congr
    intro x y hxy _ _
    rw [← hxy, mom_append, lor2_pointwise hG, dot_sub_right, dot_sub_right]
    ring
  have h3 : (sum3 u fun x y z => dot G (mom p u) (tri G (J x) (J y) (J z))) =
      sum3 u fun x y z => dot G (mom p x + mom p y + mom p z) (tri G (J x) (J y) (J z)) := by
    apply sum3_congr
    intro x y z hxyz _ _ _
    rw [← hxyz, mom_append, mom_append]
  have e3 : (sum3 u fun x y z => dot G (mom p x + mom p y + mom p z) (tri G (J x) (J y) (J z)))
      + (sum3 u fun a b c => dot G (J c) (bin G (J a) (J b) (mom p a) (mom p b)))
      - (sum3 u fun a b c => dot G (J a) (bin G (J b) (J c) (mom p b) (mom p c)))
      - (sum3 u fun a b c => -(dot G (J a) (J b) * dot G (mom p c) (J c))
          - dot G (J b) (J c) * dot G (mom p a) (J a) + 2 * dot G (J a) (J c) * dot G (mom p b) (J b)) = 0 := by
    rw [← sum3_add, ← sum3_sub, ← sum3_sub]
    exact sum3_eq_zero fun a b c => lor3_pointwise hG (J a) (J b) (J c) (mom p a) (mom p b) (mom p c)
  have e4 : (can4 u fun a b c d => dot G (J d) (tri G (J a) (J b) (J c)))
      - (can4 u fun a b c d => dot G (J a) (tri G (J b) (J c) (J d))) = 0 := by
    rw [← can4_sub]
    exact can4_eq_zero fun a b c d => lor4_pointwise hG (J a) (J b) (J c) (J d)
  rw [numerWith_eq_sums, dot_add_right, dot_sum2_right, dot_sum3_right, h2, h3, lorQ1, lorQ3]
  linear_combination e3 + e4

end Master

end YMEYM.TensorWardYM282
