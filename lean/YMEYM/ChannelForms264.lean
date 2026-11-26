import YMEYM.O1Bridge
import YMEYM.SoftBoundaryCut254

/-!
# Component 264 (task BG): channel forms modulo the row ideal

**Theorem 1 of the paper (`thm:generic-d`) is OPEN.  Nothing in this file proves it.  No paper statement is
proved here; this is combinatorial algebra on the frozen 255 channel forms.**

Objects: 255 `hardForm T` (`s_T`) and `mixedForm J` (`½ (s_J + s_{Jᶜ})`) on the strict pairs `OPair h` of
`Option (Fin h)` (`none` = parent), and the conserved tables `y : OPair h → K` with `∀ o, eval y (row o) = 0`
(255 local copies of the 009 objects, `rfl`-equal to them by the root `O1Bridge`).

* BG1: every legal hard / mixed form is non-zero on the conserved tables (`h ≥ 3` for mixed forms, sharp); the
  degenerate boundary forms are `0` or lie in the row ideal.
* BG2: the exact proportionality classification of the extended alphabet `Form h` on the conserved tables:
  two legal forms are proportional there iff they are aliases (`Alias`: equality, `mixed J ~ mixed Jᶜ`,
  `mixed {j} ~ mixed {j}ᶜ ~ hard {j}ᶜ`), for every `h` and every field of characteristic zero.
* BG3: `exists_point_off_others` (255 README O5).
* BG4: the generic points of the marked divisors for the three classes of path theorems (223/229/261, 254,
  204/220/222), with explicit products `g`.
* BG5: the same statements for `K = ℚ` as non-membership in the actual 009 `ConstrainedGramActual.rowIdeal`.

Route: test tables `tabOf (edgeMat a b − edgeMat c d)` supported on two hard edges; each form evaluates on them to
`wt · ([pred a b] − [pred c d])` with `pred` the clique / non-cut edge class, and the classification reduces to
an all-`h` comparison of two-class partitions of the edges of the complete graph on `Fin h`.
-/

set_option autoImplicit false

namespace YMEYM.ChannelForms264

noncomputable section

open MvPolynomial
open YMEYM.LinearDivisorCriterion255

section

attribute [local instance] LinearDivisorCriterion255.optionOrder

/-! ### A. Two-edge test tables -/

section

variable {K : Type*} [Field K]

/-- The symmetric unit Gram matrix of the hard edge `{a, b}`. -/
def edgeMat {h : ℕ} (a b : Fin h) : Matrix (Fin h) (Fin h) K :=
  fun i j => (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

theorem edgeMat_symm {h : ℕ} (a b i j : Fin h) :
    edgeMat (K := K) a b i j = edgeMat (K := K) a b j i := by
  have e1 : (i = a ∧ j = b) ↔ (j = b ∧ i = a) := and_comm
  have e2 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
  simp only [edgeMat, e1, e2]
  ring

theorem edgeMat_diag {h : ℕ} {a b : Fin h} (hab : a ≠ b) (i : Fin h) :
    edgeMat (K := K) a b i i = 0 := by
  unfold edgeMat
  have h1 : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
  have h2 : ¬ (i = b ∧ i = a) := fun h => hab (h.2.symm.trans h.1)
  simp [h1, h2]

theorem sum_edgeMat {h : ℕ} (a b : Fin h) (T : Finset (Fin h)) :
    ∑ i ∈ T, ∑ j ∈ T, edgeMat (K := K) a b i j = if a ∈ T ∧ b ∈ T then 2 else 0 := by
  unfold edgeMat
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
    simp [Finset.sum_add_distrib, ite_and, ha, hb, one_add_one_eq_two]

/-- The two-edge test Gram matrix `edgeMat a b − edgeMat c d`. -/
def testGram {h : ℕ} (a b c d : Fin h) : Matrix (Fin h) (Fin h) K :=
  edgeMat a b - edgeMat c d

theorem testGram_symm {h : ℕ} (a b c d i j : Fin h) :
    testGram (K := K) a b c d i j = testGram (K := K) a b c d j i := by
  simp only [testGram, Matrix.sub_apply, edgeMat_symm a b i j, edgeMat_symm c d i j]

theorem testGram_diag {h : ℕ} {a b c d : Fin h} (hab : a ≠ b) (hcd : c ≠ d) (i : Fin h) :
    testGram (K := K) a b c d i i = 0 := by
  simp only [testGram, Matrix.sub_apply, edgeMat_diag hab, edgeMat_diag hcd, sub_zero]

theorem sum_testGram {h : ℕ} (a b c d : Fin h) (T : Finset (Fin h)) :
    ∑ i ∈ T, ∑ j ∈ T, testGram (K := K) a b c d i j =
      (if a ∈ T ∧ b ∈ T then 2 else 0) - (if c ∈ T ∧ d ∈ T then 2 else 0) := by
  simp only [testGram, Matrix.sub_apply, Finset.sum_sub_distrib, sum_edgeMat]

/-- The two-edge test table: the 255 table `tabOf` of `testGram a b c d`. -/
def testTable {h : ℕ} (a b c d : Fin h) : OPair h → K :=
  tabOf (testGram a b c d)

/-- The two-edge test table is conserved. -/
theorem testTable_conserved {h : ℕ} {a b c d : Fin h} (hab : a ≠ b) (hcd : c ≠ d)
    (o : Option (Fin h)) : eval (testTable (K := K) a b c d) (row (K := K) o) = 0 := by
  rw [testTable, eval_tabOf_row _ (testGram_symm a b c d)]
  cases o with
  | none =>
    have hs := sum_testGram (K := K) a b c d Finset.univ
    simp only [Finset.mem_univ, and_self, ite_true, sub_self] at hs
    simp only [gExt, hs, mul_zero]
  | some i =>
    simp only [gExt, testGram_diag hab hcd, mul_zero]

variable [CharZero K]

/-- The Gram matrix of the table of a symmetric zero-diagonal Gram matrix is that matrix. -/
theorem gOf_tabOf {h : ℕ} (g : Matrix (Fin h) (Fin h) K) (hg : ∀ i j, g i j = g j i)
    (hd : ∀ i, g i i = 0) : gOf (tabOf g) = g := by
  funext i j
  simp only [gOf]
  rw [eval_offEntry_tabOf g hg]
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · have hne : (some i : Option (Fin h)) ≠ some j := fun h => hij (Option.some_injective _ h)
    simp only [hne, ite_false, gExt]
    field_simp

theorem eval_testTable_hardForm {h : ℕ} {a b c d : Fin h} (hab : a ≠ b) (hcd : c ≠ d)
    (T : Finset (Fin h)) :
    eval (testTable (K := K) a b c d) (hardForm (K := K) T) =
      (if a ∈ T ∧ b ∈ T then 2 else 0) - (if c ∈ T ∧ d ∈ T then 2 else 0) := by
  rw [eval_hardForm, testTable,
    gOf_tabOf _ (testGram_symm a b c d) (testGram_diag hab hcd), sum_testGram]

end

/-! ### B. The extended alphabet -/

/-- The extended channel alphabet: hard forms `hardForm T` and mixed (half-parent) forms `mixedForm J`, indexed
by subsets of the hard legs `Fin h` (paper label `i + 1`). -/
inductive Form (h : ℕ) : Type
  | hard (T : Finset (Fin h)) : Form h
  | mixed (J : Finset (Fin h)) : Form h

section

variable {K : Type*} [Field K]

/-- The channel form of an alphabet letter: 255 `hardForm` / `mixedForm`, unchanged. -/
def Form.poly {h : ℕ} : Form h → MvPolynomial (OPair h) K
  | .hard T => hardForm T
  | .mixed J => mixedForm J

/-- Legal letters: hard `2 ≤ |T| ≤ h − 1`; mixed `J`, `Jᶜ` non-empty. -/
def Form.Legal {h : ℕ} : Form h → Prop
  | .hard T => 2 ≤ T.card ∧ T.card + 1 ≤ h
  | .mixed J => J.Nonempty ∧ Jᶜ.Nonempty

/-- The alias relation: the symmetric closure of (a) `mixed J ~ mixed Jᶜ`, (b) `mixed {j} ~ hard {j}ᶜ`,
`mixed {j}ᶜ ~ hard {j}ᶜ`, and equality. -/
def Alias {h : ℕ} : Form h → Form h → Prop
  | .hard T, .hard T' => T = T'
  | .mixed J, .mixed J' => J' = J ∨ J' = Jᶜ
  | .mixed J, .hard T => ∃ j, T = {j}ᶜ ∧ (J = {j} ∨ J = {j}ᶜ)
  | .hard T, .mixed J => ∃ j, T = {j}ᶜ ∧ (J = {j} ∨ J = {j}ᶜ)

/-- The edge class of a letter: the clique of `T`, or the non-cut edges of the bipartition `{J, Jᶜ}`. -/
def Form.pred {h : ℕ} : Form h → Fin h → Fin h → Prop
  | .hard T, a, b => a ∈ T ∧ b ∈ T
  | .mixed J, a, b => (a ∈ J ↔ b ∈ J)

/-- The indicator of the edge class. -/
def Form.ind {h : ℕ} : Form h → Fin h → Fin h → K
  | .hard T, a, b => if a ∈ T ∧ b ∈ T then 1 else 0
  | .mixed J, a, b => if (a ∈ J ↔ b ∈ J) then 1 else 0

/-- The weight of a letter on a unit edge: `2` for hard, `1` for mixed. -/
def Form.wt {h : ℕ} : Form h → K
  | .hard _ => 2
  | .mixed _ => 1

theorem Form.ind_eq_of_iff {h : ℕ} (f : Form h) {a b c d : Fin h}
    (hpq : f.pred a b ↔ f.pred c d) : f.ind (K := K) a b = f.ind (K := K) c d := by
  cases f with
  | hard T =>
    simp only [Form.pred] at hpq
    simp only [Form.ind]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)
  | mixed J =>
    simp only [Form.pred] at hpq
    simp only [Form.ind]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

theorem Form.ind_sub_ne_zero {h : ℕ} (f : Form h) {a b c d : Fin h}
    (hpq : ¬ (f.pred a b ↔ f.pred c d)) : f.ind (K := K) a b - f.ind (K := K) c d ≠ 0 := by
  cases f with
  | hard T =>
    simp only [Form.pred] at hpq
    simp only [Form.ind]
    split_ifs with h1 h2 h2
    · exact absurd (iff_of_true h1 h2) hpq
    · simp
    · simp
    · exact absurd (iff_of_false h1 h2) hpq
  | mixed J =>
    simp only [Form.pred] at hpq
    simp only [Form.ind]
    split_ifs with h1 h2 h2
    · exact absurd (iff_of_true h1 h2) hpq
    · simp
    · simp
    · exact absurd (iff_of_false h1 h2) hpq

theorem Form.wt_ne_zero [CharZero K] {h : ℕ} (f : Form h) : f.wt (K := K) ≠ 0 := by
  cases f with
  | hard T => exact two_ne_zero
  | mixed J => exact one_ne_zero

/-- Every letter evaluates on a two-edge test table to `wt · ([pred a b] − [pred c d])`. -/
theorem eval_testTable_poly [CharZero K] {h : ℕ} {a b c d : Fin h} (hab : a ≠ b) (hcd : c ≠ d)
    (f : Form h) :
    eval (testTable (K := K) a b c d) (f.poly (K := K)) =
      f.wt (K := K) * (f.ind (K := K) a b - f.ind (K := K) c d) := by
  cases f with
  | hard T =>
    simp only [Form.poly, Form.wt, Form.ind]
    rw [eval_testTable_hardForm hab hcd]
    split_ifs <;> ring
  | mixed J =>
    simp only [Form.poly, Form.wt, Form.ind, mixedForm, map_mul, map_add, eval_C]
    rw [eval_testTable_hardForm hab hcd J, eval_testTable_hardForm hab hcd Jᶜ]
    simp only [Finset.mem_compl]
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> by_cases hc : c ∈ J <;> by_cases hd : d ∈ J <;>
      simp [ha, hb, hc, hd]

end

/-! ### C. Edge classes: non-constancy and the comparison of two-class partitions (all `h`) -/

section

theorem exists_not_mem_of_card {h : ℕ} {T : Finset (Fin h)} (hT : T.card + 1 ≤ h) : ∃ c, c ∉ T := by
  by_contra hcon
  have hu : T = Finset.univ := Finset.eq_univ_of_forall fun c => by
    by_contra hc
    exact hcon ⟨c, hc⟩
  rw [hu, Finset.card_univ, Fintype.card_fin] at hT
  omega

theorem exists_ne_ne {h : ℕ} (hh : 3 ≤ h) (x c : Fin h) : ∃ y : Fin h, y ≠ x ∧ y ≠ c := by
  have h2 : ({x, c} : Finset (Fin h)).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < ({x, c} : Finset (Fin h))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact ⟨y, hy.1, hy.2⟩

theorem three_distinct {h : ℕ} (hh : 3 ≤ h) : ∃ x y z : Fin h, x ≠ y ∧ y ≠ z ∧ x ≠ z :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff]⟩

/-- A legal letter has an edge in its class (`h ≥ 3`; for a mixed letter at `h = 2` there is none). -/
theorem Form.exists_pred {h : ℕ} (hh : 3 ≤ h) (f : Form h) (hf : f.Legal) :
    ∃ a b, a ≠ b ∧ f.pred a b := by
  cases f with
  | hard T =>
    simp only [Form.Legal] at hf
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact ⟨a, b, hab, ha, hb⟩
  | mixed J =>
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := three_distinct hh
    by_cases h1 : (x ∈ J ↔ y ∈ J)
    · exact ⟨x, y, hxy, h1⟩
    · by_cases h2 : (x ∈ J ↔ z ∈ J)
      · exact ⟨x, z, hxz, h2⟩
      · exact ⟨y, z, hyz, by simp only [Form.pred]; tauto⟩

/-- A legal letter has an edge outside its class. -/
theorem Form.exists_not_pred {h : ℕ} (f : Form h) (hf : f.Legal) :
    ∃ a b, a ≠ b ∧ ¬ f.pred a b := by
  cases f with
  | hard T =>
    simp only [Form.Legal] at hf
    obtain ⟨c, hc⟩ := exists_not_mem_of_card hf.2
    obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨a, c, fun hac => hc (hac ▸ ha), fun hp => hc hp.2⟩
  | mixed J =>
    simp only [Form.Legal] at hf
    obtain ⟨a, ha⟩ := hf.1
    obtain ⟨b, hb⟩ := hf.2
    rw [Finset.mem_compl] at hb
    exact ⟨a, b, fun hab => hb (hab ▸ ha), fun hp => hb (hp.mp ha)⟩

/-- hard/hard, equal classes: the same set. -/
theorem hard_hard_eq {h : ℕ} {T T' : Finset (Fin h)} (hT : 2 ≤ T.card) (hT' : 2 ≤ T'.card)
    (hc : ∀ a b, a ≠ b → ((a ∈ T ∧ b ∈ T) ↔ (a ∈ T' ∧ b ∈ T'))) : T = T' := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) x
    exact ((hc x y (Ne.symm hyx)).mp ⟨hx, hy⟩).1
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < T'.card) x
    exact ((hc x y (Ne.symm hyx)).mpr ⟨hx, hy⟩).1

/-- hard/hard, complementary classes: impossible. -/
theorem hard_hard_compl {h : ℕ} {T T' : Finset (Fin h)} (hT : 2 ≤ T.card) (hT' : 2 ≤ T'.card)
    (hc : ∀ a b, a ≠ b → ((a ∈ T ∧ b ∈ T) ↔ ¬ (a ∈ T' ∧ b ∈ T'))) : False := by
  obtain ⟨a1, ha1, a2, ha2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨b1, hb1, b2, hb2, h12'⟩ := Finset.one_lt_card.mp (by omega : 1 < T'.card)
  have hA := (hc a1 a2 h12).mp ⟨ha1, ha2⟩
  have hB : ¬ (b1 ∈ T ∧ b2 ∈ T) := fun hb => (hc b1 b2 h12').mp hb ⟨hb1, hb2⟩
  obtain ⟨a, haT, haT'⟩ : ∃ a, a ∈ T ∧ a ∉ T' := by
    by_cases h1 : a1 ∈ T'
    · exact ⟨a2, ha2, fun h2 => hA ⟨h1, h2⟩⟩
    · exact ⟨a1, ha1, h1⟩
  obtain ⟨b, hbT', hbT⟩ : ∃ b, b ∈ T' ∧ b ∉ T := by
    by_cases h1 : b1 ∈ T
    · exact ⟨b2, hb2, fun h2 => hB ⟨h1, h2⟩⟩
    · exact ⟨b1, hb1, h1⟩
  have hab : a ≠ b := fun he => hbT (he ▸ haT)
  exact hbT ((hc a b hab).mpr (fun hp => haT' hp.1)).2

/-- mixed/mixed, equal classes: the same unordered bipartition. -/
theorem mixed_mixed_eq {h : ℕ} {J J' : Finset (Fin h)}
    (hc : ∀ a b, a ≠ b → ((a ∈ J ↔ b ∈ J) ↔ (a ∈ J' ↔ b ∈ J'))) : J' = J ∨ J' = Jᶜ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ J' ↔ p ∈ J) := by
    by_contra hall
    exact h1 (Finset.ext fun p => by
      by_contra hp
      exact hall ⟨p, hp⟩)
  obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ J' ↔ q ∈ Jᶜ) := by
    by_contra hall
    exact h2 (Finset.ext fun q => by
      by_contra hq
      exact hall ⟨q, hq⟩)
  rw [Finset.mem_compl] at hq
  have hpq : p ≠ q := by
    rintro rfl
    tauto
  have := hc p q hpq
  tauto

/-- mixed/mixed, complementary classes: impossible for `h ≥ 3` (parity on a triangle). -/
theorem mixed_mixed_compl {h : ℕ} (hh : 3 ≤ h) {J J' : Finset (Fin h)}
    (hc : ∀ a b, a ≠ b → ((a ∈ J ↔ b ∈ J) ↔ ¬ (a ∈ J' ↔ b ∈ J'))) : False := by
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := three_distinct hh
  have h1 := hc x y hxy
  have h2 := hc y z hyz
  have h3 := hc x z hxz
  by_cases ax : x ∈ J <;> by_cases ay : y ∈ J <;> by_cases az : z ∈ J <;>
    by_cases bx : x ∈ J' <;> by_cases bY : y ∈ J' <;> by_cases bz : z ∈ J' <;> simp_all

/-- hard/mixed, equal classes: only the singleton alias `T = {c}ᶜ`, `J ∈ {{c}, {c}ᶜ}` (`h ≥ 3`). -/
theorem hard_mixed_eq {h : ℕ} (hh : 3 ≤ h) {T J : Finset (Fin h)} (hT : T.card + 1 ≤ h)
    (hc : ∀ a b, a ≠ b → ((a ∈ T ∧ b ∈ T) ↔ (a ∈ J ↔ b ∈ J))) :
    ∃ j, T = {j}ᶜ ∧ (J = {j} ∨ J = {j}ᶜ) := by
  obtain ⟨c, hcT⟩ := exists_not_mem_of_card hT
  have hside : ∀ x, x ≠ c → ¬ (x ∈ J ↔ c ∈ J) := by
    intro x hx hiff
    exact hcT ((hc x c hx).mpr hiff).2
  have hTx : ∀ x, x ≠ c → x ∈ T := by
    intro x hx
    obtain ⟨y, hyx, hyc⟩ := exists_ne_ne hh x c
    have h1 := hside x hx
    have h2 := hside y hyc
    have h3 : (x ∈ J ↔ y ∈ J) := by tauto
    exact ((hc x y (Ne.symm hyx)).mpr h3).1
  refine ⟨c, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hx hxc
      exact hcT (hxc ▸ hx)
    · exact hTx x
  · by_cases hcJ : c ∈ J
    · left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxc
        exact hside x hxc (iff_of_true hx hcJ)
      · rintro rfl
        exact hcJ
    · right
      ext x
      simp only [Finset.mem_compl, Finset.mem_singleton]
      constructor
      · intro hx hxc
        exact hcJ (hxc ▸ hx)
      · intro hxc
        by_contra hx
        exact hside x hxc (iff_of_false hx hcJ)

/-- hard/mixed, complementary classes: impossible. -/
theorem hard_mixed_compl {h : ℕ} {T J : Finset (Fin h)} (hT2 : 2 ≤ T.card) (hT : T.card + 1 ≤ h)
    (hc : ∀ a b, a ≠ b → ((a ∈ T ∧ b ∈ T) ↔ ¬ (a ∈ J ↔ b ∈ J))) : False := by
  obtain ⟨c, hcT⟩ := exists_not_mem_of_card hT
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hac : a ≠ c := fun he => hcT (he ▸ ha)
  have hbc : b ≠ c := fun he => hcT (he ▸ hb)
  have h1 : (a ∈ J ↔ c ∈ J) := by
    by_contra hn
    exact hcT ((hc a c hac).mpr hn).2
  have h2 : (b ∈ J ↔ c ∈ J) := by
    by_contra hn
    exact hcT ((hc b c hbc).mpr hn).2
  exact (hc a b hab).mp ⟨ha, hb⟩ (h1.trans h2.symm)

/-- For `h ≤ 2` every pair of legal letters is an alias (there is no legal hard letter, and two legal mixed
letters are singletons, equal or complementary). -/
theorem alias_of_le_two {h : ℕ} (hh : h ≤ 2) (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal) :
    Alias f f' := by
  cases f with
  | hard T =>
    simp only [Form.Legal] at hf
    omega
  | mixed J =>
    cases f' with
    | hard T =>
      simp only [Form.Legal] at hf'
      omega
    | mixed J' =>
      simp only [Form.Legal] at hf hf'
      simp only [Alias]
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ J' ↔ p ∈ J) := by
        by_contra hall
        exact h1 (Finset.ext fun p => by
          by_contra hp
          exact hall ⟨p, hp⟩)
      obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ J' ↔ q ∈ Jᶜ) := by
        by_contra hall
        exact h2 (Finset.ext fun q => by
          by_contra hq
          exact hall ⟨q, hq⟩)
      rw [Finset.mem_compl] at hq
      have hpq : p ≠ q := by
        rintro rfl
        tauto
      have hall : ∀ x : Fin h, x = p ∨ x = q := by
        intro x
        have hx := x.isLt
        have hpv := p.isLt
        have hqv := q.isLt
        have hne : (p : ℕ) ≠ q := fun he => hpq (Fin.ext he)
        simp only [Fin.ext_iff]
        omega
      obtain ⟨x1, hx1⟩ := hf.1
      obtain ⟨x2, hx2⟩ := hf.2
      obtain ⟨x3, hx3⟩ := hf'.1
      obtain ⟨x4, hx4⟩ := hf'.2
      rw [Finset.mem_compl] at hx2 hx4
      have k1 : p ∈ J ∨ q ∈ J := by
        rcases hall x1 with e | e <;> rw [e] at hx1 <;> tauto
      have k2 : p ∉ J ∨ q ∉ J := by
        rcases hall x2 with e | e <;> rw [e] at hx2 <;> tauto
      have k3 : p ∈ J' ∨ q ∈ J' := by
        rcases hall x3 with e | e <;> rw [e] at hx3 <;> tauto
      have k4 : p ∉ J' ∨ q ∉ J' := by
        rcases hall x4 with e | e <;> rw [e] at hx4 <;> tauto
      tauto

/-- Equal edge classes of two legal letters (`h ≥ 3`) force an alias. -/
theorem Form.alias_of_pred_iff {h : ℕ} (hh : 3 ≤ h) (f f' : Form h) (hf : f.Legal)
    (hf' : f'.Legal) (hc : ∀ a b, a ≠ b → (f.pred a b ↔ f'.pred a b)) : Alias f f' := by
  cases f with
  | hard T =>
    simp only [Form.Legal] at hf
    cases f' with
    | hard T' =>
      simp only [Form.Legal] at hf'
      exact hard_hard_eq hf.1 hf'.1 hc
    | mixed J => exact hard_mixed_eq hh hf.2 hc
  | mixed J =>
    cases f' with
    | hard T =>
      simp only [Form.Legal] at hf'
      exact hard_mixed_eq hh hf'.2 (fun a b hab => (hc a b hab).symm)
    | mixed J' => exact mixed_mixed_eq hc

/-- Complementary edge classes of two legal letters are impossible (`h ≥ 3`). -/
theorem Form.not_pred_iff_not {h : ℕ} (hh : 3 ≤ h) (f f' : Form h) (hf : f.Legal)
    (hf' : f'.Legal) : ¬ ∀ a b, a ≠ b → (f.pred a b ↔ ¬ f'.pred a b) := by
  intro hc
  cases f with
  | hard T =>
    simp only [Form.Legal] at hf
    cases f' with
    | hard T' =>
      simp only [Form.Legal] at hf'
      exact hard_hard_compl hf.1 hf'.1 hc
    | mixed J => exact hard_mixed_compl hf.1 hf.2 hc
  | mixed J =>
    cases f' with
    | hard T =>
      simp only [Form.Legal] at hf'
      refine hard_mixed_compl (J := J) hf'.1 hf'.2 (fun a b hab => ?_)
      have h1 : (a ∈ J ↔ b ∈ J) ↔ ¬ (a ∈ T ∧ b ∈ T) := hc a b hab
      tauto
    | mixed J' => exact mixed_mixed_compl hh hc

/-- **Two-class splitting.** If `Q` and `P` are non-constant on the edges and `P` is neither `Q` nor `¬ Q`, two
edges have the same `Q`-class and different `P`-classes. -/
theorem exists_edges_split {h : ℕ} (P Q : Fin h → Fin h → Prop)
    (hQ1 : ∃ a b, a ≠ b ∧ Q a b) (hQ0 : ∃ a b, a ≠ b ∧ ¬ Q a b)
    (hP1 : ∃ a b, a ≠ b ∧ P a b) (hP0 : ∃ a b, a ≠ b ∧ ¬ P a b)
    (hne : ¬ ∀ a b, a ≠ b → (P a b ↔ Q a b)) (hne' : ¬ ∀ a b, a ≠ b → (P a b ↔ ¬ Q a b)) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧ (Q a b ↔ Q c d) ∧ ¬ (P a b ↔ P c d) := by
  by_contra H
  have key : ∀ a b c d, a ≠ b → c ≠ d → (Q a b ↔ Q c d) → (P a b ↔ P c d) := by
    intro a b c d hab hcd hq
    by_contra hp
    exact H ⟨a, b, c, d, hab, hcd, hq, hp⟩
  obtain ⟨a1, b1, h1, q1⟩ := hQ1
  obtain ⟨a0, b0, h0, q0⟩ := hQ0
  by_cases p1 : P a1 b1 <;> by_cases p0 : P a0 b0
  · obtain ⟨a, b, hab, hp⟩ := hP0
    apply hp
    by_cases hq : Q a b
    · exact (key a b a1 b1 hab h1 (iff_of_true hq q1)).mpr p1
    · exact (key a b a0 b0 hab h0 (iff_of_false hq q0)).mpr p0
  · apply hne
    intro a b hab
    by_cases hq : Q a b
    · exact iff_of_true ((key a b a1 b1 hab h1 (iff_of_true hq q1)).mpr p1) hq
    · exact iff_of_false (fun hp => p0 ((key a b a0 b0 hab h0 (iff_of_false hq q0)).mp hp)) hq
  · apply hne'
    intro a b hab
    by_cases hq : Q a b
    · exact iff_of_false (fun hp => p1 ((key a b a1 b1 hab h1 (iff_of_true hq q1)).mp hp))
        (not_not.mpr hq)
    · exact iff_of_true ((key a b a0 b0 hab h0 (iff_of_false hq q0)).mpr p0) hq
  · obtain ⟨a, b, hab, hp⟩ := hP1
    by_cases hq : Q a b
    · exact p1 ((key a b a1 b1 hab h1 (iff_of_true hq q1)).mp hp)
    · exact p0 ((key a b a0 b0 hab h0 (iff_of_false hq q0)).mp hp)

end

/-! ### D. BG1 (non-vanishing, degenerate boundary) and BG2 (proportionality classification) -/

section

variable {K : Type*} [Field K]

/-- `hardForm` of a set with at most one element is the zero polynomial. -/
theorem hardForm_eq_zero_of_card_le_one {h : ℕ} (T : Finset (Fin h)) (hT : T.card ≤ 1) :
    hardForm (K := K) T = 0 := by
  unfold hardForm
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.card_le_one_iff.mp hT hi hj, offEntry_self, mul_zero]

/-- `hardForm univ` (the sum of all hard–hard entries) lies in the row ideal:
`2 · hardForm univ = ∑_i row (some i) − row none`. -/
theorem hardForm_univ_mem_rowIdeal {h : ℕ} :
    hardForm (K := K) (Finset.univ : Finset (Fin h)) ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  have hr : (∑ i : Fin h, row (K := K) (some i)) - row (K := K) (none : Option (Fin h)) =
      ∑ i : Fin h, ∑ j : Fin h, offEntry (K := K) (some i) (some j) := by
    simp only [row, Fintype.sum_option, offEntry_self, zero_add, Finset.sum_add_distrib]
    rw [show (∑ i : Fin h, offEntry (K := K) (some i) (none : Option (Fin h))) =
        ∑ j : Fin h, offEntry (K := K) (none : Option (Fin h)) (some j) from
      Finset.sum_congr rfl fun i _ => offEntry_comm _ _]
    ring
  have hh : hardForm (K := K) (Finset.univ : Finset (Fin h)) =
      C (1 / 2 : K) * ((∑ i : Fin h, row (K := K) (some i)) - row (K := K) (none : Option (Fin h))) := by
    rw [hr]
    simp only [hardForm, Finset.mul_sum]
  rw [hh]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
    (Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨some i, rfl⟩) (Ideal.subset_span ⟨none, rfl⟩))

/-- Alias (a): `mixed J` and `mixed Jᶜ` are the same polynomial. -/
theorem mixedForm_compl {h : ℕ} (J : Finset (Fin h)) : mixedForm (K := K) Jᶜ = mixedForm (K := K) J := by
  rw [mixedForm, mixedForm, compl_compl, add_comm]

/-- `mixedForm ∅` lies in the row ideal. -/
theorem mixedForm_empty_mem_rowIdeal {h : ℕ} :
    mixedForm (K := K) (∅ : Finset (Fin h)) ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  rw [mixedForm, Finset.compl_empty, hardForm_eq_zero_of_card_le_one _ (by simp), zero_add]
  exact Ideal.mul_mem_left _ _ hardForm_univ_mem_rowIdeal

/-- `mixedForm univ` lies in the row ideal. -/
theorem mixedForm_univ_mem_rowIdeal {h : ℕ} :
    mixedForm (K := K) (Finset.univ : Finset (Fin h)) ∈ rowIdeal (K := K) (ν := Option (Fin h)) := by
  rw [← Finset.compl_empty, mixedForm_compl]
  exact mixedForm_empty_mem_rowIdeal

/-- A mixed form with both sides of size at most one is zero. -/
theorem mixedForm_eq_zero_of_card_le_one {h : ℕ} (J : Finset (Fin h)) (hJ : J.card ≤ 1)
    (hJc : Jᶜ.card ≤ 1) : mixedForm (K := K) J = 0 := by
  rw [mixedForm, hardForm_eq_zero_of_card_le_one J hJ, hardForm_eq_zero_of_card_le_one Jᶜ hJc,
    add_zero, mul_zero]

/-- **Sharpness of `h ≥ 3` for mixed forms.** At `h = 2` every legal mixed form is the zero polynomial. -/
theorem mixedForm_two_eq_zero (J : Finset (Fin 2)) (hJ : J.Nonempty) (hJc : Jᶜ.Nonempty) :
    mixedForm (K := K) J = 0 := by
  have h1 := Finset.card_pos.mpr hJ
  have h2 := Finset.card_pos.mpr hJc
  have h3 : Jᶜ.card = 2 - J.card := by rw [Finset.card_compl, Fintype.card_fin]
  exact mixedForm_eq_zero_of_card_le_one J (by omega) (by omega)

/-- Alias (b): `mixed {j} = ½ · hard {j}ᶜ` (as polynomials). -/
theorem mixedForm_singleton {h : ℕ} (j : Fin h) :
    mixedForm (K := K) {j} = C (1 / 2 : K) * hardForm (K := K) {j}ᶜ := by
  rw [mixedForm, hardForm_eq_zero_of_card_le_one {j} (by simp), zero_add]

/-- Alias (b) for the complement: `mixed {j}ᶜ = ½ · hard {j}ᶜ`. -/
theorem mixedForm_singleton_compl {h : ℕ} (j : Fin h) :
    mixedForm (K := K) ({j}ᶜ : Finset (Fin h)) = C (1 / 2 : K) * hardForm (K := K) {j}ᶜ := by
  rw [mixedForm_compl, mixedForm_singleton]

/-- Alias (b) in the packet's form: `mixedForm {j} − C (1/2) * hardForm {j}ᶜ ∈ rowIdeal` (it is `0`). -/
theorem mixedForm_singleton_sub_mem_rowIdeal {h : ℕ} (j : Fin h) :
    mixedForm (K := K) {j} - C (1 / 2 : K) * hardForm (K := K) {j}ᶜ ∈
      rowIdeal (K := K) (ν := Option (Fin h)) := by
  rw [mixedForm_singleton, sub_self]
  exact zero_mem _

variable [CharZero K]

/-- Aliases are proportional as polynomials. -/
theorem alias_proportional {h : ℕ} (f f' : Form h) (hal : Alias f f') :
    ∃ a : K, f.poly (K := K) = C a * f'.poly (K := K) := by
  cases f with
  | hard T =>
    cases f' with
    | hard T' =>
      refine ⟨1, ?_⟩
      have hT : T = T' := hal
      simp only [Form.poly, hT, C_1, one_mul]
    | mixed J =>
      obtain ⟨j, hT, hJ⟩ := hal
      refine ⟨2, ?_⟩
      have h2 : (2 : K) * (1 / 2) = 1 := by norm_num
      simp only [Form.poly]
      rcases hJ with hJ | hJ
      · rw [hT, hJ, mixedForm_singleton, ← mul_assoc, ← C_mul, h2, C_1, one_mul]
      · rw [hT, hJ, mixedForm_singleton_compl, ← mul_assoc, ← C_mul, h2, C_1, one_mul]
  | mixed J =>
    cases f' with
    | hard T =>
      obtain ⟨j, hT, hJ⟩ := hal
      refine ⟨1 / 2, ?_⟩
      simp only [Form.poly]
      rcases hJ with hJ | hJ
      · rw [hT, hJ, mixedForm_singleton]
      · rw [hT, hJ, mixedForm_singleton_compl]
    | mixed J' =>
      refine ⟨1, ?_⟩
      simp only [Form.poly, C_1, one_mul]
      rcases hal with hJ | hJ
      · rw [hJ]
      · rw [hJ, mixedForm_compl]

/-- **BG1, generic form.** A legal letter is non-zero on the conserved tables (`h ≥ 3`). -/
theorem Form.ne_on_conserved {h : ℕ} (hh : 3 ≤ h) (f : Form h) (hf : f.Legal) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (f.poly (K := K)) ≠ 0 := by
  obtain ⟨a, b, hab, hp⟩ := f.exists_pred hh hf
  obtain ⟨c, d, hcd, hnp⟩ := f.exists_not_pred hf
  refine ⟨testTable a b c d, testTable_conserved hab hcd, ?_⟩
  show eval (testTable (K := K) a b c d) (f.poly (K := K)) ≠ 0
  rw [eval_testTable_poly hab hcd]
  exact mul_ne_zero f.wt_ne_zero (f.ind_sub_ne_zero fun hiff => hnp (hiff.mp hp))

/-- **BG1 (hard), minimal hypotheses.** -/
theorem hardForm_ne_on_conserved_of_card {h : ℕ} (T : Finset (Fin h)) (h2 : 2 ≤ T.card)
    (hT : T.card + 1 ≤ h) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (hardForm (K := K) T) ≠ 0 :=
  (Form.hard T).ne_on_conserved (by omega) ⟨h2, hT⟩

/-- **BG1 (hard), packet form.** -/
theorem hardForm_ne_on_conserved {h : ℕ} (hh : 4 ≤ h) (T : Finset (Fin h)) (h2 : 2 ≤ T.card)
    (hT : T.card + 1 ≤ h) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (hardForm (K := K) T) ≠ 0 :=
  (Form.hard T).ne_on_conserved (by omega) ⟨h2, hT⟩

/-- **BG1 (mixed), minimal hypotheses** (`h ≥ 3` is sharp: `mixedForm_two_eq_zero`). -/
theorem mixedForm_ne_on_conserved_of_three {h : ℕ} (hh : 3 ≤ h) (J : Finset (Fin h)) (hJ : J.Nonempty)
    (hJc : Jᶜ.Nonempty) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (mixedForm (K := K) J) ≠ 0 :=
  (Form.mixed J).ne_on_conserved hh ⟨hJ, hJc⟩

/-- **BG1 (mixed), packet form.** -/
theorem mixedForm_ne_on_conserved {h : ℕ} (hh : 4 ≤ h) (J : Finset (Fin h)) (hJ : J.Nonempty)
    (hJc : Jᶜ.Nonempty) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (mixedForm (K := K) J) ≠ 0 :=
  (Form.mixed J).ne_on_conserved (by omega) ⟨hJ, hJc⟩

/-- **BG2 (c), separating table.** For two legal letters that are not aliases there is one conserved table on
which `f'` vanishes and `f` does not (no bound on `h`). -/
theorem exists_separating_table {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal)
    (hna : ¬ Alias f f') :
    ∃ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) ∧ aeval y (f'.poly (K := K)) = 0 ∧
      aeval y (f.poly (K := K)) ≠ 0 := by
  by_cases hh : 3 ≤ h
  · obtain ⟨a, b, c, d, hab, hcd, hq, hp⟩ := exists_edges_split f.pred f'.pred
      (f'.exists_pred hh hf') (f'.exists_not_pred hf') (f.exists_pred hh hf) (f.exists_not_pred hf)
      (fun hc => hna (Form.alias_of_pred_iff hh f f' hf hf' hc)) (Form.not_pred_iff_not hh f f' hf hf')
    refine ⟨testTable a b c d, testTable_conserved hab hcd, ?_, ?_⟩
    · show eval (testTable (K := K) a b c d) (f'.poly (K := K)) = 0
      rw [eval_testTable_poly hab hcd, f'.ind_eq_of_iff hq, sub_self, mul_zero]
    · show eval (testTable (K := K) a b c d) (f.poly (K := K)) ≠ 0
      rw [eval_testTable_poly hab hcd]
      exact mul_ne_zero f.wt_ne_zero (f.ind_sub_ne_zero hp)
  · exact absurd (alias_of_le_two (by omega) f f' hf hf') hna

/-- **BG2 (c), packet form.** Two legal letters that are not aliases are non-proportional on the conserved
tables, for every `h` and every field of characteristic zero. -/
theorem nonproportional {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal)
    (hna : ¬ Alias f f') :
    ∀ a : K, ∃ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) ∧
      aeval y (f.poly (K := K)) ≠ a * aeval y (f'.poly (K := K)) := by
  intro a
  obtain ⟨y, hy, h0, h1⟩ := exists_separating_table (K := K) f f' hf hf' hna
  refine ⟨y, hy, ?_⟩
  rw [h0, mul_zero]
  exact h1

/-- **BG2, exact classification.** Two legal letters are proportional on the conserved tables iff they are
aliases (every `h`, every field of characteristic zero). -/
theorem proportional_iff_alias {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal) :
    (∃ a : K, ∀ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) →
      aeval y (f.poly (K := K)) = a * aeval y (f'.poly (K := K))) ↔ Alias f f' := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hna
    obtain ⟨y, hy, hne⟩ := nonproportional (K := K) f f' hf hf' hna a
    exact hne (ha y hy)
  · intro hal
    obtain ⟨a, ha⟩ := alias_proportional (K := K) f f' hal
    refine ⟨a, fun y _ => ?_⟩
    rw [ha, map_mul, aeval_C]
    rfl

end

/-! ### E. BG3: a conserved point of a divisor off the other forms (255 README O5) -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- **BG3.** A non-zero (on the conserved tables) linear form `ℓ` and finitely many linear forms `ℓs i`, none of
them proportional to `ℓ` on the conserved tables: some conserved point of `ℓ = 0` avoids every `ℓs i = 0`.
Route: pull back by the 255 retraction `bind₁ retrRow`, primality of a non-zero linear form, divisibility of linear
forms = proportionality, and the 255 point criterion `not_dvd_iff_exists_point`. -/
theorem exists_point_off_others {h : ℕ} (hh : 2 ≤ h) {ι : Type*} (s : Finset ι)
    (ℓ : MvPolynomial (OPair h) K) (ℓs : ι → MvPolynomial (OPair h) K)
    (hlin : ℓ.totalDegree ≤ 1 ∧ constantCoeff ℓ = 0)
    (hlins : ∀ i ∈ s, (ℓs i).totalDegree ≤ 1 ∧ constantCoeff (ℓs i) = 0)
    (hℓW : ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ ℓ ≠ 0)
    (hprop : ∀ i ∈ s, ∀ a : K, ∃ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) ∧
      aeval y (ℓs i) ≠ a * aeval y ℓ) :
    ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ ℓ = 0 ∧
      aeval x₀ (∏ i ∈ s, ℓs i) ≠ 0 := by
  have hev : ∀ (y : OPair h → K) (P : MvPolynomial (OPair h) K),
      aeval y (bind₁ (retrRow (K := K) (h := h)) P) =
        aeval (fun e => eval y (retrRow (K := K) (h := h) e)) P :=
    fun y P => eval_bind _ y P
  have hlin' := lin_bind (retrRow (K := K) (h := h)) lin_retrRow ℓ hlin.1 hlin.2
  obtain ⟨d₀, hd₀W, hd₀⟩ := hℓW
  have hne : bind₁ (retrRow (K := K) (h := h)) ℓ ≠ 0 := by
    intro h0
    apply hd₀
    have h1 := hev d₀ ℓ
    rw [h0, map_zero, retrRow_fix d₀ hd₀W] at h1
    exact h1.symm
  have hprime := prime_of_linear _ hlin'.1 hlin'.2 hne
  have hnd : ∀ i ∈ s, ¬ bind₁ (retrRow (K := K) (h := h)) ℓ ∣
      bind₁ (retrRow (K := K) (h := h)) (ℓs i) := by
    intro i hi hdvd
    have hlini := lin_bind (retrRow (K := K) (h := h)) lin_retrRow (ℓs i) (hlins i hi).1
      (hlins i hi).2
    obtain ⟨a, ha⟩ := (dvd_iff_proportional _ _ hlin'.1 hlin'.2 hne hlini.1 hlini.2).mp hdvd
    obtain ⟨y, hyW, hy⟩ := hprop i hi a
    apply hy
    have h1 := hev y (ℓs i)
    have h2 := hev y ℓ
    rw [retrRow_fix y hyW] at h1 h2
    rw [← h1, ← h2, ha, smul_eq_C_mul, map_mul, aeval_C]
    rfl
  have hnprod : ¬ bind₁ (retrRow (K := K) (h := h)) ℓ ∣
      ∏ i ∈ s, bind₁ (retrRow (K := K) (h := h)) (ℓs i) := by
    rw [hprime.dvd_finsetProd_iff]
    rintro ⟨i, hi, hd⟩
    exact hnd i hi hd
  obtain ⟨x, hx1, hx2⟩ := (not_dvd_iff_exists_point _ _ hlin'.1 hlin'.2 hne).mp hnprod
  refine ⟨fun e => eval x (retrRow (K := K) (h := h) e), fun o => retrRow_conserved hh x o, ?_, ?_⟩
  · rw [← hev]
    exact hx1
  · rw [← hev, map_prod]
    exact hx2

omit [CharZero K] in
theorem Form.lin_poly {h : ℕ} (f : Form h) :
    (f.poly (K := K)).totalDegree ≤ 1 ∧ constantCoeff (f.poly (K := K)) = 0 := by
  cases f with
  | hard T => exact lin_hardForm T
  | mixed J => exact lin_mixedForm J

/-- **BG4, generic form.** A legal marked letter `m` (`h ≥ 3`) and finite families of legal hard and mixed letters,
none an alias of `m`: some conserved point of `m = 0` avoids all of them. -/
theorem exists_point_off_forms {h : ℕ} (hh : 3 ≤ h) (m : Form h) (hm : m.Legal)
    (A B : Finset (Finset (Fin h)))
    (hA : ∀ T ∈ A, (Form.hard T).Legal ∧ ¬ Alias (Form.hard T) m)
    (hB : ∀ J ∈ B, (Form.mixed J).Legal ∧ ¬ Alias (Form.mixed J) m) :
    ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ (m.poly (K := K)) = 0 ∧
      aeval x₀ ((∏ T ∈ A, hardForm (K := K) T) * ∏ J ∈ B, mixedForm (K := K) J) ≠ 0 := by
  obtain ⟨x₀, hx₀W, hx₀m, hx₀g⟩ := exists_point_off_others (K := K) (by omega) (A.disjSum B)
    (m.poly (K := K)) (Sum.elim (fun T => hardForm (K := K) T) (fun J => mixedForm (K := K) J))
    m.lin_poly
    (by
      intro i _
      cases i with
      | inl T => exact lin_hardForm T
      | inr J => exact lin_mixedForm J)
    (m.ne_on_conserved hh hm)
    (by
      intro i hi a
      cases i with
      | inl T =>
        have hT := hA T (Finset.inl_mem_disjSum.mp hi)
        exact nonproportional (K := K) (Form.hard T) m hT.1 hm hT.2 a
      | inr J =>
        have hJ := hB J (Finset.inr_mem_disjSum.mp hi)
        exact nonproportional (K := K) (Form.mixed J) m hJ.1 hm hJ.2 a)
  refine ⟨x₀, hx₀W, hx₀m, ?_⟩
  rw [Finset.prod_disjSum] at hx₀g
  exact hx₀g

end

/-! ### F. BG4: the three marked-channel packages -/

section

variable {K : Type*} [Field K]

/-- The hard alphabet of 223 `HardGenericExcept … T` / 220 `HardGeneric` in `Fin h` labels: all `T'` with
`2 ≤ |T'| ≤ h − 1`, except the marked `T`. -/
def hardAlphabetExcept {h : ℕ} (T : Finset (Fin h)) : Finset (Finset (Fin h)) :=
  Finset.univ.filter (fun T' : Finset (Fin h) => T' ≠ T ∧ 2 ≤ T'.card ∧ T'.card + 1 ≤ h)

/-- The full hard alphabet of 220 `HardGeneric`: all `T` with `2 ≤ |T| ≤ h − 1`. -/
def hardAlphabet (h : ℕ) : Finset (Finset (Fin h)) :=
  Finset.univ.filter (fun T : Finset (Fin h) => 2 ≤ T.card ∧ T.card + 1 ≤ h)

/-- The mixed alphabet of 223 `MixedGenericAll`: all `J` with `J, Jᶜ ≠ ∅`. -/
def mixedAlphabetAll (h : ℕ) : Finset (Finset (Fin h)) :=
  Finset.univ.filter (fun J : Finset (Fin h) => J.Nonempty ∧ Jᶜ.Nonempty)

/-- The mixed alphabet of 254 `MixedGenericMid`: all `J` with `2 ≤ |J| ≤ h − 2`. -/
def mixedAlphabetMid (h : ℕ) : Finset (Finset (Fin h)) :=
  Finset.univ.filter (fun J : Finset (Fin h) => 2 ≤ J.card ∧ J.card + 2 ≤ h)

/-- The mixed alphabet of 220 `MixedGeneric … I`: all `J'` with `J', J'ᶜ ≠ ∅`, except `J` and `Jᶜ`. -/
def mixedAlphabetExcept {h : ℕ} (J : Finset (Fin h)) : Finset (Finset (Fin h)) :=
  Finset.univ.filter (fun J' : Finset (Fin h) => J'.Nonempty ∧ J'ᶜ.Nonempty ∧ J' ≠ J ∧ J' ≠ Jᶜ)

/-- (i) The auxiliary product for a proper marked hard channel `T` (path theorems 223 / 229 / 261 with 223
`HardGenericExcept … T` and `MixedGenericAll`). -/
def gHardCut {h : ℕ} (T : Finset (Fin h)) : MvPolynomial (OPair h) K :=
  (∏ T' ∈ hardAlphabetExcept T, hardForm T') * ∏ J ∈ mixedAlphabetAll h, mixedForm J

/-- (ii) The auxiliary product for a marked soft-boundary channel `T`, `|T| = h − 1` (254 with 223
`HardGenericExcept … T` and 254 `MixedGenericMid`). -/
def gSoftBoundary {h : ℕ} (T : Finset (Fin h)) : MvPolynomial (OPair h) K :=
  (∏ T' ∈ hardAlphabetExcept T, hardForm T') * ∏ J ∈ mixedAlphabetMid h, mixedForm J

/-- (iii) The auxiliary product for a marked mixed (half-parent) channel `J` (204 through 220
`actual_source_half_parent_regular_of_generic`, hypotheses 220 `HardGeneric` and `MixedGeneric … I`). -/
def gMixedCut {h : ℕ} (J : Finset (Fin h)) : MvPolynomial (OPair h) K :=
  (∏ T ∈ hardAlphabet h, hardForm T) * ∏ J' ∈ mixedAlphabetExcept J, mixedForm J'

theorem card_compl_singleton {h : ℕ} (j : Fin h) : ({j}ᶜ : Finset (Fin h)).card = h - 1 := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- A letter `hard {j}ᶜ`-type alias forces `|J| ∈ {1, h − 1}`. -/
theorem card_of_singleton_alias {h : ℕ} {J : Finset (Fin h)} {j : Fin h}
    (hJ : J = {j} ∨ J = {j}ᶜ) : J.card = 1 ∨ J.card = h - 1 := by
  rcases hJ with hJ | hJ
  · left
    rw [hJ, Finset.card_singleton]
  · right
    rw [hJ, card_compl_singleton]

/-- The soft-boundary alias of a hard set of size `h − 1`: `T = {j}ᶜ` with `{j} = Tᶜ`. -/
theorem eq_compl_singleton_of_card {h : ℕ} {T : Finset (Fin h)} (hT : T.card + 1 = h) :
    ∃ j, T = {j}ᶜ := by
  have hc : Tᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  exact ⟨j, by rw [← hj, compl_compl]⟩

variable [CharZero K]

/-- **BG4 (i).** Proper marked hard channel (`2 ≤ |T|`, `|T| + 2 ≤ h`; the 223/229/261 channels have `|T|` odd,
`3 ≤ |T|`): a conserved point of `hardForm T = 0` with `gHardCut T ≠ 0`. -/
theorem hardCut_generic_point {h : ℕ} (T : Finset (Fin h)) (hT2 : 2 ≤ T.card) (hT : T.card + 2 ≤ h) :
    ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ (hardForm (K := K) T) = 0 ∧
      aeval x₀ (gHardCut (K := K) T) ≠ 0 := by
  obtain ⟨x₀, h1, h2, h3⟩ := exists_point_off_forms (K := K) (by omega) (Form.hard T) ⟨hT2, by omega⟩
    (hardAlphabetExcept T) (mixedAlphabetAll h)
    (by
      intro T' hT'
      simp only [hardAlphabetExcept, Finset.mem_filter, Finset.mem_univ, true_and] at hT'
      exact ⟨⟨hT'.2.1, hT'.2.2⟩, hT'.1⟩)
    (by
      intro J hJ
      simp only [mixedAlphabetAll, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      refine ⟨hJ, ?_⟩
      rintro ⟨j, hTj, -⟩
      have hc := congrArg Finset.card hTj
      rw [card_compl_singleton] at hc
      omega)
  exact ⟨x₀, h1, h2, h3⟩

/-- **BG4 (ii).** Marked soft-boundary channel (`|T| = h − 1`, `2 ≤ |T|`): a conserved point of `hardForm T = 0`
with `gSoftBoundary T ≠ 0`. -/
theorem softBoundary_generic_point {h : ℕ} (T : Finset (Fin h)) (hT2 : 2 ≤ T.card)
    (hT : T.card + 1 = h) :
    ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ (hardForm (K := K) T) = 0 ∧
      aeval x₀ (gSoftBoundary (K := K) T) ≠ 0 := by
  obtain ⟨x₀, h1, h2, h3⟩ := exists_point_off_forms (K := K) (by omega) (Form.hard T) ⟨hT2, by omega⟩
    (hardAlphabetExcept T) (mixedAlphabetMid h)
    (by
      intro T' hT'
      simp only [hardAlphabetExcept, Finset.mem_filter, Finset.mem_univ, true_and] at hT'
      exact ⟨⟨hT'.2.1, hT'.2.2⟩, hT'.1⟩)
    (by
      intro J hJ
      simp only [mixedAlphabetMid, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      refine ⟨⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_⟩, ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin]
        omega
      · rintro ⟨j, -, hJj⟩
        rcases card_of_singleton_alias hJj with hc | hc <;> omega)
  exact ⟨x₀, h1, h2, h3⟩

/-- **BG4 (iii).** Marked mixed channel (`2 ≤ |J| ≤ h − 2`; the 204 channels have `|J|` even and `0 ∉ J`): a
conserved point of `mixedForm J = 0` with `gMixedCut J ≠ 0`. -/
theorem mixedCut_generic_point {h : ℕ} (J : Finset (Fin h)) (hJ2 : 2 ≤ J.card) (hJ : J.card + 2 ≤ h) :
    ∃ x₀ : OPair h → K, (∀ o, eval x₀ (row (K := K) o) = 0) ∧ aeval x₀ (mixedForm (K := K) J) = 0 ∧
      aeval x₀ (gMixedCut (K := K) J) ≠ 0 := by
  have hJl : (Form.mixed J).Legal := by
    refine ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨x₀, h1, h2, h3⟩ := exists_point_off_forms (K := K) (by omega) (Form.mixed J) hJl
    (hardAlphabet h) (mixedAlphabetExcept J)
    (by
      intro T hT
      simp only [hardAlphabet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨hT, ?_⟩
      rintro ⟨j, -, hJj⟩
      rcases card_of_singleton_alias hJj with hc | hc <;> omega)
    (by
      intro J' hJ'
      simp only [mixedAlphabetExcept, Finset.mem_filter, Finset.mem_univ, true_and] at hJ'
      refine ⟨⟨hJ'.1, hJ'.2.1⟩, ?_⟩
      rintro (he | he)
      · exact hJ'.2.2.1 he.symm
      · exact hJ'.2.2.2 (by rw [he, compl_compl]))
  exact ⟨x₀, h1, h2, h3⟩

omit [CharZero K] in
/-- **Why (ii) needs 254 `MixedGenericMid`.** On the soft boundary (`|T| = h − 1`, `h ≥ 2`) the (i) product
`gHardCut T` vanishes on the whole marked divisor: it contains `mixedForm {j}` (`{j} = Tᶜ`), which is
`½ · hardForm T` (alias (b)). This is the polynomial form of 254 `soft_boundary_not_mixedGenericAll`. -/
theorem gHardCut_soft_boundary_vanishes {h : ℕ} (hh : 2 ≤ h) (T : Finset (Fin h))
    (hT : T.card + 1 = h) (x : OPair h → K) (hx : aeval x (hardForm (K := K) T) = 0) :
    aeval x (gHardCut (K := K) T) = 0 := by
  obtain ⟨j, hTj⟩ := eq_compl_singleton_of_card hT
  have hmem : ({j} : Finset (Fin h)) ∈ mixedAlphabetAll h := by
    simp only [mixedAlphabetAll, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.singleton_nonempty j, ?_⟩
    rw [← hTj]
    exact Finset.card_pos.mp (by omega)
  unfold gHardCut
  rw [map_mul]
  apply mul_eq_zero_of_right
  rw [map_prod]
  apply Finset.prod_eq_zero hmem
  rw [mixedForm_singleton, map_mul, ← hTj, hx, mul_zero]

end

/-! ### G. Ideal-membership forms of BG1–BG2 (255 local row ideal) and the route-scout §5B alphabet -/

section

variable {K : Type*} [Field K]

/-- A row-ideal element vanishes at every conserved table (any `h`, any field). -/
theorem eval_eq_zero_of_mem_rowIdeal {h : ℕ} (y : OPair h → K)
    (hy : ∀ o, eval y (row (K := K) o) = 0) (P : MvPolynomial (OPair h) K)
    (hP : P ∈ rowIdeal (K := K) (ν := Option (Fin h))) : eval y P = 0 := by
  have hle : rowIdeal (K := K) (ν := Option (Fin h)) ≤ RingHom.ker (eval y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨o, rfl⟩
    exact RingHom.mem_ker.mpr (hy o)
  exact RingHom.mem_ker.mp (hle hP)

/-- The route-scout §5B / 255 BE4 `Chan.Admissible` alphabet (the actual pole channels of `presentationDen` and
`cden`): odd hard `3 ≤ |T| ≤ h − 1`; even mixed `2 ≤ |J| ≤ h − 2` on the side without paper label `1`
(index `0`). -/
def Form.Admissible {h : ℕ} : Form h → Prop
  | .hard T => T.card % 2 = 1 ∧ 3 ≤ T.card ∧ T.card + 1 ≤ h
  | .mixed J => J.card % 2 = 0 ∧ 2 ≤ J.card ∧ J.card + 2 ≤ h ∧ ∀ i ∈ J, (i : ℕ) ≠ 0

theorem Form.Admissible.legal {h : ℕ} {f : Form h} (hf : f.Admissible) : f.Legal := by
  cases f with
  | hard T =>
    obtain ⟨-, h3, h4⟩ := hf
    exact ⟨by omega, h4⟩
  | mixed J =>
    obtain ⟨-, h2, h3, -⟩ := hf
    refine ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega

theorem Form.Admissible.four_le {h : ℕ} {f : Form h} (hf : f.Admissible) : 4 ≤ h := by
  cases f with
  | hard T =>
    obtain ⟨-, h3, h4⟩ := hf
    omega
  | mixed J =>
    obtain ⟨-, h2, h3, -⟩ := hf
    omega

/-- Distinct admissible letters are never aliases (the complement of an admissible mixed side contains index `0`;
singleton aliases have `|J| ∈ {1, h − 1}`). -/
theorem admissible_not_alias {h : ℕ} (c c' : Form h) (hc : c.Admissible) (hc' : c'.Admissible)
    (hne : c ≠ c') : ¬ Alias c c' := by
  cases c with
  | hard T =>
    cases c' with
    | hard T' =>
      intro hal
      exact hne (congrArg Form.hard hal)
    | mixed J =>
      rintro ⟨j, -, hJj⟩
      obtain ⟨-, h2, h3, -⟩ := hc'
      rcases card_of_singleton_alias hJj with hc1 | hc1 <;> omega
  | mixed J =>
    cases c' with
    | hard T =>
      rintro ⟨j, -, hJj⟩
      obtain ⟨-, h2, h3, -⟩ := hc
      rcases card_of_singleton_alias hJj with hc1 | hc1 <;> omega
    | mixed J' =>
      rintro (he | he)
      · exact hne (congrArg Form.mixed he.symm)
      · obtain ⟨-, h2, h3, h0⟩ := hc
        obtain ⟨-, -, -, h0'⟩ := hc'
        have hpos : 0 < h := by omega
        have hz : (⟨0, hpos⟩ : Fin h) ∉ J := fun hz => h0 _ hz rfl
        have hz' : (⟨0, hpos⟩ : Fin h) ∈ J' := by
          rw [he, Finset.mem_compl]
          exact hz
        exact h0' _ hz' rfl

variable [CharZero K]

/-- **BG1 as ideal non-membership** (local 255 row ideal). -/
theorem legal_not_mem_rowIdeal {h : ℕ} (hh : 3 ≤ h) (f : Form h) (hf : f.Legal) :
    f.poly (K := K) ∉ rowIdeal (K := K) (ν := Option (Fin h)) := by
  intro hmem
  obtain ⟨d₀, hd₀W, hd₀⟩ := f.ne_on_conserved (K := K) hh hf
  exact hd₀ (eval_eq_zero_of_mem_rowIdeal d₀ hd₀W _ hmem)

/-- **BG2 (c) as ideal non-membership** (local 255 row ideal; no bound on `h`). -/
theorem nonalias_sub_not_mem_rowIdeal {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal)
    (hna : ¬ Alias f f') (a : K) :
    f.poly (K := K) - C a * f'.poly (K := K) ∉ rowIdeal (K := K) (ν := Option (Fin h)) := by
  intro hmem
  obtain ⟨y, hyW, hy0, hy1⟩ := exists_separating_table (K := K) f f' hf hf' hna
  have h0 := eval_eq_zero_of_mem_rowIdeal y hyW _ hmem
  change eval y (f'.poly (K := K)) = 0 at hy0
  rw [map_sub, map_mul, eval_C, hy0, mul_zero, sub_zero] at h0
  exact hy1 h0

/-- **BG2, exact classification as ideal membership** (local 255 row ideal; no bound on `h`). -/
theorem sub_mem_rowIdeal_iff_alias {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal) :
    (∃ a : K, f.poly (K := K) - C a * f'.poly (K := K) ∈ rowIdeal (K := K) (ν := Option (Fin h))) ↔
      Alias f f' := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hna
    exact nonalias_sub_not_mem_rowIdeal f f' hf hf' hna a ha
  · intro hal
    obtain ⟨a, ha⟩ := alias_proportional (K := K) f f' hal
    refine ⟨a, ?_⟩
    rw [ha, sub_self]
    exact zero_mem _

end

/-! ### I. BG6 (optional): the endpoint predicates of the path theorems from `g ≠ 0` (255 README O6)

Label plumbing only. The `ℕ`-labelled hard legs of the 255/210 realized path through conserved `(x, d)` are
`qOf x d i = leg (gOf x) (gOf d) ⟨i − 1⟩` for `1 ≤ i ≤ h` (and `0` otherwise), the parent is the 210
`parent (gOf x) (gOf d)`, the metric is 208 `fixedMetric`, and `n = h + 2`. -/

section

/-- The `Fin h`-preimage of a set of `ℕ` labels (label `j + 1` ↦ index `j`). -/
def preFin {h : ℕ} (T : Finset ℕ) : Finset (Fin h) :=
  Finset.univ.filter (fun j : Fin h => (j : ℕ) + 1 ∈ T)

/-- The `ℕ` labels (`j ↦ j + 1`) of a set of indices. -/
def labSet {h : ℕ} (T : Finset (Fin h)) : Finset ℕ :=
  T.image (fun j : Fin h => (j : ℕ) + 1)

theorem succ_injOn {h : ℕ} (s : Finset (Fin h)) :
    Set.InjOn (fun j : Fin h => (j : ℕ) + 1) (s : Set (Fin h)) :=
  fun a _ b _ hab => Fin.ext (by simpa using hab)

theorem image_preFin {h : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 h) :
    (preFin (h := h) T).image (fun j : Fin h => (j : ℕ) + 1) = T := by
  ext n
  simp only [Finset.mem_image, preFin, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hn
    have hb := Finset.mem_Icc.mp (hT hn)
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · show n - 1 + 1 ∈ T
      rwa [Nat.sub_add_cancel hb.1]
    · show n - 1 + 1 = n
      omega

theorem card_preFin {h : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 h) :
    (preFin (h := h) T).card = T.card := by
  conv_rhs => rw [← image_preFin hT]
  rw [Finset.card_image_of_injOn (succ_injOn _)]

theorem preFin_labSet {h : ℕ} (T : Finset (Fin h)) : preFin (labSet T) = T := by
  ext j
  simp only [preFin, labSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hj⟩
    have hja : a = j := Fin.ext (by omega)
    exact hja ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem preFin_sdiff_labSet {h : ℕ} (T : Finset (Fin h)) :
    preFin (Finset.Icc 1 h \ labSet T) = Tᶜ := by
  ext j
  have hj := j.isLt
  have hl : (j : ℕ) + 1 ∈ labSet T ↔ j ∈ T := by
    have h1 : j ∈ preFin (labSet T) ↔ j ∈ T := by rw [preFin_labSet]
    simpa only [preFin, Finset.mem_filter, Finset.mem_univ, true_and] using h1
  simp only [preFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_Icc, Finset.mem_compl, hl]
  constructor
  · exact fun hc => hc.2
  · exact fun hc => ⟨⟨by omega, by omega⟩, hc⟩

theorem preFin_eq_univ {h : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 h)
    (hu : preFin (h := h) J = Finset.univ) : J = Finset.Icc 1 h := by
  apply Finset.Subset.antisymm hJ
  intro n hn
  have hb := Finset.mem_Icc.mp hn
  have hm : (⟨n - 1, by omega⟩ : Fin h) ∈ preFin (h := h) J := by
    rw [hu]
    exact Finset.mem_univ _
  simp only [preFin, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rwa [Nat.sub_add_cancel hb.1] at hm

theorem preFin_nonempty {h : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 h) (hne : J.Nonempty) :
    (preFin (h := h) J).Nonempty := by
  obtain ⟨n, hn⟩ := hne
  have hb := Finset.mem_Icc.mp (hJ hn)
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  simp only [preFin, Finset.mem_filter, Finset.mem_univ, true_and]
  rwa [Nat.sub_add_cancel hb.1]

variable {K : Type*} [Field K] [CharZero K]

open FixedMetricSeriesGram208 AffineFixedGramCut210 ChiralSoftRegular

/-- The `ℕ`-labelled hard legs of the realized path (255 README O2/O6 `qOf`). -/
def qOf {h : ℕ} (x d : OPair h → K) : ℕ → Sum (Fin h) (Fin h) → PowerSeries K := fun i =>
  if hi : 1 ≤ i ∧ i ≤ h then leg (gOf x) (gOf d) ⟨i - 1, by omega⟩ else 0

omit [CharZero K] in
theorem atZero_finsetSum {κ ι : Type*} [Fintype κ] [DecidableEq κ] (s : Finset ι)
    (v : ι → κ → PowerSeries K) : atZero (∑ j ∈ s, v j) = ∑ j ∈ s, atZero (v j) := by
  funext a
  simp only [atZero, Finset.sum_apply, map_sum]

omit [CharZero K] in
theorem qOf_succ {h : ℕ} (x d : OPair h → K) (j : Fin h) :
    qOf x d ((j : ℕ) + 1) = leg (gOf x) (gOf d) j := by
  unfold qOf
  rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ h by omega)]
  congr 1

omit [CharZero K] in
theorem sum_atZero_qOf {h : ℕ} (x d : OPair h → K) {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 h) :
    ∑ i ∈ T, atZero (qOf x d i) = atZero (∑ j ∈ preFin (h := h) T, leg (gOf x) (gOf d) j) := by
  conv_lhs => rw [← image_preFin hT]
  rw [Finset.sum_image (succ_injOn _), atZero_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by rw [qOf_succ]

/-- The endpoint hard mass of the realized configuration is the value of the hard form of the preimage. -/
theorem endpoint_hard_mass {h : ℕ} (x d : OPair h → K) {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 h) :
    Matrix.toBilin' (fixedMetric (K := K)) (∑ i ∈ T, atZero (qOf x d i)) (∑ i ∈ T, atZero (qOf x d i)) =
      eval x (hardForm (K := K) (preFin T)) := by
  rw [sum_atZero_qOf x d hT, ← metric_zero, hardMass_path]
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul,
    add_zero]

/-- The endpoint mixed (half-parent) mass of the realized configuration is the value of the mixed form of the
preimage (conserved `x`, `d`). -/
theorem endpoint_mixed_mass {h : ℕ} (x d : OPair h → K) (hx : ∀ o, eval x (row (K := K) o) = 0)
    (hd : ∀ o, eval d (row (K := K) o) = 0) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 h) :
    Matrix.toBilin' (fixedMetric (K := K))
        ((∑ i ∈ J, atZero (qOf x d i)) + (1 / 2 : K) • atZero (parent (gOf x) (gOf d)))
        ((∑ i ∈ J, atZero (qOf x d i)) + (1 / 2 : K) • atZero (parent (gOf x) (gOf d))) =
      eval x (mixedForm (K := K) (preFin J)) := by
  have hm : (∑ i ∈ J, atZero (qOf x d i)) + (1 / 2 : K) • atZero (parent (gOf x) (gOf d)) =
      atZero (marked (gOf x) (gOf d) (preFin J)) := by
    rw [sum_atZero_qOf x d hJ, marked]
    funext a
    simp only [atZero, Pi.add_apply, Pi.smul_apply, map_add, PowerSeries.smul_eq_C_mul, map_mul,
      PowerSeries.constantCoeff_C, smul_eq_mul]
  rw [hm, ← metric_zero, mixedMass_path x d hx hd]
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul,
    add_zero]

omit [CharZero K] in
theorem hard_factor_ne_zero {h : ℕ} (x : OPair h → K) (A B : Finset (Finset (Fin h)))
    (hg : aeval x ((∏ T ∈ A, hardForm (K := K) T) * ∏ J ∈ B, mixedForm (K := K) J) ≠ 0)
    {T : Finset (Fin h)} (hT : T ∈ A) : eval x (hardForm (K := K) T) ≠ 0 := by
  rw [map_mul, map_prod, map_prod] at hg
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hg) T hT

omit [CharZero K] in
theorem mixed_factor_ne_zero {h : ℕ} (x : OPair h → K) (A B : Finset (Finset (Fin h)))
    (hg : aeval x ((∏ T ∈ A, hardForm (K := K) T) * ∏ J ∈ B, mixedForm (K := K) J) ≠ 0)
    {J : Finset (Fin h)} (hJ : J ∈ B) : eval x (mixedForm (K := K) J) ≠ 0 := by
  rw [map_mul, map_prod, map_prod] at hg
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) J hJ

/-- 223 `HardGenericExcept` of the realized endpoint from the non-vanishing of the hard alphabet `T' ≠ T`. -/
theorem hardGenericExcept_of_alphabet {h : ℕ} (x d : OPair h → K) (T : Finset (Fin h))
    (hA : ∀ F ∈ hardAlphabetExcept T, eval x (hardForm (K := K) F) ≠ 0) :
    HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := K)))
      (fun i => atZero (qOf x d i)) (h + 2) (labSet T) := by
  intro T' hsub h2 hlt hne
  have hsub' : T' ⊆ Finset.Icc 1 h := by simpa using hsub
  rw [endpoint_hard_mass x d hsub']
  apply hA
  simp only [hardAlphabetExcept, Finset.mem_filter, Finset.mem_univ, true_and, card_preFin hsub']
  refine ⟨fun hFT => hne ?_, h2, by omega⟩
  rw [← image_preFin hsub', hFT]
  rfl

/-- 223 `MixedGenericAll` of the realized endpoint from the non-vanishing of the full mixed alphabet. -/
theorem mixedGenericAll_of_alphabet {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (hB : ∀ J ∈ mixedAlphabetAll h, eval x (mixedForm (K := K) J) ≠ 0) :
    HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' (fixedMetric (K := K)))
      (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) := by
  intro J hsub hne hfull
  have hsub' : J ⊆ Finset.Icc 1 h := by simpa using hsub
  have hfull' : J ≠ Finset.Icc 1 h := by simpa using hfull
  rw [endpoint_mixed_mass x d hx hd hsub']
  apply hB
  simp only [mixedAlphabetAll, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨preFin_nonempty hsub' hne, ?_⟩
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
  exact hfull' (preFin_eq_univ hsub' hc)

/-- 254 `MixedGenericMid` of the realized endpoint from the non-vanishing of the middle mixed alphabet. -/
theorem mixedGenericMid_of_alphabet {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (hB : ∀ J ∈ mixedAlphabetMid h, eval x (mixedForm (K := K) J) ≠ 0) :
    SoftBoundaryCut254.MixedGenericMid (Matrix.toBilin' (fixedMetric (K := K)))
      (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) := by
  intro J hsub h2 h4
  have hsub' : J ⊆ Finset.Icc 1 h := by simpa using hsub
  rw [endpoint_mixed_mass x d hx hd hsub']
  apply hB
  simp only [mixedAlphabetMid, Finset.mem_filter, Finset.mem_univ, true_and, card_preFin hsub']
  exact ⟨h2, by omega⟩

/-- 220 `HardGeneric` of the realized endpoint from the non-vanishing of the full hard alphabet. -/
theorem hardGeneric_of_alphabet {h : ℕ} (x d : OPair h → K)
    (hA : ∀ F ∈ hardAlphabet h, eval x (hardForm (K := K) F) ≠ 0) :
    PositionalDenominatorDictionary220.HardGeneric (Matrix.toBilin' (fixedMetric (K := K)))
      (fun i => atZero (qOf x d i)) (h + 2) := by
  intro T' hsub h2 hlt
  have hsub' : T' ⊆ Finset.Icc 1 h := by simpa using hsub
  rw [endpoint_hard_mass x d hsub']
  apply hA
  simp only [hardAlphabet, Finset.mem_filter, Finset.mem_univ, true_and, card_preFin hsub']
  exact ⟨h2, by omega⟩

/-- 220 `MixedGeneric … (labSet J₀)` of the realized endpoint from the non-vanishing of the mixed alphabet
without `J₀`, `J₀ᶜ`. -/
theorem mixedGeneric_of_alphabet {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (J₀ : Finset (Fin h)) (hB : ∀ J ∈ mixedAlphabetExcept J₀, eval x (mixedForm (K := K) J) ≠ 0) :
    PositionalDenominatorDictionary220.MixedGeneric (Matrix.toBilin' (fixedMetric (K := K)))
      (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) (labSet J₀) := by
  intro J hsub hne hfull hI hIc
  have hsub' : J ⊆ Finset.Icc 1 h := by simpa using hsub
  have hfull' : J ≠ Finset.Icc 1 h := by simpa using hfull
  have hIc' : J ≠ Finset.Icc 1 h \ labSet J₀ := by simpa using hIc
  rw [endpoint_mixed_mass x d hx hd hsub']
  apply hB
  simp only [mixedAlphabetExcept, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨preFin_nonempty hsub' hne, ?_, ?_, ?_⟩
  · by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
    exact hfull' (preFin_eq_univ hsub' hc)
  · intro he
    apply hI
    rw [← image_preFin hsub', he]
    rfl
  · intro he
    apply hIc'
    have hs2 : Finset.Icc 1 h \ labSet J₀ ⊆ Finset.Icc 1 h := Finset.sdiff_subset
    rw [← image_preFin hsub', ← image_preFin hs2, he, preFin_sdiff_labSet]

/-- **BG6 (i).** If `gHardCut T ≠ 0` at a conserved table `x`, the realized endpoint through `(x, d)` satisfies
223 `HardGenericExcept … (labSet T)` and `MixedGenericAll` (the genericity hypotheses of 223/229/261). -/
theorem endpoint_generic_of_gHardCut {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (T : Finset (Fin h)) (hg : aeval x (gHardCut (K := K) T) ≠ 0) :
    HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (h + 2) (labSet T) ∧
      HardChannelSimplePole223.MixedGenericAll (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) :=
  ⟨hardGenericExcept_of_alphabet x d T fun _ hF => hard_factor_ne_zero x _ _ hg hF,
    mixedGenericAll_of_alphabet x d hx hd fun _ hJ => mixed_factor_ne_zero x _ _ hg hJ⟩

/-- **BG6 (ii).** If `gSoftBoundary T ≠ 0` at a conserved table `x`, the realized endpoint satisfies 223
`HardGenericExcept … (labSet T)` and 254 `MixedGenericMid` (the genericity hypotheses of 254). -/
theorem endpoint_generic_of_gSoftBoundary {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (T : Finset (Fin h)) (hg : aeval x (gSoftBoundary (K := K) T) ≠ 0) :
    HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (h + 2) (labSet T) ∧
      SoftBoundaryCut254.MixedGenericMid (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) :=
  ⟨hardGenericExcept_of_alphabet x d T fun _ hF => hard_factor_ne_zero x _ _ hg hF,
    mixedGenericMid_of_alphabet x d hx hd fun _ hJ => mixed_factor_ne_zero x _ _ hg hJ⟩

/-- **BG6 (iii).** If `gMixedCut J ≠ 0` at a conserved table `x`, the realized endpoint satisfies 220
`HardGeneric` and `MixedGeneric … (labSet J)` (the genericity hypotheses of 220
`actual_source_half_parent_regular_of_generic`, hence of 204). -/
theorem endpoint_generic_of_gMixedCut {h : ℕ} (x d : OPair h → K)
    (hx : ∀ o, eval x (row (K := K) o) = 0) (hd : ∀ o, eval d (row (K := K) o) = 0)
    (J : Finset (Fin h)) (hg : aeval x (gMixedCut (K := K) J) ≠ 0) :
    PositionalDenominatorDictionary220.HardGeneric (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (h + 2) ∧
      PositionalDenominatorDictionary220.MixedGeneric (Matrix.toBilin' (fixedMetric (K := K)))
        (fun i => atZero (qOf x d i)) (atZero (parent (gOf x) (gOf d))) (h + 2) (labSet J) :=
  ⟨hardGeneric_of_alphabet x d fun _ hF => hard_factor_ne_zero x _ _ hg hF,
    mixedGeneric_of_alphabet x d hx hd J fun _ hJ => mixed_factor_ne_zero x _ _ hg hJ⟩

end

/-! ### J. The inputs `hdeg`, `hconst`, `hℓW`, `hprop` of 255 `prod_criterion_mod_rowIdeal` for a channel family -/

section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- `Form.poly` of a hard letter is the 255 `hardForm` (definitional). -/
theorem Form.poly_hard {h : ℕ} (T : Finset (Fin h)) :
    (Form.hard T).poly (K := K) = hardForm (K := K) T := rfl

omit [CharZero K] in
/-- `Form.poly` of a mixed letter is the 255 `mixedForm` (definitional). -/
theorem Form.poly_mixed {h : ℕ} (J : Finset (Fin h)) :
    (Form.mixed J).poly (K := K) = mixedForm (K := K) J := rfl

/-- **`hℓW` for every admissible channel** (hard `T`: `|T|` odd, `3 ≤ |T| ≤ h − 1`; mixed `J`: `|J|` even,
`2 ≤ |J| ≤ h − 2`, `0 ∉ J`): it is non-zero at some conserved table. No bound on `h` (admissibility forces
`h ≥ 4`). -/
theorem admissible_ne_on_conserved {h : ℕ} (c : Form h) (hc : c.Admissible) :
    ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧ aeval d₀ (c.poly (K := K)) ≠ 0 :=
  c.ne_on_conserved (by have := hc.four_le; omega) hc.legal

/-- **`hprop` for every pair of distinct admissible channels** (hard/hard, hard/mixed, mixed/hard, mixed/mixed):
they are non-proportional on the conserved tables. No bound on `h`. -/
theorem admissible_nonproportional {h : ℕ} (c c' : Form h) (hc : c.Admissible) (hc' : c'.Admissible)
    (hne : c ≠ c') :
    ∀ a : K, ∃ y : OPair h → K, (∀ o, eval y (row (K := K) o) = 0) ∧
      aeval y (c.poly (K := K)) ≠ a * aeval y (c'.poly (K := K)) :=
  nonproportional c c' hc.legal hc'.legal (admissible_not_alias c c' hc hc' hne)

/-- For a finite family of legal, pairwise non-alias letters (`h ≥ 3`), the linearity, non-vanishing and pairwise
non-proportionality inputs of 255 `prod_criterion_mod_rowIdeal` with `ℓ := Form.poly`. -/
theorem legal_criterion_inputs {h : ℕ} (hh : 3 ≤ h) (s : Finset (Form h)) (hs : ∀ c ∈ s, c.Legal)
    (hna : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → ¬ Alias c c') :
    (∀ c ∈ s, (c.poly (K := K)).totalDegree ≤ 1) ∧ (∀ c ∈ s, constantCoeff (c.poly (K := K)) = 0) ∧
      (∀ c ∈ s, ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧
        aeval d₀ (c.poly (K := K)) ≠ 0) ∧
      (∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → ∀ a : K, ∃ y : OPair h → K,
        (∀ o, eval y (row (K := K) o) = 0) ∧ aeval y (c.poly (K := K)) ≠ a * aeval y (c'.poly (K := K))) :=
  ⟨fun c _ => (c.lin_poly (K := K)).1, fun c _ => (c.lin_poly (K := K)).2,
    fun c hc => c.ne_on_conserved hh (hs c hc),
    fun c hc c' hc' hne => nonproportional c c' (hs c hc) (hs c' hc') (hna c hc c' hc' hne)⟩

/-- The same inputs for a finite family of admissible channels (route-scout §5B alphabet; no bound on `h`). -/
theorem admissible_criterion_inputs {h : ℕ} (s : Finset (Form h)) (hs : ∀ c ∈ s, c.Admissible) :
    (∀ c ∈ s, (c.poly (K := K)).totalDegree ≤ 1) ∧ (∀ c ∈ s, constantCoeff (c.poly (K := K)) = 0) ∧
      (∀ c ∈ s, ∃ d₀ : OPair h → K, (∀ o, eval d₀ (row (K := K) o) = 0) ∧
        aeval d₀ (c.poly (K := K)) ≠ 0) ∧
      (∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → ∀ a : K, ∃ y : OPair h → K,
        (∀ o, eval y (row (K := K) o) = 0) ∧ aeval y (c.poly (K := K)) ≠ a * aeval y (c'.poly (K := K))) := by
  by_cases hne : s.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    exact legal_criterion_inputs (by have := (hs c₀ hc₀).four_le; omega) s
      (fun c hc => (hs c hc).legal)
      (fun c hc c' hc' hcc => admissible_not_alias c c' (hs c hc) (hs c' hc') hcc)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

end

end

/-! ### H. BG5: the statements over `ℚ` in the actual 009 ring `EndgameFrame262.MQ h`

The 255 objects are `rfl`-equal to the 009 objects (root `O1Bridge`: `offEntry_eq_009`, `row_eq_009`,
`rowIdeal_eq_009`, `optionOrder_eq_009`); the statements below use the 009 `ConstrainedGramActual.rowIdeal` with the
009 instance `ConstrainedGramActual.optionLinearOrder`, as `EndgameFrame262.MQ` does. -/

section

attribute [local instance] ConstrainedGramActual.optionLinearOrder

/-- **BG5 (BG1 over ℚ).** A legal channel form is not in the 009 row ideal (`h ≥ 3`; sharp for mixed forms). -/
theorem legal_not_mem_rowIdeal_009 {h : ℕ} (hh : 3 ≤ h) (f : Form h) (hf : f.Legal) :
    (f.poly (K := ℚ) : EndgameFrame262.MQ h) ∉
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) :=
  legal_not_mem_rowIdeal (K := ℚ) hh f hf

/-- **BG5 (BG2 (c) over ℚ).** For legal non-alias letters, `f − a f'` is not in the 009 row ideal (no bound on
`h`). -/
theorem nonalias_sub_not_mem_rowIdeal_009 {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal)
    (hna : ¬ Alias f f') (a : ℚ) :
    (f.poly (K := ℚ) - MvPolynomial.C a * f'.poly (K := ℚ) : EndgameFrame262.MQ h) ∉
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) :=
  nonalias_sub_not_mem_rowIdeal (K := ℚ) f f' hf hf' hna a

/-- **BG5 (exact classification over ℚ).** For legal letters, some `f − a f'` lies in the 009 row ideal iff
`f` and `f'` are aliases. -/
theorem sub_mem_rowIdeal_009_iff_alias {h : ℕ} (f f' : Form h) (hf : f.Legal) (hf' : f'.Legal) :
    (∃ a : ℚ, (f.poly (K := ℚ) - MvPolynomial.C a * f'.poly (K := ℚ) : EndgameFrame262.MQ h) ∈
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h))) ↔ Alias f f' :=
  sub_mem_rowIdeal_iff_alias (K := ℚ) f f' hf hf'

/-- **Route-scout §5B, first target** (with `Form` / `Form.poly` / `Form.Admissible` for the BE4 design names
`Chan` / `chanForm` / `Chan.Admissible`; admissibility already forces `4 ≤ h`, and `Even h` is not needed). -/
theorem admissible_chan_nonzero {h : ℕ} (c : Form h) (hc : c.Admissible) :
    (c.poly (K := ℚ) : EndgameFrame262.MQ h) ∉
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) :=
  legal_not_mem_rowIdeal_009 (by have := hc.four_le; omega) c hc.legal

/-- **Route-scout §5B, second target.** Distinct admissible channels are non-proportional modulo the 009 row
ideal. -/
theorem admissible_chan_nonproportional {h : ℕ} (c c' : Form h) (hc : c.Admissible)
    (hc' : c'.Admissible) (hne : c ≠ c') (a : ℚ) :
    (c.poly (K := ℚ) - MvPolynomial.C a * c'.poly (K := ℚ) : EndgameFrame262.MQ h) ∉
      ConstrainedGramActual.rowIdeal (K := ℚ) (ν := Option (Fin h)) :=
  nonalias_sub_not_mem_rowIdeal_009 c c' hc.legal hc'.legal (admissible_not_alias c c' hc hc' hne) a

end

end

end YMEYM.ChannelForms264
