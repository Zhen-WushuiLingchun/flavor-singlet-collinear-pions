import YMEYM.CayleyCurrentCut
import YMEYM.CayleyLaurentResidue
import YMEYM.ChiralPionSoft
import YMEYM.ChiralDegree

/-!
# Anchored presentations of a word with a marked interval: transport and contraction

Infrastructure for the single-pion sewing of the actual source tree sum `ChiralAction.treeSum`:

* endpoint specialisation of the source vertex `Vlist` and of the block variables `tBlock`
  (`specializes_Vlist`, `tBlock_specializes`), and of a whole presentation weight whose block
  currents specialise (`weight_specializes`);
* transport of the anchored transversal `ChiralPionSoft.anchSet` along a map of the letters
  (`sum_anchSet_map`; `presMap f` is injective on presentations of a fixed word because a
  partition is determined by its block lengths);
* the **rotation dictionary** (`rot_dict`, `rot_dict'`): for the word `L ++ I ++ R` and the
  contracted word `L ++ [x] ++ R`, a rotation `j` not cutting `I` reads `X ++ I ++ Y`, and the
  rotation `jc q m j` of the contracted word reads `X ++ [x] ++ Y`, with `|X| = posIn n q j`;
* the contraction `Φ`/expansion `Ψ` of the first block of an anchored presentation, and the
  bijection between the anchored presentations of `L ++ I ++ R` whose first block contains the
  marked interval (`Inside`) and the anchored presentations of `L ++ [x] ++ R`
  (`contrP_mem`, `expP_mem`, `expP_contrP`, `contrP_expP`).

All positions are literal list positions; letters are never compared.
-/

set_option autoImplicit false

namespace YMEYM.SourceCutTransversal

open CayleyTrees ChiralAction ChiralSoftRegular CayleySoftRegular CayleyMarkedCut
  CayleyPoleFactorization CayleyCurrentCut SourceCyclicTrees ChiralPionSoft

/-! ### A. Specialisation of the source vertex and of presentation weights -/

section Specialize

variable {K : Type*} [Field K]

theorem specializes_C (c : K) : Specializes (inclusion (PowerSeries.C c)) c :=
  ⟨PowerSeries.C c, rfl, PowerSeries.constantCoeff_C c⟩

theorem specializes_finset_sum {α : Type*} (s : Finset α) (f : α → LaurentSeries K) (g : α → K)
    (h : ∀ a ∈ s, Specializes (f a) (g a)) : Specializes (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specializes_zero (K := K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact specializes_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem specializes_const_vertex (n : ℕ) :
    CayleySoftRegular.Specializes ((-1 : LaurentSeries K) ^ (n / 2 - 2) / 12)
      ((-1 : K) ^ (n / 2 - 2) / 12) := by
  have h := specializes_C ((-1 : K) ^ (n / 2 - 2) / 12)
  have e : inclusion (PowerSeries.C ((-1 : K) ^ (n / 2 - 2) / 12)) =
      (-1 : LaurentSeries K) ^ (n / 2 - 2) / 12 := by
    change ((inclusion (K := K)).comp PowerSeries.C) ((-1 : K) ^ (n / 2 - 2) / 12) = _
    simp only [map_div₀, map_pow, map_neg, map_one, map_ofNat]
  rwa [e] at h

theorem specializes_Vphi (n : ℕ) (t : Fin n → LaurentSeries K) (t₀ : Fin n → K)
    (h : ∀ i, Specializes (t i) (t₀ i)) : Specializes (Vphi n t) (Vphi n t₀) := by
  unfold Vphi oddGapSum
  refine specializes_mul (specializes_const_vertex n) ?_
  exact specializes_finset_sum _ _ _ fun p _ =>
    specializes_mul (specializes_mul (specializes_mul (h _) (h _)) (h _)) (h _)

theorem specializes_Vlist (ts : List (LaurentSeries K)) (ts₀ : List K)
    (hlen : ts.length = ts₀.length)
    (h : ∀ i (hi : i < ts.length), Specializes ts[i] (ts₀[i]'(hlen ▸ hi))) :
    Specializes (Vlist ts) (Vlist ts₀) := by
  unfold Vlist
  rw [Vphi_cast hlen.symm]
  apply specializes_Vphi
  intro i
  simp only [Fin.val_cast]
  have hi : (i : ℕ) < ts.length := by rw [hlen]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ i.isLt]
  exact h i hi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block variable `t_B = 2 B(P_B, P)` specialises. -/
theorem tBlock_specializes (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (b : List (ι → PowerSeries K)) :
    Specializes (tBlock (metric G) (lift P) (b.map lift))
      (tBlock (Matrix.toBilin' G) (atZero P) (b.map atZero)) := by
  refine ⟨2 * seriesMetric G b.sum P, ?_, ?_⟩
  · simp only [tBlock, total, lift_sum, metric_lift, map_mul, map_ofNat]
  · simp only [tBlock, total, zero_sum, map_mul, map_ofNat, metric_zero]

/-- A presentation weight specialises once every block current does. -/
theorem weight_specializes (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (p : List (List (ι → PowerSeries K)))
    (hc : ∀ b ∈ p, Specializes (curr (metric G) (b.map lift))
      (curr (Matrix.toBilin' G) (b.map atZero))) :
    Specializes (weight (metric G) (lift P) (p.map (List.map lift)))
      (weight (Matrix.toBilin' G) (atZero P) (p.map (List.map atZero))) := by
  unfold weight
  refine specializes_mul ?_ ?_
  · rw [List.map_map, List.map_map]
    apply specializes_Vlist _ _ (by simp)
    intro i hi
    simp only [List.getElem_map, Function.comp]
    exact tBlock_specializes G P _
  · rw [List.map_map, List.map_map]
    exact specializes_prod p _ _ hc

/-- `inclusion (X·U)` times anything that specialises specialises to `0`. -/
theorem specializes_XU_mul (U : PowerSeries K) (y : LaurentSeries K) (v : K)
    (hy : CayleySoftRegular.Specializes y v) :
    CayleySoftRegular.Specializes (inclusion (PowerSeries.X * U) * y) 0 := by
  obtain ⟨A, hA, -⟩ := hy
  exact ⟨PowerSeries.X * U * A, by rw [map_mul, hA], by simp⟩

theorem charZero_laurent [CharZero K] : CharZero (LaurentSeries K) :=
  (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance

end Specialize

/-! ### B. Transport of the anchored transversal along a map of the letters -/

section Transport

variable {α β : Type*}

/-- A partition of a word is determined by its block lengths. -/
theorem eq_of_flatten_eq_of_map_length_eq : ∀ (p p' : List (List α)),
    p.flatten = p'.flatten → p.map List.length = p'.map List.length → p = p'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: p, b' :: p', hf, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons] at hf
    have hb : b = b' := by
      have := congrArg (List.take b.length) hf
      rwa [List.take_left, List.take_left' hl.1.symm] at this
    subst hb
    have hp : p.flatten = p'.flatten := List.append_cancel_left hf
    rw [eq_of_flatten_eq_of_map_length_eq p p' hp hl.2]

/-- The presentation with the letters mapped. -/
def presMap (f : α → β) (x : Pres α) : Pres β := ⟨x.1, x.2.map (List.map f)⟩

theorem off_map (f : α → β) (p : List (List α)) (k : ℕ) : off (p.map (List.map f)) k = off p k := by
  simp [off, ← List.map_take, ← List.map_flatten]

variable [DecidableEq α] [DecidableEq β]

theorem presMap_mem_presSet (f : α → β) {w : List α} {x : Pres α} (hx : x ∈ presSet w) :
    presMap f x ∈ presSet (w.map f) := by
  rw [mem_presSet_iff] at hx ⊢
  refine ⟨by show x.1 < (w.map f).length; simpa using hx.1, ?_⟩
  rw [presMap, ← List.map_rotate, srcSplits_map]
  exact List.mem_map_of_mem hx.2

theorem presMap_mem_anchSet (f : α → β) {q : ℕ} {w : List α} {x : Pres α} (hx : x ∈ anchSet q w) :
    presMap f x ∈ anchSet q (w.map f) := by
  rw [mem_anchSet_iff] at hx ⊢
  refine ⟨presMap_mem_presSet f hx.1, ?_⟩
  have h := hx.2
  unfold Anch at h ⊢
  simpa [presMap, off_map] using h

omit [DecidableEq β] in
theorem presMap_injOn (f : α → β) {q : ℕ} {w : List α} :
    Set.InjOn (presMap f) (anchSet q w : Set (Pres α)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, mem_anchSet_iff, mem_presSet_iff] at hx hy
  obtain ⟨j, p⟩ := x
  obtain ⟨j', p'⟩ := y
  simp only [presMap, Sigma.mk.injEq] at hxy
  obtain ⟨rfl, hpp⟩ := hxy
  have hpp' : p.map (List.map f) = p'.map (List.map f) := eq_of_heq hpp
  have hf : p.flatten = p'.flatten := by
    rw [(mem_srcSplits_iff.mp hx.1.2).1, (mem_srcSplits_iff.mp hy.1.2).1]
  have hl : p.map List.length = p'.map List.length := by
    have := congrArg (List.map List.length) hpp'
    simpa [List.map_map, Function.comp_def] using this
  rw [eq_of_flatten_eq_of_map_length_eq p p' hf hl]

theorem presMap_surjOn (f : α → β) {q : ℕ} {w : List α} :
    Set.SurjOn (presMap f) (anchSet q w : Set (Pres α)) (anchSet q (w.map f) : Set (Pres β)) := by
  intro y hy
  simp only [Finset.mem_coe, mem_anchSet_iff, mem_presSet_iff] at hy
  obtain ⟨j, p⟩ := y
  obtain ⟨⟨hj, hp⟩, hA⟩ := hy
  rw [← List.map_rotate, srcSplits_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
  refine ⟨⟨j, p₀⟩, ?_, rfl⟩
  simp only [Finset.mem_coe, mem_anchSet_iff, mem_presSet_iff]
  refine ⟨⟨by simpa using hj, hp₀⟩, ?_⟩
  unfold Anch at hA ⊢
  simpa [off_map] using hA

/-- **Transport of an anchored sum along a map of the letters.** -/
theorem sum_anchSet_map {M : Type*} [AddCommMonoid M] (f : α → β) (q : ℕ) (w : List α)
    (F : Pres β → M) :
    ∑ y ∈ anchSet q (w.map f), F y = ∑ x ∈ anchSet q w, F (presMap f x) :=
  (Finset.sum_nbij (presMap f) (fun _ hx => presMap_mem_anchSet f hx) (presMap_injOn f)
    (presMap_surjOn f) (fun _ _ => rfl)).symm

end Transport

/-! ### C. The rotation dictionary -/

section Dictionary

variable {α : Type*}

/-- The start of the contracted word corresponding to the start `j` of the original word. -/
def jc (q m j : ℕ) : ℕ := if j ≤ q then j else j - m + 1

/-- The start of the original word corresponding to the start `j'` of the contracted word. -/
def je (q m j' : ℕ) : ℕ := if j' ≤ q then j' else j' + m - 1

theorem je_jc {q m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ q ∨ q + m ≤ j) : je q m (jc q m j) = j := by
  unfold jc je
  split_ifs <;> omega

theorem jc_je {q m j' : ℕ} (hm : 1 ≤ m) : jc q m (je q m j') = j' := by
  unfold jc je
  split_ifs <;> omega

theorem je_cases {q m j' : ℕ} (hm : 1 ≤ m) : je q m j' ≤ q ∨ q + m ≤ je q m j' := by
  unfold je; split_ifs <;> omega

theorem posIn_of_le {n q j : ℕ} (hq : q < n) (hj : j ≤ q) : posIn n q j = q - j := by
  unfold posIn
  rw [show q + n - j = (q - j) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem posIn_of_gt {n q j : ℕ} (hj : q < j) (hjn : j < n) : posIn n q j = q + n - j := by
  unfold posIn
  exact Nat.mod_eq_of_lt (by omega)

theorem drop_append_append_of_le (L I R : List α) {j : ℕ} (hj : j ≤ L.length) :
    (L ++ I ++ R).drop j = L.drop j ++ I ++ R := by
  rw [List.append_assoc, List.drop_append_of_le_length hj, List.append_assoc]

theorem take_append_append_of_le (L I R : List α) {j : ℕ} (hj : j ≤ L.length) :
    (L ++ I ++ R).take j = L.take j := by
  rw [List.append_assoc, List.take_append_of_le_length hj]

theorem drop_append_append_of_ge (L I R : List α) {j : ℕ} (hj : L.length + I.length ≤ j) :
    (L ++ I ++ R).drop j = R.drop (j - L.length - I.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.length_append,
    Nat.sub_sub]

theorem take_append_append_of_ge (L I R : List α) {j : ℕ} (hj : L.length + I.length ≤ j) :
    (L ++ I ++ R).take j = L ++ I ++ R.take (j - L.length - I.length) := by
  rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_append, Nat.sub_sub]

/-- **Rotation dictionary.** For a start `j` that does not cut `I`, the rotated original word is
`X ++ I ++ Y` and the rotated contracted word (start `jc q m j`) is `X ++ [x] ++ Y`, with
`|X| = posIn n q j`, `jc q m j < n₀`, `posIn n₀ q (jc q m j) = posIn n q j`. -/
theorem rot_dict (L I R : List α) (x : α) {j : ℕ} (hj : j < (L ++ I ++ R).length)
    (hI : 1 ≤ I.length) (hcase : j ≤ L.length ∨ L.length + I.length ≤ j) :
    ∃ X Y : List α,
      (L ++ I ++ R).rotate j = X ++ I ++ Y ∧
      (L ++ [x] ++ R).rotate (jc L.length I.length j) = X ++ [x] ++ Y ∧
      X.length = posIn (L ++ I ++ R).length L.length j ∧
      jc L.length I.length j < (L ++ [x] ++ R).length ∧
      posIn (L ++ [x] ++ R).length L.length (jc L.length I.length j) =
        posIn (L ++ I ++ R).length L.length j := by
  have hn : (L ++ I ++ R).length = L.length + I.length + R.length := by
    simp only [List.length_append]
  have hn₀ : (L ++ [x] ++ R).length = L.length + 1 + R.length := by
    simp only [List.length_append, List.length_singleton]
  rcases hcase with hj₁ | hj₁
  · -- `j ≤ |L|`
    have hjc : jc L.length I.length j = j := by simp [jc, hj₁]
    refine ⟨L.drop j, R ++ L.take j, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.rotate_eq_drop_append_take hj.le, drop_append_append_of_le L I R hj₁,
        take_append_append_of_le L I R hj₁]
      simp [List.append_assoc]
    · rw [hjc, List.rotate_eq_drop_append_take (by rw [hn₀]; omega),
        drop_append_append_of_le L [x] R hj₁, take_append_append_of_le L [x] R hj₁]
      simp [List.append_assoc]
    · rw [List.length_drop, posIn_of_le (by rw [hn]; omega) hj₁]
    · rw [hjc, hn₀]; omega
    · rw [hjc, posIn_of_le (by rw [hn₀]; omega) hj₁, posIn_of_le (by rw [hn]; omega) hj₁]
  · -- `|L| + |I| ≤ j`
    have hjc : jc L.length I.length j = j - I.length + 1 := by
      simp only [jc]; rw [if_neg (by omega)]
    have hq : L.length < j := by omega
    refine ⟨R.drop (j - L.length - I.length) ++ L, R.take (j - L.length - I.length), ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.rotate_eq_drop_append_take hj.le, drop_append_append_of_ge L I R hj₁,
        take_append_append_of_ge L I R hj₁]
      simp [List.append_assoc]
    · rw [hjc, List.rotate_eq_drop_append_take (by rw [hn₀]; omega),
        drop_append_append_of_ge L [x] R (by simp; omega),
        take_append_append_of_ge L [x] R (by simp; omega)]
      simp only [List.length_singleton, List.append_assoc]
      rw [show j - I.length + 1 - L.length - 1 = j - L.length - I.length by omega]
    · rw [List.length_append, List.length_drop, posIn_of_gt hq hj]
      rw [hn] at hj ⊢
      omega
    · rw [hjc, hn₀]; rw [hn] at hj; omega
    · rw [hjc, posIn_of_gt (by omega) (by rw [hn₀]; rw [hn] at hj; omega), posIn_of_gt hq hj, hn, hn₀]
      omega

theorem je_lt (L I R : List α) (x : α) {j' : ℕ} (hj' : j' < (L ++ [x] ++ R).length)
    (hI : 1 ≤ I.length) : je L.length I.length j' < (L ++ I ++ R).length := by
  simp only [List.length_append, List.length_singleton] at hj' ⊢
  unfold je; split_ifs <;> omega

end Dictionary

/-! ### D. Contraction and expansion of the first block -/

section Contract

variable {α : Type*}

/-- Replace the interval `[pI, pI + m)` of the first block by the single letter `v`. -/
def contractHead (pI m : ℕ) (v : α) : List (List α) → List (List α)
  | [] => []
  | b :: T => (b.take pI ++ [v] ++ b.drop (pI + m)) :: T

/-- Replace the letter at index `pI` of the first block by the word `I`. -/
def expandHead (pI : ℕ) (I : List α) : List (List α) → List (List α)
  | [] => []
  | c :: T => (c.take pI ++ I ++ c.drop (pI + 1)) :: T

theorem take_drop_split (X M Y : List α) :
    (X ++ M ++ Y).take X.length = X ∧ (X ++ M ++ Y).drop (X.length + M.length) = Y := by
  constructor
  · rw [List.append_assoc, List.take_left]
  · rw [List.drop_left' (by simp)]

/-- A block containing the marked interval, from the flattened word. -/
theorem decomp {b t X M Y : List α} (h : b ++ t = X ++ M ++ Y) (hb : X.length + M.length ≤ b.length) :
    b = X ++ M ++ Y.take (b.length - X.length - M.length) ∧
      t = Y.drop (b.length - X.length - M.length) := by
  have hb' : b = (X ++ M ++ Y).take b.length := by
    rw [← h, List.take_left]
  have ht' : t = (X ++ M ++ Y).drop b.length := by
    rw [← h, List.drop_left]
  constructor
  · refine hb'.trans ?_
    rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_append, Nat.sub_sub]
  · refine ht'.trans ?_
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
      List.length_append, Nat.sub_sub]

theorem off_one_cons' (b : List α) (T : List (List α)) : off (b :: T) 1 = b.length := by
  simp [off]

end Contract

/-! ### E. The Inside/contraction bijection on anchored presentations -/

section Bijection

variable {α : Type*} [DecidableEq α]
variable (L I R : List α) (x : α)

/-- The first block contains the marked interval. -/
def Inside (n q m : ℕ) (y : Pres α) : Prop := posIn n q y.1 + m ≤ off y.2 1

instance instDecidableInside (n q m : ℕ) (y : Pres α) : Decidable (Inside n q m y) := by unfold Inside; infer_instance

/-- Contraction of an anchored presentation of `L ++ I ++ R` to one of `L ++ [x] ++ R`. -/
def contrP (y : Pres α) : Pres α :=
  ⟨jc L.length I.length y.1, contractHead (posIn (L ++ I ++ R).length L.length y.1) I.length x y.2⟩

/-- Expansion of an anchored presentation of `L ++ [x] ++ R` to one of `L ++ I ++ R`. -/
def expP (y : Pres α) : Pres α :=
  ⟨je L.length I.length y.1, expandHead (posIn (L ++ [x] ++ R).length L.length y.1) I y.2⟩

/-- An anchored presentation with the marked interval inside the first block does not cut `I`. -/
theorem not_cut_of_inside {y : Pres α} (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hin : Inside (L ++ I ++ R).length L.length I.length y) :
    y.1 ≤ L.length ∨ L.length + I.length ≤ y.1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hyP, hA⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  have hposIn : posIn (L ++ I ++ R).length L.length y.1 = L.length + (L ++ I ++ R).length - y.1 :=
    posIn_of_gt hcon.1 hj
  unfold Inside at hin
  obtain ⟨b, T, hyb⟩ : ∃ b T, y.2 = b :: T := by
    have := four_le_of_mem hyP
    cases h : y.2 with
    | nil => rw [h] at this; simp at this
    | cons b T => exact ⟨b, T, rfl⟩
  have hbmem : b ∈ y.2 := by rw [hyb]; exact List.mem_cons_self ..
  have hlen := ChiralDegree.source_block_length hp hbmem
  rw [hyb, off_one_cons'] at hin
  rw [List.length_rotate] at hlen
  simp only [List.length_append] at hlen hposIn hin hcon hj
  omega

/-- The structure of an Inside anchored presentation: first block `X ++ I ++ Y'`. -/
theorem inside_data (hI1 : 1 ≤ I.length) {y : Pres α} (hy : y ∈ anchSet L.length (L ++ I ++ R))
    (hin : Inside (L ++ I ++ R).length L.length I.length y) :
    ∃ (X Y Y' : List α) (T : List (List α)),
      y.2 = (X ++ I ++ Y') :: T ∧ X.length = posIn (L ++ I ++ R).length L.length y.1 ∧
      Y' = Y.take ((X ++ I ++ Y').length - X.length - I.length) ∧
      T.flatten = Y.drop ((X ++ I ++ Y').length - X.length - I.length) ∧
      (L ++ I ++ R).rotate y.1 = X ++ I ++ Y ∧
      (L ++ [x] ++ R).rotate (jc L.length I.length y.1) = X ++ [x] ++ Y ∧
      jc L.length I.length y.1 < (L ++ [x] ++ R).length ∧
      posIn (L ++ [x] ++ R).length L.length (jc L.length I.length y.1) =
        posIn (L ++ I ++ R).length L.length y.1 := by
  obtain ⟨hyP, hA⟩ := mem_anchSet_iff.mp hy
  obtain ⟨hj, hp⟩ := mem_presSet_iff.mp hyP
  obtain ⟨X, Y, h1, h2, h3, h4, h5⟩ := rot_dict L I R x hj hI1
    (not_cut_of_inside L I R hy hin)
  obtain ⟨b, T, hyb⟩ : ∃ b T, y.2 = b :: T := by
    have := four_le_of_mem hyP
    cases h : y.2 with
    | nil => rw [h] at this; simp at this
    | cons b T => exact ⟨b, T, rfl⟩
  have hf := (mem_srcSplits_iff.mp hp).1
  rw [hyb, List.flatten_cons, h1] at hf
  unfold Inside at hin
  rw [hyb, off_one_cons'] at hin
  obtain ⟨hb, hT⟩ := decomp hf (by omega)
  refine ⟨X, Y, Y.take (b.length - X.length - I.length), T, ?_, h3, ?_, ?_, h1, h2, h4, h5⟩
  · rw [hyb, ← hb]
  · rw [← hb]
  · rw [← hb]; exact hT

end Bijection

end YMEYM.SourceCutTransversal
