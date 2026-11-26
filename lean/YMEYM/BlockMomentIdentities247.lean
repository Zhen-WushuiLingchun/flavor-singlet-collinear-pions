import YMEYM.FunctionalRowDefs246
import YMEYM.ActualGKKFirstMoment246
import YMEYM.HardRowDictionary242
import YMEYM.ThreeLetterClosure245

/-!
# 247 — two-block shuffle moments of the actual Cayley numerators

Author-side development, not accepted (Claude same-family review pending).
Theorem 1 of the paper remains OPEN; no paper statement is proved here.

## A. q-Dynkin orthogonality to braided two-block shuffles

For the literal 099 `Dq (phase s) c P` (111 unit phases `q4 (sp s i j)`), two non-empty words
`A`, `C` with `A ++ C ~ P ++ [c]` and `c ∈ A`,
`Σ_{w ∈ shuffles A C} q4 (X_A w) · Dq(P)(w) = 0`, where `X_A w` is the 102 inverted-cross-pair
exponent of `w` relative to `A`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.BlockMomentIdentities247

noncomputable section

open DiskKernelRows
open TruncatedPhase095 BraidedDynkin099
open BraidedShuffleCoefficient102 (IsListShuffle invertedCrossPairs)

/-! ### A.1 Shuffle predicate facts -/

section

theorem isLS_nil_iff {U V : List ℕ} : IsListShuffle U V [] ↔ U = [] ∧ V = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact IsListShuffle.nil

theorem isLS_cons_iff {U V v : List ℕ} {x : ℕ} :
    IsListShuffle U V (x :: v) ↔
      (∃ U', U = x :: U' ∧ IsListShuffle U' V v) ∨ (∃ V', V = x :: V' ∧ IsListShuffle U V' v) := by
  constructor
  · intro h
    cases h with
    | takeLeft _ h => exact Or.inl ⟨_, rfl, h⟩
    | takeRight _ h => exact Or.inr ⟨_, rfl, h⟩
  · rintro (⟨U', rfl, h⟩ | ⟨V', rfl, h⟩)
    · exact IsListShuffle.takeLeft x h
    · exact IsListShuffle.takeRight x h

theorem isLS_snoc_iff {U V v : List ℕ} {x : ℕ} :
    IsListShuffle U V (v ++ [x]) ↔
      (∃ U', U = U' ++ [x] ∧ IsListShuffle U' V v) ∨
        (∃ V', V = V' ++ [x] ∧ IsListShuffle U V' v) := by
  constructor
  · intro h
    obtain ⟨U₀, U₁, V₀, V₁, rfl, rfl, h₀, h₁⟩ :=
      CanonicalSuffixSupport139.listShuffle_split v [x] h
    rcases isLS_cons_iff.mp h₁ with ⟨U', rfl, h'⟩ | ⟨V', rfl, h'⟩
    · obtain ⟨rfl, rfl⟩ := isLS_nil_iff.mp h'
      exact Or.inl ⟨U₀, rfl, by simpa using h₀⟩
    · obtain ⟨rfl, rfl⟩ := isLS_nil_iff.mp h'
      exact Or.inr ⟨V₀, rfl, by simpa using h₀⟩
  · rintro (⟨U', rfl, h⟩ | ⟨V', rfl, h⟩)
    · have h1 : IsListShuffle [x] [] [x] := IsListShuffle.takeLeft x IsListShuffle.nil
      simpa using CanonicalIntervalPhase133.shuffle_append h h1
    · have h1 : IsListShuffle [] [x] [x] := IsListShuffle.takeRight x IsListShuffle.nil
      simpa using CanonicalIntervalPhase133.shuffle_append h h1

theorem mem_sh_iff {U V w : List ℕ} : w ∈ shuffles U V ↔ IsListShuffle U V w :=
  CanonicalIntervalPhase133.mem_shuffles_iff_shuffle U V w

theorem perm_of_isLS {U V w : List ℕ} (h : IsListShuffle U V w) : w.Perm (U ++ V) :=
  HardRowIdentities232.isListShuffle_perm h

/-- Filtering a permutation of `A ++ C` by a predicate that is true on `A` and false on `C`. -/
theorem filter_perm_left {v A C : List ℕ} (p : ℕ → Bool) (hv : v.Perm (A ++ C))
    (hA : ∀ y ∈ A, p y = true) (hC : ∀ y ∈ C, p y = false) : (v.filter p).Perm A := by
  have h := hv.filter p
  have h1 : A.filter p = A := List.filter_eq_self.mpr hA
  have h2 : C.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [hC y hy]
  rw [List.filter_append, h1, h2, List.append_nil] at h
  exact h

/-- A letter followed by a non-empty word cannot be the last letter of a duplicate-free word. -/
theorem cons_ne_snoc {x : ℕ} {A A'' : List ℕ} (hnd : (x :: A).Nodup) (hA : A ≠ []) :
    x :: A ≠ A'' ++ [x] := by
  intro h
  cases A'' with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact hA h.2
  | cons y A''' =>
    simp only [List.cons_append, List.cons.injEq] at h
    have hx : x ∈ A := by rw [h.2]; simp
    exact (List.nodup_cons.mp hnd).1 hx

end

/-! ### A.2 Braided weights -/

section

variable {K : Type*} [Field K] [CharZero K]

/-- The inverted-cross-pair exponent of a word `w` relative to the left block `A`:
`Σ sp s v u` over the 102 pairs `(v, u)` with `v ∉ A` before `u ∈ A` in `w`. -/
def crossExp (s : ℕ → ℕ → K) (A w : List ℕ) : K :=
  ((invertedCrossPairs w A).map fun p => DiskPeriodBG.sp s p.1 p.2).sum

/-- The braided two-block weight of a single word. -/
def braidWeight (s : ℕ → ℕ → K) (A C w : List ℕ) : R4 K :=
  if w ∈ shuffles A C then q4 K (crossExp s A w) else 0

/-- The braided two-block pairing `Σ_{w ∈ shuffles A C} q4 (X_A w) · F w` of a word polynomial. -/
def braidPairing (s : ℕ → ℕ → K) (A C : List ℕ) (F : WordPoly (R4 K) ℕ) : R4 K :=
  ((shuffles A C).map fun w => q4 K (crossExp s A w) * F w).sum

omit [CharZero K] in
theorem crossExp_cons_mem (s : ℕ → ℕ → K) {A v : List ℕ} {x : ℕ} (hx : x ∈ A) :
    crossExp s A (x :: v) = crossExp s A v := by
  simp [crossExp, invertedCrossPairs, hx]

omit [CharZero K] in
theorem crossExp_congr (s : ℕ → ℕ → K) {A A' v : List ℕ} (h : ∀ y ∈ v, y ∈ A ↔ y ∈ A') :
    crossExp s A v = crossExp s A' v := by
  unfold crossExp
  rw [HardRowIdentities232.icp_congr v h]

omit [CharZero K] in
theorem crossExp_self (s : ℕ → ℕ → K) (A : List ℕ) : crossExp s A A = 0 :=
  HardRowIdentities232.icp_zero_of_mem _ A fun _ h => h

omit [CharZero K] in
/-- A right-block letter in front: it is inverted with every left letter of the rest. -/
theorem crossExp_cons_not_mem (s : ℕ → ℕ → K) {A C' v : List ℕ} {x : ℕ} (hx : x ∉ A)
    (hv : v.Perm (A ++ C')) (hC' : ∀ y ∈ C', y ∉ A) :
    crossExp s A (x :: v) = (A.map fun u => DiskPeriodBG.sp s x u).sum + crossExp s A v := by
  have h := HardRowIdentities232.icp_append (fun a b => DiskPeriodBG.sp s a b) A [x] v
  simp only [List.singleton_append] at h
  unfold crossExp
  rw [h]
  have h0 : ((invertedCrossPairs [x] A).map fun p => DiskPeriodBG.sp s p.1 p.2).sum = 0 :=
    HardRowIdentities232.icp_zero_of_not_mem _ [x] (by simpa using hx)
  have hf : ([x].filter fun y => decide (y ∉ A)) = [x] := by simp [hx]
  rw [h0, hf]
  have hp := filter_perm_left (fun y => decide (y ∈ A)) hv (fun y hy => by simp [hy])
    (fun y hy => by simp [hC' y hy])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [((hp.map fun u => DiskPeriodBG.sp s x u).sum_eq)]
  ring

omit [CharZero K] in
/-- A left-block letter at the end: every right letter before it is inverted with it. -/
theorem crossExp_snoc_mem (s : ℕ → ℕ → K) {A' C v : List ℕ} {x : ℕ} (hxv : x ∉ v)
    (hv : v.Perm (A' ++ C)) (hC : ∀ y ∈ C, y ∉ A' ++ [x]) :
    crossExp s (A' ++ [x]) (v ++ [x]) =
      (C.map fun y => DiskPeriodBG.sp s y x).sum + crossExp s A' v := by
  have h := HardRowIdentities232.icp_append (fun a b => DiskPeriodBG.sp s a b) (A' ++ [x]) v [x]
  unfold crossExp
  rw [h]
  have h0 : ((invertedCrossPairs [x] (A' ++ [x])).map fun p => DiskPeriodBG.sp s p.1 p.2).sum = 0 :=
    HardRowIdentities232.icp_zero_of_mem _ [x] (by simp)
  have hf : ([x].filter fun y => decide (y ∈ A' ++ [x])) = [x] := by simp
  rw [h0, hf]
  have hp : (v.filter fun y => decide (y ∉ A' ++ [x])).Perm C := by
    have hv' : v.Perm (C ++ A') := hv.trans List.perm_append_comm
    refine filter_perm_left (fun y => decide (y ∉ A' ++ [x])) hv' (fun y hy => by simp [hC y hy])
      (fun y hy => ?_)
    simp [hy]
  have hcongr : ((invertedCrossPairs v (A' ++ [x])).map fun p => DiskPeriodBG.sp s p.1 p.2).sum =
      ((invertedCrossPairs v A').map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
    rw [HardRowIdentities232.icp_congr v fun y hy => ?_]
    constructor
    · intro hy'
      rcases List.mem_append.mp hy' with h1 | h1
      · exact h1
      · simp only [List.mem_singleton] at h1
        subst h1
        exact absurd hy hxv
    · intro hy'
      exact List.mem_append_left _ hy'
  rw [hcongr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [((hp.map fun y => DiskPeriodBG.sp s y x).sum_eq)]
  ring

omit [CharZero K] in
/-- A right-block letter at the end contributes no inverted pair. -/
theorem crossExp_snoc_not_mem (s : ℕ → ℕ → K) {A v : List ℕ} {x : ℕ} (hx : x ∉ A) :
    crossExp s A (v ++ [x]) = crossExp s A v := by
  have h := HardRowIdentities232.icp_append (fun a b => DiskPeriodBG.sp s a b) A v [x]
  unfold crossExp
  rw [h]
  have h0 : ((invertedCrossPairs [x] A).map fun p => DiskPeriodBG.sp s p.1 p.2).sum = 0 :=
    HardRowIdentities232.icp_zero_of_not_mem _ [x] (by simpa using hx)
  have hf : ([x].filter fun y => decide (y ∈ A)) = [] := by simp [hx]
  rw [h0, hf]
  simp

/-! ### A.3 Pointwise recursions of the braided weight -/

omit [CharZero K] in
theorem weight_cons_left (s : ℕ → ℕ → K) {A' C v : List ℕ} {x : ℕ}
    (hnd : (x :: A' ++ C).Nodup) :
    braidWeight s (x :: A') C (x :: v) = braidWeight s A' C v := by
  have hx : x ∉ A' ++ C := (List.nodup_cons.mp (by simpa using hnd)).1
  have hiff : x :: v ∈ shuffles (x :: A') C ↔ v ∈ shuffles A' C := by
    rw [mem_sh_iff, mem_sh_iff, isLS_cons_iff]
    constructor
    · rintro (⟨U', hU, h⟩ | ⟨V', rfl, h⟩)
      · have hU' : A' = U' := (List.cons.inj hU).2
        subst hU'
        exact h
      · exact absurd (List.mem_append_right A' List.mem_cons_self) hx
    · intro h
      exact Or.inl ⟨A', rfl, h⟩
  unfold braidWeight
  by_cases hv : v ∈ shuffles A' C
  · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
    have hvp : v.Perm (A' ++ C) := perm_of_isLS (mem_sh_iff.mp hv)
    have hxv : x ∉ v := fun h => hx (hvp.subset h)
    rw [crossExp_cons_mem s List.mem_cons_self]
    congr 1
    apply crossExp_congr
    intro y hy
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact absurd hy hxv
      · exact h
    · intro h
      exact List.mem_cons_of_mem x h
  · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv]

theorem weight_cons_right (s : ℕ → ℕ → K) {A C' v : List ℕ} {x : ℕ}
    (hnd : (A ++ x :: C').Nodup) :
    braidWeight s A (x :: C') (x :: v) =
      q4 K ((A.map fun u => DiskPeriodBG.sp s x u).sum) * braidWeight s A C' v := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hxA : x ∉ A := fun h => hdisj x h x List.mem_cons_self rfl
  have hC'A : ∀ y ∈ C', y ∉ A := fun y hy hyA =>
    hdisj y hyA y (List.mem_cons_of_mem x hy) rfl
  have hiff : x :: v ∈ shuffles A (x :: C') ↔ v ∈ shuffles A C' := by
    rw [mem_sh_iff, mem_sh_iff, isLS_cons_iff]
    constructor
    · rintro (⟨U', rfl, h⟩ | ⟨V', hV, h⟩)
      · exact absurd List.mem_cons_self hxA
      · have hV' : C' = V' := (List.cons.inj hV).2
        subst hV'
        exact h
    · intro h
      exact Or.inr ⟨C', rfl, h⟩
  unfold braidWeight
  by_cases hv : v ∈ shuffles A C'
  · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
    have hvp : v.Perm (A ++ C') := perm_of_isLS (mem_sh_iff.mp hv)
    rw [crossExp_cons_not_mem s hxA hvp hC'A, q4_add]
  · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv, mul_zero]

omit [CharZero K] in
theorem weight_cons_zero (s : ℕ → ℕ → K) {A C v : List ℕ} {x : ℕ}
    (hA : ∀ A', A ≠ x :: A') (hC : ∀ C', C ≠ x :: C') :
    braidWeight s A C (x :: v) = 0 := by
  unfold braidWeight
  rw [ite_eq_right]
  rw [mem_sh_iff, isLS_cons_iff]
  rintro (⟨U', hU, -⟩ | ⟨V', hV, -⟩)
  · exact hA U' hU
  · exact hC V' hV

theorem weight_snoc_left (s : ℕ → ℕ → K) {A' C v : List ℕ} {x : ℕ}
    (hnd : (A' ++ [x] ++ C).Nodup) :
    braidWeight s (A' ++ [x]) C (v ++ [x]) =
      q4 K ((C.map fun y => DiskPeriodBG.sp s y x).sum) * braidWeight s A' C v := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hxC : x ∉ C := fun h => hdisj x (by simp) x h rfl
  have hCA : ∀ y ∈ C, y ∉ A' ++ [x] := fun y hy hyA => hdisj y hyA y hy rfl
  have hA'nd : (A' ++ [x]).Nodup := (List.nodup_append.mp hnd).1
  have hxA' : x ∉ A' := by
    intro h
    have := (List.nodup_append.mp hA'nd).2.2 x h x (by simp)
    exact this rfl
  have hiff : v ++ [x] ∈ shuffles (A' ++ [x]) C ↔ v ∈ shuffles A' C := by
    rw [mem_sh_iff, mem_sh_iff, isLS_snoc_iff]
    constructor
    · rintro (⟨U', hU, h⟩ | ⟨V', rfl, h⟩)
      · have hU' : A' = U' := List.append_cancel_right hU
        subst hU'
        exact h
      · exact absurd (by simp) hxC
    · intro h
      exact Or.inl ⟨A', rfl, h⟩
  unfold braidWeight
  by_cases hv : v ∈ shuffles A' C
  · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
    have hvp : v.Perm (A' ++ C) := perm_of_isLS (mem_sh_iff.mp hv)
    have hxv : x ∉ v := fun h => by
      rcases List.mem_append.mp (hvp.subset h) with h' | h'
      · exact hxA' h'
      · exact hxC h'
    rw [crossExp_snoc_mem s hxv hvp hCA, q4_add]
  · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv, mul_zero]

omit [CharZero K] in
theorem weight_snoc_right (s : ℕ → ℕ → K) {A C' v : List ℕ} {x : ℕ}
    (hnd : (A ++ (C' ++ [x])).Nodup) :
    braidWeight s A (C' ++ [x]) (v ++ [x]) = braidWeight s A C' v := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hxA : x ∉ A := fun h => hdisj x h x (by simp) rfl
  have hiff : v ++ [x] ∈ shuffles A (C' ++ [x]) ↔ v ∈ shuffles A C' := by
    rw [mem_sh_iff, mem_sh_iff, isLS_snoc_iff]
    constructor
    · rintro (⟨U', rfl, h⟩ | ⟨V', hV, h⟩)
      · exact absurd (by simp) hxA
      · have hV' : C' = V' := List.append_cancel_right hV
        subst hV'
        exact h
    · intro h
      exact Or.inr ⟨C', rfl, h⟩
  unfold braidWeight
  by_cases hv : v ∈ shuffles A C'
  · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, crossExp_snoc_not_mem s hxA]
  · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv]

omit [CharZero K] in
theorem weight_snoc_zero (s : ℕ → ℕ → K) {A C v : List ℕ} {x : ℕ}
    (hA : ∀ A', A ≠ A' ++ [x]) (hC : ∀ C', C ≠ C' ++ [x]) :
    braidWeight s A C (v ++ [x]) = 0 := by
  unfold braidWeight
  rw [ite_eq_right]
  rw [mem_sh_iff, isLS_snoc_iff]
  rintro (⟨U', hU, -⟩ | ⟨V', hV, -⟩)
  · exact hA U' hU
  · exact hC V' hV

/-! ### A.4 The pairing as a linear functional -/

omit [CharZero K] in
theorem braidPairing_add (s : ℕ → ℕ → K) (A C : List ℕ) (F G : WordPoly (R4 K) ℕ) :
    braidPairing s A C (F + G) = braidPairing s A C F + braidPairing s A C G := by
  unfold braidPairing
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [Finsupp.add_apply, mul_add]

omit [CharZero K] in
theorem braidPairing_smul (s : ℕ → ℕ → K) (A C : List ℕ) (r : R4 K) (F : WordPoly (R4 K) ℕ) :
    braidPairing s A C (r • F) = r * braidPairing s A C F := by
  unfold braidPairing
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [CharZero K] in
theorem braidPairing_zero (s : ℕ → ℕ → K) (A C : List ℕ) :
    braidPairing s A C 0 = 0 := by
  unfold braidPairing
  simp

omit [CharZero K] in
theorem braidPairing_sub (s : ℕ → ℕ → K) (A C : List ℕ) (F G : WordPoly (R4 K) ℕ) :
    braidPairing s A C (F - G) = braidPairing s A C F - braidPairing s A C G := by
  have h : F - G = F + (-1 : R4 K) • G := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h, braidPairing_add, braidPairing_smul]
  ring

omit [CharZero K] in
theorem sum_ite_single_nodup {M : Type*} [CommRing M] (f : List ℕ → M) (w : List ℕ) (r : M) :
    ∀ L : List (List ℕ), L.Nodup →
      (L.map fun w' => f w' * (if w = w' then r else 0)).sum = if w ∈ L then f w * r else 0
  | [], _ => by simp
  | y :: L, hL => by
    have hy : y ∉ L := (List.nodup_cons.mp hL).1
    have ih := sum_ite_single_nodup f w r L (List.nodup_cons.mp hL).2
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hwy : w = y
    · subst hwy
      simp [hy]
    · simp [hwy]

omit [CharZero K] in
theorem braidPairing_single (s : ℕ → ℕ → K) {A C : List ℕ} (hdisj : ∀ x ∈ A, x ∉ C)
    (w : List ℕ) (r : R4 K) :
    braidPairing s A C (Finsupp.single w r) = r * braidWeight s A C w := by
  unfold braidPairing braidWeight
  have hnd := CanonicalRowSupport132.shuffles_nodup_of_disjoint A C hdisj
  simp only [Finsupp.single_apply]
  rw [sum_ite_single_nodup (fun w' => q4 K (crossExp s A w')) w r _ hnd]
  split_ifs <;> ring

omit [CharZero K] in
theorem braidPairing_nil_right (s : ℕ → ℕ → K) (A : List ℕ) (F : WordPoly (R4 K) ℕ) :
    braidPairing s A [] F = F A := by
  unfold braidPairing
  simp [crossExp_self, q4_zero]

omit [CharZero K] in
theorem disj_of_nodup {A C : List ℕ} (h : (A ++ C).Nodup) : ∀ x ∈ A, x ∉ C :=
  fun x hx hxC => (List.nodup_append.mp h).2.2 x hx x hxC rfl

/-! ### A.5 The pairing against left and right multiplication -/

omit [CharZero K] in
theorem pairing_left_left (s : ℕ → ℕ → K) {A' C : List ℕ} {x : ℕ}
    (hnd : (x :: A' ++ C).Nodup) (F : WordPoly (R4 K) ℕ) :
    braidPairing s (x :: A') C (left x F) = braidPairing s A' C F := by
  have hnd' : (A' ++ C).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, braidPairing_add, hF, hG]
  | single w r =>
    rw [left_single, braidPairing_single s (disj_of_nodup hnd),
      braidPairing_single s (disj_of_nodup hnd'), weight_cons_left s hnd]

theorem pairing_left_right (s : ℕ → ℕ → K) {A C' : List ℕ} {x : ℕ}
    (hnd : (A ++ x :: C').Nodup) (F : WordPoly (R4 K) ℕ) :
    braidPairing s A (x :: C') (left x F) =
      q4 K ((A.map fun u => DiskPeriodBG.sp s x u).sum) * braidPairing s A C' F := by
  have hnd' : (A ++ C').Nodup := by
    have h := hnd.perm (List.perm_middle (a := x) (l₁ := A) (l₂ := C'))
    exact (List.nodup_cons.mp h).2
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, braidPairing_add, hF, hG, mul_add]
  | single w r =>
    rw [left_single, braidPairing_single s (disj_of_nodup hnd),
      braidPairing_single s (disj_of_nodup hnd'), weight_cons_right s hnd]
    ring

omit [CharZero K] in
theorem pairing_left_zero (s : ℕ → ℕ → K) {A C : List ℕ} {x : ℕ}
    (hnd : (A ++ C).Nodup) (hA : ∀ A', A ≠ x :: A') (hC : ∀ C', C ≠ x :: C')
    (F : WordPoly (R4 K) ℕ) :
    braidPairing s A C (left x F) = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, hF, hG, add_zero]
  | single w r =>
    rw [left_single, braidPairing_single s (disj_of_nodup hnd), weight_cons_zero s hA hC,
      mul_zero]

theorem pairing_right_left (s : ℕ → ℕ → K) {A' C : List ℕ} {x : ℕ}
    (hnd : (A' ++ [x] ++ C).Nodup) (F : WordPoly (R4 K) ℕ) :
    braidPairing s (A' ++ [x]) C (right x F) =
      q4 K ((C.map fun y => DiskPeriodBG.sp s y x).sum) * braidPairing s A' C F := by
  have hnd' : (A' ++ C).Nodup := by
    have h : (A' ++ [x] ++ C).Perm (x :: (A' ++ C)) := by
      rw [List.append_assoc]
      exact List.perm_middle
    exact (List.nodup_cons.mp (hnd.perm h)).2
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, braidPairing_add, hF, hG, mul_add]
  | single w r =>
    rw [right_single, braidPairing_single s (disj_of_nodup hnd),
      braidPairing_single s (disj_of_nodup hnd'), weight_snoc_left s hnd]
    ring

omit [CharZero K] in
theorem pairing_right_right (s : ℕ → ℕ → K) {A C' : List ℕ} {x : ℕ}
    (hnd : (A ++ (C' ++ [x])).Nodup) (F : WordPoly (R4 K) ℕ) :
    braidPairing s A (C' ++ [x]) (right x F) = braidPairing s A C' F := by
  have hnd' : (A ++ C').Nodup := by
    rw [← List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).1
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, braidPairing_add, hF, hG]
  | single w r =>
    rw [right_single, braidPairing_single s (disj_of_nodup hnd),
      braidPairing_single s (disj_of_nodup hnd'), weight_snoc_right s hnd]

omit [CharZero K] in
theorem pairing_right_zero (s : ℕ → ℕ → K) {A C : List ℕ} {x : ℕ}
    (hnd : (A ++ C).Nodup) (hA : ∀ A', A ≠ A' ++ [x]) (hC : ∀ C', C ≠ C' ++ [x])
    (F : WordPoly (R4 K) ℕ) :
    braidPairing s A C (right x F) = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp [braidPairing_zero]
  | add F G hF hG => rw [map_add, braidPairing_add, hF, hG, add_zero]
  | single w r =>
    rw [right_single, braidPairing_single s (disj_of_nodup hnd), weight_snoc_zero s hA hC,
      mul_zero]

end

/-! ### A.6 Orthogonality of the q-Dynkin polynomials to braided two-block shuffles -/

section

variable {K : Type*} [Field K] [CharZero K]

open BraidedPhaseDictionary111 (phase phase_word)

/-- **q-Dynkin orthogonality.** The literal 099 q-Dynkin polynomial `Dq (phase s) c P` pairs to
zero with the braided shuffle of two non-empty words `A`, `C` (`A ++ C ~ P ++ [c]`, no repeated
labels) as soon as the anchor `c` lies in the left word `A`. -/
theorem braidPairing_Dq (s : ℕ → ℕ → K) (c : ℕ) :
    ∀ (P A C : List ℕ), (P ++ [c]).Nodup → (A ++ C).Perm (P ++ [c]) → c ∈ A → C ≠ [] →
      braidPairing s A C (Dq (phase s) c P) = 0
  | [], A, C, _, hperm, hc, hC => by
    exfalso
    have hl := hperm.length_eq
    have hA : 0 < A.length := List.length_pos_of_mem hc
    have hC' : 0 < C.length := List.length_pos_of_ne_nil hC
    simp only [List.length_append, List.nil_append, List.length_singleton] at hl
    omega
  | x :: xs, A, C, hnd, hperm, hc, hC => by
    have ih := braidPairing_Dq s c xs
    have hnd2 : (x :: (xs ++ [c])).Nodup := by simpa using hnd
    have hnd' : (xs ++ [c]).Nodup := (List.nodup_cons.mp hnd2).2
    have hx : x ∉ xs ++ [c] := (List.nodup_cons.mp hnd2).1
    have hxc : x ≠ c := fun h => hx (by simp [h])
    have hndAC : (A ++ C).Nodup := hperm.nodup_iff.mpr hnd
    have hxAC : x ∈ A ++ C := hperm.symm.subset (by simp)
    have hperm2 : (A ++ C).Perm (x :: (xs ++ [c])) := by simpa using hperm
    rw [Dq, braidPairing_sub, braidPairing_smul]
    rcases List.mem_append.mp hxAC with hxA | hxC
    · -- the new letter lies in the left word
      have hxC : x ∉ C := disj_of_nodup hndAC x hxA
      have hCl : ∀ C', C ≠ x :: C' := fun C' h => hxC (by rw [h]; exact List.mem_cons_self)
      have hCr : ∀ C', C ≠ C' ++ [x] := fun C' h => hxC (by rw [h]; simp)
      by_cases hhead : ∃ A', A = x :: A'
      · obtain ⟨A', rfl⟩ := hhead
        have hcA' : c ∈ A' := by
          rcases List.mem_cons.mp hc with h | h
          · exact absurd h.symm hxc
          · exact h
        have hperm' : (A' ++ C).Perm (xs ++ [c]) := by
          have h2 : (x :: (A' ++ C)).Perm (x :: (xs ++ [c])) := by simpa using hperm2
          exact (List.perm_cons x).mp h2
        have hAr : ∀ A'', x :: A' ≠ A'' ++ [x] := fun A'' =>
          cons_ne_snoc (List.nodup_append.mp hndAC).1 (List.ne_nil_of_mem hcA')
        rw [pairing_left_left s (by simpa using hndAC), ih A' C hnd' hperm' hcA' hC,
          pairing_right_zero s hndAC hAr hCr, mul_zero, sub_zero]
      · have hAl : ∀ A', A ≠ x :: A' := fun A' h => hhead ⟨A', h⟩
        rw [pairing_left_zero s hndAC hAl hCl, zero_sub]
        by_cases hlast : ∃ A', A = A' ++ [x]
        · obtain ⟨A', rfl⟩ := hlast
          have hcA' : c ∈ A' := by
            rcases List.mem_append.mp hc with h | h
            · exact h
            · simp only [List.mem_singleton] at h
              exact absurd h.symm hxc
          have hperm' : (A' ++ C).Perm (xs ++ [c]) := by
            have h1 : (A' ++ [x] ++ C).Perm (x :: (A' ++ C)) := by
              rw [List.append_assoc]
              exact List.perm_middle
            exact (List.perm_cons x).mp (h1.symm.trans hperm2)
          rw [pairing_right_left s hndAC, ih A' C hnd' hperm' hcA' hC]
          simp
        · have hAr : ∀ A', A ≠ A' ++ [x] := fun A' h => hlast ⟨A', h⟩
          rw [pairing_right_zero s hndAC hAr hCr]
          simp
    · -- the new letter lies in the right word
      have hxA : x ∉ A := fun h => disj_of_nodup hndAC x h hxC
      have hAl : ∀ A', A ≠ x :: A' := fun A' h => hxA (by rw [h]; exact List.mem_cons_self)
      have hAr : ∀ A', A ≠ A' ++ [x] := fun A' h => hxA (by rw [h]; simp)
      by_cases hhead : ∃ C', C = x :: C'
      · obtain ⟨C', rfl⟩ := hhead
        have hperm' : (A ++ C').Perm (xs ++ [c]) := by
          have h2 := (List.perm_middle (a := x) (l₁ := A) (l₂ := C')).symm.trans hperm2
          exact (List.perm_cons x).mp h2
        by_cases hC' : C' = []
        · subst hC'
          -- the cancelling boundary case `C = [x]`
          have hl := pairing_left_right s hndAC (Dq (phase s) c xs)
          have hr := pairing_right_right (C' := []) s (by simpa using hndAC) (Dq (phase s) c xs)
          simp only [List.nil_append] at hr
          rw [hl, hr, braidPairing_nil_right, phase_word]
          have hAp : A.Perm (xs ++ [c]) := by simpa using hperm'
          rw [(hAp.map (DiskPeriodBG.sp s x)).sum_eq]
          ring
        · have hCr : ∀ C'', x :: C' ≠ C'' ++ [x] := fun C'' =>
            cons_ne_snoc (List.nodup_append.mp hndAC).2.1 hC'
          rw [pairing_left_right s hndAC, ih A C' hnd' hperm' hc hC',
            pairing_right_zero s hndAC hAr hCr]
          simp
      · have hCl : ∀ C', C ≠ x :: C' := fun C' h => hhead ⟨C', h⟩
        rw [pairing_left_zero s hndAC hAl hCl, zero_sub]
        by_cases hlast : ∃ C', C = C' ++ [x]
        · obtain ⟨C', rfl⟩ := hlast
          have hC' : C' ≠ [] := by
            rintro rfl
            exact hCl [] rfl
          have hperm' : (A ++ C').Perm (xs ++ [c]) := by
            have h1 : (A ++ (C' ++ [x])).Perm (x :: (A ++ C')) := by
              rw [← List.append_assoc]
              exact List.perm_append_comm
            exact (List.perm_cons x).mp (h1.symm.trans hperm2)
          rw [pairing_right_right s hndAC, ih A C' hnd' hperm' hc hC']
          simp
        · have hCr : ∀ C', C ≠ C' ++ [x] := fun C' h => hlast ⟨C', h⟩
          rw [pairing_right_zero s hndAC hAr hCr]
          simp

omit [CharZero K] in
theorem braidPairing_list_sum (s : ℕ → ℕ → K) (A C : List ℕ) {ι : Type*}
    (F : ι → WordPoly (R4 K) ℕ) :
    ∀ xs : List ι, braidPairing s A C ((xs.map F).sum) = (xs.map fun x => braidPairing s A C (F x)).sum
  | [] => by simp [braidPairing_zero]
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, braidPairing_add, braidPairing_list_sum s A C F xs]
    simp

end

/-! ### B. The two-block relation of the actual BG numerator pair -/

section

variable {K : Type*} [Field K] [CharZero K]

open BraidedPhaseDictionary111 (phase)

/-- **Two-block braided shuffle relation of the actual 029 BG pair (in `R3`).** For a
proper-regular zero-root second word `Bw ~ L` and any two non-empty words `A`, `C` with
`A ++ C ~ L`: `Σ_{w ∈ shuffles A C} q3(X_A w) (N₀(w|Bw) − z² N₂(w|Bw)/6) = 0`. Derived from 122's
`f = g` (`reduce_f_eq_g`, anchor := any letter of `A`) and `braidPairing_Dq`; no moment is assumed. -/
theorem bg_two_block (s : ℕ → ℕ → K) (Bw L A C : List ℕ) (hL : L.Nodup) (hBL : Bw.Perm L)
    (hproper : DiskAmputatedSine085.ProperRegular s Bw) (hroot : DiskPeriodBG.sA s Bw = 0)
    (hA : A ≠ []) (hC : C ≠ []) (hAC : (A ++ C).Perm L) :
    ((shuffles A C).map fun w => q3 K (crossExp s A w) *
      (const3 K (DiskPeriodBG.numer s w Bw).1 -
        z3 K ^ 2 * const3 K ((DiskPeriodBG.numer s w Bw).2 / 6))).sum = 0 := by
  obtain ⟨c, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  have hcA : c ∈ c :: A' := List.mem_cons_self
  have hc : c ∈ L := hAC.subset (List.mem_append_left _ hcA)
  let f : List ℕ → R4 K := DiskAmputatedWard110.actualF s Bw
  have hreg := ActualBGGKK122.regular_erased_of_proper_perm s c Bw L hBL hc hproper
  have hfg := ActualBGGKK122.reduce_f_eq_g s c f L hL hc hreg
    (fun i _ _ W _ => ActualBGGKK122.actual_BG_two_sign_Ward s Bw hproper hroot i W)
  have hzero : braidPairing s (c :: A') C (BraidedExtension101.g (phase s) c f L) = 0 := by
    unfold BraidedExtension101.g BraidedExtension101.extension
    rw [braidPairing_list_sum]
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
    have hσp : σ.Perm (L.erase c) := List.mem_permutations'.mp hσ
    have hσL : (σ ++ [c]).Perm L :=
      (List.perm_append_comm (l₁ := σ) (l₂ := [c])).trans
        ((hσp.cons c).trans (List.perm_cons_erase hc).symm)
    rw [braidPairing_smul, braidPairing_Dq s c σ (c :: A') C (hσL.nodup_iff.mpr hL)
      (hAC.trans hσL.symm) hcA hC, mul_zero]
  have hmain : ((shuffles (c :: A') C).map fun w =>
      q3 K (crossExp s (c :: A') w) * reduce K (f w)) =
      (shuffles (c :: A') C).map fun w =>
        reduce K (q4 K (crossExp s (c :: A') w) * BraidedExtension101.g (phase s) c f L w) := by
    apply List.map_congr_left
    intro w hw
    have hwL : w.Perm L := (perm_of_mem_shuffles _ _ w hw).trans hAC
    rw [map_mul, reduce_q4_eq_q3, hfg w hwL]
  have hsum : ((shuffles (c :: A') C).map fun w =>
      q3 K (crossExp s (c :: A') w) * reduce K (f w)).sum = 0 := by
    rw [hmain, ← ActualBGGKK122.reduce_list_sum]
    change reduce K (braidPairing s (c :: A') C (BraidedExtension101.g (phase s) c f L)) = 0
    rw [hzero, map_zero]
  simpa only [f, ActualBGGKK122.actual_BG_reduced] using hsum

end

/-! ### C. The two-block relation of the actual Cayley pair `(numer, cayleyN2)` -/

section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem const3_add (u v : K) : const3 K (u + v) = const3 K u + const3 K v := by
  unfold const3
  rw [Polynomial.C_add, map_add]

omit [CharZero K] in
theorem const3_mul (u v : K) : const3 K (u * v) = const3 K u * const3 K v := by
  unfold const3
  rw [Polynomial.C_mul, map_mul]

omit [CharZero K] in
theorem const3_zero : const3 K 0 = 0 := by
  unfold const3
  rw [Polynomial.C_0, map_zero]

omit [CharZero K] in
/-- A `K`-linear combination of pairs `(u γ, v γ)` gives the same combination of their `R3`
representatives `q3 x (const3 u − z² const3 (v/6))`. -/
theorem lincomb_R3 {ι : Type*} (c u v : ι → K) (x : R3 K) :
    ∀ γs : List ι,
      x * (const3 K ((γs.map fun γ => c γ * u γ).sum) -
          z3 K ^ 2 * const3 K ((γs.map fun γ => c γ * v γ).sum / 6)) =
        (γs.map fun γ => const3 K (c γ) *
          (x * (const3 K (u γ) - z3 K ^ 2 * const3 K (v γ / 6)))).sum
  | [] => by simp [const3_zero]
  | γ :: γs => by
    have ih := lincomb_R3 c u v x γs
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, add_div, const3_add, const3_add, const3_mul,
      show c γ * v γ / 6 = c γ * (v γ / 6) by ring, const3_mul]
    ring

omit [CharZero K] in
theorem sum_swap {ι κ : Type*} {M : Type*} [AddCommMonoid M] (xs : List ι) (ys : List κ)
    (F : ι → κ → M) :
    (xs.map fun x => (ys.map fun y => F x y).sum).sum =
      (ys.map fun y => (xs.map fun x => F x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The second BG word `a :: γ ++ [b]` of the 156 expansion is a permutation of `H`. -/
theorem basis_word_perm (H : List ℕ) (b a : ℕ) (hnd : H.Nodup) (ha : a ∈ H) (hb : b ∈ H)
    (hab : a ≠ b) (γ : List ℕ) (hγ : γ ∈ (ActualCayleyBAS156.middle H b a).permutations') :
    (a :: γ ++ [b]).Perm H := by
  have hp : γ.Perm ((H.erase b).erase a) := List.mem_permutations'.mp hγ
  have hae : a ∈ H.erase b := (hnd.mem_erase_iff).mpr ⟨hab, ha⟩
  have hbase : (b :: a :: γ).Perm H :=
    ((hp.cons a).cons b).trans
      (((List.perm_cons_erase hae).symm.cons b).trans (List.perm_cons_erase hb).symm)
  exact (List.perm_append_comm (l₁ := a :: γ) (l₂ := [b])).trans hbase

/-- **Two-block braided shuffle relation of the actual Cayley pair (in `R3`).** Under the
hypotheses of 156 `actual_cayley_BG_expansion` (table `s = mandelstam B k P n`), for two
non-empty words `A`, `C` with `A ++ C ~ H`:
`Σ_{w ∈ shuffles A C} q3(X_A w) (numer(w) − z² cayleyN2(w)/6) = 0`. -/
theorem cayley_two_block (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ) (H : List ℕ)
    (b a : ℕ) (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : DiskPeriodBG.sA (DiskSource.mandelstam B k P n) H = 0)
    (A C : List ℕ) (hA : A ≠ []) (hC : C ≠ []) (hAC : (A ++ C).Perm H) :
    ((shuffles A C).map fun w => q3 K (crossExp (DiskSource.mandelstam B k P n) A w) *
      (const3 K (CayleyTrees.numer B (w.map k)) -
        z3 K ^ 2 * const3 K
          (FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) H b a w / 6))).sum
      = 0 := by
  set s := DiskSource.mandelstam B k P n with hs
  set G := (ActualCayleyBAS156.middle H b a).permutations' with hG
  set coef := ActualCayleyBAS156.cayleyCoefficient B k s H b a with hcoef
  have hterm : ∀ w ∈ shuffles A C,
      q3 K (crossExp s A w) *
        (const3 K (CayleyTrees.numer B (w.map k)) -
          z3 K ^ 2 * const3 K (FunctionalRowDefs246.cayleyN2 B k s H b a w / 6)) =
      (G.map fun γ => const3 K (coef γ) *
        (q3 K (crossExp s A w) *
          (const3 K (DiskPeriodBG.numer s w (a :: γ ++ [b])).1 -
            z3 K ^ 2 * const3 K ((DiskPeriodBG.numer s w (a :: γ ++ [b])).2 / 6)))).sum := by
    intro w hw
    have hwH : w.Perm H := (perm_of_mem_shuffles _ _ w hw).trans hAC
    have hexp := ActualCayleyBAS156.actual_cayley_BG_expansion B k P n H b a hsymm hnd h3 ho
      hb ha hab hhard hnull hprop hodd hregular hroot w hwH
    rw [hexp]
    unfold ActualCayleyBAS156.bgCombination FunctionalRowDefs246.cayleyN2
    exact lincomb_R3 coef (fun γ => (DiskPeriodBG.numer s w (a :: γ ++ [b])).1)
      (fun γ => (DiskPeriodBG.numer s w (a :: γ ++ [b])).2) _ G
  rw [List.map_congr_left hterm, sum_swap]
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hr
  have hBw : (a :: γ ++ [b]).Perm H := basis_word_perm H b a hnd ha hb hab γ hγ
  have hprop' : DiskAmputatedSine085.ProperRegular s (a :: γ ++ [b]) :=
    ActualPeriodReconstruction137.proper_regular_perm s hBw.symm hregular
  have hroot' : DiskPeriodBG.sA s (a :: γ ++ [b]) = 0 := by
    rw [DiskLeadingDuality.sA_perm s hBw, hroot]
  have h0 := bg_two_block s (a :: γ ++ [b]) H A C hnd hBw hprop' hroot' hA hC hAC
  rw [List.sum_map_mul_left, h0, mul_zero]

end

/-! ### D. Coefficient extraction -/

section

variable {K : Type*} [Field K] [CharZero K]

open Polynomial

omit [CharZero K] in
theorem coeff_zero_phaseActualPoly (p u v : K) :
    (ActualBGGKK122.phaseActualPoly p u v).coeff 0 = u := by
  rw [ActualBGGKK122.phaseActualPoly, Polynomial.mul_coeff_zero]
  simp [q3Poly, ActualBGGKK122.actualPoly]

omit [CharZero K] in
theorem coeff_list_sum {α : Type*} (i : ℕ) (xs : List α) (F : α → K[X]) :
    ((xs.map F).sum).coeff i = (xs.map fun x => (F x).coeff i).sum := by
  induction xs with
  | nil => simp
  | cons x ys ih => simp [ih]

/-- **The three coefficients of a vanishing `R3` braided sum.** If
`Σ_w q3(x w) (const3 (u w) − z² const3 (v w / 6)) = 0` in `R3`, then `Σ u = 0`, `Σ x u = 0` and
`Σ v = 3 Σ x² u`. -/
theorem two_block_coefficients {α : Type*} (S : List α) (x u v : α → K)
    (h : (S.map fun w => q3 K (x w) * (const3 K (u w) - z3 K ^ 2 * const3 K (v w / 6))).sum = 0) :
    (S.map u).sum = 0 ∧ (S.map fun w => x w * u w).sum = 0 ∧
      (S.map v).sum = 3 * (S.map fun w => x w ^ 2 * u w).sum := by
  set Q : K[X] := (S.map fun w => ActualBGGKK122.phaseActualPoly (x w) (u w) (v w)).sum with hQ
  have hmk : (Ideal.Quotient.mk (I3 K)) Q = 0 := by
    rw [hQ, ActualBGGKK122.map_poly_list_sum]
    simp only [ActualBGGKK122.map_phaseActualPoly]
    exact h
  have hd : (Polynomial.X : K[X]) ^ 3 ∣ Q :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have hc : ∀ i < 3, Q.coeff i = 0 := fun i hi => (Polynomial.X_pow_dvd_iff.mp hd) i hi
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  rw [hQ, coeff_list_sum] at h0 h1 h2
  simp only [coeff_zero_phaseActualPoly] at h0
  simp only [ActualGKKFirstMoment246.coeff_one_phase_actual] at h1
  simp only [ActualBGGKK122.coeff_two_phaseActualPoly] at h2
  refine ⟨h0, h1, ?_⟩
  have e1 : ∀ T : List α, (T.map fun w => x w ^ 2 * u w / 2 - v w / 6).sum =
      (3 * (T.map fun w => x w ^ 2 * u w).sum - (T.map v).sum) / 6 := by
    intro T
    induction T with
    | nil => simp
    | cons w T ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [e1] at h2
  have h6 : (6 : K) ≠ 0 := by norm_num
  have h2' := (div_eq_zero_iff.mp h2).resolve_right h6
  linear_combination -h2'

end

/-! ### E. AG1 and AG2: the two-sided split moments of 232 -/

section

open HardRowIdentities232 (lowerPart upperPart firstMoment secondMoment)

theorem mem_icp {σ U : List ℕ} {p : ℕ × ℕ} (h : p ∈ invertedCrossPairs σ U) :
    p.1 ∈ σ ∧ p.2 ∈ σ := by
  induction σ with
  | nil => simp [invertedCrossPairs] at h
  | cons x xs ih =>
    simp only [invertedCrossPairs, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with hx
      · simp at h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem x (List.mem_filter.mp hy).1⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2⟩

theorem mem_lowerPart {T : List ℕ} {l x : ℕ} (h : x ∈ lowerPart T l) :
    x ∈ lowerBlock l ∧ x ∈ T := by
  unfold lowerPart at h
  simpa using h

theorem mem_upperPart {n l x : ℕ} {T : List ℕ} (h : x ∈ upperPart n T l) :
    x ∈ upperBlock n l ∧ x ∈ T := by
  unfold upperPart at h
  simpa using h

/-- The labels of a block that is covered by a two-sided split are hard labels. -/
theorem hard_of_split {n l : ℕ} {T : List ℕ} (hV : upperPart n T l ≠ [])
    (hperm : (lowerPart T l ++ upperPart n T l).Perm T) : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2 := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hV
  have hjb := (CanonicalRowSupport132.mem_upperBlock_iff n l j).mp (mem_upperPart hj).1
  intro i hi
  rcases List.mem_append.mp (hperm.symm.subset hi) with h | h
  · have := (CanonicalRowSupport132.mem_lowerBlock_iff l i).mp (mem_lowerPart h).1
    omega
  · have := (CanonicalRowSupport132.mem_upperBlock_iff n l i).mp (mem_upperPart h).1
    omega

/-- On the letters of a two-sided shuffle word, membership in the lower part and in the lower
block agree. -/
theorem lower_iff_of_mem_shuffles {n l : ℕ} {T σ : List ℕ}
    (hσ : σ ∈ shuffles (lowerPart T l) (upperPart n T l)) :
    ∀ y ∈ σ, y ∈ lowerPart T l ↔ y ∈ lowerBlock l := by
  intro y hy
  have hy' := (perm_of_mem_shuffles _ _ σ hσ).subset hy
  constructor
  · intro h
    exact (mem_lowerPart h).1
  · intro h
    rcases List.mem_append.mp hy' with h' | h'
    · exact h'
    · exact absurd (mem_upperPart h').1 (CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l y h)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem mandelstam_hard (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) {n i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n - 2) (hj : 1 ≤ j ∧ j ≤ n - 2) :
    DiskSource.mandelstam B k P n i j = 2 * B (k i) (k j) := by
  unfold DiskSource.mandelstam DiskSource.endpointLegN
  rw [ite_eq_left hi, ite_eq_left hj]

/-- **Two-sided split moments of the actual Cayley numerators (mandelstam table).** For an odd
duplicate-free on-shell null block `T` with non-vanishing proper sub-channels (`hfull`), and a
two-sided covering split `(lowerPart T l, upperPart n T l)` at the label `l`: the zeroth moment
vanishes, 232's first moment vanishes, and `Σ_Sh cayleyN2 = 3 · secondMoment`. -/
theorem cayley_split_moments (n : ℕ) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hodd : T.length % 2 = 1)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (l : ℕ) (hU : lowerPart T l ≠ []) (hV : upperPart n T l ≠ [])
    (hperm : (lowerPart T l ++ upperPart n T l).Perm T) :
    ((shuffles (lowerPart T l) (upperPart n T l)).map fun σ =>
        CayleyTrees.numer B (σ.map k)).sum = 0 ∧
      firstMoment n (DiskSource.mandelstam B k P n) B k T l = 0 ∧
      ((shuffles (lowerPart T l) (upperPart n T l)).map
          (FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) T b a)).sum =
        3 * secondMoment n (DiskSource.mandelstam B k P n) B k T l := by
  set s := DiskSource.mandelstam B k P n with hs
  have hTb := hard_of_split hV hperm
  have hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j) := fun i hi j hj =>
    mandelstam_hard B k P (hTb i hi) (hTb j hj)
  have h3 : 3 ≤ T.length := by
    have h1 := List.length_pos_of_ne_nil hU
    have h2 := List.length_pos_of_ne_nil hV
    have := hperm.length_eq
    rw [List.length_append] at this
    omega
  have hroot : DiskPeriodBG.sA s T = 0 := by
    rw [← HardRowIdentities232.prop_eq_sA B hsymm k s T hnull hsk]
    exact hshell
  have hregular : DiskAmputatedSine085.ProperRegular s T := by
    intro U hU hlt W hW h2
    have hWT : W.Sublist T := hW.trans hU
    rw [← HardRowIdentities232.prop_eq_sA B hsymm k s W (fun i hi => hnull i (hWT.subset hi))
      (fun i hi j hj => hsk i (hWT.subset hi) j (hWT.subset hj))]
    exact hfull W hWT.subperm h2 (lt_of_le_of_lt hW.length_le hlt)
  have hoddV := HardRowIdentities232.regV_of_reg B k T fun U hU h3 hlt _ =>
    hfull U hU (by omega) hlt
  have h2b := cayley_two_block B k P n T b a hsymm hT h3 hodd hb ha hab hTb hnull hshell hoddV
    hregular hroot (lowerPart T l) (upperPart n T l) hU hV hperm
  obtain ⟨h0, h1, h2⟩ := two_block_coefficients _ (fun w => crossExp s (lowerPart T l) w)
    (fun w => CayleyTrees.numer B (w.map k))
    (fun w => FunctionalRowDefs246.cayleyN2 B k s T b a w) h2b
  have hx : ∀ σ ∈ shuffles (lowerPart T l) (upperPart n T l),
      crossExp s (lowerPart T l) σ =
        ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum :=
    fun σ hσ => crossExp_congr s (lower_iff_of_mem_shuffles hσ)
  refine ⟨h0, ?_, ?_⟩
  · unfold firstMoment
    rw [← h1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro σ hσ
    rw [hx σ hσ]
  · unfold secondMoment
    rw [h2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro σ hσ
    rw [hx σ hσ]

/-- **AG1 (232's open obligation O1).** For every split label `l` whose two parts are non-empty
and cover `T`, 232's first moment vanishes. Hypotheses: those of 232 `firstMoment_left_single`
with `hreg` strengthened to `hfull` (every proper sub-block with at least two labels has a
non-zero propagator; this is the regularity 156 `ProperRegular` needs). Even blocks are trivial. -/
theorem firstMoment_zero (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (l : ℕ) (hU : lowerPart T l ≠ []) (hV : upperPart n T l ≠ [])
    (hperm : (lowerPart T l ++ upperPart n T l).Perm T) :
    firstMoment n s B k T l = 0 := by
  by_cases hev : T.length % 2 = 0
  · unfold firstMoment
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    rw [CayleyTrees.numer_of_even B (by
      rw [List.length_map, ((perm_of_mem_shuffles _ _ σ hσ).trans hperm).length_eq]
      exact hev), mul_zero]
  · have hodd : T.length % 2 = 1 := by omega
    obtain ⟨a, A', hA'⟩ := List.exists_cons_of_ne_nil hU
    obtain ⟨b, C', hC'⟩ := List.exists_cons_of_ne_nil hV
    have haL : a ∈ lowerPart T l := by rw [hA']; exact List.mem_cons_self
    have hbU : b ∈ upperPart n T l := by rw [hC']; exact List.mem_cons_self
    have ha : a ∈ T := (mem_lowerPart haL).2
    have hb : b ∈ T := (mem_upperPart hbU).2
    have hab : a ≠ b := by
      rintro rfl
      exact CanonicalRowSupport132.lowerBlock_disjoint_upperBlock n l a (mem_lowerPart haL).1
        (mem_upperPart hbU).1
    have hmom := (cayley_split_moments n B k 0 hsymm T hT hodd hnull hshell hfull a b ha hb hab
      l hU hV hperm).2.1
    have hTb := hard_of_split hV hperm
    have hsk0 : ∀ i ∈ T, ∀ j ∈ T, DiskSource.mandelstam B k (0 : V) n i j = 2 * B (k i) (k j) :=
      fun i hi j hj => mandelstam_hard B k 0 (hTb i hi) (hTb j hj)
    rw [← hmom]
    unfold firstMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro σ hσ
    congr 2
    apply List.map_congr_left
    intro p hp
    have hσT : ∀ y ∈ σ, y ∈ T := fun y hy => ((perm_of_mem_shuffles _ _ σ hσ).trans hperm).subset hy
    obtain ⟨hp1, hp2⟩ := mem_icp hp
    rw [HardRowIdentities232.sp_eq_of_mem hsymm hsk (hσT _ hp1) (hσT _ hp2),
      HardRowIdentities232.sp_eq_of_mem hsymm hsk0 (hσT _ hp1) (hσT _ hp2)]

/-- **AG2 (two-block corrected second moment).** For the actual Cayley numerators with the 156
coefficients (`cayleyN2`, any admissible anchors `a ≠ b ∈ T`, table `mandelstam B k P n`), at every
two-sided covering split: `Σ_{σ ∈ Sh} cayleyN2 σ = 3 · secondMoment`. -/
theorem cayleyN2_shuffle_sum (n : ℕ) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hodd : T.length % 2 = 1)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (l : ℕ) (hU : lowerPart T l ≠ []) (hV : upperPart n T l ≠ [])
    (hperm : (lowerPart T l ++ upperPart n T l).Perm T) :
    ((shuffles (lowerPart T l) (upperPart n T l)).map
        (FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) T b a)).sum =
      3 * secondMoment n (DiskSource.mandelstam B k P n) B k T l :=
  (cayley_split_moments n B k P hsymm T hT hodd hnull hshell hfull a b ha hb hab l hU hV
    hperm).2.2

end

/-! ### F. AG1 corollaries: 232 N4 with `blockConstant` without the first-moment hypothesis -/

section

open HardRowIdentities232 (CyclicBlock lowerPart upperPart firstMoment secondMoment blockConstant)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem hreg_of_hfull (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (T : List ℕ)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0) :
    ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → CayleyTrees.prop B (U.map k) ≠ 0 :=
  fun U hU h3 hlt _ => hfull U hU (by omega) hlt

/-- **232 N4 with `blockConstant`, unconditionally (column level).** 232
`hardCutRow_zero_block` with its first-moment premise `hM1` discharged by `firstMoment_zero`. -/
theorem hardCutRow_zero_block_full (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * CayleyTrees.numer B (σ.map k) +
        blockConstant n s B k T * K1row n s (L ++ σ ++ R)).sum = 0 :=
  HardRowIdentities232.hardCutRow_zero_block n s B k hsymm T hT hnc hnull hshell
    (hreg_of_hfull B k T hfull)
    (fun l _ hU hV hperm => firstMoment_zero n s B k hsymm T hT hnull hshell hfull hsk l hU hV hperm)
    L R

/-- **232 N4 with `blockConstant`, unconditionally (word level).** 232
`hardCutRow_zero_block_word` with `hM1` discharged. -/
theorem hardCutRow_zero_block_word_full (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup)
    (hnc : ¬ CyclicBlock n T) (hT1 : n - 1 ∉ T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (hsk : ∀ i ∈ T, ∀ j ∈ T, s i j = 2 * B (k i) (k j))
    (L₁ R₁ : List ℕ) :
    (T.permutations'.map fun τ =>
      (((columns n).filter fun r => decide (1 :: r ++ [n - 1] = L₁ ++ τ ++ R₁)).map
        fun r => 6 * K3row n s r * CayleyTrees.numer B (τ.map k) +
          blockConstant n s B k T * K1row n s r).sum).sum = 0 :=
  HardRowIdentities232.hardCutRow_zero_block_word n s B k hsymm T hT hnc hT1 hnull hshell
    (hreg_of_hfull B k T hfull)
    (fun l _ hU hV hperm => firstMoment_zero n s B k hsymm T hT hnull hshell hfull hsk l hU hV hperm)
    L₁ R₁

end

section

open HardRowIdentities232 (CyclicBlock lowerPart upperPart firstMoment secondMoment blockConstant)
open HardCutResidueFormula229 (k0 s0)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- `hfull` at the 229 endpoint from 223 `HardGenericExcept` (every hard sub-channel `T' ≠ T`
with `2 ≤ |T'| < n − 2` is off shell); variant of 242 `hardReg_of_hard` with even sizes. -/
theorem hardFull_of_hard (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (T : List ℕ) (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset) :
    ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop (Matrix.toBilin' G) (U.map (k0 q Q n)) ≠ 0 := by
  have hTle : T.length ≤ n - 2 := by
    rw [← List.toFinset_card_of_nodup hTnd]
    calc T.toFinset.card ≤ (Finset.Icc 1 (n - 2)).card :=
          Finset.card_le_card fun i hi => by
            rw [List.mem_toFinset] at hi
            exact Finset.mem_Icc.mpr (hTb i hi)
      _ = n - 2 := by simp
  intro U hU h2 hlt
  obtain ⟨U', hp, hs⟩ := hU
  have hUnd : U.Nodup := hp.nodup_iff.mp (hTnd.sublist hs)
  have hUb : ∀ i ∈ U, 1 ≤ i ∧ i ≤ n - 2 := fun i hi => hTb i (hs.subset (hp.symm.subset hi))
  have hne : U.toFinset ≠ T.toFinset := by
    intro h
    have := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hUnd, List.toFinset_card_of_nodup hTnd] at this
    omega
  have hB := HardChannelSimplePole223.hard_except_list_ne_zero _ _ n _ hhard hUnd hUb
    h2 (by omega) hne
  have hmap : U.map (k0 q Q n) = U.map fun i => atZero (q i) :=
    List.map_congr_left fun i hi => HardRowIdentities232.k0_hard q Q (hUb i hi).1 (hUb i hi).2
  rw [HardRowDictionary242.prop_map_k0_eq, hmap]
  exact hB

omit [CharZero K] in
/-- The 229 endpoint table is the `mandelstam` table of the endpoint legs `k0` with parent
`atZero Q` (both legs are `atZero (q i)` on hard labels and `½ atZero Q` at `n − 1`, `n`). -/
theorem s0_eq_mandelstam (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) :
    s0 G q Q n = DiskSource.mandelstam (Matrix.toBilin' G) (k0 q Q n) (atZero Q) n := by
  have hleg : ∀ i, DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n i =
      DiskSource.endpointLegN K (k0 q Q n) (atZero Q) n i := by
    intro i
    unfold DiskSource.endpointLegN
    by_cases h : 1 ≤ i ∧ i ≤ n - 2
    · rw [ite_eq_left h, ite_eq_left h, HardRowIdentities232.k0_hard q Q h.1 h.2]
    · rw [ite_eq_right h, ite_eq_right h]
  funext i j
  unfold s0 DiskSource.mandelstam
  rw [hleg i, hleg j]

/-- **AG1 at the 229 endpoint (the `hM1` shape of 242).** Under the endpoint hypotheses of 242
(no further genericity: `hfull` comes from `HardGenericExcept`, the dictionary from 232 `s0_eq`),
232's first moment vanishes at every hard label with a two-sided covering split. -/
theorem firstMoment_zero_endpoint (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0) :
    ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T →
        firstMoment n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T l = 0 :=
  fun l _ hU hV hperm => firstMoment_zero n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) hsymm T
    hTnd (HardRowDictionary242.null_k0 G q Q n T hTb hKnull) hTcut
    (hardFull_of_hard G q Q n T hTnd hTb hhard)
    (fun i _ j _ => HardRowIdentities232.s0_eq G q Q n i j) l hU hV hperm

/-- **N4 with the `blockConstant` of 232 on every contracted word, unconditionally.** 242
`hardCutRowZero_of_232_block` with its first-moment hypothesis discharged. -/
theorem hardCutRowZero_block_endpoint (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) :
    ∀ c ∈ HardCutRowReduction234.cwords n T,
      HardCutRowReduction234.HardCutRowZero G q Q n T
        (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c :=
  HardRowDictionary242.hardCutRowZero_of_232_block G q Q n hn4 T hTnd hTb hsymm hKnull hhard hTcut
    hnc (firstMoment_zero_endpoint G q Q n T hTnd hTb hsymm hKnull hhard hTcut)

/-- **D2 modulo N2(b) alone, with the `blockConstant` of 232.** 242
`nonCyclicCutVanishing_of_N2b_firstMoment` with its first-moment hypothesis discharged: the 229
`NonCyclicCutVanishing` follows from the 234 `TDomainFactorisation` with `b = blockConstant`
(N2(b), open; its constant-diagonal form is not instantiable for `|T| ≥ 5`, see the 246 notes). -/
theorem nonCyclicCutVanishing_of_N2b_blockConstant (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hT3 : 3 ≤ T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T)
    (hfac : ∀ c ∈ HardCutRowReduction234.cwords n T, HardCutRowReduction234.TDomainFactorisation
      G q Q n T (blockConstant n (s0 G q Q n) (Matrix.toBilin' G) (k0 q Q n) T) c) :
    HardCutResidueFormula229.NonCyclicCutVanishing G q Q n T :=
  HardRowDictionary242.nonCyclicCutVanishing_of_N2b_firstMoment G q Q n hn4 T hTnd hTb hTodd hT3
    hsymm hKnull hhard hTcut hnc (firstMoment_zero_endpoint G q Q n T hTnd hTb hsymm hKnull hhard
      hTcut) hfac

end

section

open HardCutResidueFormula229 (k0 s0)
open HardCutRowReduction234 (cwords TDomainFactorisation OffDomainRowZero HardLeadingRowZero
  HardCutRowZero)
open ShiftRootClassification230 (SpuriousClass)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **The residual `hrows` of 245 with the block constant of 232, first-moment premise
discharged.** 245 `hrows_at_shift_of_N2b_firstMoment` without `hM1`: at a separated root of the
031 shift where a spurious class `T` is on shell, the four 234 row `Prop`s with
`bT = blockConstant` follow from N2(b) with that constant alone (N2(b) remains open). -/
theorem hrows_at_shift_of_N2b_blockConstant (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (hNe : Even N)
    (hG : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ o, Matrix.toBilin' G (p o) (p o) = 0) (b : K)
    (hsep : ShiftRootClassification230.RootSeparated G p a b)
    (T : Finset ℕ) (hsp : SpuriousClass N T)
    (hm : ShiftRootClassification230.hardMass G p a b T = 0)
    (L : List ℕ) (hLnd : L.Nodup) (hLT : L.toFinset = T)
    (hfac : ∀ c ∈ cwords (N + 2) L,
      TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
        (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
        (HardRowIdentities232.blockConstant (N + 2)
          (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
          (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
            (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c) :
    ∀ c ∈ cwords (N + 2) L,
      OffDomainRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        TDomainFactorisation G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
          (HardRowIdentities232.blockConstant (N + 2)
            (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
            (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c ∧
        HardLeadingRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L c ∧
        HardCutRowZero G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
          (SourceShiftSoft.shiftSeries p a b none) (N + 2) L
          (HardRowIdentities232.blockConstant (N + 2)
            (s0 G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) (Matrix.toBilin' G)
            (k0 (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
              (SourceShiftSoft.shiftSeries p a b none) (N + 2)) L) c := by
  have hsp' : SpuriousClass N L.toFinset := by rw [hLT]; exact hsp
  have hm' : ShiftRootClassification230.hardMass G p a b L.toFinset = 0 := by rw [hLT]; exact hm
  obtain ⟨-, hTb, -, -⟩ := HardRowDictionary242.spurious_facts hLnd hsp'
  refine ThreeLetterClosure245.hrows_at_shift_of_N2b_firstMoment G p a hNe hG hnull b hsep T hsp hm
    L hLnd hLT ?_ hfac
  exact firstMoment_zero_endpoint G (DiskShiftFamily.kOf (SourceShiftSoft.shiftSeries p a b))
    (SourceShiftSoft.shiftSeries p a b none) (N + 2) L hLnd hTb hG
    (ShiftRootRegularity228.shift_hKnull G p a hnull b)
    (ShiftRootClassification230.hardGenericExcept_of_separated G p a b hsep _
      (ShiftRootClassification230.hardRange_of_class hsp'.1) hm').1
    (ThreeLetterClosure245.hTcut_of_hardMass G p a b hLnd hTb hm')

end

/-! ### G. AG3: the functional hard cut row (N4) -/

section

open HardRowIdentities232 (CyclicBlock lowerPart upperPart firstMoment secondMoment)

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The moment expansion of 232 `moment_expand` with a functional diagonal `g`. -/
theorem moment_expand_fun {α : Type*} (S : List α) (num x g : α → K) (η q Z : K) :
    (S.map fun σ => 6 * (η * (-q * (Z + x σ) ^ 2 / 2 - q ^ 3 / 6)) * num σ + g σ * (η * q)).sum =
      -3 * η * q * (Z ^ 2 * (S.map num).sum + 2 * Z * (S.map fun σ => x σ * num σ).sum +
        (S.map fun σ => x σ ^ 2 * num σ).sum) - η * q ^ 3 * (S.map num).sum +
        η * q * (S.map g).sum := by
  induction S with
  | nil => simp
  | cons σ S ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- **Functional N4 at one column label (reduction).** The 232 `hardCutRow_zero_general` with the
constant `cutConstant` replaced by an arbitrary diagonal function `g` of the filling: the cut-row
block sum at a column ending in `l` vanishes provided the first moment vanishes (`hM1`) and
`Σ_Sh g = 3 · secondMoment` (`hM2`) at `l`. Both premises are discharged for the actual Cayley
numerators and `g = cayleyN2` in `hardCutRow_zero_cayleyN2`. -/
theorem hardCutRow_zero_fun_general (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K)
    (k : ℕ → V) (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup)
    (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → CayleyTrees.prop B (U.map k) ≠ 0)
    (g : List ℕ → K) (L R' : List ℕ) (l : ℕ)
    (hM1 : l ∈ hardLabels n → lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T → firstMoment n s B k T l = 0)
    (hM2 : l ∈ hardLabels n → lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T →
        ((shuffles (lowerPart T l) (upperPart n T l)).map g).sum =
          3 * secondMoment n s B k T l) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ (R' ++ [l])) * CayleyTrees.numer B (σ.map k) +
        g σ * K1row n s (L ++ σ ++ (R' ++ [l]))).sum = 0 := by
  have hw : ∀ σ : List ℕ, L ++ σ ++ (R' ++ [l]) = (L ++ σ ++ R') ++ [l] := fun σ => by
    simp only [List.append_assoc]
  rw [show (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ (R' ++ [l])) * CayleyTrees.numer B (σ.map k) +
        g σ * K1row n s (L ++ σ ++ (R' ++ [l]))) =
      T.permutations'.map fun σ =>
        if l ∈ hardLabels n ∧ L ++ σ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l) then
          6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
            q n s l ^ 3 / 6)) * CayleyTrees.numer B (σ.map k) +
            g σ * ((eta n l : K) * q n s l)
        else 0 from List.map_congr_left fun σ _ => by
      rw [hw, HardRowIdentities232.K1row_snoc, HardRowIdentities232.K3row_snoc]
      split_ifs <;> ring]
  by_cases hl : l ∈ hardLabels n
  · simp only [hl, true_and]
    by_cases hex : ∃ σ₀, σ₀.Perm T ∧
        L ++ σ₀ ++ R' ∈ shuffles (lowerBlock l) (upperBlock n l)
    · obtain ⟨σ₀, hσ₀, h₀⟩ := hex
      obtain ⟨U₀, U₁, U₂, V₀, V₁, V₂, hlo, hup, hL, hσ, hR⟩ := HardRowIdentities232.block_split h₀
      obtain ⟨hf1, hf2⟩ := HardRowIdentities232.block_parts (HardRowIdentities232.blocks_nodup n l)
        h₀ hσ₀ hlo hup hL hσ hR
      rw [HardRowIdentities232.sum_block hT (HardRowIdentities232.blocks_nodup n l) h₀ hσ₀ hlo hup
        hL hσ hR
        (fun σ => 6 * ((eta n l : K) * (-(q n s l) * E n s l (L ++ σ ++ R' ++ [l]) ^ 2 / 2 -
            q n s l ^ 3 / 6)) * CayleyTrees.numer B (σ.map k) +
            g σ * ((eta n l : K) * q n s l))]
      have hUV : (U₁ ++ V₁).Perm T :=
        (HardRowIdentities232.isListShuffle_perm hσ).symm.trans hσ₀
      have hU1 : U₁ ≠ [] := fun h =>
        hnc (HardRowIdentities232.cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inl h))
      have hV1 : V₁ ≠ [] := fun h =>
        hnc (HardRowIdentities232.cyclic_of_empty_side hl hlo hup hσ hσ₀ (Or.inr h))
      have hE : ∀ σ ∈ shuffles U₁ V₁, E n s l (L ++ σ ++ R' ++ [l]) =
          (E n s l (L ++ σ₀ ++ R' ++ [l]) -
            ((invertedCrossPairs σ₀ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum) +
          ((invertedCrossPairs σ (lowerBlock l)).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
        intro σ hσm
        have hσT : σ.Perm T := (perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV
        have hmem := (HardRowIdentities232.block_iff (HardRowIdentities232.blocks_nodup n l) h₀
          hσ₀ hlo hup hL hσ hR σ hσT).mpr hσm
        have := HardRowIdentities232.E_shift n l s hl hmem h₀ (hσT.trans hσ₀.symm)
        linear_combination this
      rw [List.map_congr_left fun σ hσm => by rw [hE σ hσm], moment_expand_fun]
      have hzero : ((shuffles U₁ V₁).map fun σ => CayleyTrees.numer B (σ.map k)).sum = 0 := by
        by_cases hev : T.length % 2 = 0
        · apply List.sum_eq_zero
          intro x hx
          obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hx
          apply CayleyTrees.numer_of_even
          rw [List.length_map, ((perm_of_mem_shuffles U₁ V₁ σ hσm).trans hUV).length_eq]
          exact hev
        · have h2 : 2 ≤ T.length := by
            rw [← hUV.length_eq, List.length_append]
            have := List.length_pos_of_ne_nil hU1
            have := List.length_pos_of_ne_nil hV1
            omega
          exact ActualCayleyPrimitive153.numerator_shuffle_zero_nat B k hsymm T hT
            (by omega) (by omega) hnull hshell hreg U₁ V₁ hU1 hV1 hUV
      have hU1' : lowerPart T l ≠ [] := by
        rw [HardRowIdentities232.lowerPart, hf1]
        exact hU1
      have hV1' : upperPart n T l ≠ [] := by
        rw [HardRowIdentities232.upperPart, hf2]
        exact hV1
      have hUV' : (lowerPart T l ++ upperPart n T l).Perm T := by
        rw [HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1, hf2]
        exact hUV
      have hm1 := hM1 hl hU1' hV1' hUV'
      have hm2 := hM2 hl hU1' hV1' hUV'
      simp only [firstMoment, HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1,
        hf2] at hm1
      simp only [secondMoment, HardRowIdentities232.lowerPart, HardRowIdentities232.upperPart, hf1,
        hf2] at hm2
      rw [hzero, hm1, hm2]
      ring
    · apply List.sum_eq_zero
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      rw [ite_eq_right_iff]
      exact fun h => absurd ⟨σ, List.mem_permutations'.mp hσ, h⟩ hex
  · simp [hl]

/-- **Functional N4 at every column (reduction).** For every column position `L ++ σ ++ R` of a
non-cyclic block, the functional cut-row block sum vanishes provided `hM1` and `hM2` hold at every
hard label with a two-sided covering split. -/
theorem hardCutRow_zero_fun (n : ℕ) (s : ℕ → ℕ → K) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hreg : ∀ U : List ℕ, U.Subperm T → 3 ≤ U.length → U.length < T.length →
      U.length % 2 = 1 → CayleyTrees.prop B (U.map k) ≠ 0)
    (g : List ℕ → K)
    (hM1 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T → firstMoment n s B k T l = 0)
    (hM2 : ∀ l ∈ hardLabels n, lowerPart T l ≠ [] → upperPart n T l ≠ [] →
      (lowerPart T l ++ upperPart n T l).Perm T →
        ((shuffles (lowerPart T l) (upperPart n T l)).map g).sum =
          3 * secondMoment n s B k T l)
    (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n s (L ++ σ ++ R) * CayleyTrees.numer B (σ.map k) +
        g σ * K1row n s (L ++ σ ++ R)).sum = 0 := by
  rcases List.eq_nil_or_concat R with rfl | ⟨R', l, rfl⟩
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    have hσT := List.mem_permutations'.mp hσ
    have hσne : σ ≠ [] := by
      rintro rfl
      have hT0 := hσT.nil_eq
      subst hT0
      exact hnc (HardRowIdentities232.cyclicBlock_nil n)
    obtain ⟨h1, h3⟩ := HardRowIdentities232.rows_zero_of_no_terms n s (L ++ σ ++ []) fun _ ht =>
      hnc (HardRowIdentities232.cyclic_of_suffix_term hσne (by simpa using ht) hσT)
    rw [h1, h3]
    ring
  · simp only [List.concat_eq_append]
    exact hardCutRow_zero_fun_general n s B k hsymm T hT hnc hnull hshell hreg g L R' l (hM1 l)
      (hM2 l)

/-- **AG3, column level (unconditional).** For an odd non-cyclic on-shell null block with
non-vanishing proper sub-channels, the functional cut row with the diagonal `cayleyN2` (156
coefficients, anchors `a ≠ b ∈ T`, table `mandelstam B k P n`) vanishes at every column. -/
theorem hardCutRow_zero_cayleyN2 (n : ℕ) (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (hsymm : ∀ x y, B x y = B y x) (T : List ℕ) (hT : T.Nodup) (hodd : T.length % 2 = 1)
    (hnc : ¬ CyclicBlock n T)
    (hnull : ∀ i ∈ T, B (k i) (k i) = 0) (hshell : CayleyTrees.prop B (T.map k) = 0)
    (hfull : ∀ U : List ℕ, U.Subperm T → 2 ≤ U.length → U.length < T.length →
      CayleyTrees.prop B (U.map k) ≠ 0)
    (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (L R : List ℕ) :
    (T.permutations'.map fun σ =>
      6 * K3row n (DiskSource.mandelstam B k P n) (L ++ σ ++ R) * CayleyTrees.numer B (σ.map k) +
        FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) T b a σ *
          K1row n (DiskSource.mandelstam B k P n) (L ++ σ ++ R)).sum = 0 :=
  hardCutRow_zero_fun n _ B k hsymm T hT hnc hnull hshell (hreg_of_hfull B k T hfull) _
    (fun l _ hU hV hperm => (cayley_split_moments n B k P hsymm T hT hodd hnull hshell hfull a b
      ha hb hab l hU hV hperm).2.1)
    (fun l _ hU hV hperm => (cayley_split_moments n B k P hsymm T hT hodd hnull hshell hfull a b
      ha hb hab l hU hV hperm).2.2) L R

end

section

open HardRowIdentities232 (CyclicBlock)
open HardCutResidueFormula229 (k0 s0)
open ChiralSoftRegular (atZero)
open HardChannelSimplePole223 (HardGenericExcept)

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **AG3 (N4, functional, at the 229 endpoint).** For a non-cyclic odd block `T` under the
endpoint hypotheses of 242 and any anchors `a ≠ b ∈ T`, the 246 functional hard cut row holds on
every contracted word with the diagonal `cayleyN2 (toBilin' G) (k0 q Q n) (s0 G q Q n) T b a`. -/
theorem hardCutRowZeroFun_cayleyN2 (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∀ c ∈ HardCutRowReduction234.cwords n T,
      FunctionalRowDefs246.HardCutRowZeroFun G q Q n T
        (FunctionalRowDefs246.cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a) c := by
  intro c hc
  unfold FunctionalRowDefs246.HardCutRowZeroFun
  rcases KLTRowDictionary241.cwords_cases hn4 (HardRowDictionary242.ne_nil_of_not_cyclicBlock hnc)
      hTb hc with ⟨-, L, R, rfl, hL⟩ | ⟨h1, R, rfl, hR⟩
  · refine (KLTRowDictionary241.sum_blockPerms_interior hTnd hL fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          FunctionalRowDefs246.cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a τ *
            K1row n (s0 G q Q n) t).trans ?_
    rw [s0_eq_mandelstam]
    exact hardCutRow_zero_cayleyN2 n (Matrix.toBilin' G) (k0 q Q n) (atZero Q) hsymm T hTnd
      (Nat.odd_iff.mp hTodd) hnc (HardRowDictionary242.null_k0 G q Q n T hTb hKnull) hTcut
      (hardFull_of_hard G q Q n T hTnd hTb hhard) a b ha hb hab L R
  · refine (KLTRowDictionary241.sum_blockPerms_anchored hTnd h1 hR fun t τ =>
        6 * K3row n (s0 G q Q n) t * CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)) +
          FunctionalRowDefs246.cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a τ *
            K1row n (s0 G q Q n) t).trans ?_
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1z, h3z⟩ := HardRowDictionary242.anchored_rows_zero n (s0 G q Q n) hnc h1 R τ hτ
    rw [h1z, h3z]
    ring

/-- **AG3, reduction to the frozen candidate `blockBf`.** The same functional N4 with the 246
diagonal `blockBf` at one contracted word `c`, under the single block-local dictionary `hdict` on the
valid fillings `blockPerms n T c` (the shape proved by task AN, component 252, `hdict_blockPerms`;
the stronger shape on all `σ ~ T` is false for anchored blocks). A reduction, not a closure. -/
theorem hardCutRowZeroFun_blockBf_of_dict (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn4 : 4 ≤ n) (T : List ℕ) (hTnd : T.Nodup)
    (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2) (hTodd : Odd T.length)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hhard : HardGenericExcept (Matrix.toBilin' G) (fun i => atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (hnc : ¬ CyclicBlock n T) (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (c : List ℕ × List ℕ) (hc : c ∈ HardCutRowReduction234.cwords n T)
    (hdict : ∀ σ ∈ HardCutRowReduction234.blockPerms n T c,
      FunctionalRowDefs246.blockBf G q Q n T σ =
        FunctionalRowDefs246.cayleyN2 (Matrix.toBilin' G) (k0 q Q n) (s0 G q Q n) T b a σ) :
    FunctionalRowDefs246.HardCutRowZeroFun G q Q n T (FunctionalRowDefs246.blockBf G q Q n T) c := by
  have h := hardCutRowZeroFun_cayleyN2 G q Q n hn4 T hTnd hTb hTodd hsymm hKnull hhard hTcut hnc
    a b ha hb hab c hc
  unfold FunctionalRowDefs246.HardCutRowZeroFun at h ⊢
  rw [← h]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [hdict σ hσ]

end

/-! ### H. AG0: anchored generalized KK of the actual Cayley pair `(numer, cayleyN2)` -/

section

open Polynomial
open BraidedPhaseDictionary111 (inversionExponent)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem coeff_zero_of_quotient_eq {P Q : K[X]}
    (h : (Ideal.Quotient.mk (I3 K)) P = (Ideal.Quotient.mk (I3 K)) Q) :
    P.coeff 0 = Q.coeff 0 := by
  have hm : P - Q ∈ I3 K := Ideal.Quotient.eq.mp h
  have hd : (Polynomial.X : K[X]) ^ 3 ∣ P - Q := Ideal.mem_span_singleton.mp hm
  have hz := (Polynomial.X_pow_dvd_iff.mp hd) 0 (by omega)
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using hz

omit [CharZero K] in
/-- The `z⁰` coefficient of a finite generalized-KK row in `R3` (companion of 122
`finite_gkk_second_coefficient` and 246 `finite_gkk_first_coefficient`). -/
theorem finite_gkk_zeroth_coefficient {α : Type*} (m : ℕ) (xs : List α)
    (p u v : α → K) (u₀ v₀ : K)
    (h : const3 K u₀ - z3 K ^ 2 * const3 K (v₀ / 6) =
      (-1 : R3 K) ^ m *
        (xs.map fun x => q3 K (p x) * (const3 K (u x) - z3 K ^ 2 * const3 K (v x / 6))).sum) :
    u₀ = (-1 : K) ^ m * (xs.map u).sum := by
  let P := ActualBGGKK122.actualPoly u₀ v₀
  let Q := Polynomial.C ((-1 : K) ^ m) *
    (xs.map fun x => ActualBGGKK122.phaseActualPoly (p x) (u x) (v x)).sum
  have hq : (Ideal.Quotient.mk (I3 K)) P = (Ideal.Quotient.mk (I3 K)) Q := by
    calc (Ideal.Quotient.mk (I3 K)) P = const3 K u₀ - z3 K ^ 2 * const3 K (v₀ / 6) :=
          ActualBGGKK122.map_actualPoly u₀ v₀
      _ = _ := h
      _ = (Ideal.Quotient.mk (I3 K)) Q := by
        simp only [Q, map_mul, ActualBGGKK122.map_poly_list_sum,
          ActualBGGKK122.map_phaseActualPoly, ActualBGGKK122.map_neg_one_pow]
  have hc := coeff_zero_of_quotient_eq hq
  have hP : P.coeff 0 = u₀ := by simp [P, ActualBGGKK122.actualPoly]
  rw [hP] at hc
  rw [hc]
  simp only [Q, Polynomial.coeff_C_mul, coeff_list_sum, coeff_zero_phaseActualPoly]

variable {V : Type*} [AddCommGroup V] [Module K V]

open Classical in
/-- **AG0 in `R3`: generalized KK of the actual Cayley pair at any anchor `c ∈ H`.** Under the
hypotheses of 156 `actual_cayley_BG_expansion` (table `s = mandelstam B k P n`, anchors `a ≠ b`
of the 156 expansion), for every word `U ++ [c] ++ W ~ H`:
`numer(UcW) − z² cayleyN2(UcW)/6 = (-1)^|W| Σ_Q q3(w + inv Q) (numer(Qc) − z² cayleyN2(Qc)/6)`,
`Q` over the permutations of `H.erase c` that shuffle `U` with `W.reverse`,
`w = Σ_{x ∈ W} sp s c x`. From 122 `actual_BG_generalized_KK_explicit` for every BG column and the
156 coefficients (independent of the word). -/
theorem actual_cayley_GKK_R3 (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ) (H : List ℕ)
    (b a : ℕ) (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : DiskPeriodBG.sA (DiskSource.mandelstam B k P n) H = 0)
    (c : ℕ) (hc : c ∈ H) (U W : List ℕ) (hword : (U ++ [c] ++ W).Perm H) :
    const3 K (CayleyTrees.numer B ((U ++ [c] ++ W).map k)) -
        z3 K ^ 2 * const3 K (FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n)
          H b a (U ++ [c] ++ W) / 6) =
      (-1 : R3 K) ^ W.length *
        (((H.erase c).permutations'.filter fun R => IsListShuffle U W.reverse R).map fun R =>
          q3 K ((W.map (DiskPeriodBG.sp (DiskSource.mandelstam B k P n) c)).sum +
              inversionExponent (DiskSource.mandelstam B k P n) R U W) *
            (const3 K (CayleyTrees.numer B ((R ++ [c]).map k)) -
              z3 K ^ 2 * const3 K (FunctionalRowDefs246.cayleyN2 B k
                (DiskSource.mandelstam B k P n) H b a (R ++ [c]) / 6))).sum := by
  set s := DiskSource.mandelstam B k P n with hs
  set S := (H.erase c).permutations'.filter fun R => IsListShuffle U W.reverse R with hS
  set G := (ActualCayleyBAS156.middle H b a).permutations' with hG
  set coef := ActualCayleyBAS156.cayleyCoefficient B k s H b a with hcoef
  set w : K := (W.map (DiskPeriodBG.sp s c)).sum with hw
  let F : List ℕ → List ℕ → R3 K := fun Bw X =>
    const3 K (DiskPeriodBG.numer s X Bw).1 - z3 K ^ 2 * const3 K ((DiskPeriodBG.numer s X Bw).2 / 6)
  -- every BG column obeys the 122 generalized KK with the combined phase `q3 (w + inv)`
  have hBG : ∀ γ ∈ G, F (a :: γ ++ [b]) (U ++ [c] ++ W) =
      (-1 : R3 K) ^ W.length *
        (S.map fun R => q3 K (w + inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum := by
    intro γ hγ
    have hBw := basis_word_perm H b a hnd ha hb hab γ hγ
    have hpr : DiskAmputatedSine085.ProperRegular s (a :: γ ++ [b]) :=
      ActualPeriodReconstruction137.proper_regular_perm s hBw.symm hregular
    have hrt : DiskPeriodBG.sA s (a :: γ ++ [b]) = 0 := by
      rw [DiskLeadingDuality.sA_perm s hBw, hroot]
    have hR3 := ActualBGGKK122.actual_BG_generalized_KK_explicit s c (a :: γ ++ [b]) H U W hnd hc
      (ActualBGGKK122.regular_erased_of_proper_perm s c (a :: γ ++ [b]) H hBw hc hpr) hpr hrt hword
    have hsum : ∀ xs : List (List ℕ),
        q3 K w * (xs.map fun R => q3 K (inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum =
          (xs.map fun R => q3 K (w + inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons R Rs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih, ActualBGGKK122.q3_add]
        ring
    calc F (a :: γ ++ [b]) (U ++ [c] ++ W)
        = ((-1 : R3 K) ^ W.length * q3 K w) *
            (S.map fun R => q3 K (inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum :=
          hR3
      _ = (-1 : R3 K) ^ W.length * (q3 K w *
            (S.map fun R => q3 K (inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum) := by
          ring
      _ = _ := by rw [hsum]
  -- the Cayley pair is the 156 combination of the BG pairs on every ordering of `H`
  have hcomb : ∀ X : List ℕ, X.Perm H →
      const3 K (CayleyTrees.numer B (X.map k)) -
          z3 K ^ 2 * const3 K (FunctionalRowDefs246.cayleyN2 B k s H b a X / 6) =
        (G.map fun γ => const3 K (coef γ) * F (a :: γ ++ [b]) X).sum := by
    intro X hX
    have hexp := ActualCayleyBAS156.actual_cayley_BG_expansion B k P n H b a hsymm hnd h3 ho
      hb ha hab hhard hnull hprop hodd hregular hroot X hX
    rw [hexp]
    unfold ActualCayleyBAS156.bgCombination FunctionalRowDefs246.cayleyN2
    have h := lincomb_R3 coef (fun γ => (DiskPeriodBG.numer s X (a :: γ ++ [b])).1)
      (fun γ => (DiskPeriodBG.numer s X (a :: γ ++ [b])).2) (1 : R3 K) G
    simp only [one_mul] at h
    exact h
  have hRperm : ∀ R ∈ S, (R ++ [c]).Perm H := by
    intro R hR
    have hp : R.Perm (H.erase c) := List.mem_permutations'.mp (List.mem_filter.mp hR).1
    exact (List.perm_append_comm (l₁ := R) (l₂ := [c])).trans
      ((hp.cons c).trans (List.perm_cons_erase hc).symm)
  rw [hcomb _ hword]
  rw [List.map_congr_left fun γ hγ => by rw [hBG γ hγ]]
  have hstep : ∀ γ ∈ G, const3 K (coef γ) * ((-1 : R3 K) ^ W.length *
      (S.map fun R => q3 K (w + inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c])).sum) =
      (-1 : R3 K) ^ W.length * (S.map fun R => const3 K (coef γ) *
        (q3 K (w + inversionExponent s R U W) * F (a :: γ ++ [b]) (R ++ [c]))).sum := by
    intro γ _
    rw [List.sum_map_mul_left]
    ring
  rw [List.map_congr_left hstep, List.sum_map_mul_left, sum_swap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  rw [hcomb _ (hRperm R hR), ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro γ _
  ring

open Classical in
/-- **AG0, `z⁰` coefficient: KK relation of the actual Cayley numerator at any anchor.** -/
theorem actual_cayley_KK_zeroth (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ)
    (H : List ℕ) (b a : ℕ) (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : DiskPeriodBG.sA (DiskSource.mandelstam B k P n) H = 0)
    (c : ℕ) (hc : c ∈ H) (U W : List ℕ) (hword : (U ++ [c] ++ W).Perm H) :
    CayleyTrees.numer B ((U ++ [c] ++ W).map k) =
      (-1 : K) ^ W.length *
        (((H.erase c).permutations'.filter fun R => IsListShuffle U W.reverse R).map fun R =>
          CayleyTrees.numer B ((R ++ [c]).map k)).sum :=
  finite_gkk_zeroth_coefficient W.length _ _ _ _ _ _
    (actual_cayley_GKK_R3 B k P n H b a hsymm hnd h3 ho hb ha hab hhard hnull hprop hodd
      hregular hroot c hc U W hword)

open Classical in
/-- **AG0, `z²` coefficient (122 normalisation).** The order-two component `cayleyN2` of the
actual Cayley pair obeys the corrected generalized KK relation
`cayleyN2(UcW) = (-1)^|W| Σ_Q (cayleyN2(Qc) − 3 (w + inv Q)² numer(Qc))`. -/
theorem actual_cayley_GKK_second (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ)
    (H : List ℕ) (b a : ℕ) (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : DiskPeriodBG.sA (DiskSource.mandelstam B k P n) H = 0)
    (c : ℕ) (hc : c ∈ H) (U W : List ℕ) (hword : (U ++ [c] ++ W).Perm H) :
    FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) H b a (U ++ [c] ++ W) =
      (-1 : K) ^ W.length *
        (((H.erase c).permutations'.filter fun R => IsListShuffle U W.reverse R).map fun R =>
          FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) H b a (R ++ [c]) -
            3 * ((W.map (DiskPeriodBG.sp (DiskSource.mandelstam B k P n) c)).sum +
              inversionExponent (DiskSource.mandelstam B k P n) R U W) ^ 2 *
              CayleyTrees.numer B ((R ++ [c]).map k)).sum :=
  ActualBGGKK122.finite_gkk_second_coefficient W.length _ _ _ _ _ _
    (actual_cayley_GKK_R3 B k P n H b a hsymm hnd h3 ho hb ha hab hhard hnull hprop hodd
      hregular hroot c hc U W hword)

open Classical in
/-- **AG0, `z²` coefficient in the form of the packet:**
`Σ_Q (cayleyN2(Qc) − 3 (w + inv Q)² numer(Qc)) = (-1)^|W| cayleyN2(UcW)`. -/
theorem actual_cayley_GKK_second_sum (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V) (n : ℕ)
    (H : List ℕ) (b a : ℕ) (hsymm : ∀ v w, B v w = B w v)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hb : b ∈ H) (ha : a ∈ H) (hab : a ≠ b)
    (hhard : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n - 2)
    (hnull : ∀ i ∈ H, B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B (H.map k) = 0)
    (hodd : ∀ T : List V, T.Subperm (H.map k) → 3 ≤ T.length →
      T.length < H.length → T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : DiskAmputatedSine085.ProperRegular (DiskSource.mandelstam B k P n) H)
    (hroot : DiskPeriodBG.sA (DiskSource.mandelstam B k P n) H = 0)
    (c : ℕ) (hc : c ∈ H) (U W : List ℕ) (hword : (U ++ [c] ++ W).Perm H) :
    (((H.erase c).permutations'.filter fun R => IsListShuffle U W.reverse R).map fun R =>
        FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) H b a (R ++ [c]) -
          3 * ((W.map (DiskPeriodBG.sp (DiskSource.mandelstam B k P n) c)).sum +
            inversionExponent (DiskSource.mandelstam B k P n) R U W) ^ 2 *
            CayleyTrees.numer B ((R ++ [c]).map k)).sum =
      (-1 : K) ^ W.length *
        FunctionalRowDefs246.cayleyN2 B k (DiskSource.mandelstam B k P n) H b a (U ++ [c] ++ W) := by
  rw [actual_cayley_GKK_second B k P n H b a hsymm hnd h3 ho hb ha hab hhard hnull hprop hodd
    hregular hroot c hc U W hword, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

end

end

end YMEYM.BlockMomentIdentities247
