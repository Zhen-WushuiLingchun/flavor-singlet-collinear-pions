import YMEYM.DotsCorrectionOffDiagonal

/-!
# 257 helper — shuffle, cut and ordering combinatorics for the anchor-column identity

Pure finite combinatorics of `DiskKernelRows.shuffles`, 035 `cuts`/`cuts1` and `List.permutations'`
with values in a field. No kinematics, no table and no physical object appears here.
Author-side development, not accepted. Theorem 1 of the paper remains OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace YMEYM.TerminalDiagonal257

noncomputable section

open DiskKernelRows CayleyRowIdentity DiskShufflePrimitive
open TDomainFactorisation240.BlockAlgebra

variable {K : Type*} [Field K]

/-! ### A1. Sums over orderings -/

theorem perms_snoc_perm {S : List ℕ} (hS : S.Nodup) (hne : S ≠ []) :
    S.permutations'.Perm (S.flatMap fun y => (S.erase y).permutations'.map (· ++ [y])) := by
  have hnd : (S.flatMap fun y => (S.erase y).permutations'.map (· ++ [y])).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun y _ => (DotsBlockAlgebraGeneral.permsNodup (hS.erase y)).map
      (fun a b h => List.append_cancel_right h), ?_⟩
    refine hS.imp ?_
    intro a b hab w hw1 hw2
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw1
    obtain ⟨v, _, e⟩ := List.mem_map.mp hw2
    have h := congrArg List.getLast? e
    simp only [List.getLast?_concat] at h
    exact hab (Option.some.inj h).symm
  rw [List.perm_ext_iff_of_nodup (DotsBlockAlgebraGeneral.permsNodup hS) hnd]
  intro τ
  rw [List.mem_permutations', List.mem_flatMap]
  constructor
  · intro h
    cases τ using List.reverseRecOn with
    | nil => exact absurd (List.Perm.nil_eq h).symm hne
    | append_singleton u y =>
      have hy : y ∈ S := h.subset (by simp)
      refine ⟨y, hy, List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
      rw [List.mem_permutations']
      have h2 : (y :: u).Perm S := (List.perm_append_singleton y u).symm.trans h
      simpa using h2.erase y
  · rintro ⟨y, hy, hm⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact (List.perm_append_singleton y u).trans
      (((List.mem_permutations'.mp hu).cons y).trans (List.perm_cons_erase hy).symm)

theorem sum_perms_snoc {S : List ℕ} (hS : S.Nodup) (hne : S ≠ []) (F : List ℕ → K) :
    (S.permutations'.map F).sum =
      (S.map fun y => ((S.erase y).permutations'.map fun u => F (u ++ [y])).sum).sum := by
  rw [((perms_snoc_perm hS hne).map F).sum_eq, DotsBlockAlgebraGeneral.sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [List.map_map]
  rfl

theorem sum_ite_eq_nodup : ∀ {S : List ℕ}, S.Nodup → ∀ {b : ℕ}, b ∈ S → ∀ (X : ℕ → K),
    (S.map fun y => if y = b then X y else 0).sum = X b
  | [], _, _, hb, _ => absurd hb List.not_mem_nil
  | a :: S, hS, b, hb, X => by
    rw [List.map_cons, List.sum_cons]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      have h0 : (S.map fun y => if y = a then X y else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        refine ite_eq_right fun e => ?_
        subst e
        exact (List.nodup_cons.mp hS).1 hy
      rw [h0, add_zero]
    · have hb' : b ∈ S := (List.mem_cons.mp hb).resolve_left (fun e => hab e.symm)
      rw [ite_eq_right hab, zero_add]
      exact sum_ite_eq_nodup (List.nodup_cons.mp hS).2 hb' X

/-- The point mass among the orderings of a duplicate-free block. -/
theorem sum_perms_point {S : List ℕ} (hS : S.Nodup) {σ : List ℕ} (hσ : σ.Perm S)
    (X : List ℕ → K) :
    (S.permutations'.map fun τ => if σ = τ then X τ else 0).sum = X σ := by
  rw [← List.sum_toFinset _ (DotsBlockAlgebraGeneral.permsNodup hS)]
  rw [Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.mpr (List.mem_permutations'.mpr hσ))]

/-! ### A2. Associativity of the shuffle sums -/

theorem sum_shuffles_cons_cons {α : Type*} (x : α) (w : List α) (y : α) (Y : List α)
    (G : List α → K) :
    ((shuffles (x :: w) (y :: Y)).map G).sum =
      ((shuffles w (y :: Y)).map fun r => G (x :: r)).sum +
        ((shuffles (x :: w) Y).map fun r => G (y :: r)).sum := by
  rw [shuffles_cons_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

theorem sum_shuffles_assoc {α : Type*} (A B C : List α) (F : List α → K) :
    ((shuffles A B).map fun w => ((shuffles w C).map F).sum).sum =
      ((shuffles B C).map fun w => ((shuffles A w).map F).sum).sum := by
  induction A generalizing B C F with
  | nil => simp
  | cons a A ihA =>
    induction B generalizing C F with
    | nil => simp
    | cons b B ihB =>
      induction C generalizing F with
      | nil => simp
      | cons c C ihC =>
        rw [sum_shuffles_cons_cons a A b B (fun w => ((shuffles w (c :: C)).map F).sum),
          sum_shuffles_cons_cons b B c C (fun w => ((shuffles (a :: A) w).map F).sum)]
        have l1 : ∀ w : List α, ((shuffles (a :: w) (c :: C)).map F).sum =
            ((shuffles w (c :: C)).map fun r => F (a :: r)).sum +
              ((shuffles (a :: w) C).map fun r => F (c :: r)).sum :=
          fun w => sum_shuffles_cons_cons a w c C F
        have l2 : ∀ w : List α, ((shuffles (b :: w) (c :: C)).map F).sum =
            ((shuffles w (c :: C)).map fun r => F (b :: r)).sum +
              ((shuffles (b :: w) C).map fun r => F (c :: r)).sum :=
          fun w => sum_shuffles_cons_cons b w c C F
        have r1 : ∀ w : List α, ((shuffles (a :: A) (b :: w)).map F).sum =
            ((shuffles A (b :: w)).map fun r => F (a :: r)).sum +
              ((shuffles (a :: A) w).map fun r => F (b :: r)).sum :=
          fun w => sum_shuffles_cons_cons a A b w F
        have r2 : ∀ w : List α, ((shuffles (a :: A) (c :: w)).map F).sum =
            ((shuffles A (c :: w)).map fun r => F (a :: r)).sum +
              ((shuffles (a :: A) w).map fun r => F (c :: r)).sum :=
          fun w => sum_shuffles_cons_cons a A c w F
        simp only [l1, l2, r1, r2, List.sum_map_add]
        have t24 := sum_shuffles_cons_cons a A b B
          (fun w => ((shuffles w C).map fun r => F (c :: r)).sum)
        have hC := ihC (fun r => F (c :: r))
        have hA := ihA (b :: B) (c :: C) (fun r => F (a :: r))
        have hB := ihB (c :: C) (fun r => F (b :: r))
        have tA := sum_shuffles_cons_cons b B c C
          (fun w => ((shuffles A w).map fun r => F (a :: r)).sum)
        rw [t24] at hC
        rw [tA] at hA
        linear_combination hA + hB + hC

/-! ### A3. The generalized reflection (lemma K) -/

theorem length_of_mem_shuffles {α : Type*} {A B w : List α} (h : w ∈ shuffles A B) :
    w.length = A.length + B.length := by
  rw [(perm_of_mem_shuffles A B w h).length_eq, List.length_append]

/-- For a shuffle-primitive weight, a word `U` shuffled into the prefix `Z` of `Z ++ y :: R` is carried,
reversed, behind `y`: `Σ_{w ∈ Sh(U, Z)} f (w ++ y :: R) = (−1)^{|U|} Σ_{π ∈ Sh(U^T, R)} f (Z ++ y :: π)`.
At `Z = []` this is 137 `primitive_front_KK`. -/
theorem lemmaK (f : List ℕ → K) (hf : Primitive f) (U Z R : List ℕ) (y : ℕ) :
    ((shuffles U Z).map fun w => f (w ++ y :: R)).sum =
      (-1 : K) ^ U.length * ((shuffles U.reverse R).map fun π => f (Z ++ y :: π)).sum := by
  have htail : ∀ A C : List ℕ, f (A ++ y :: C) =
      (-1 : K) ^ C.length * ((shuffles A C.reverse).map fun r => f (r ++ [y])).sum := by
    intro A C
    have h := ActualPeriodReconstruction137.primitive_tail_identity f hf A y C
    unfold CayleyShuffleTail.tailSum at h
    rw [h, ← mul_assoc, ← mul_pow]
    norm_num
  set G : List ℕ → K := fun r => f (r ++ [y])
  have hL : ((shuffles U Z).map fun w => f (w ++ y :: R)).sum =
      (-1 : K) ^ R.length * ((shuffles U Z).map fun w =>
        ((shuffles w R.reverse).map G).sum).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun w _ => htail w R)
  have hR : ((shuffles U.reverse R).map fun π => f (Z ++ y :: π)).sum =
      ((shuffles U.reverse R).map fun π => (-1 : K) ^ (U.length + R.length) *
        ((shuffles Z π.reverse).map G).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun π hπ => ?_)
    rw [htail Z π, length_of_mem_shuffles hπ, List.length_reverse]
  rw [hL, hR, List.sum_map_mul_left]
  have hrev := ActualPeriodReconstruction137.sum_shuffles_reverse U.reverse R
    (fun p => ((shuffles Z p).map G).sum)
  simp only [List.reverse_reverse] at hrev
  rw [hrev, ActualPeriodReconstruction137.sum_shuffles_comm U Z,
    sum_shuffles_assoc Z U R.reverse G, pow_add]
  have h1 : (-1 : K) ^ U.length * (-1) ^ U.length = 1 := by rw [← mul_pow]; norm_num
  generalize ((shuffles U R.reverse).map fun p => ((shuffles Z p).map G).sum).sum = S
  linear_combination (-((-1 : K) ^ R.length) * S) * h1

/-! ### A4. `cuts1` bookkeeping -/

theorem cuts1_concat (l : List ℕ) (x : ℕ) :
    cuts1 (l ++ [x]) = (cuts1 l).map (fun p => (p.1, p.2.1, p.2.2 ++ [x])) ++ [(l, x, [])] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, cuts1_cons, ih, cuts1_cons]
    simp [Function.comp_def]

theorem splitSum_eq_cuts1 : ∀ (X : List ℕ) (F : List ℕ → List ℕ → K),
    splitSum F X = ((cuts1 X).map fun p => F p.1 (p.2.1 :: p.2.2)).sum := by
  intro X
  induction X with
  | nil => intro F; rfl
  | cons a X ih =>
    intro F
    rw [splitSum_cons, ih, cuts1_cons]
    simp [List.map_map, Function.comp_def]

/-- Two nested head cuts of a word, reorganised: `A = U ++ V`, `V = V₁ ++ z :: V₂`. -/
theorem sum_cuts1_cuts1_cons : ∀ (A : List ℕ) (X : List ℕ → List ℕ → ℕ → List ℕ → K),
    ((cuts1 A).map fun p => ((cuts1 (p.2.1 :: p.2.2)).map fun q =>
        X p.1 q.1 q.2.1 q.2.2).sum).sum =
      ((cuts1 A).map fun r => ((cuts r.1).map fun s => X s.1 s.2 r.2.1 r.2.2).sum).sum := by
  intro A
  induction A with
  | nil => intro X; rfl
  | cons a A ih =>
    intro X
    have h := ih (fun U V₁ z V₂ => X (a :: U) V₁ z V₂)
    simp only [cuts1_cons, cuts_cons, cuts_nil, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, List.map_nil, List.sum_nil, add_zero] at h ⊢
    rw [h, List.sum_map_add]
    ring

/-- Two nested cuts of a word, in either order: `σ = M ++ z :: V₂ ++ y :: R`. -/
theorem sum_cuts1_nested : ∀ (σ : List ℕ) (Y : List ℕ → ℕ → List ℕ → ℕ → List ℕ → K),
    ((cuts1 σ).map fun p => ((cuts1 p.1).map fun r => Y r.1 r.2.1 r.2.2 p.2.1 p.2.2).sum).sum =
      ((cuts1 σ).map fun r => ((cuts1 r.2.2).map fun p =>
        Y r.1 r.2.1 p.1 p.2.1 p.2.2).sum).sum := by
  intro σ
  induction σ with
  | nil => intro Y; rfl
  | cons a σ ih =>
    intro Y
    have h := ih (fun M z V₂ y R => Y (a :: M) z V₂ y R)
    simp only [cuts1_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h ⊢
    rw [List.sum_map_add, h]
    simp [cuts1_nil]

/-- Sums over a last-letter condition on the third part of a cut. -/
theorem sum_cuts1_last (x : ℕ) (H : List ℕ → ℕ → List ℕ → K) (V : List ℕ) :
    ((cuts1 V).map fun p => if p.2.2.getLast? = some x then H p.1 p.2.1 p.2.2.dropLast else 0).sum =
      if V.getLast? = some x then ((cuts1 V.dropLast).map fun p => H p.1 p.2.1 p.2.2).sum
      else 0 := by
  cases V using List.reverseRecOn with
  | nil => simp [cuts1_nil]
  | append_singleton V v =>
    rw [cuts1_concat, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.getLast?_concat, List.dropLast_concat, Option.some.injEq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getLast?_nil, add_zero]
    by_cases hv : v = x
    · simp [hv]
    · simp [hv]

/-- Sums over a head condition on the first part of a cut. -/
theorem sum_cuts1_head (x : ℕ) (H : List ℕ → ℕ → List ℕ → K) (V : List ℕ) :
    ((cuts1 V).map fun p => if p.1.head? = some x then H p.1.tail p.2.1 p.2.2 else 0).sum =
      if V.head? = some x then ((cuts1 V.tail).map fun p => H p.1 p.2.1 p.2.2).sum else 0 := by
  cases V with
  | nil => simp [cuts1_nil]
  | cons v V =>
    rw [cuts1_cons]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, List.head?_nil,
      List.head?_cons, List.tail_cons, Option.some.injEq]
    by_cases hv : v = x
    · simp [hv]
    · simp [hv]

/-- The source cut `V = [v]`. -/
theorem sum_cuts1_single (F : ℕ → K) (V : List ℕ) (x : ℕ) :
    ((cuts1 V).map fun p => if p.1 = [] ∧ p.2.2 = [] then (if p.2.1 = x then F p.2.1 else 0)
      else 0).sum = if V = [x] then F x else 0 := by
  cases V with
  | nil => simp [cuts1_nil]
  | cons v V =>
    rw [cuts1_cons]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, List.cons_ne_nil,
      false_and, ite_false, true_and, List.cons.injEq]
    have h0 : ((cuts1 V).map fun _ => (0 : K)).sum = 0 := by simp
    rw [h0, add_zero]
    by_cases hv : v = x
    · subst hv
      by_cases hV : V = [] <;> simp [hV]
    · simp [hv]

/-! ### A5. Counting one word among shuffles -/

theorem cnt_snoc (A B D : List ℕ) (x : ℕ) :
    ((shuffles A B).map fun w => if w = D ++ [x] then (1 : K) else 0).sum =
      (if A.getLast? = some x then
          ((shuffles A.dropLast B).map fun w => if w = D then (1 : K) else 0).sum else 0) +
        (if B.getLast? = some x then
          ((shuffles A B.dropLast).map fun w => if w = D then (1 : K) else 0).sum else 0) := by
  have hsnoc : ∀ (a : ℕ) (L : List (List ℕ)),
      (L.map fun w => if w ++ [a] = D ++ [x] then (1 : K) else 0).sum =
        if a = x then (L.map fun w => if w = D then (1 : K) else 0).sum else 0 := by
    intro a L
    by_cases ha : a = x
    · subst ha
      simp only [snoc_inj, and_true, ite_true]
    · rw [ite_eq_right ha]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact ite_eq_right fun h => ha (snoc_inj.mp h).2
  cases A using List.reverseRecOn with
  | nil =>
    cases B using List.reverseRecOn with
    | nil => simp
    | append_singleton B b =>
      have := hsnoc b [B]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp only [shuffles_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.getLast?_nil, List.getLast?_concat, List.dropLast_concat,
        Option.some.injEq, this]
      simp
  | append_singleton A a _ =>
    cases B using List.reverseRecOn with
    | nil =>
      have := hsnoc a [A]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp only [shuffles_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.getLast?_nil, List.getLast?_concat, List.dropLast_concat,
        Option.some.injEq, this]
      simp
    | append_singleton B b =>
      rw [CayleyShuffleTail.sum_shuffles_last, hsnoc, hsnoc]
      simp only [List.getLast?_concat, List.dropLast_concat, Option.some.injEq]

/-- The last-letter split of `ρ ↦ G (z :: ρ)` over shuffles, for a last-letter condition. -/
theorem sum_shuffles_cons_last (G : List ℕ → K) (z x : ℕ) (A B : List ℕ) :
    ((shuffles A B).map fun ρ => if (z :: ρ).getLast? = some x then G (z :: ρ).dropLast
      else 0).sum =
      (if A = [] ∧ B = [] then (if z = x then G [] else 0) else 0) +
        (if A.getLast? = some x then ((shuffles A.dropLast B).map fun ρ => G (z :: ρ)).sum
          else 0) +
        (if B.getLast? = some x then ((shuffles A B.dropLast).map fun ρ => G (z :: ρ)).sum
          else 0) := by
  have hc : ∀ (a : ℕ) (w : List ℕ), (z :: (w ++ [a])).getLast? = some a ∧
      (z :: (w ++ [a])).dropLast = z :: w := by
    intro a w
    rw [← List.cons_append]
    exact ⟨List.getLast?_concat, List.dropLast_concat⟩
  have hsnoc : ∀ (a : ℕ) (L : List (List ℕ)),
      (L.map fun w => if (z :: (w ++ [a])).getLast? = some x then G (z :: (w ++ [a])).dropLast
        else 0).sum = if a = x then (L.map fun w => G (z :: w)).sum else 0 := by
    intro a L
    simp only [(hc a _).1, (hc a _).2, Option.some.injEq]
    by_cases ha : a = x
    · simp [ha]
    · simp [ha]
  cases A using List.reverseRecOn with
  | nil =>
    cases B using List.reverseRecOn with
    | nil =>
      simp only [shuffles_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.getLast?_singleton, Option.some.injEq, List.dropLast_singleton,
        and_self, ite_true, List.getLast?_nil]
      by_cases h : z = x <;> simp [h]
    | append_singleton B b =>
      have := hsnoc b [B]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp only [shuffles_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.getLast?_nil, List.getLast?_concat, List.dropLast_concat,
        Option.some.injEq, this]
      simp
  | append_singleton A a _ =>
    cases B using List.reverseRecOn with
    | nil =>
      have := hsnoc a [A]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp only [shuffles_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.getLast?_nil, List.getLast?_concat, List.dropLast_concat,
        Option.some.injEq, this]
      simp
    | append_singleton B b =>
      rw [CayleyShuffleTail.sum_shuffles_last, hsnoc, hsnoc]
      simp only [List.getLast?_concat, List.dropLast_concat, Option.some.injEq]
      have hne : ¬ (A ++ [a] = [] ∧ B ++ [b] = []) := by simp
      rw [ite_eq_right hne, zero_add]

/-! ### A6. The closed form of the anchor-column recursion -/

theorem list_sum_map_neg {ι : Type*} (L : List ι) (g : ι → K) :
    (L.map fun i => -g i).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `Σ_{V = V₁ ++ z :: V₂} (−1)^{|V₁|} c z Σ_{ρ ∈ Sh(V₁^T, V₂)} Σ_{w ∈ Sh(U, z :: ρ)} h w`. -/
def RC (c : ℕ → K) (U V : List ℕ) (h : List ℕ → K) : K :=
  ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
    ((shuffles p.1.reverse p.2.2).map fun ρ => ((shuffles U (p.2.1 :: ρ)).map h).sum).sum).sum

theorem RC_add (c : ℕ → K) (U V : List ℕ) (h₁ h₂ : List ℕ → K) :
    RC c U V (fun w => h₁ w + h₂ w) = RC c U V h₁ + RC c U V h₂ := by
  simp only [RC, List.sum_map_add, mul_add]

theorem RC_zero (c : ℕ → K) (U V : List ℕ) : RC c U V (fun _ => 0) = 0 := by
  simp [RC]

theorem RC_mul (c : ℕ → K) (U V : List ℕ) (a : K) (h : List ℕ → K) :
    RC c U V (fun w => a * h w) = a * RC c U V h := by
  simp only [RC, List.sum_map_mul_left]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

theorem RC_list (c : ℕ → K) (U V : List ℕ) (P : List (List ℕ)) (g : List ℕ → List ℕ → K) :
    RC c U V (fun w => (P.map fun D => g D w).sum) = (P.map fun D => RC c U V (g D)).sum := by
  induction P with
  | nil => simpa using RC_zero c U V
  | cons D P ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [RC_add, ih]

theorem RC_congr (c : ℕ → K) (U V : List ℕ) (h h' : List ℕ → K)
    (hh : ∀ p ∈ cuts1 V, ∀ ρ ∈ shuffles p.1.reverse p.2.2, ∀ w ∈ shuffles U (p.2.1 :: ρ),
      h w = h' w) : RC c U V h = RC c U V h' := by
  unfold RC
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  congr 1
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  exact congrArg List.sum (List.map_congr_left fun w hw => hh p hp ρ hρ w hw)

theorem RC_nil_word (c : ℕ → K) (U V : List ℕ) :
    RC c U V (fun w => if w = [] then (1 : K) else 0) = 0 := by
  rw [RC_congr c U V _ (fun _ => 0) (fun p _ ρ _ w hw => by
    have hl := length_of_mem_shuffles hw
    have hne : w ≠ [] := by
      intro e
      rw [e] at hl
      simp at hl
    exact ite_eq_right hne), RC_zero]

/-- **The last-letter recursion of the closed form** (the combinatorial shadow of 240 `L_snoc` with
the constant singleton source `c`). -/
theorem RC_snoc (c : ℕ → K) (U V D : List ℕ) (x : ℕ) :
    RC c U V (fun w => if w = D ++ [x] then (1 : K) else 0) =
      (if U.getLast? = some x then RC c U.dropLast V (fun w => if w = D then (1 : K) else 0)
        else 0) +
      (if V.getLast? = some x then RC c U V.dropLast (fun w => if w = D then (1 : K) else 0)
        else 0) -
      (if V.head? = some x then RC c U V.tail (fun w => if w = D then (1 : K) else 0) else 0) +
      (if V = [x] ∧ U = D then c x else 0) := by
  set δ : List ℕ → K := fun w => if w = D then (1 : K) else 0 with hδ
  set G : List ℕ → K := fun w => ((shuffles U w).map δ).sum with hG
  have hin : ∀ (V₁ : List ℕ) (z : ℕ) (V₂ : List ℕ),
      ((shuffles V₁.reverse V₂).map fun ρ =>
          ((shuffles U (z :: ρ)).map fun w => if w = D ++ [x] then (1 : K) else 0).sum).sum =
        (if U.getLast? = some x then
            ((shuffles V₁.reverse V₂).map fun ρ => ((shuffles U.dropLast (z :: ρ)).map δ).sum).sum
          else 0) +
        ((if V₁ = [] ∧ V₂ = [] then (if z = x then G [] else 0) else 0) +
          (if V₁.head? = some x then
            ((shuffles V₁.tail.reverse V₂).map fun ρ => G (z :: ρ)).sum else 0) +
          (if V₂.getLast? = some x then
            ((shuffles V₁.reverse V₂.dropLast).map fun ρ => G (z :: ρ)).sum else 0)) := by
    intro V₁ z V₂
    have e1 : ∀ ρ : List ℕ,
        ((shuffles U (z :: ρ)).map fun w => if w = D ++ [x] then (1 : K) else 0).sum =
          (if U.getLast? = some x then ((shuffles U.dropLast (z :: ρ)).map δ).sum else 0) +
            (if (z :: ρ).getLast? = some x then G (z :: ρ).dropLast else 0) := by
      intro ρ
      rw [cnt_snoc]
    simp only [e1, List.sum_map_add]
    congr 1
    · by_cases hU : U.getLast? = some x
      · simp only [hU, ite_true]
      · simp [hU]
    · rw [sum_shuffles_cons_last G z x V₁.reverse V₂, List.getLast?_reverse,
        List.dropLast_reverse]
      simp only [List.reverse_eq_nil_iff]
  rw [RC]
  simp only [hin, mul_add, List.sum_map_add]
  have p1 : ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
      (if U.getLast? = some x then ((shuffles p.1.reverse p.2.2).map fun ρ =>
        ((shuffles U.dropLast (p.2.1 :: ρ)).map δ).sum).sum else 0)).sum =
      if U.getLast? = some x then RC c U.dropLast V δ else 0 := by
    by_cases hU : U.getLast? = some x
    · simp only [hU, ite_true]; rfl
    · simp [hU]
  have p2 : ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
      (if p.1 = [] ∧ p.2.2 = [] then (if p.2.1 = x then G [] else 0) else 0)).sum =
      if V = [x] ∧ U = D then c x else 0 := by
    have h := sum_cuts1_single (fun z => c z * G []) V x
    have hG0 : G [] = if U = D then 1 else 0 := by
      simp only [hG, hδ, shuffles_nil_right, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [show ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
        (if p.1 = [] ∧ p.2.2 = [] then (if p.2.1 = x then G [] else 0) else 0)) =
        ((cuts1 V).map fun p => if p.1 = [] ∧ p.2.2 = [] then
          (if p.2.1 = x then c p.2.1 * G [] else 0) else 0) from
      List.map_congr_left fun p _ => by
        by_cases h1 : p.1 = [] ∧ p.2.2 = []
        · rw [ite_eq_left h1, ite_eq_left h1, h1.1]
          by_cases h2 : p.2.1 = x <;> simp [h2]
        · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]]
    rw [h, hG0]
    by_cases hV : V = [x] <;> by_cases hUD : U = D <;> simp [hV, hUD]
  have p3 : ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
      (if p.1.head? = some x then ((shuffles p.1.tail.reverse p.2.2).map fun ρ =>
        G (p.2.1 :: ρ)).sum else 0)).sum =
      -(if V.head? = some x then RC c U V.tail δ else 0) := by
    have h := sum_cuts1_head x (fun V₁ z V₂ => -((-1 : K) ^ V₁.length * c z *
      ((shuffles V₁.reverse V₂).map fun ρ => G (z :: ρ)).sum)) V
    rw [show ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
        (if p.1.head? = some x then ((shuffles p.1.tail.reverse p.2.2).map fun ρ =>
          G (p.2.1 :: ρ)).sum else 0)) =
        ((cuts1 V).map fun p => if p.1.head? = some x then
          -((-1 : K) ^ p.1.tail.length * c p.2.1 *
            ((shuffles p.1.tail.reverse p.2.2).map fun ρ => G (p.2.1 :: ρ)).sum) else 0) from
      List.map_congr_left fun p _ => by
        obtain ⟨V₁, z, V₂⟩ := p
        cases V₁ with
        | nil => simp
        | cons v V₁ =>
          by_cases hv : v = x
          · simp only [hv, List.head?_cons, ite_true, List.tail_cons, List.length_cons, pow_succ]
            ring
          · simp [hv]]
    rw [h]
    by_cases hV : V.head? = some x
    · rw [ite_eq_left hV, ite_eq_left hV, list_sum_map_neg]
      rfl
    · rw [ite_eq_right hV, ite_eq_right hV, neg_zero]
  have p4 : ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
      (if p.2.2.getLast? = some x then ((shuffles p.1.reverse p.2.2.dropLast).map fun ρ =>
        G (p.2.1 :: ρ)).sum else 0)).sum =
      if V.getLast? = some x then RC c U V.dropLast δ else 0 := by
    have h := sum_cuts1_last x (fun V₁ z V₂ => (-1 : K) ^ V₁.length * c z *
      ((shuffles V₁.reverse V₂).map fun ρ => G (z :: ρ)).sum) V
    rw [show ((cuts1 V).map fun p => (-1 : K) ^ p.1.length * c p.2.1 *
        (if p.2.2.getLast? = some x then ((shuffles p.1.reverse p.2.2.dropLast).map fun ρ =>
          G (p.2.1 :: ρ)).sum else 0)) =
        ((cuts1 V).map fun p => if p.2.2.getLast? = some x then
          (-1 : K) ^ p.1.length * c p.2.1 *
            ((shuffles p.1.reverse p.2.2.dropLast).map fun ρ => G (p.2.1 :: ρ)).sum else 0) from
      List.map_congr_left fun p _ => by
        by_cases h1 : p.2.2.getLast? = some x
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]]
    rw [h]
    rfl
  rw [p1, p2, p3, p4]
  ring

/-! ### A7. Cut decomposition of the anchored moment -/

/-- The left weight `λ_t(z, W, ω) = Σ_{ω = c ++ y :: v, y ∈ W} Σ_{u ∈ z :: c} t u y` of the letters of
`W` in the anchored word `z :: ω`. -/
def leftWeight (t : ℕ → ℕ → K) (z : ℕ) (W ω : List ℕ) : K :=
  ((cuts1 ω).map fun p => if p.2.1 ∈ W then kd t p.2.1 (z :: p.1) else 0).sum

/-- Evaluate a function of a head cut `c ++ y :: π` at a cut `c ++ v` (zero when `v = []`). -/
def hdA (G : List ℕ → ℕ → List ℕ → K) (c : List ℕ) : List ℕ → K
  | [] => 0
  | y :: π => G c y π

theorem cuts1_as_cuts : ∀ (ω : List ℕ) (G : List ℕ → ℕ → List ℕ → K),
    ((cuts1 ω).map fun p => G p.1 p.2.1 p.2.2).sum =
      ((cuts ω).map fun cv => hdA G cv.1 cv.2).sum := by
  intro ω
  induction ω with
  | nil => intro G; simp [cuts1_nil, cuts_nil, hdA]
  | cons a ω ih =>
    intro G
    rw [cuts1_cons, cuts_cons]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [ih (fun c y π => G (a :: c) y π)]
    refine congrArg₂ (· + ·) rfl
      (congrArg List.sum (List.map_congr_left fun cv _ => ?_))
    obtain ⟨c, v⟩ := cv
    cases v <;> rfl

theorem hdA_shuffles (G : List ℕ → ℕ → List ℕ → K) (c A₂ W₂ : List ℕ)
    (hG : ∀ a ∈ A₂, ∀ π, G c a π = 0) :
    ((shuffles A₂ W₂).map fun v => hdA G c v).sum =
      hdA (fun c y R => ((shuffles A₂ R).map fun π => G c y π).sum) c W₂ := by
  cases W₂ with
  | nil =>
    cases A₂ with
    | nil => simp [hdA]
    | cons a A₂ => simp [hdA, hG a List.mem_cons_self]
  | cons y R =>
    cases A₂ with
    | nil => simp [hdA]
    | cons a A₂ =>
      rw [shuffles_cons_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
      have h0 : ((shuffles A₂ (y :: R)).map ((fun v => hdA G c v) ∘ fun x => a :: x)).sum = 0 := by
        apply List.sum_eq_zero
        intro q hq
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
        simp [hdA, hG a List.mem_cons_self]
      rw [h0, zero_add]
      simp [hdA, Function.comp_def]

theorem moment_decomp (t : ℕ → ℕ → K) (z : ℕ) (A W : List ℕ) (hAW : ∀ a ∈ A, a ∉ W)
    (F : List ℕ → K) :
    ((shuffles A W).map fun ω => leftWeight t z W ω * F ω).sum =
      ((cuts A).map fun ac => ((cuts1 W).map fun p =>
        ((shuffles ac.1 p.1).map fun c => ((shuffles ac.2 p.2.2).map fun π =>
          kd t p.2.1 (z :: c) * F (c ++ p.2.1 :: π)).sum).sum).sum).sum := by
  set G : List ℕ → ℕ → List ℕ → K := fun c y π =>
    (if y ∈ W then kd t y (z :: c) else 0) * F (c ++ y :: π) with hGdef
  have h1 : ∀ ω : List ℕ, leftWeight t z W ω * F ω = cutSum (hdA G) ω := by
    intro ω
    unfold leftWeight cutSum
    rw [← cuts1_as_cuts, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [(mem_cuts1.mp hp).symm]
  rw [List.map_congr_left fun ω _ => h1 ω]
  change lhsSum (hdA G) A W = _
  rw [lhsSum_eq_rhsSum]
  unfold rhsSum innerSum shPair
  refine congrArg List.sum (List.map_congr_left fun ac hac => ?_)
  have hA2 : ∀ a ∈ ac.2, a ∉ W := fun a ha => hAW a (by
    rw [← mem_cuts.mp hac]; exact List.mem_append_right _ ha)
  have hin : ∀ dc : List ℕ × List ℕ,
      ((shuffles ac.1 dc.1).map fun c => ((shuffles ac.2 dc.2).map fun v => hdA G c v).sum).sum =
        hdA (fun W₁ y R => ((shuffles ac.1 W₁).map fun c =>
          ((shuffles ac.2 R).map fun π => G c y π).sum).sum) dc.1 dc.2 := by
    intro dc
    rw [List.map_congr_left fun c _ => hdA_shuffles G c ac.2 dc.2
      (fun a ha π => by simp only [hGdef, ite_eq_right (hA2 a ha), zero_mul])]
    obtain ⟨W₁, W₂⟩ := dc
    cases W₂ with
    | nil => simp [hdA]
    | cons y R => simp [hdA]
  rw [List.map_congr_left fun dc _ => hin dc, ← cuts1_as_cuts]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hy : p.2.1 ∈ W := by
    rw [← mem_cuts1.mp hp]
    simp
  simp only [hGdef, ite_eq_left hy]

end

end YMEYM.TerminalDiagonal257
