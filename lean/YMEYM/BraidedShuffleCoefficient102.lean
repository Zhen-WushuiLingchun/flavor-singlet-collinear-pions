import YMEYM.BraidedDynkin099

/-! Literal coefficient formula for the finite q-Dynkin polynomial. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YMEYM.BraidedShuffleCoefficient102

open BraidedDynkin099
noncomputable section

variable {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
local instance propDecidable102 (p : Prop) : Decidable p := Classical.propDecidable p

/-- `P` interleaves the left word `U` and the reversal of the right word `V`.
The right constructor records the original input letter at the end of `V`. -/
inductive IsBraidShuffle : List α → List α → List α → Prop
  | nil : IsBraidShuffle [] [] []
  | left {P U V : List α} (x : α) :
      IsBraidShuffle P U V → IsBraidShuffle (x :: P) (x :: U) V
  | right {P U V : List α} (x : α) :
      IsBraidShuffle P U V → IsBraidShuffle (x :: P) U (V ++ [x])

/-- Product of the original-suffix factors for the letters routed to the right.
`P` is the input prefix, so `xs ++ [a]` is the exact suffix of its head. -/
def suffixPhase (q : α → α → Rˣ) (a : α) : List α → List α → Rˣ
  | [], _ => 1
  | x :: xs, V =>
      (if x ∈ V then qWord q x (xs ++ [a]) else 1) * suffixPhase q a xs V

theorem suffixPhase_append_fresh (q : α → α → Rˣ) (a x : α)
    (P V : List α) (hx : x ∉ P) :
    suffixPhase q a P (V ++ [x]) = suffixPhase q a P V := by
  induction P with
  | nil => rfl
  | cons y ys ih =>
      have hyx : y ≠ x := by
        intro h
        apply hx
        simp [h]
      have hxy : x ∉ ys := by
        intro h
        exact hx (List.mem_cons_of_mem y h)
      simp [suffixPhase, List.mem_append, hyx, ih hxy]

theorem right_apply_append_single (x y : α) (F : WordPoly R α)
    (w : List α) :
    right x F (w ++ [y]) = if x = y then F w else 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG =>
      simp only [map_add, Finsupp.add_apply, hF, hG]
      split <;> simp
  | single v c =>
      by_cases hxy : x = y
      · subst y
        simp [right_single, Finsupp.single_apply]
      · simp [right_single, Finsupp.single_apply, hxy]

theorem left_at_target (x y a : α) (F : WordPoly R α)
    (U V : List α) :
    left x F ((y :: U) ++ [a] ++ V) =
      if x = y then F (U ++ [a] ++ V) else 0 := by
  simpa only [List.cons_append] using left_apply_cons x y (U ++ [a] ++ V) F

theorem right_at_target_nil (x a : α) (hxa : x ≠ a)
    (F : WordPoly R α) (U : List α) :
    right x F (U ++ [a]) = 0 := by
  simpa [hxa] using right_apply_append_single x a F U

theorem right_at_target_last (x y a : α) (F : WordPoly R α)
    (U V : List α) :
    right x F (U ++ [a] ++ (V ++ [y])) =
      if x = y then F (U ++ [a] ++ V) else 0 := by
  simpa only [List.append_assoc] using
    right_apply_append_single x y F (U ++ [a] ++ V)

theorem shuffle_cons_iff (x : α) (P U V : List α) :
    IsBraidShuffle (x :: P) U V ↔
      (∃ U', U = x :: U' ∧ IsBraidShuffle P U' V) ∨
      (∃ V', V = V' ++ [x] ∧ IsBraidShuffle P U V') := by
  constructor
  · intro h
    cases h with
    | left _ h => exact Or.inl ⟨_, rfl, h⟩
    | right _ h => exact Or.inr ⟨_, rfl, h⟩
  · rintro (⟨U', rfl, h⟩ | ⟨V', rfl, h⟩)
    · exact IsBraidShuffle.left x h
    · exact IsBraidShuffle.right x h

theorem shuffle_nil_iff (U V : List α) :
    IsBraidShuffle ([] : List α) U V ↔ U = [] ∧ V = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact IsBraidShuffle.nil

theorem shuffle_cons_left_iff (x : α) (P U V : List α) (hxV : x ∉ V) :
    IsBraidShuffle (x :: P) (x :: U) V ↔ IsBraidShuffle P U V := by
  rw [shuffle_cons_iff]
  constructor
  · rintro (⟨U', h, hs⟩ | ⟨V', h, hs⟩)
    · have heq : U = U' := (List.cons.inj h).2
      simpa [heq] using hs
    · subst V
      exact False.elim (hxV (by simp))
  · intro h
    exact Or.inl ⟨U, rfl, h⟩

theorem shuffle_cons_right_iff (x : α) (P U V : List α)
    (hU : U = [] ∨ ∃ y Us, U = y :: Us ∧ y ≠ x) :
    IsBraidShuffle (x :: P) U (V ++ [x]) ↔ IsBraidShuffle P U V := by
  rw [shuffle_cons_iff]
  constructor
  · rintro (⟨U', h, hs⟩ | ⟨V', h, hs⟩)
    · rcases hU with hU | ⟨y, Us, hU, hyx⟩
      · simp [hU] at h
      · have hxy : x ≠ y := Ne.symm hyx
        have hhead : x = y := by
          rw [hU] at h
          exact (List.cons.inj h).1.symm
        exact False.elim (hxy hhead)
    · have heq : V = V' := List.append_cancel_right h
      simpa [heq] using hs
  · intro h
    exact Or.inr ⟨V, rfl, h⟩

theorem shuffle_cons_ne (x y : α) (hxy : x ≠ y) (P Us V : List α)
    (hxV : V = [] ∨ ∃ Vs z, V = Vs ++ [z] ∧ z ≠ x) :
    ¬ IsBraidShuffle (x :: P) (y :: Us) V := by
  rw [shuffle_cons_iff]
  rintro (⟨U', h, hs⟩ | ⟨V', h, hs⟩)
  · exact hxy (List.cons.inj h).1.symm
  · rcases hxV with hV | ⟨Vs, z, hV, hzx⟩
    · simp [hV] at h
    · have hz : z = x := by
        have h' : Vs ++ [z] = V' ++ [x] := by simpa [hV] using h
        have hl := congrArg List.length h'
        simp only [List.length_append, List.length_singleton] at hl
        have hlen : Vs.length = V'.length := by omega
        have hz' : [z] = [x] := (List.append_inj h' hlen).2
        exact (List.cons.inj hz').1
      exact hzx hz

/-- A basis coefficient of the actual `Dq` is either zero or its unique
left/right-choice product. Distinct output positions make the choice unique. -/
theorem Dq_coefficient (q : α → α → Rˣ) (a : α)
    (P U V : List α) (hP : (P ++ [a]).Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    Dq q a P (U ++ [a] ++ V) =
      if IsBraidShuffle P U V then
        (-1 : R) ^ V.length * (suffixPhase q a P V : R)
      else 0 := by
  classical
  induction P generalizing U V with
  | nil =>
      by_cases hU : U = []
      · subst U
        by_cases hV : V = []
        · subst V
          simp [Dq, shuffle_nil_iff, suffixPhase]
        · have hneq : [a] ++ V ≠ [a] := by
            intro h
            have hl := congrArg List.length h
            have hp : 0 < V.length := List.length_pos_iff.mpr hV
            simp only [List.length_append, List.length_singleton] at hl
            omega
          simp [Dq, shuffle_nil_iff, hV, hneq]
      · have hneq : U ++ [a] ++ V ≠ [a] := by
          intro h
          have hl := congrArg List.length h
          have hp : 0 < U.length := List.length_pos_iff.mpr hU
          simp only [List.length_append, List.length_singleton] at hl
          omega
        have hs : ([a] : List α) ≠ U ++ a :: V := by
          intro h
          apply hneq
          simpa only [List.singleton_append, List.append_assoc] using h.symm
        simp [Dq, Finsupp.single_apply, shuffle_nil_iff, hU, hs]
  | cons x xs ih =>
      have hsplit : (x :: (xs ++ [a])).Nodup := by simpa using hP
      have hnot : x ∉ xs ++ [a] := (List.nodup_cons.mp hsplit).1
      have hxa : x ≠ a := by
        intro h
        subst x
        exact hnot (by simp)
      have htail : (xs ++ [a]).Nodup :=
        (List.nodup_cons.mp hsplit).2
      have hxs : x ∉ xs := by
        intro hx
        exact hnot (by simp [hx])
      cases U with
      | nil =>
          induction V using List.reverseRecOn with
          | nil =>
              simp only [List.nil_append, List.append_nil, Dq,
                Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
              rw [left_apply_cons]
              have hr : right x (Dq q a xs) [a] = 0 := by
                simpa using right_at_target_nil x a hxa (Dq q a xs) []
              rw [hr]
              simp [hxa, shuffle_cons_iff]
          | append_singleton Vs y _ =>
              simp only [List.nil_append, Dq, Finsupp.sub_apply,
                Finsupp.smul_apply, smul_eq_mul]
              have hl : left x (Dq q a xs) ([a] ++ (Vs ++ [y])) = 0 := by
                simpa [hxa] using left_apply_cons x a (Vs ++ [y]) (Dq q a xs)
              have hr : right x (Dq q a xs) ([a] ++ (Vs ++ [y])) =
                  if x = y then Dq q a xs ([a] ++ Vs) else 0 := by
                simpa using right_at_target_last x y a (Dq q a xs) [] Vs
              rw [hl, hr]
              simp only [if_neg hxa, zero_sub]
              by_cases hxy : x = y
              · subst y
                have hsmall : ([a] ++ Vs).Nodup := by
                  have ht : (([a] ++ Vs) ++ [x]).Nodup := by
                    simpa only [List.nil_append, List.append_assoc] using hUV
                  exact List.Nodup.of_append_left ht
                have hi : Dq q a xs ([a] ++ Vs) =
                    if IsBraidShuffle xs [] Vs then
                      (-1 : R) ^ Vs.length * (suffixPhase q a xs Vs : R) else 0 := by
                  simpa only [List.nil_append] using ih [] Vs htail hsmall
                rw [if_pos rfl, hi]
                rw [shuffle_cons_right_iff x xs [] Vs (Or.inl rfl)]
                simp [suffixPhase, suffixPhase_append_fresh q a x xs Vs hxs]
                by_cases hs : IsBraidShuffle xs [] Vs <;>
                  simp [hs, mul_comm, mul_left_comm, mul_assoc]
                rw [pow_succ]
                ring
              · rw [if_neg hxy]
                have hshuffle : ¬ IsBraidShuffle (x :: xs) [] (Vs ++ [y]) := by
                  rw [shuffle_cons_iff]
                  rintro (⟨U', h, _⟩ | ⟨V', h, _⟩)
                  · cases h
                  · have hr := congrArg List.reverse h
                    simp only [List.reverse_append, List.reverse_cons,
                      List.reverse_nil, List.nil_append] at hr
                    exact hxy (List.cons.inj hr).1.symm
                simp [hshuffle]
      | cons y Us =>
          have hsmallL : (Us ++ [a] ++ V).Nodup := by
            exact (List.nodup_cons.mp (by simpa only [List.cons_append] using hUV)).2
          induction V using List.reverseRecOn with
          | nil =>
              simp only [List.append_nil, Dq, Finsupp.sub_apply,
                Finsupp.smul_apply, smul_eq_mul]
              have hl : left x (Dq q a xs) (y :: Us ++ [a]) =
                  if x = y then Dq q a xs (Us ++ [a]) else 0 := by
                simpa using left_at_target x y a (Dq q a xs) Us []
              have hr : right x (Dq q a xs) (y :: Us ++ [a]) = 0 := by
                simpa using right_at_target_nil x a hxa (Dq q a xs) (y :: Us)
              rw [hl, hr]
              simp only [if_neg hxa, mul_zero, sub_zero]
              by_cases hxy : x = y
              · subst y
                have hi : Dq q a xs (Us ++ [a]) =
                    if IsBraidShuffle xs Us [] then
                      (-1 : R) ^ (0 : Nat) * (suffixPhase q a xs [] : R) else 0 := by
                  simpa only [List.append_nil, List.length_nil] using
                    ih Us [] htail hsmallL
                rw [if_pos rfl, hi]
                rw [shuffle_cons_left_iff x xs Us [] (by simp)]
                simp [suffixPhase]
              · rw [if_neg hxy]
                have hs := shuffle_cons_ne x y hxy xs Us [] (Or.inl rfl)
                simp [hs]
          | append_singleton Vs z _ =>
              simp only [Dq, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
              rw [left_at_target, right_at_target_last x z a]
              by_cases hxy : x = y
              · subst y
                have hxV : x ∉ Vs ++ [z] := by
                  have h := (List.nodup_cons.mp (by simpa only [List.cons_append] using hUV)).1
                  intro hx
                  exact h (by simp [hx])
                have hxz : x ≠ z := by
                  intro h
                  apply hxV
                  simp [h]
                rw [if_pos rfl, if_neg hxz]
                simp only [mul_zero, sub_zero]
                rw [ih Us (Vs ++ [z]) htail hsmallL]
                rw [shuffle_cons_left_iff x xs Us (Vs ++ [z]) hxV]
                simp [suffixPhase, hxV]
              · rw [if_neg hxy]
                simp only [zero_sub]
                by_cases hxz : x = z
                · subst z
                  have hsmallR : ((y :: Us) ++ [a] ++ Vs).Nodup := by
                    exact List.Nodup.of_append_left (by simpa only [List.append_assoc] using hUV)
                  rw [if_pos rfl, ih (y :: Us) Vs htail hsmallR]
                  rw [shuffle_cons_right_iff x xs (y :: Us) Vs
                    (Or.inr ⟨y, Us, rfl, Ne.symm hxy⟩)]
                  simp [suffixPhase, suffixPhase_append_fresh q a x xs Vs hxs]
                  by_cases hs : IsBraidShuffle xs (y :: Us) Vs <;>
                    simp [hs, mul_comm, mul_left_comm, mul_assoc]
                  rw [pow_succ]
                  ring
                · rw [if_neg hxz]
                  have hs := shuffle_cons_ne x y hxy xs Us (Vs ++ [z])
                    (Or.inr ⟨Vs, z, rfl, Ne.symm hxz⟩)
                  simp [hs]

@[simp] theorem qWord_cons (q : α → α → Rˣ) (x y : α) (P : List α) :
    qWord q x (y :: P) = q x y * qWord q x P := rfl

@[simp] theorem qWord_nil (q : α → α → Rˣ) (x : α) :
    qWord q x [] = 1 := rfl

theorem shuffle_mem_left {P₀ U₀ V₀ : List α} (h : IsBraidShuffle P₀ U₀ V₀)
    {y : α} (hy : y ∈ U₀) : y ∈ P₀ := by
  induction h with
  | nil => simp at hy
  | left x h ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · simp [ih hy]
  | right x h ih => simp [ih hy]

theorem shuffle_mem_right {P₀ U₀ V₀ : List α} (h : IsBraidShuffle P₀ U₀ V₀)
    {y : α} (hy : y ∈ V₀) : y ∈ P₀ := by
  induction h with
  | nil => simp at hy
  | left x h ih => simp [ih hy]
  | right x h ih =>
      rename_i P U V
      have hmem : y ∈ V ∨ y = x := by simpa using hy
      rcases hmem with hv | rfl
      · simp [ih hv]
      · simp

theorem filter_mem_cons_fresh (x : α) (P U : List α) (hx : x ∉ P) :
    P.filter (· ∈ x :: U) = P.filter (· ∈ U) := by
  induction P with
  | nil => rfl
  | cons y ys ih =>
      have hyx : y ≠ x := by
        intro h
        apply hx
        simp [h]
      have hxs : x ∉ ys := by
        intro h
        apply hx
        simp [h]
      simp only [List.filter_cons]
      rw [ih hxs]
      simp [hyx]

theorem shuffle_filter_left {P₀ U₀ V₀ : List α} (h : IsBraidShuffle P₀ U₀ V₀)
    (hP : P₀.Nodup) : P₀.filter (· ∈ U₀) = U₀ := by
  induction h with
  | nil => rfl
  | left x h ih =>
      rename_i P U V
      have hx : x ∉ P := (List.nodup_cons.mp hP).1
      have hp : P.Nodup := (List.nodup_cons.mp hP).2
      simp only [List.filter_cons]
      rw [filter_mem_cons_fresh x P U hx, ih hp]
      simp
  | right x h ih =>
      rename_i P U V
      have hx : x ∉ P := (List.nodup_cons.mp hP).1
      have hp : P.Nodup := (List.nodup_cons.mp hP).2
      have hxU : x ∉ U := by
        intro hxU
        exact hx (shuffle_mem_left h hxU)
      simp [List.filter_cons, hxU, ih hp]

theorem qWord_shuffle (q : α → α → Rˣ) (z : α)
    {P₀ U₀ V₀ : List α} (h : IsBraidShuffle P₀ U₀ V₀) :
    qWord q z P₀ = qWord q z U₀ * qWord q z V₀ := by
  induction h with
  | nil => simp [qWord]
  | left x h ih =>
      simp [ih, mul_assoc]
  | right x h ih =>
      simp [qWord_append, ih, mul_comm, mul_left_comm, mul_assoc]

/-- The product over internal pairs in the output right word. -/
def internalPhase (q : α → α → Rˣ) : List α → Rˣ
  | [] => 1
  | x :: xs => qWord q x xs * internalPhase q xs

theorem internalPhase_append_singleton (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x) (V : List α) (x : α) :
    internalPhase q (V ++ [x]) = qWord q x V * internalPhase q V := by
  induction V with
  | nil => simp [internalPhase, qWord]
  | cons y ys ih =>
      simp [internalPhase, qWord_append, ih, hsym y x,
        mul_comm, mul_left_comm, mul_assoc]

/-- Each right letter contributes its phase against the left letters that
still follow it in the original input. These are exactly the inverted cross
pairs of the output shuffle relative to `U ++ V`. -/
def invertedCross (q : α → α → Rˣ) : List α → List α → Rˣ
  | [], _ => 1
  | x :: xs, U =>
      (if x ∈ U then 1 else qWord q x (xs.filter (· ∈ U))) *
        invertedCross q xs U

theorem invertedCross_fresh_left (q : α → α → Rˣ)
    (x : α) (P U : List α) (hx : x ∉ P) :
    invertedCross q P (x :: U) = invertedCross q P U := by
  induction P with
  | nil => rfl
  | cons y ys ih =>
      have hyx : y ≠ x := by
        intro h
        apply hx
        simp [h]
      have hxs : x ∉ ys := by
        intro h
        apply hx
        simp [h]
      simp only [invertedCross]
      rw [ih hxs, filter_mem_cons_fresh x ys U hxs]
      simp [hyx]

/-- Formula (F)'s phase factorization for a genuine positional shuffle.
The only extra algebraic property beyond unit values is q symmetry. -/
theorem suffixPhase_eq_reference_phase (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x) (a : α)
    {P₀ U₀ V₀ : List α} (h : IsBraidShuffle P₀ U₀ V₀)
    (hN : (P₀ ++ [a]).Nodup) :
    suffixPhase q a P₀ V₀ =
      qWord q a V₀ * internalPhase q V₀ * invertedCross q P₀ U₀ := by
  induction h with
  | nil => simp [suffixPhase, internalPhase, invertedCross, qWord]
  | left x h ih =>
      rename_i P U V
      have hsplit : (x :: (P ++ [a])).Nodup := by simpa using hN
      have hx : x ∉ P ++ [a] := (List.nodup_cons.mp hsplit).1
      have htail : (P ++ [a]).Nodup := (List.nodup_cons.mp hsplit).2
      have hxP : x ∉ P := by
        intro hxP
        exact hx (by simp [hxP])
      have hxV : x ∉ V := by
        intro hxV
        exact hxP (shuffle_mem_right h hxV)
      rw [suffixPhase, if_neg hxV, one_mul, ih htail]
      simp [invertedCross, invertedCross_fresh_left q x P U hxP]
  | right x h ih =>
      rename_i P U V
      have hsplit : (x :: (P ++ [a])).Nodup := by simpa using hN
      have hx : x ∉ P ++ [a] := (List.nodup_cons.mp hsplit).1
      have htail : (P ++ [a]).Nodup := (List.nodup_cons.mp hsplit).2
      have hxP : x ∉ P := by
        intro hxP
        exact hx (by simp [hxP])
      have hxU : x ∉ U := by
        intro hxU
        exact hxP (shuffle_mem_left h hxU)
      have hxp : (P : List α).Nodup := List.Nodup.of_append_left htail
      have hcross : invertedCross q (x :: P) U =
          qWord q x U * invertedCross q P U := by
        simp [invertedCross, hxU, shuffle_filter_left h hxp]
      rw [suffixPhase, suffixPhase_append_fresh q a x P V hxP,
        if_pos (by simp), hcross, ih htail,
        internalPhase_append_singleton q hsym V x]
      simp [qWord_append, qWord_shuffle q x h, hsym x a,
        mul_comm, mul_left_comm, mul_assoc]

/-- A conventional head-by-head shuffle predicate. Its right input is the
reversal of the output suffix. The constructors preserve positional labels. -/
inductive IsListShuffle : List α → List α → List α → Prop
  | nil : IsListShuffle [] [] []
  | takeLeft {U W P : List α} (x : α) :
      IsListShuffle U W P → IsListShuffle (x :: U) W (x :: P)
  | takeRight {U W P : List α} (x : α) :
      IsListShuffle U W P → IsListShuffle U (x :: W) (x :: P)

theorem braid_iff_shuffle (P U V : List α) :
    IsBraidShuffle P U V ↔ IsListShuffle U V.reverse P := by
  constructor
  · intro h
    induction h with
    | nil => exact IsListShuffle.nil
    | left x h ih => exact IsListShuffle.takeLeft x ih
    | right x h ih =>
        simpa only [List.reverse_append, List.reverse_singleton,
          List.singleton_append] using
          IsListShuffle.takeRight x ih
  · intro h
    have backward : ∀ {U W P : List α}, IsListShuffle U W P →
        IsBraidShuffle P U W.reverse := by
      intro U W P hs
      induction hs with
      | nil => exact IsBraidShuffle.nil
      | takeLeft x hs ih => exact IsBraidShuffle.left x ih
      | takeRight x hs ih =>
          simpa only [List.reverse_cons] using IsBraidShuffle.right x ih
    simpa using backward h

/-- The full q-Dynkin coefficient in the reference `U ++ V` pair phases.
This is the literal basis coefficient required before any linear extension. -/
theorem Dq_coefficient_reference (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x) (a : α)
    (P U V : List α) (hP : (P ++ [a]).Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    Dq q a P (U ++ [a] ++ V) =
      if IsListShuffle U V.reverse P then
        (-1 : R) ^ V.length *
          ((qWord q a V * internalPhase q V * invertedCross q P U : Rˣ) : R)
      else 0 := by
  rw [Dq_coefficient q a P U V hP hUV]
  rw [← braid_iff_shuffle P U V]
  split_ifs with hs
  · rw [suffixPhase_eq_reference_phase q hsym a hs hP]
  · rfl

theorem Dq_coefficient_support [Nontrivial R] (q : α → α → Rˣ)
    (a : α) (P U V : List α) (hP : (P ++ [a]).Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    Dq q a P (U ++ [a] ++ V) ≠ 0 ↔ IsListShuffle U V.reverse P := by
  rw [Dq_coefficient q a P U V hP hUV, ← braid_iff_shuffle P U V]
  by_cases hs : IsBraidShuffle P U V
  · have hn : (-1 : R) ^ V.length ≠ 0 := by
      have hu : IsUnit (-1 : R) := isUnit_one.neg
      exact (hu.pow V.length).ne_zero
    simp [hs, hn]
  · simp [hs]

theorem Dq_coefficient_reference_perm (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x) (a : α)
    (P U V : List α) (hP : (P ++ [a]).Nodup)
    (hperm : (U ++ [a] ++ V).Perm (P ++ [a])) :
    Dq q a P (U ++ [a] ++ V) =
      if IsListShuffle U V.reverse P then
        (-1 : R) ^ V.length *
          ((qWord q a V * internalPhase q V * invertedCross q P U : Rˣ) : R)
      else 0 := by
  have hUV : (U ++ [a] ++ V).Nodup := hperm.nodup_iff.mpr hP
  exact Dq_coefficient_reference q hsym a P U V hP hUV

/-- Every ordered pair of distinct positions internal to `V`. -/
def internalPairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ internalPairs xs

/-- For each right-routed `v`, pair it with every later left-routed `u` in the
input `P`. This is the literal inverted-cross-pair list. -/
def invertedCrossPairs : List α → List α → List (α × α)
  | [], _ => []
  | x :: xs, U =>
      (if x ∈ U then [] else (xs.filter (· ∈ U)).map (fun y => (x, y))) ++
        invertedCrossPairs xs U

def pairPhase (q : α → α → Rˣ) (pairs : List (α × α)) : Rˣ :=
  (pairs.map (fun p => q p.1 p.2)).prod

theorem internalPhase_eq_pairs (q : α → α → Rˣ) (V : List α) :
    internalPhase q V = pairPhase q (internalPairs V) := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
      simp [internalPhase, internalPairs, pairPhase, qWord, ih,
        List.map_append, List.prod_append]
      rfl

theorem invertedCross_eq_pairs (q : α → α → Rˣ)
    (P U : List α) :
    invertedCross q P U = pairPhase q (invertedCrossPairs P U) := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x ∈ U
      · simp [invertedCross, invertedCrossPairs, pairPhase, hx, ih]
      · simp [invertedCross, invertedCrossPairs, pairPhase, qWord,
          List.map_append, List.prod_append, hx, ih]
        rfl

theorem Dq_coefficient_literal_pairs (q : α → α → Rˣ)
    (hsym : ∀ x y, q x y = q y x) (a : α)
    (P U V : List α) (hP : (P ++ [a]).Nodup)
    (hUV : (U ++ [a] ++ V).Nodup) :
    Dq q a P (U ++ [a] ++ V) =
      if IsListShuffle U V.reverse P then
        (-1 : R) ^ V.length *
          ((qWord q a V * pairPhase q (internalPairs V) *
            pairPhase q (invertedCrossPairs P U) : Rˣ) : R)
      else 0 := by
  rw [Dq_coefficient_reference q hsym a P U V hP hUV,
    internalPhase_eq_pairs, invertedCross_eq_pairs]

end
end YMEYM.BraidedShuffleCoefficient102
