import YMEYM.DotsBlockAlgebraGeneral
import YMEYM.ActualLocalLStraddle

/-! General block transport of the literal local recursion. The copied 248
closed-form lemmas are newly compiled in a private renamed module; every new
weighted statement here is proved from their full types and shuffle primitivity.
Primitivity is sufficient only for these whole-block transports. It is not used
as a replacement for the actual straddle theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.DotsWeightedLTransport

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentLinear DiskShufflePrimitive
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral

variable {K : Type*} [Field K]

/-- The sign needed at the left endpoint of the second row word. -/
theorem signed_reflection (f : List ℕ → K) (hf : Primitive f) {σ : List ℕ} (hσ : σ ≠ []) :
    (-1 : K) ^ σ.length * f σ.reverse = -f σ := by
  obtain ⟨A, a, rfl⟩ : ∃ A a, σ = A ++ [a] :=
    ⟨σ.dropLast, σ.getLast hσ, (List.dropLast_append_getLast hσ).symm⟩
  have h := ActualPeriodReconstruction137.primitive_front_KK f hf A [] a
  simp only [List.append_nil, shuffles_nil_right, List.map_singleton, List.sum_singleton] at h
  simp only [List.length_append, List.length_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append, pow_succ]
  rw [mul_comm ((-1 : K) ^ A.length) (-1), mul_assoc, ← h, neg_one_mul]

/-- The singleton-marker source, with a full arbitrary primitive block.
This is the all-length replacement of the explicit three-letter L_end source. -/
theorem weighted_bracket (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (X D : List ℕ) (hfree : ∀ r ∈ T, r ∉ X) :
    WS T f (fun τ => linearRec t X σ (D ++ τ)) =
      f σ * (if X = D then (T.map fun y => wt t y X).sum else 0) := by
  have hσnd := hσ.nodup_iff.mpr hTnd
  unfold WS
  rw [sum_perms_head hTnd hTne]
  have hhead : ∀ y ∈ T,
      ((T.erase y).permutations'.map fun τ =>
        linearRec t X σ (D ++ y :: τ) * f (y :: τ)).sum =
        f σ * (if X = D then wt t y X else 0) := by
    intro y hy
    obtain ⟨A, B, hrow⟩ := List.append_of_mem (hσ.mem_iff.mpr hy)
    have hp : (A ++ B).Perm (T.erase y) := by
      have h := ((List.perm_middle (l₁ := A) (l₂ := B) (a := y)).symm.trans
        (hrow ▸ hσ)).erase y
      simpa using h
    have hABnd := hp.nodup_iff.mpr (hTnd.erase y)
    have hrev : (A.reverse ++ B).Perm (T.erase y) :=
      ((List.reverse_perm A).append_right B).trans hp
    have hshuffle : (shuffles A.reverse B).Nodup :=
      shuffles_nodup_disj (hrev.nodup_iff.mpr (hTnd.erase y))
    have hind := sum_perms_ind (hTnd.erase y) hshuffle
      (fun w hw => (perm_of_mem_shuffles _ _ w hw).trans hrev) (fun w => f (y :: w))
    have hterm : ∀ τ ∈ (T.erase y).permutations',
        linearRec t X σ (D ++ y :: τ) * f (y :: τ) =
        ((-1 : K) ^ A.length * (if X = D then wt t y X else 0)) *
          (if τ ∈ shuffles A.reverse B then f (y :: τ) else 0) := by
      intro τ hτ
      have hτp := List.mem_permutations'.mp hτ
      rw [hrow, cf_lb t X D y (hfree y hy) τ A B (hτp.trans hp.symm)
        (hτp.nodup_iff.mpr (hTnd.erase y))
        (fun hm => List.Nodup.not_mem_erase hTnd (hτp.subset hm))
        (fun r hr => hfree r (List.mem_of_mem_erase (hτp.subset hr)))]
      by_cases hm : τ ∈ shuffles A.reverse B <;> simp [hm]
    rw [List.map_congr_left hterm, List.sum_map_mul_left, hind]
    have hKK := ActualPeriodReconstruction137.primitive_front_KK f hf A B y
    have hKK' : f σ = (-1 : K) ^ A.length *
        ((shuffles A.reverse B).map fun w => f (y :: w)).sum := by
      simpa only [hrow, List.append_assoc, List.singleton_append] using hKK
    rw [hKK']
    ring
  rw [List.map_congr_left hhead]
  by_cases h : X = D <;> simp [h, List.sum_map_mul_left]

/-- Whole block at the end of the first row word, with a nonempty free
second word. It gives the right-endpoint part of general L transport. -/
theorem weighted_first_suffix (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hσ : σ.Perm T) (X Y D : List ℕ) (hY : Y ≠ [])
    (hfree : ∀ r ∈ T, r ∉ X ∧ r ∉ Y) :
    WS T f (fun τ => linearRec t (X ++ σ) Y (D ++ τ)) =
      f σ * linearRec t X Y D := by
  have hterm : ∀ τ, τ.Perm T →
      linearRec t (X ++ σ) Y (D ++ τ) = if σ = τ then linearRec t X Y D else 0 := by
    intro τ hτ
    have h := cf_C1 t X Y D hY τ σ [] (by simpa using hτ.trans hσ.symm)
      (hτ.nodup_iff.mpr hTnd) (fun r hr => hfree r (hτ.subset hr))
    simpa only [List.nil_append, List.reverse_nil, shuffles_nil_right,
      List.mem_singleton, List.length_nil, pow_zero, one_mul, eq_comm] using h
  rw [WS_congr T f _ _ hterm, WS_point T f hTnd hσ]
  ring

/-- Whole block at the end of a second row word with a nonempty free prefix. -/
theorem weighted_second_suffix (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hσ : σ.Perm T) (X Y D : List ℕ) (hY : Y ≠ [])
    (hfree : ∀ r ∈ T, r ∉ X ∧ r ∉ Y) :
    WS T f (fun τ => linearRec t X (Y ++ σ) (D ++ τ)) =
      f σ * linearRec t X Y D := by
  have hterm : ∀ τ, τ.Perm T →
      linearRec t X (Y ++ σ) (D ++ τ) = if σ = τ then linearRec t X Y D else 0 := by
    intro τ hτ
    exact cf_Vr t X Y D hY τ σ (hτ.trans hσ.symm).length_eq.symm
      (fun r hr => ⟨(hfree r (hτ.subset hr)).1,
        head_ne_of_not_mem (hfree r (hτ.subset hr)).2⟩)
  rw [WS_congr T f _ _ hterm, WS_point T f hTnd hσ]
  ring

/-- Whole block at the beginning of the second row word. Its reversal sign
is fixed by primitivity, and produces the negative left endpoint. -/
theorem weighted_second_prefix (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (X Y D : List ℕ) (hY : Y ≠ []) (hfree : ∀ r ∈ T, r ∉ X ∧ r ∉ Y) :
    WS T f (fun τ => linearRec t X (σ ++ Y) (D ++ τ)) =
      -(f σ * linearRec t X Y D) := by
  have hterm : ∀ τ, τ.Perm T → linearRec t X (σ ++ Y) (D ++ τ) =
      if σ.reverse = τ then (-1 : K) ^ σ.length * linearRec t X Y D else 0 := by
    intro τ hτ
    have h := cf_C1 t X Y D hY τ [] σ (by simpa using hτ.trans hσ.symm)
      (hτ.nodup_iff.mpr hTnd) (fun r hr => hfree r (hτ.subset hr))
    simpa only [List.append_nil, shuffles_nil_left, List.mem_singleton, eq_comm] using h
  rw [WS_congr T f _ _ hterm, WS_point T f hTnd ((List.reverse_perm σ).trans hσ)]
  have hσne : σ ≠ [] := fun h => hTne (List.Perm.nil_eq (h ▸ hσ)).symm
  have hs := signed_reflection f hf hσne
  calc _ = ((-1 : K) ^ σ.length * f σ.reverse) * linearRec t X Y D := by ring
    _ = _ := by rw [hs]; ring

/-- A terminal column block cannot be consumed by three free row endpoints. -/
theorem terminal_zero (t : ℕ → ℕ → K) (T : List ℕ) (hTne : T ≠ [])
    (U V D : List ℕ)
    (hU : ∀ r ∈ T, U.getLast? ≠ some r)
    (hVr : ∀ r ∈ T, V.getLast? ≠ some r)
    (hVl : ∀ r ∈ T, V.head? ≠ some r) {τ : List ℕ} (hτ : τ.Perm T) :
    linearRec t U V (D ++ τ) = 0 := by
  have hne : τ ≠ [] := fun h => hTne (List.Perm.nil_eq (h ▸ hτ)).symm
  obtain ⟨W, r, h⟩ : ∃ W r, τ = W ++ [r] :=
    ⟨τ.dropLast, τ.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hr : r ∈ T := hτ.subset (by rw [h]; simp)
  rw [h, ← List.append_assoc]
  exact peel_zero t (hU r hr) (hVr r hr) (hVl r hr)
    (fun e => hVl r hr (by rw [e]; rfl))

variable {g : ℕ → ℕ} {κ : ℕ}

/-- The pure source case: the row second word is exactly the marker. -/
theorem L_end_single (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (G : GoodB g κ T) (U D : List ℕ) (hU : κ ∉ U) (hD : κ ∉ D) :
    WS T f (fun τ => linearRec t (E g κ σ U) (E g κ σ [κ]) (E g κ τ (D ++ [κ]))) =
      f σ * linearRec (ctab t g κ σ) U [κ] (D ++ [κ]) := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil T hTne
  have GG := G.toGood hr
  simp only [E_free hU, E_snoc_k_free _ hD, E_cons_k, E_nil, List.append_nil]
  rw [weighted_bracket t T σ f hTnd hTne hσ hf (U.map g) (D.map g)
    (fun r hr => G.free hU hr)]
  rw [peel_V1 _ U D κ κ (getLast_ne_of_not_mem hU)]
  have hif : (U.map g = D.map g) ↔ U = D := G.map_inj hU hD
  have hsum : (T.map fun y => wt t y (U.map g)).sum = wt (ctab t g κ σ) κ U := by
    rw [wt_kB t G σ hU]
    exact (hσ.map (fun y => wt t y (U.map g))).sum_eq.symm
  simp only [true_and, hif, hsum]

/-- General terminal-marker L transport. All cases of marker placement in
both row words, including a singleton marker and reversed left endpoint,
are included. This whole-block theorem does not assume local straddle zero. -/
theorem L_end (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (G : GoodB g κ T) (D U V : List ℕ) (hD : κ ∉ D)
    (hUV : (U ++ V).Nodup) (hk : κ ∈ U ++ V) :
    WS T f (fun τ => linearRec t (E g κ σ U) (E g κ σ V) (E g κ τ (D ++ [κ]))) =
      f σ * linearRec (ctab t g κ σ) U V (D ++ [κ]) := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil T hTne
  have GG := G.toGood hr
  obtain ⟨hUnd, hVnd, hdis⟩ := List.nodup_append.mp hUV
  rcases List.mem_append.mp hk with hkU | hkV
  · have hV : κ ∉ V := fun hv => hdis κ hkU κ hv rfl
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hkU
    obtain ⟨hA, hB⟩ := not_mem_mid hUnd
    simp only [E_mid σ hA hB, E_free hV, E_snoc_k_free _ hD]
    by_cases hBn : B = []
    · subst B
      simp only [List.map_nil, List.append_nil] at *
      by_cases hVn : V = []
      · subst V
        simp [L_nil_V, WS]
      · rw [weighted_first_suffix t T σ f hTnd hσ (A.map g) (V.map g) (D.map g)
          (by simpa using hVn) (fun y hy => ⟨G.free hA hy, G.free hV hy⟩)]
        rw [peel_U _ A V D κ κ hV, ite_eq_left rfl,
          L_free t σ GG D A V hD hA hV]
    · have hBm : B.map g ≠ [] := by simpa using hBn
      have hzero : WS T f (fun τ =>
          linearRec t (A.map g ++ (σ ++ B.map g)) (V.map g) (D.map g ++ τ)) = 0 := by
        apply WS_zero
        intro τ hτ
        apply terminal_zero t T hTne _ _ _
          (fun y hy => by
            simpa only [List.append_assoc] using
              getLast_append_ne hBm (G.free hB hy) (A.map g ++ σ))
          (fun y hy => getLast_ne_of_not_mem (G.free hV hy))
          (fun y hy => head_ne_of_not_mem (G.free hV hy)) hτ
      have hlast : (A ++ κ :: B).getLast? ≠ some κ := by
        simpa only [List.append_assoc, List.singleton_append] using
          getLast_append_ne hBn hB (A ++ [κ])
      rw [hzero, peel_zero _ hlast (getLast_ne_of_not_mem hV)
        (head_ne_of_not_mem hV) (single_ne_of_not_mem hV), mul_zero]
  · have hU : κ ∉ U := fun hu => hdis κ hu κ hkV rfl
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hkV
    obtain ⟨hA, hB⟩ := not_mem_mid hVnd
    by_cases hAn : A = []
    · subst A
      simp only [List.nil_append] at *
      by_cases hBn : B = []
      · subst B
        simpa using L_end_single t T σ f hTnd hTne hσ hf G U D hU hD
      · simp only [E_free hU, E_cons_k, E_free hB, E_snoc_k_free _ hD]
        rw [weighted_second_prefix t T σ f hTnd hTne hσ hf
          (U.map g) (B.map g) (D.map g) (by simpa using hBn)
          (fun y hy => ⟨G.free hU hy, G.free hB hy⟩)]
        rw [peel_Vl _ U B D κ κ (getLast_ne_of_not_mem hU)
          (getLast_ne_of_not_mem hB) hBn, ite_eq_left rfl,
          L_free t σ GG D U B hD hU hB]
        ring
    · by_cases hBn : B = []
      · subst B
        simp only [List.append_nil, List.map_nil, E_mid σ hA (List.not_mem_nil),
          E_free hU, E_snoc_k_free _ hD, List.append_nil]
        rw [weighted_second_suffix t T σ f hTnd hσ (U.map g) (A.map g) (D.map g)
          (by simpa using hAn) (fun y hy => ⟨G.free hU hy, G.free hA hy⟩)]
        rw [peel_Vr _ U A D κ κ (getLast_ne_of_not_mem hU)
          (head_ne_of_not_mem hA) hAn, ite_eq_left rfl,
          L_free t σ GG D U A hD hU hA]
      · simp only [E_mid σ hA hB, E_free hU, E_snoc_k_free _ hD]
        have hAm : A.map g ≠ [] := by simpa using hAn
        have hBm : B.map g ≠ [] := by simpa using hBn
        have hzero : WS T f (fun τ => linearRec t (U.map g)
            (A.map g ++ (σ ++ B.map g)) (D.map g ++ τ)) = 0 := by
          apply WS_zero
          intro τ hτ
          apply terminal_zero t T hTne _ _ _
            (fun y hy => getLast_ne_of_not_mem (G.free hU hy))
            (fun y hy => by
              simpa only [List.append_assoc] using
                getLast_append_ne hBm (G.free hB hy) (A.map g ++ σ))
            (fun y hy => by rw [head_append_ne_nil hAm]; exact head_ne_of_not_mem (G.free hA hy)) hτ
        have hlast : (A ++ κ :: B).getLast? ≠ some κ := by
          simpa only [List.append_assoc, List.singleton_append] using
            getLast_append_ne hBn hB (A ++ [κ])
        rw [hzero, peel_zero _ (getLast_ne_of_not_mem hU) hlast
          (by rw [head_append_ne_nil hAn]; exact head_ne_of_not_mem hA)
          (by intro e; have he := congrArg List.head? e
              rw [head_append_ne_nil hAn, List.head?_cons] at he
              exact head_ne_of_not_mem hA he), mul_zero]

/-- General denominator-free whole-block L transport. The only condition on
the numerator function is genuine shuffle primitivity. No straddle-zero
condition is included, and no condition is imposed on the table. -/
theorem L_fact (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (G : GoodB g κ T) (D : List ℕ) :
    ∀ U V : List ℕ, D.Nodup → κ ∈ D → (U ++ V).Nodup → κ ∈ U ++ V →
      WS T f (fun τ => linearRec t (E g κ σ U) (E g κ σ V) (E g κ τ D)) =
        f σ * linearRec (ctab t g κ σ) U V D := by
  have hσne : σ ≠ [] := by
    intro e
    subst σ
    exact hTne (by simpa using hσ.symm)
  induction D using List.reverseRecOn with
  | nil => intro U V _ h; exact absurd h List.not_mem_nil
  | append_singleton D a ih =>
    intro U V hD hkD hUV hk
    by_cases ha : a = κ
    · subst a
      exact L_end t T σ f hTnd hTne hσ hf G D U V (not_mem_mid hD).1 hUV hk
    · have hkD' : κ ∈ D := by
        rcases List.mem_append.mp hkD with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm ha
      have hDn : D.Nodup := hD.sublist (List.sublist_append_left _ _)
      rw [WS_congr T f _ _ (fun τ hτ => L_stepB t G hσne
        (fun b hb => hσ.subset hb) ha U V D hk
        (hσ.length_eq.trans hτ.length_eq.symm) (fun b hb => hτ.subset hb)),
        WS_add, WS_sub, WS_add, WS_ite, WS_ite, WS_ite, WS_ite,
        WS_point T f hTnd hσ, L_snoc]
      have i1 : (if U.getLast? = some a then WS T f (fun τ =>
          linearRec t (E g κ σ U.dropLast) (E g κ σ V) (E g κ τ D)) else 0) =
          f σ * (if U.getLast? = some a then
            linearRec (ctab t g κ σ) U.dropLast V D else 0) := by
        by_cases h : U.getLast? = some a
        · rw [ite_eq_left h, ite_eq_left h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.dropLast_sublist U).append (List.Sublist.refl V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ (mem_dropLast_of h (Ne.symm ha) h1)
          · exact List.mem_append_right _ h1
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      have i2 : (if V.getLast? = some a then WS T f (fun τ =>
          linearRec t (E g κ σ U) (E g κ σ V.dropLast) (E g κ τ D)) else 0) =
          f σ * (if V.getLast? = some a then
            linearRec (ctab t g κ σ) U V.dropLast D else 0) := by
        by_cases h : V.getLast? = some a
        · rw [ite_eq_left h, ite_eq_left h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.Sublist.refl U).append (List.dropLast_sublist V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (mem_dropLast_of h (Ne.symm ha) h1)
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      have i3 : (if V.head? = some a then WS T f (fun τ =>
          linearRec t (E g κ σ U) (E g κ σ V.tail) (E g κ τ D)) else 0) =
          f σ * (if V.head? = some a then
            linearRec (ctab t g κ σ) U V.tail D else 0) := by
        by_cases h : V.head? = some a
        · rw [ite_eq_left h, ite_eq_left h]
          refine ih _ _ hDn hkD'
            (hUV.sublist ((List.Sublist.refl U).append (List.tail_sublist V))) ?_
          rcases List.mem_append.mp hk with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (mem_tail_of h (Ne.symm ha) h1)
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      have i4 : (if V = [a] ∧ U = D then wt (ctab t g κ σ) a U * f σ else 0) =
          f σ * (if V = [a] ∧ U = D then wt (ctab t g κ σ) a U else 0) := by
        split_ifs <;> ring
      rw [i1, i2, i3, i4]
      ring

end

end YMEYM.DotsWeightedLTransport
