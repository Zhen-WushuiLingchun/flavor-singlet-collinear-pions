import AlgebraAppendicesFrozen
import Mathlib.Tactic

set_option autoImplicit false

namespace PionProjection.PfaffianPhase

open scoped BigOperators

private theorem pfFuel_agree {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (L : List ℕ)
    (f g : ℕ) (he : L.length % 2 = 0) (hf : L.length ≤ 2 * f) (hg : L.length ≤ 2 * g) :
    pfFuel M f L = pfFuel M g L := by
  cases hL : L with
  | nil => simp [pfFuel]
  | cons a U =>
    rw [hL] at he hf hg
    cases f with
    | zero => simp at hf
    | succ f =>
      cases g with
      | zero => simp at hg
      | succ g =>
        simp only [pfFuel]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        have hl := List.length_eraseIdx_of_lt hj'
        simp only [List.length_cons] at hf hg he
        rw [pfFuel_agree M (U.eraseIdx j) f g (by omega) (by omega) (by omega)]
termination_by L.length
decreasing_by simp only [hL, List.length_cons]; omega

private theorem pf_cons_indices {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (a : ℕ) (U : List ℕ)
    (he : (a :: U).length % 2 = 0) :
    pf M (a :: U) = ((List.range U.length).map fun j =>
      (-1 : R) ^ j * M a (U.getD j 0) * pf M (U.eraseIdx j)).sum := by
  change pfFuel M (U.length + 1) (a :: U) = _
  rw [pfFuel]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have hl := List.length_eraseIdx_of_lt hj'
  simp only [List.length_cons] at he
  unfold pf
  rw [pfFuel_agree M (U.eraseIdx j) U.length (U.eraseIdx j).length (by omega) (by omega) (by omega)]

private theorem pf_cons_terms {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (a : ℕ) (U : List ℕ)
    (he : (a :: U).length % 2 = 0) (hn : U.Nodup) :
    pf M (a :: U) = ∑ b ∈ U.toFinset, (-1 : R) ^ U.idxOf b * M a b * pf M (U.erase b) := by
  rw [pf_cons_indices M a U he, List.sum_toFinset _ hn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < U.length := by simpa using hj₂
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem U 0 hj,
      List.erase_eq_eraseIdx_of_idxOf, hn.idxOf_getElem j hj]

private theorem pf_congr_entries {R : Type*} [CommRing R] (M N : ℕ → ℕ → R) (L : List ℕ)
    (he : L.length % 2 = 0) (hn : L.Nodup) (h : ∀ a ∈ L, ∀ b ∈ L, M a b = N a b) :
    pf M L = pf N L := by
  cases hL : L with
  | nil => rfl
  | cons a U =>
    rw [hL] at hn he h
    rw [pf_cons_terms M a U he (List.nodup_cons.mp hn).2,
      pf_cons_terms N a U he (List.nodup_cons.mp hn).2]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    have hlen := List.length_erase_of_mem hb'
    simp only [List.length_cons] at he
    rw [h a (by simp) b (by simp [hb']), pf_congr_entries M N (U.erase b) (by omega)
      ((List.nodup_cons.mp hn).2.erase b)]
    intro x hx y hy
    exact h x (by simp [List.mem_of_mem_erase hx]) y (by simp [List.mem_of_mem_erase hy])
termination_by L.length
decreasing_by simp only [hL, List.length_cons]; omega

private theorem pf_neg_matrix {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (L : List ℕ)
    (he : L.length % 2 = 0) (hn : L.Nodup) :
    pf (fun a b => - M a b) L = (-1 : R) ^ (L.length / 2) * pf M L := by
  cases hL : L with
  | nil => simp [pf, pfFuel]
  | cons a U =>
    rw [hL] at he hn
    rw [pf_cons_terms _ a U he (List.nodup_cons.mp hn).2,
      pf_cons_terms M a U he (List.nodup_cons.mp hn).2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    have hlen := List.length_erase_of_mem hb'
    simp only [List.length_cons] at he ⊢
    have hex : (U.length + 1) / 2 = (U.erase b).length / 2 + 1 := by omega
    rw [pf_neg_matrix M (U.erase b) (by omega) ((List.nodup_cons.mp hn).2.erase b), hex, pow_succ]
    ring
termination_by L.length
decreasing_by simp only [hL, List.length_cons]; omega

private theorem pfFuel_map_labels {R : Type*} [CommRing R] (M : ℕ → ℕ → R)
    (g : ℕ → ℕ) (f : ℕ) (L : List ℕ) :
    pfFuel M f (L.map g) = pfFuel (fun a b => M (g a) (g b)) f L := by
  induction f generalizing L with
  | zero => cases L <;> rfl
  | succ f ih =>
    cases L with
    | nil => rfl
    | cons a U =>
      simp only [List.map_cons, pfFuel, List.length_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [List.eraseIdx_map, ih, List.getD_eq_getElem (U.map g) _ (by simpa using hj'),
        List.getD_eq_getElem U 0 hj', List.getElem_map]

private theorem pf_map_labels {R : Type*} [CommRing R] (M : ℕ → ℕ → R)
    (g : ℕ → ℕ) (L : List ℕ) :
    pf M (L.map g) = pf (fun a b => M (g a) (g b)) L := by
  simp only [pf, List.length_map, pfFuel_map_labels]

private theorem pf_separate {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (L V : List ℕ)
    (heL : L.length % 2 = 0) (heV : V.length % 2 = 0) (hn : (L ++ V).Nodup)
    (hzero : ∀ a ∈ L, ∀ b ∈ V, M a b = 0) : pf M (L ++ V) = pf M L * pf M V := by
  cases hL : L with
  | nil => simp [pf, pfFuel]
  | cons a U =>
    rw [hL] at heL hn hzero
    change (a :: (U ++ V)).Nodup at hn
    have hn' := (List.nodup_cons.mp hn).2
    have hU := (List.nodup_append.mp hn').1
    have he : (a :: (U ++ V)).length % 2 = 0 := by
      simp only [List.length_cons, List.length_append] at heL ⊢
      omega
    change pf M (a :: (U ++ V)) = pf M (a :: U) * pf M V
    rw [pf_cons_terms M a (U ++ V) he hn', pf_cons_terms M a U heL hU]
    have hd : Disjoint U.toFinset V.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx hV
      exact (List.nodup_append.mp hn').2.2 x (List.mem_toFinset.mp hx)
        x (List.mem_toFinset.mp hV) rfl
    rw [List.toFinset_append, Finset.sum_union hd]
    have hz : ∑ b ∈ V.toFinset, (-1 : R) ^ (U ++ V).idxOf b * M a b * pf M ((U ++ V).erase b) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [hzero a (by simp) b (List.mem_toFinset.mp hb), mul_zero, zero_mul]
    rw [hz, add_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    have hlen := List.length_erase_of_mem hb'
    have hnd : (U.erase b ++ V).Nodup := ((List.erase_sublist (l := U) (a := b)).append_right V).nodup hn'
    simp only [List.length_cons] at heL
    rw [List.idxOf_append_of_mem hb', List.erase_append_left V hb', pf_separate M (U.erase b) V
      (by omega) heV hnd (fun x hx y hy => hzero x (by simp [List.mem_of_mem_erase hx]) y hy)]
    ring
termination_by L.length
decreasing_by simp only [hL, List.length_cons]; omega

private def traceWord (i j : ℕ) (U V W : List ℕ) : List ℕ := U ++ (i :: (V ++ (j :: W)))

private theorem inner_sublist (i j : ℕ) (U V W : List ℕ) :
    List.Sublist (U ++ (V ++ W)) (traceWord i j U V W) := by
  unfold traceWord
  exact (List.Sublist.cons i ((List.Sublist.cons j (List.Sublist.refl W)).append_left V)).append_left U

private theorem trace_absent {i j : ℕ} {U V W : List ℕ} (hn : (traceWord i j U V W).Nodup) :
    i ∉ U ++ (V ++ W) ∧ j ∉ U ++ (V ++ W) := by
  have hU := List.nodup_append.mp hn
  have hi := List.nodup_cons.mp hU.2.1
  have hV := List.nodup_append.mp hi.2
  have hj := List.nodup_cons.mp hV.2.1
  have hiU : i ∉ U := fun h => hU.2.2 i h i (by simp) rfl
  have hjU : j ∉ U := fun h => hU.2.2 j h j (by simp) rfl
  have hjV : j ∉ V := fun h => hV.2.2 j h j (by simp) rfl
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hiU h
    · exact hi.1 ((List.Sublist.cons j (List.Sublist.refl W)).append_left V |>.subset h)
  · simp [hjU, hjV, hj.1]

private def IsolatedPair {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (i j : ℕ) : Prop :=
  ∀ a b : ℕ, (a = i ∧ b ≠ j) ∨ (a = j ∧ b ≠ i) ∨ (b = i ∧ a ≠ j) ∨ (b = j ∧ a ≠ i) → M a b = 0

/-- Removing the isolated pair gives one transposition for each intervening index. -/
private theorem pf_isolated_pair {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (i j : ℕ)
    (hij : i ≠ j) (hzero : IsolatedPair M i j) (U V W : List ℕ)
    (he : (traceWord i j U V W).length % 2 = 0) (hn : (traceWord i j U V W).Nodup) :
    pf M (traceWord i j U V W) = (-1 : R) ^ V.length * M i j * pf M (U ++ (V ++ W)) := by
  cases hU : U with
  | nil =>
    rw [hU] at he hn
    change pf M (i :: (V ++ (j :: W))) = _
    have hn' : (i :: (V ++ (j :: W))).Nodup := hn
    have hN := (List.nodup_cons.mp hn').2
    have hN' := List.nodup_append.mp hN
    have hjV : j ∉ V := fun h => hN'.2.2 j h j (by simp) rfl
    rw [pf_cons_terms M i (V ++ (j :: W)) he hN, Finset.sum_eq_single j]
    · rw [List.idxOf_append_of_notMem hjV, List.idxOf_cons_self, Nat.add_zero,
        List.erase_append_right _ hjV, List.erase_cons_head]
      rfl
    · intro b _ hbj
      rw [hzero i b (Or.inl ⟨rfl, hbj⟩), mul_zero, zero_mul]
    · intro h
      exact (h (List.mem_toFinset.mpr (by simp))).elim
  | cons a U =>
    rw [hU] at he hn
    let T := traceWord i j U V W
    let D := U ++ (V ++ W)
    have hnT : (a :: T).Nodup := hn
    have hT := (List.nodup_cons.mp hnT).2
    have hab : a ≠ i ∧ a ≠ j := by
      constructor <;> intro hab <;> apply (List.nodup_cons.mp hnT).1 <;> simp [T, traceWord, hab]
    have hND := (inner_sublist i j U V W).nodup hT
    have heD : (a :: D).length % 2 = 0 := by
      simp only [traceWord, List.length_append, List.length_cons] at he
      simp only [D, List.length_cons, List.length_append]
      omega
    have hAbs := trace_absent hT
    have hfin : T.toFinset = insert i (insert j D.toFinset) := by
      ext b
      simp only [List.mem_toFinset, T, D, traceWord, List.mem_append, List.mem_cons, Finset.mem_insert]
      tauto
    have hjD : j ∉ D.toFinset := fun h => hAbs.2 (List.mem_toFinset.mp h)
    have hiD' : i ∉ D := hAbs.1
    have hiD : i ∉ insert j D.toFinset := by simp [hij, hiD']
    change pf M (a :: T) = (-1 : R) ^ V.length * M i j * pf M (a :: D)
    rw [pf_cons_terms M a T he hT, pf_cons_terms M a D heD hND, hfin,
      Finset.sum_insert hiD, Finset.sum_insert hjD,
      hzero a i (Or.inr (Or.inr (Or.inl ⟨rfl, hab.2⟩))),
      hzero a j (Or.inr (Or.inr (Or.inr ⟨rfl, hab.1⟩)))]
    simp only [mul_zero, zero_mul, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hbD := List.mem_toFinset.mp hb
    have hbT := (inner_sublist i j U V W).subset hbD
    have hbi : b ≠ i := fun h => hAbs.1 (h ▸ hbD)
    have hbj : b ≠ j := fun h => hAbs.2 (h ▸ hbD)
    have hbi' : ¬ (i == b) := by simpa only [beq_iff_eq] using hbi.symm
    have hbj' : ¬ (j == b) := by simpa only [beq_iff_eq] using hbj.symm
    have hstep (U' V' W' : List ℕ) (hshort : U'.length < (a :: U).length)
        (ht : T.erase b = traceWord i j U' V' W') (hd : D.erase b = U' ++ (V' ++ W'))
        (hp : (-1 : R) ^ T.idxOf b * (-1 : R) ^ V'.length =
          (-1 : R) ^ D.idxOf b * (-1 : R) ^ V.length) :
        (-1 : R) ^ T.idxOf b * M a b * pf M (T.erase b) =
          (-1 : R) ^ V.length * M i j * ((-1 : R) ^ D.idxOf b * M a b * pf M (D.erase b)) := by
      have hNt : (traceWord i j U' V' W').Nodup := ht ▸ hT.erase b
      have he' : (traceWord i j U' V' W').length % 2 = 0 := by
        have hErase : (T.erase b).length = T.length - 1 := List.length_erase_of_mem hbT
        have hPos : 0 < T.length := List.length_pos_of_mem hbT
        have heT : (T.length + 1) % 2 = 0 := he
        rw [← ht]
        omega
      rw [ht, hd, pf_isolated_pair M i j hij hzero U' V' W' he' hNt]
      calc
        _ = ((-1 : R) ^ T.idxOf b * (-1 : R) ^ V'.length) *
            (M a b * M i j * pf M (U' ++ (V' ++ W'))) := by ring
        _ = _ := by rw [hp]; ring
    by_cases hbU : b ∈ U
    · refine hstep (U.erase b) V W (by have := List.length_erase_of_mem hbU; simp; omega) ?_ ?_ ?_
      · exact List.erase_append_left _ hbU
      · exact List.erase_append_left _ hbU
      · simp only [T, traceWord, D, List.idxOf_append_of_mem hbU]
    have hbVW := (List.mem_append.mp hbD).resolve_left hbU
    by_cases hbV : b ∈ V
    · have hvlen := List.length_erase_of_mem hbV
      have hPos := List.length_pos_of_mem hbV
      refine hstep U (V.erase b) W (by simp) ?_ ?_ ?_
      · simp only [T, traceWord, List.erase_append_right _ hbU,
          List.erase_cons_tail hbi', List.erase_append_left _ hbV]
      · simp only [D, List.erase_append_right _ hbU, List.erase_append_left _ hbV]
      · rw [← pow_add, ← pow_add]
        congr 1
        simp only [T, traceWord, D, List.idxOf_append_of_notMem hbU, List.idxOf_cons_ne _ hbi.symm,
          List.idxOf_append_of_mem hbV]
        omega
    · refine hstep U V (W.erase b) (by simp) ?_ ?_ ?_
      · simp only [T, traceWord, List.erase_append_right _ hbU, List.erase_append_right _ hbV,
          List.erase_cons_tail hbi', List.erase_cons_tail hbj']
      · simp only [D, List.erase_append_right _ hbU, List.erase_append_right _ hbV]
      · have hidx : T.idxOf b = D.idxOf b + 2 := by
          simp only [T, traceWord, D, List.idxOf_append_of_notMem hbU, List.idxOf_append_of_notMem hbV,
            List.idxOf_cons_ne _ hbi.symm, List.idxOf_cons_ne _ hbj.symm]
          omega
        rw [hidx, pow_add]
        norm_num
termination_by U.length
decreasing_by simpa only [hU] using hshort

/-- The reduced phase follows from the two block identities by multiplication in the field. -/
theorem reduced_phase_of_blocks {K : Type*} [Field K] (n i j : ℕ) (h₄ : 4 ≤ n) (he : n % 2 = 0)
    (denominator pfA pfB pfPsi : K)
    (hB : pfB = (-1 : K) ^ (i + j + 1) * (-1 : K) ^ ((n - 2) / 2) * pfA / denominator)
    (hPsi : pfPsi = pfA * pfB) :
    (-1 : K) ^ (i + j) / denominator * pfPsi =
      (-1 : K) ^ (n / 2) * ((-1 : K) ^ (i + j) / denominator * pfA) ^ 2 := by
  have hpow : n / 2 = (n - 2) / 2 + 1 := by omega
  rw [hPsi, hB, hpow, pow_succ, pow_succ]
  simp only [div_eq_mul_inv]
  ring

private theorem range_trace (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (List.range n).map (· + 1) =
      traceWord i j (List.range' 1 (i-1)) (List.range' (i+1) (j-i-1)) (List.range' (j+1) (n-j)) := by
  have hstartj : i + 1 + (j - i - 1) = j := by omega
  have hstarti : 1 + (i - 1) = i := by omega
  rw [List.range_eq_range', ← List.range'_succ_left]
  change List.range' 1 n = _
  symm
  unfold traceWord
  have hjword : j :: List.range' (j+1) (n-j) = List.range' (i+1+(j-i-1)) (n-j+1) :=
    congrArg (fun start => List.range' start (n-j+1)) hstartj.symm
  rw [hjword, List.range'_append_1, ← List.range'_succ]
  have hiword : List.range' i (j-i-1 + (n-j+1) + 1) =
      List.range' (1+(i-1)) (j-i-1 + (n-j+1) + 1) :=
    congrArg (fun start => List.range' start _) hstarti.symm
  rw [hiword, List.range'_append_1]
  congr 1
  omega

private theorem filter_trace (i j : ℕ) (U V W : List ℕ)
    (hn : (traceWord i j U V W).Nodup) :
    (traceWord i j U V W).filter (fun a => a ≠ i ∧ a ≠ j) = U ++ (V ++ W) := by
  let p (a : ℕ) := decide (a ≠ i ∧ a ≠ j)
  change (traceWord i j U V W).filter p = _
  have hAbs := trace_absent hn
  have hi0 : p i = false := by simp [p]
  have hj0 : p j = false := by simp [p]
  have hfilter (L : List ℕ) (hL : ∀ a ∈ L, a ∈ U ++ (V ++ W)) :
      L.filter p = L := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hi : a ≠ i := fun h => hAbs.1 (h ▸ hL a ha)
    have hj : a ≠ j := fun h => hAbs.2 (h ▸ hL a ha)
    simp [p, hi, hj]
  simp only [traceWord, List.filter_append, List.filter_cons, hi0, hj0, Bool.false_eq_true, ite_false,
    hfilter U (fun a ha => by simp [ha]),
    hfilter V (fun a ha => by simp [ha]),
    hfilter W (fun a ha => by simp [ha])]

theorem pfaffian_phase : PfaffianPhaseContract := by
  intro K _ _ n z kk i j hn he hi hij hj _hkk _hz A Bm Psi all rest both pfA'
  let U := List.range' 1 (i - 1)
  let V := List.range' (i + 1) (j - i - 1)
  let W := List.range' (j + 1) (n - j)
  have hij' := ne_of_lt hij
  have hAll : all = traceWord i j U V W := range_trace n i j hi hij hj
  have hl : all.length = n := by simp [all]
  have hInj : Function.Injective (fun x : ℕ => x + 1) := fun _ _ h => Nat.add_right_cancel h
  have hAllND : all.Nodup := List.nodup_range.map hInj
  have hTraceND : (traceWord i j U V W).Nodup := hAll ▸ hAllND
  have hRest : rest = U ++ (V ++ W) := by
    change all.filter _ = _
    rw [hAll, filter_trace i j U V W hTraceND]
  have hRestLen : rest.length = n - 2 := by
    simp only [hAll, traceWord, List.length_append, List.length_cons] at hl
    simp only [hRest, List.length_append]
    omega
  have hRestEven : rest.length % 2 = 0 := by rw [hRestLen]; omega
  have hRestND : rest.Nodup := by rw [hRest]; exact (inner_sublist i j U V W).nodup hTraceND
  have hlabels (a : ℕ) (ha : a ∈ all) : 1 ≤ a ∧ a ≤ n := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hk' := List.mem_range.mp hk
    omega
  have hRestLabels (a : ℕ) (ha : a ∈ rest) : 1 ≤ a ∧ a ≤ n :=
    hlabels a (List.mem_of_mem_filter ha)
  have hRestNe (a : ℕ) (ha : a ∈ rest) : a ≠ i ∧ a ≠ j := by
    rw [hRest] at ha
    have h := trace_absent hTraceND
    exact ⟨fun ha' => h.1 (ha' ▸ ha), fun ha' => h.2 (ha' ▸ ha)⟩
  have hisolated : IsolatedPair Bm i j := by
    intro a b hs
    rcases hs with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · simp [Bm, hb, hij']
    · simp [Bm, hb, Ne.symm hij']
    · simp [Bm, ha, hij']
    · simp [Bm, ha, Ne.symm hij']
  have hPhase : (-1 : K) ^ V.length = (-1 : K) ^ (i + j + 1) := by
    have hpow : i + j + 1 = V.length + 2 * (i + 1) := by simp [V]; omega
    rw [hpow, pow_add, pow_mul]
    norm_num
  have hBmRest : pf Bm rest = pf (fun a b => - A a b) rest := by
    apply pf_congr_entries Bm _ rest hRestEven hRestND
    intro a ha b hb
    obtain ⟨hai, haj⟩ := hRestNe a ha
    obtain ⟨hbi, hbj⟩ := hRestNe b hb
    by_cases hab : a = b <;> simp [Bm, A, hab, hai, haj, hbi, hbj]
  have hB : pf Bm all = (-1 : K) ^ (i + j + 1) * (-1 : K) ^ ((n - 2) / 2) *
      pf A rest / (z i - z j) := by
    have hEven : (traceWord i j U V W).length % 2 = 0 := by rw [← hAll, hl]; exact he
    calc
      pf Bm all = (-1 : K) ^ V.length * Bm i j * pf Bm rest := by
        have h := pf_isolated_pair Bm i j hij' hisolated U V W hEven hTraceND
        rw [← hRest, ← hAll] at h
        exact h
      _ = _ := by
        rw [hPhase, hBmRest, pf_neg_matrix A rest hRestEven hRestND, hRestLen]
        simp [Bm, hij', div_eq_mul_inv]
        ring
  let offset := all.map (· + n)
  have hfull : (List.range (2 * n)).map (· + 1) = all ++ offset := by
    rw [show 2 * n = n + n by omega, List.range_add, List.map_append]
    congr 1
    simp only [offset, all, List.map_map]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply]
    omega
  have hOffLabels (a : ℕ) (ha : a ∈ offset) : n < a := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have := (hlabels k hk).1
    omega
  have hOffFilt : offset.filter (fun a => a ≠ i ∧ a ≠ j) = offset := by
    apply List.filter_eq_self.mpr
    intro a ha
    have h := hOffLabels a ha
    have hai : a ≠ i := by omega
    have haj : a ≠ j := by omega
    simp [hai, haj]
  have hBoth : both = rest ++ offset := by
    change ((List.range (2 * n)).map (· + 1)).filter _ = _
    rw [hfull, List.filter_append, hOffFilt]
  have hBothND : (rest ++ offset).Nodup := by
    rw [← hBoth]
    exact (List.nodup_range.map hInj).filter _
  have hOffEven : offset.length % 2 = 0 := by simpa [offset, hl] using he
  have hAblock : pf Psi rest = pf A rest := by
    apply pf_congr_entries Psi A rest hRestEven hRestND
    intro a ha b hb
    simp [Psi, (hRestLabels a ha).2, (hRestLabels b hb).2]
  have hBblock : pf Psi offset = pf Bm all := by
    rw [show offset = all.map (· + n) from rfl, pf_map_labels]
    apply pf_congr_entries _ Bm all (by rw [hl]; exact he) hAllND
    intro a ha b hb
    have ha' : n < a + n := by have := (hlabels a ha).1; omega
    have hb' : n < b + n := by have := (hlabels b hb).1; omega
    simp [Psi, ha', hb', Nat.not_le.mpr ha']
  have hPsi : pf Psi both = pf A rest * pf Bm all := by
    rw [hBoth, pf_separate Psi rest offset hRestEven hOffEven hBothND, hAblock, hBblock]
    intro a ha b hb
    have ha' := (hRestLabels a ha).2
    have hb' := hOffLabels b hb
    simp [Psi, ha', Nat.not_le.mpr hb', Nat.not_lt.mpr ha']
  exact ⟨hB, hPsi, reduced_phase_of_blocks n i j hn he (z i - z j) (pf A rest)
    (pf Bm all) (pf Psi both) hB hPsi⟩

end PionProjection.PfaffianPhase
