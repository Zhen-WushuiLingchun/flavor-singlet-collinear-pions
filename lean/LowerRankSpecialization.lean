import AlgebraAppendicesFrozen
import YMEYM.PionProjectionKinematics
import YMEYM.PionProjectionRational
import YMEYM.DiskPeriodHomogeneity
import Mathlib.Tactic

set_option autoImplicit false

namespace PionProjection.KLTResidue

open YMEYM DiskPeriodBG DiskKernelRows
open scoped BigOperators

noncomputable section

section Specialization

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable (ev : R →+* K) (g : ℕ → ℕ → FractionRing R) (s : ℕ → ℕ → K)

private theorem regular_sA (h : ∀ a b, RegularAt ev (g a b) (s a b)) (A : List ℕ) :
    RegularAt ev (sA g A) (sA s A) := by
  induction A with
  | nil => exact regularAt_zero
  | cons a A ih =>
    exact (regularAt_list_sum A _ _ (fun b _ => by unfold sp; split <;> apply h)).add ih

private theorem regular_numer_aux (A B : List ℕ)
    (h : ∀ p ∈ decomp2 A, ∀ V : List ℕ,
      RegularAt ev (phi g p.1 V).1 (phi s p.1 V).1 ∧ RegularAt ev (phi g p.2 V).1 (phi s p.2 V).1) :
    RegularAt ev (numer g A B).1 (numer s A B).1 := by
  simp only [numer, numerAux, quadPart, DiskPeriodHomogeneity.fst_list_sum, List.map_map, Function.comp_def]
  apply regularAt_list_sum
  intro a ha
  apply regularAt_list_sum
  intro b _
  have h₁ := ((h a ha b.1).1).mul ((h a ha b.2).2)
  have h₂ := ((h a ha b.2).1).mul ((h a ha b.1).2)
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

private theorem left_right_infix (A : List ℕ) (p : List ℕ × List ℕ) (hp : p ∈ decomp2 A) :
    p.1.IsInfix A ∧ p.2.IsInfix A := by
  rw [← (decomp2_spec A p hp).2.2]
  exact ⟨⟨[], p.2, by simp⟩, ⟨p.1, [], by simp⟩⟩

private theorem regular_phi (A B : List ℕ)
    (h : ∀ T : List ℕ, T.IsInfix A → 2 ≤ T.length →
      RegularAt ev (sA g T) (sA s T) ∧ sA s T ≠ 0) :
    RegularAt ev (phi g A B).1 (phi s A B).1 := by
  induction hlen : A.length using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hP : B.Perm A
    · cases A with
      | nil => simpa only [phi_nil] using (regularAt_zero (ev := ev))
      | cons a A =>
        cases A with
        | nil =>
          obtain rfl := List.perm_singleton.mp hP
          simpa [phi_single] using (regularAt_one (ev := ev))
        | cons a' A =>
          have h2 : 2 ≤ (a :: a' :: A).length := by simp
          rw [phi_val g h2 hP, phi_val s h2 hP]
          have hc := h _ (List.infix_refl _) h2
          refine (regular_numer_aux ev g s _ _ ?_).div hc.1 hc.2
          intro p hp V
          have hsub := left_right_infix _ p hp
          have hlt := decomp2_len hp
          exact ⟨ih _ (hlen ▸ hlt.1) p.1 V (fun U hu => h U (hu.trans hsub.1)) rfl,
            ih _ (hlen ▸ hlt.2) p.2 V (fun U hu => h U (hu.trans hsub.2)) rfl⟩
    · rw [phi_zero_of_not_perm g hP, phi_zero_of_not_perm s hP]
      exact regularAt_zero

private theorem regular_numer (A B : List ℕ)
    (h : ∀ T : List ℕ, T.IsInfix A → 2 ≤ T.length → T.length < A.length →
      RegularAt ev (sA g T) (sA s T) ∧ sA s T ≠ 0) :
    RegularAt ev (numer g A B).1 (numer s A B).1 := by
  apply regular_numer_aux
  intro p hp V
  have hsub := left_right_infix _ p hp
  have hlt := decomp2_len hp
  exact ⟨regular_phi ev g s p.1 V (fun U hu h2 => h U (hu.trans hsub.1) h2
    (hu.sublist.length_le.trans_lt hlt.1)),
    regular_phi ev g s p.2 V (fun U hu h2 => h U (hu.trans hsub.2) h2
      (hu.sublist.length_le.trans_lt hlt.2))⟩

private theorem regular_sum {ι : Type*} (S : Finset ι)
    (x : ι → FractionRing R) (a : ι → K) (h : ∀ i ∈ S, RegularAt ev (x i) (a i)) :
    RegularAt ev (∑ i ∈ S, x i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (regularAt_zero (ev := ev))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem regular_prod {ι : Type*} (S : Finset ι)
    (x : ι → FractionRing R) (a : ι → K) (h : ∀ i ∈ S, RegularAt ev (x i) (a i)) :
    RegularAt ev (∏ i ∈ S, x i) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (regularAt_one (ev := ev))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem regular_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (FractionRing R)) (N : Matrix ι ι K) (h : ∀ i j, RegularAt ev (M i j) (N i j)) :
    RegularAt ev M.det N.det := by
  simp only [Matrix.det_apply']
  apply regular_sum
  intro p _
  have hsgn : RegularAt ev ((p.sign : ℤ) : FractionRing R) ((p.sign : ℤ) : K) := by
    simpa only [map_intCast] using (regularAt_of_base (ev := ev) ((p.sign : ℤ) : R))
  exact hsgn.mul (regular_prod ev Finset.univ _ _ fun i _ => h (p i) i)

private theorem regular_nonzero {a : FractionRing R} {b : K} (h : RegularAt ev a b) (hne : b ≠ 0) : a ≠ 0 := by
  obtain ⟨A, D, hD, hEq, hVal⟩ := h
  intro h0
  rw [h0, mul_zero] at hEq
  have hz : A = 0 := (IsFractionRing.injective R (FractionRing R)) (hEq.symm.trans (map_zero _).symm)
  rw [hz, map_zero] at hVal
  exact (mul_ne_zero hD hne) hVal

end Specialization

private def entryPoly (m a b : ℕ) : HiddenZeros.ShellRing (m-1) :=
  if h : (1 ≤ a ∧ a ≤ m-1) ∧ (1 ≤ b ∧ b ≤ m-1) then
    HiddenZeros.shellS (m-1) ⟨a-1, by omega⟩ ⟨b-1, by omega⟩
  else 0

private theorem shellTable_eq_entryPoly (m a b : ℕ) :
    shellTable m a b = algebraMap _ _ (entryPoly m a b) := by
  rw [shellTable, entryPoly]
  split <;> simp

private def positivePoint {r : ℕ} (omission e : HiddenZeros.Pair r) : ℝ :=
  1 - (if e = omission then (Fintype.card (HiddenZeros.Pair r) : ℝ) + 1 else 0)

private def witnessEval {r : ℕ} (omission : HiddenZeros.Pair r) : HiddenZeros.ShellRing r →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (positivePoint omission)

private theorem positivePoint_sum {r : ℕ} (omission : HiddenZeros.Pair r) :
    (∑ e, positivePoint omission e) = -1 := by
  simp [positivePoint, Finset.sum_sub_distrib]

private theorem witnessEval_shellS_of_lt {r : ℕ} (omission : HiddenZeros.Pair r) (a b : Fin r)
    (hab : a < b) (hne : (a,b) ≠ omission.val) :
    witnessEval omission (HiddenZeros.shellS r a b) = 1 := by
  by_cases h : a.val = 0 ∧ b.val = 1
  · rw [HiddenZeros.shellS, ite_eq_left (Or.inl h), map_neg, map_sum]
    have evX (e : HiddenZeros.Pair r) : witnessEval omission (MvPolynomial.X e) = positivePoint omission e := by
      simp [witnessEval]
    simp only [evX, positivePoint_sum, neg_neg]
  · have hs : HiddenZeros.shellS r a b = MvPolynomial.X ⟨(a,b), hab, h⟩ :=
      smallS_free (n := r+1) hab h
    rw [hs]
    simp [witnessEval, positivePoint, show (⟨(a,b), hab, h⟩ : HiddenZeros.Pair r) ≠ omission
      from fun he => hne (congrArg Subtype.val he)]

private theorem witnessEval_shellS {r : ℕ} (omission : HiddenZeros.Pair r) (a b : Fin r)
    (hab : a ≠ b) (hne : (a,b) ≠ omission.val) (hrev : (b,a) ≠ omission.val) :
    witnessEval omission (HiddenZeros.shellS r a b) = 1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact witnessEval_shellS_of_lt omission a b h hne
  · have hsym : HiddenZeros.shellS r a b = HiddenZeros.shellS r b a := smallS_symm (r+1) a b
    rw [hsym]
    exact witnessEval_shellS_of_lt omission b a h hrev

private theorem sA_of_matching_pairs {K : Type*} [Field K] (s t : ℕ → ℕ → K) (A : List ℕ)
    (hN : A.Nodup) (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a b = t a b) : sA s A = sA t A := by
  induction A with
  | nil => rfl
  | cons a T ih =>
    simp only [sA]
    have hn' := List.nodup_cons.mp hN
    rw [ih hn'.2 (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hne : a ≠ b := fun e => hn'.1 (e.symm ▸ hb)
    unfold sp
    split
    · exact h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne
    · exact h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hne.symm

private theorem proper_subword_excludes_ends {a b : ℕ} (L T : List ℕ)
    (hN : (a :: L ++ [b]).Nodup) (hsub : T.IsInfix (a :: L ++ [b]))
    (hlen : T.length < (a :: L ++ [b]).length) : ¬ (a ∈ T ∧ b ∈ T) := by
  rintro ⟨hleft, hright⟩
  obtain ⟨P,Q,h⟩ := hsub
  have hnd : (P ++ T ++ Q).Nodup := h.symm ▸ hN
  have hP : P = [] := by
    cases P with
    | nil => rfl
    | cons p P =>
      have h' : p :: (P ++ T ++ Q) = a :: L ++ [b] := h
      have hPa := (List.cons.inj h').1
      have hnb := (List.nodup_cons.mp (show (p :: (P ++ T ++ Q)).Nodup from hnd)).1
      exact (hnb (by simp [hPa, hleft])).elim
  have hQ : Q = [] := by
    induction Q using List.reverseRecOn with
    | nil => rfl
    | append_singleton Q q _ =>
      have h' : (P ++ T ++ Q) ++ [q] = (a :: L) ++ [b] := by simpa only [List.append_assoc] using h
      have hqb : q = b := by
        have hm := congrArg List.getLast? h'
        simpa only [List.getLast?_concat, Option.some.injEq] using hm
      have hd : ((P ++ T ++ Q) ++ [q]).Nodup := by simpa only [List.append_assoc] using hnd
      exact ((List.nodup_append.mp hd).2.2 b (by simp [hright]) q (by simp) hqb.symm).elim
  have hlen_eq := congrArg List.length h
  simp only [hP, hQ, List.nil_append, List.append_nil] at hlen_eq
  omega

private theorem row_word_info {m : ℕ} (hm : 3 ≤ m) (β : List ℕ) (hβ : β ∈ columns m) :
    (1 :: β ++ [m-1]).Nodup ∧ ∀ a ∈ (1 :: β ++ [m-1]), 1 ≤ a ∧ a ≤ m-1 := by
  have hp : β.Perm (hardLabels m) := List.mem_permutations'.mp hβ
  have hLabel (a : ℕ) (h : a ∈ β) : 2 ≤ a ∧ a ≤ m-2 := by
    have hr := List.mem_range'_1.mp (hp.mem_iff.mp h)
    omega
  have hN : β.Nodup := hp.nodup_iff.mpr List.nodup_range'
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · have := (hLabel 1 h).1
        omega
      · simp only [List.mem_singleton] at h
        omega
    · refine List.nodup_append.mpr ⟨hN, by simp, ?_⟩
      intro a ha b hb hEq
      simp only [List.mem_singleton] at hb
      have := (hLabel a ha).2
      omega
  · intro a h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    rcases List.mem_append.mp h with h | h
    · have h2 := hLabel a h
      omega
    · simp only [List.mem_singleton] at h
      omega

private theorem nonempty_row_not_anchor {m : ℕ} (hm : 4 ≤ m) (β : List ℕ) (hβ : β ∈ columns m)
    (W : List ℕ) (hW : W.IsInfix (1 :: β ++ [m-1])) (hproper : W.length < (1 :: β ++ [m-1]).length) :
    W.Nodup ∧ (∀ a ∈ W, 1 ≤ a ∧ a ≤ m-1) ∧ ¬ (1 ∈ W ∧ m-1 ∈ W) := by
  have hrow := row_word_info (show 3 ≤ m by omega) β hβ
  exact ⟨hW.sublist.nodup hrow.1, fun a ha => hrow.2 a (hW.sublist.subset ha),
    proper_subword_excludes_ends β W hrow.1 hW hproper⟩

private theorem ones_infix_value {m : ℕ} (hm : 4 ≤ m) (β : List ℕ) (hβ : β ∈ columns m)
    (W : List ℕ) (hW : W.IsInfix (1 :: β ++ [m-1])) (hproper : W.length < (1 :: β ++ [m-1]).length)
    (omission : HiddenZeros.Pair (m-1))
    (hval₁ : omission.val.1.val = 0) (hval₂ : omission.val.2.val = m-2) :
    RegularAt (witnessEval omission) (sA (shellTable m) W) (sA (fun _ _ => (1:ℝ)) W) := by
  let ev := witnessEval omission
  let s a b := ev (entryPoly m a b)
  have hpair (a b : ℕ) : RegularAt ev (shellTable m a b) (s a b) := by
    rw [shellTable_eq_entryPoly]
    exact regularAt_of_base (entryPoly m a b)
  have hvalue := regular_sA ev (shellTable m) s hpair W
  have hw := nonempty_row_not_anchor hm β hβ W hW hproper
  have heq : sA s W = sA (fun _ _ => (1:ℝ)) W := by
    apply sA_of_matching_pairs _ _ W hw.1
    intro a ha b hb hab
    have hla := hw.2.1 a ha
    have hlb := hw.2.1 b hb
    let x : Fin (m-1) := ⟨a-1, by omega⟩
    let y : Fin (m-1) := ⟨b-1, by omega⟩
    have hx : x.val = a-1 := rfl
    have hy : y.val = b-1 := rfl
    have hxy : x ≠ y := by
      intro h
      have he := congrArg Fin.val h
      exact hab (by omega)
    have hn : (x,y) ≠ omission.val := by
      intro he
      have h₁ := congrArg (fun e : Fin (m-1) × Fin (m-1) => e.1.val) he
      have h₂ := congrArg (fun e : Fin (m-1) × Fin (m-1) => e.2.val) he
      change x.val = omission.val.1.val at h₁
      change y.val = omission.val.2.val at h₂
      have ha' : a = 1 := by omega
      have hb' : b = m-1 := by omega
      exact hw.2.2 ⟨ha' ▸ ha, hb' ▸ hb⟩
    have hr : (y,x) ≠ omission.val := by
      intro he
      have h₁ := congrArg (fun e : Fin (m-1) × Fin (m-1) => e.1.val) he
      have h₂ := congrArg (fun e : Fin (m-1) × Fin (m-1) => e.2.val) he
      change y.val = omission.val.1.val at h₁
      change x.val = omission.val.2.val at h₂
      have hb' : b = 1 := by omega
      have ha' : a = m-1 := by omega
      exact hw.2.2 ⟨hb' ▸ hb, ha' ▸ ha⟩
    change ev (entryPoly m a b) = 1
    rw [entryPoly, dite_eq_left ⟨hla,hlb⟩]
    exact witnessEval_shellS omission x y hxy hn hr
  exact heq ▸ hvalue

/-- At a legal chart point every proper row interval has the value at the positive unit table. -/
theorem lower_rank_same_regular (m : ℕ) (hm : 4 ≤ m)
    (hones : ∀ W : List ℕ, 2 ≤ W.length → sA (fun _ _ => (1:ℝ)) W ≠ 0) :
    let cols := columns m
    ∃ ev : HiddenZeros.ShellRing (m-1) →+* ℝ,
      RegularAt ev
        (Matrix.of fun (p q : Fin cols.length) =>
          (numer (shellTable m) (1 :: cols.get p ++ [m-1]) (1 :: cols.get q ++ [m-1])).1).det
        (Matrix.of fun (p q : Fin cols.length) =>
          (numer (fun _ _ => (1:ℝ)) (1 :: cols.get p ++ [m-1]) (1 :: cols.get q ++ [m-1])).1).det := by
  classical
  let a : Fin (m-1) := ⟨0, by omega⟩
  let b : Fin (m-1) := ⟨m-2, by omega⟩
  let omission : HiddenZeros.Pair (m-1) := ⟨(a,b), by change 0 < m-2; omega,
    by change ¬ (0 = 0 ∧ m-2 = 1); omega⟩
  let cols := columns m
  refine ⟨witnessEval omission, regular_det _ _ _ ?_⟩
  intro p q
  apply regular_numer _ (shellTable m) (fun _ _ => (1:ℝ)) _ _
  intro W hW hlen hproper
  exact ⟨ones_infix_value hm (cols.get p) (List.get_mem cols p) W hW hproper omission rfl rfl, hones W hlen⟩

theorem lower_rank_three_regular :
    let cols := columns 3
    ∃ ev : HiddenZeros.ShellRing (3-1) →+* ℝ,
      RegularAt ev
        (Matrix.of fun (p q : Fin cols.length) =>
          (numer (shellTable 3) (1 :: cols.get p ++ [3-1]) (1 :: cols.get q ++ [3-1])).1).det
        (Matrix.of fun (p q : Fin cols.length) =>
          (numer (fun _ _ => (1:ℝ)) (1 :: cols.get p ++ [3-1]) (1 :: cols.get q ++ [3-1])).1).det := by
  let cols := columns 3
  let ev : HiddenZeros.ShellRing (3-1) →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun _ => 0)
  refine ⟨ev, regular_det _ _ _ ?_⟩
  intro p q
  have hcol : columns 3 = [[]] := rfl
  have hget : cols.get p = [] := by simpa only [cols, hcol, List.mem_singleton] using List.get_mem cols p
  apply regular_numer ev (shellTable 3) (fun _ _ => (1:ℝ)) _ _
  intro W _ hlen hproper
  change W.length < (1 :: cols.get p ++ [3-1]).length at hproper
  have ht : (1 :: cols.get p ++ [3-1]).length = 2 := by rw [hget]; rfl
  rw [ht] at hproper
  omega

theorem nonzero_at_regular_value {R K : Type*} [CommRing R] [IsDomain R] [Field K] {ev : R →+* K}
    {a : FractionRing R} {b : K} (h : RegularAt ev a b) (hn : b ≠ 0) : a ≠ 0 :=
  regular_nonzero ev h hn

end
end PionProjection.KLTResidue
