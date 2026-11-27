import YMEYM.Round8CayleyPartitions
import YMEYM.PionProjectionRational

/-! Single-channel residue of the ordered Cayley recursion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PionProjection.Residues.CayleyCut
noncomputable section

open YMEYM CayleyTrees ActualVectorCutCollapsed ActualVectorCutCollapsedWords TensorGenerators275

private theorem alt_sublist {α : Type*} : ∀ w : List α, (alt w).Sublist w
  | [] => .slnil
  | [_a] => List.Sublist.refl _
  | a :: b :: w => (alt_sublist w).cons b |>.cons_cons a

private theorem sum_flatten_eq {V : Type*} [AddMonoid V] (parts : List (List V)) :
    parts.flatten.sum = (parts.map List.sum).sum := by
  induction parts with
  | nil => rfl
  | cons a parts ih => simp [List.sum_append, ih]

private theorem sum_marked {α A : Type*} [AddMonoid A] (l : List α) (p : α → Prop)
    [DecidablePred p] (f : α → A) :
    (l.map (fun a => if p a then f a else 0)).sum = ((l.filter (fun a => decide (p a))).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

section Word

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def wordMass (B : LinearMap.BilinForm K V) (q : ℕ → V) (w : List ℕ) : K := prop B (w.map q)
def wordCurr (B : LinearMap.BilinForm K V) (q : ℕ → V) (w : List ℕ) : K := curr B (w.map q)
def wordNumer (B : LinearMap.BilinForm K V) (q : ℕ → V) (w : List ℕ) : K := numer B (w.map q)
def wordVertex (B : LinearMap.BilinForm K V) (q : ℕ → V) (parts : List (List ℕ)) : K :=
  vertex B (parts.map (List.map q))

theorem wordNumer_eq (B : LinearMap.BilinForm K V) (q : ℕ → V) (w : List ℕ) :
    wordNumer B q w = ((oddSplits w).map (fun p => wordVertex B q p * (p.map (wordCurr B q)).prod)).sum := by
  simp only [wordNumer, CayleyTrees.numer_eq, oddSplits_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, wordVertex, wordCurr, List.map_map]
  rfl

theorem wordCurr_eq (B : LinearMap.BilinForm K V) (q : ℕ → V) {w : List ℕ} (h : w.length ≠ 1) :
    wordCurr B q w = -(wordNumer B q w) / wordMass B q w :=
  curr_of_length_ne_one B (by simpa only [List.length_map] using h)

end Word

section RegularWords

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K]
variable (ev : R →+* K) (BF : LinearMap.BilinForm (FractionRing R) (σ → FractionRing R))
  (BK : LinearMap.BilinForm K (σ → K)) (qF : ℕ → σ → FractionRing R) (qK : ℕ → σ → K)
variable (hPair : ∀ i j, RegularAt ev (BF (qF i) (qF j)) (BK (qK i) (qK j)))

include hPair

private theorem regularAt_bilin_sum (A B : List ℕ) :
    RegularAt ev (BF (mom qF A) (mom qF B)) (BK (mom qK A) (mom qK B)) := by
  induction A with
  | nil => simpa only [mom_nil, map_zero, LinearMap.zero_apply] using (regularAt_zero (ev := ev))
  | cons a A ih =>
    simp only [mom_cons, map_add, LinearMap.add_apply]
    apply RegularAt.add _ ih
    clear ih
    induction B with
    | nil => simpa only [mom_nil, map_zero] using (regularAt_zero (ev := ev))
    | cons b B ih => simpa only [mom_cons, map_add] using (hPair a b).add ih

theorem wordMass_regular (X : List ℕ) : RegularAt ev (wordMass BF qF X) (wordMass BK qK X) :=
  regularAt_bilin_sum ev BF BK qF qK hPair X X

private theorem wordVertex_regular (parts : List (List ℕ)) :
    RegularAt ev (wordVertex BF qF parts) (wordVertex BK qK parts) := by
  simp only [wordVertex, vertex, List.length_map, oddSum, alt_map, ← List.map_flatten]
  exact (((regularAt_one (ev := ev)).neg).pow _).mul (regularAt_bilin_sum ev BF BK qF qK hPair _ _)

private theorem wordCurr_regular {T I X : List ℕ} (hX : X <:+: T) (hXlt : X.length < T.length)
    (hne : ¬ I <:+: X)
    (hReg : ∀ Y : List ℕ, Y <:+: T → 2 ≤ Y.length → Y.length < T.length → Y ≠ I →
      wordMass BK qK Y ≠ 0) (hx : X ≠ []) : RegularAt ev (wordCurr BF qF X) (wordCurr BK qK X) := by
  by_cases h1 : X.length = 1
  · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [wordCurr, List.map_cons, List.map_nil, curr_singleton]
    exact regularAt_one
  · have hN := cayleyNumer_regular ev BF BK qF qK hPair X (by
      intro Y hY h3 h2 hOdd
      exact hReg Y (hY.trans hX) (by omega) (by omega) (fun he => hne (he ▸ hY)))
    rw [wordCurr_eq BF qF h1, wordCurr_eq BK qK h1]
    have hLen := List.length_pos_of_ne_nil hx
    exact hN.neg.div (wordMass_regular ev BF BK qF qK hPair X)
      (hReg X hX (by omega) hXlt (fun h => hne (h.symm ▸ ⟨[], [], by simp⟩)))

end RegularWords

section OneCut

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K]
variable (ev : R →+* K) (BF : LinearMap.BilinForm (FractionRing R) (σ → FractionRing R))
  (BK : LinearMap.BilinForm K (σ → K)) (qF : ℕ → σ → FractionRing R) (qK : ℕ → σ → K)
variable (hPair : ∀ i j, RegularAt ev (BF (qF i) (qF j)) (BK (qK i) (qK j)))
variable {head node : ℕ} {tail T : List ℕ}
local notation "I" => head :: tail
local notation "C" => contract head tail node
local notation "qC" => cutMom qK I node
local notation "sF" => wordMass BF qF I
local notation "vL" => -wordNumer BK qK I

private theorem mass_contract {X : List ℕ} (hd : X.Nodup) (hn : node ∉ X) (hi : I <:+: X) :
    wordMass BK qC (C X) = wordMass BK qK X := by
  have hm := mom_contract qK (contract_of_infix hd hn hi).1
  change BK (mom qC (C X)) (mom qC (C X)) = BK (mom qK X) (mom qK X)
  rw [hm]

private theorem vertex_contract {X : List ℕ} (hd : X.Nodup) (hn : node ∉ X) {p : List (List ℕ)}
    (hp : p ∈ oddSplits X) (hg : ContainsPart I p) :
    wordVertex BK qK p = wordVertex BK qC (p.map C) := by
  have hs : oddSum (p.map (List.map qK)) = oddSum ((p.map C).map (List.map qC)) := by
    simp only [oddSum, alt_map, sum_flatten_eq, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro X hX
    exact (mom_contract qK (part_expand_contract hd hn hp hg ((alt_sublist p).subset hX))).symm
  simp only [wordVertex, vertex, List.length_map, hs]

private theorem uncut_contracted_curr {X : List ℕ} (hn : node ∉ X)
    (hout : ∀ a ∈ X, a ∉ I) : wordCurr BK qC (C X) = wordCurr BK qK X := by
  rw [contract_eq_of_outside head node tail hout]
  unfold wordCurr
  congr 1
  apply List.map_congr_left
  intro a ha
  have h : a ≠ node := fun h => hn (h ▸ ha)
  exact Function.update_of_ne h _ _

variable (hReg : ∀ X : List ℕ, X <:+: T → 2 ≤ X.length → X.length < T.length → X ≠ (head :: tail) →
      wordMass BK qK X ≠ 0)

include hPair hReg in
private theorem numerator_cut_step (hd : T.Nodup) (hn : node ∉ T) (hOdd : (head :: tail).length % 2 = 1)
    (hCut : wordMass BK qK I = 0) {U : List ℕ} (hUT : U <:+: T) (hIU : I <:+: U)
    (hcur : ∀ X : List ℕ, X <:+: U → X.length < U.length → I <:+: X →
      RegularAt ev (sF * wordCurr BF qF X) (vL * wordCurr BK qC (C X))) :
    RegularAt ev (sF * wordNumer BF qF U) (vL * wordNumer BK qC (C U)) := by
  let F (p : List (List ℕ)) := wordVertex BF qF p * (p.map (wordCurr BF qF)).prod
  let G (p : List (List ℕ)) := wordVertex BK qC p * (p.map (wordCurr BK qC)).prod
  have hdu := hUT.sublist.nodup hd
  have hnu : node ∉ U := fun h => hn (hUT.sublist.subset h)
  have hzero : RegularAt ev sF 0 := hCut ▸ wordMass_regular ev BF BK qF qK hPair I
  have hzCurr {p : List (List ℕ)} (hp : p ∈ oddSplits U) {X : List ℕ} (hX : X ∈ p) (hIX : ¬ I <:+: X) :
      RegularAt ev (wordCurr BF qF X) (wordCurr BK qK X) := by
    have hXU := (flatten_of_mem_oddSplits hp) ▸ List.infix_of_mem_flatten hX
    exact wordCurr_regular ev BF BK qF qK hPair (hXU.trans hUT)
      (lt_of_lt_of_le (length_lt_of_mem_oddSplits hp hX) hUT.length_le) hIX hReg
      ((mem_oddSplits_iff.mp hp).2.1 X hX)
  have hTerm (p : List (List ℕ)) (hp : p ∈ oddSplits U) :
      RegularAt ev (sF * F p) (if ContainsPart I p then vL * G (p.map C) else 0) := by
    by_cases hg : ContainsPart I p
    · rw [ite_eq_left hg]
      have hGood := hg
      obtain ⟨X, hx, hIX⟩ := hGood
      have hXU := (flatten_of_mem_oddSplits hp) ▸ List.infix_of_mem_flatten hx
      have hX := hcur X hXU (length_lt_of_mem_oddSplits hp hx) hIX
      have hVert := wordVertex_regular ev BF BK qF qK hPair p
      rw [vertex_contract BK qK hdu hnu hp hg] at hVert
      obtain ⟨l, r, hp', hOut⟩ := marked_other_family hdu hp hx hIX
      have hOther (Y : List ℕ) (hy : Y ∈ l ++ r) :
          RegularAt ev (wordCurr BF qF Y) (wordCurr BK qC (C Y)) := by
        have hm : Y ∈ p := by rw [hp']; simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
        have hYn : node ∉ Y := fun h => hnu
          (((flatten_of_mem_oddSplits hp) ▸ List.infix_of_mem_flatten hm).sublist.subset h)
        rw [uncut_contracted_curr BK qK hYn (hOut Y hy)]
        exact hzCurr hp hm (fun h => hOut Y hy head (h.sublist.subset (by simp)) (by simp))
      have hl := regularAt_list_prod l (wordCurr BF qF) (wordCurr BK qC ∘ C)
        (fun Y hy => hOther Y (List.mem_append_left _ hy))
      have hr := regularAt_list_prod r (wordCurr BF qF) (wordCurr BK qC ∘ C)
        (fun Y hy => hOther Y (List.mem_append_right _ hy))
      have ht := hVert.mul (hl.mul (hX.mul hr))
      rw [hp'] at ht ⊢
      simp only [F, G, List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.map_map] at ht ⊢
      convert ht using 1 <;> ring
    · rw [ite_eq_right hg]
      have hpReg := regularAt_list_prod p (wordCurr BF qF) (wordCurr BK qK)
        (fun X hX => hzCurr hp hX (fun h => hg ⟨X, hX, h⟩))
      simpa only [F, zero_mul] using hzero.mul ((wordVertex_regular ev BF BK qF qK hPair p).mul hpReg)
  have hSum := regularAt_list_sum (oddSplits U) (fun p => sF * F p)
    (fun p => if ContainsPart I p then vL * G (p.map C) else 0) hTerm
  simp only [List.sum_map_mul_left, sum_marked] at hSum
  have hPerm := ((partition_permutation hdu hnu hIU hOdd).map G).sum_eq
  simp only [List.map_map, Function.comp_def] at hPerm
  rw [hPerm] at hSum
  simpa only [wordNumer_eq, F, G] using hSum

include hPair hReg in
theorem local_cut (hd : T.Nodup) (hn : node ∉ T) (hIT : I <:+: T) (hOdd : (head :: tail).length % 2 = 1)
    (hI : 2 ≤ (head :: tail).length) (hDen : sF ≠ 0) (hCut : wordMass BK qK I = 0) :
    RegularAt ev (sF * wordNumer BF qF T) (vL * wordNumer BK qC (C T)) := by
  have hLeft : RegularAt ev (wordNumer BF qF I) (wordNumer BK qK I) := by
    apply cayleyNumer_regular ev BF BK qF qK hPair I
    intro X hX h3 hlt _
    refine hReg X (hX.trans hIT) (by omega) (by have := hIT.length_le; omega) ?_
    intro he
    subst X
    omega
  have hhc := (List.nodup_cons.mp (hIT.sublist.nodup hd)).1
  have hCur : ∀ X : List ℕ, X <:+: T → X.length < T.length → I <:+: X →
      RegularAt ev (sF * wordCurr BF qF X) (vL * wordCurr BK qC (C X)) := by
    intro X
    induction hX : X.length using Nat.strong_induction_on generalizing X with
    | h m ih =>
      intro hXT hlt hIX
      by_cases he : X = I
      · subst X
        rw [contract_cut head node tail hhc, wordCurr_eq BF qF (w := I) (by omega)]
        simp only [wordCurr, List.map_cons, List.map_nil, curr_singleton, mul_one]
        have hf : sF * (-wordNumer BF qF I / sF) = -(wordNumer BF qF I) := by field_simp
        rw [hf]
        exact hLeft.neg
      · have hIL := hIX.length_le
        have hStrict : (head :: tail).length < X.length := by
          rcases hIX with ⟨l, r, hr⟩
          by_contra! hh
          have hlens := congrArg List.length hr
          simp only [List.length_append] at hlens
          have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hrest : r = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst l; subst r
          apply he
          simpa using hr.symm
        have hXc := contract_length_of_infix (node := node) (hXT.sublist.nodup hd) hIX
        have hMass := mass_contract BK qK (hXT.sublist.nodup hd) (fun hm => hn (hXT.sublist.subset hm)) hIX
        have hN := numerator_cut_step ev BF BK qF qK hPair hReg hd hn hOdd hCut hXT hIX
          (fun Y hY hYlt hIY => ih Y.length (by omega) Y rfl (hY.trans hXT) (by omega) hIY)
        rw [wordCurr_eq BF qF (w := X) (by omega), wordCurr_eq BK qC (w := C X) (by omega), hMass]
        have hD := wordMass_regular ev BF BK qF qK hPair X
        have hv := hN.neg.div hD (hReg X hXT (by omega) (by omega) he)
        convert hv using 1 <;> ring
  exact numerator_cut_step ev BF BK qF qK hPair hReg hd hn hOdd hCut (⟨[], [], by simp⟩ : T <:+: T) hIT
    (fun X hX hlt hIX => hCur X hX hlt hIX)

end OneCut

end
end PionProjection.Residues.CayleyCut
