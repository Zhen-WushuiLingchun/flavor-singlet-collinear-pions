import YMEYM.CayleyTrees

/-!
# Component 131: the coupled quartic branch recursions from the literal Cayley recursion

Objects. `curr`, `numer`, `vertex`, `prop`, `oddSum`, `alt`, `splits`, `oddSplits` are the
existing literal Cayley objects of `YMEYM.CayleyTrees` (paper `eq:alln-action`, `J_C`).
`negCurrent` is the literal finite formula of the second line of paper
`eq:qtds-current-dictionary`,
`J_Q^-(w) = Σ_{r≥0} (-1)^r Σ_{w = w₁⋯w_{2r+1}, blocks nonempty} Π J_C(w_j)`.
`triples w` lists the positional decompositions `w = u ++ v ++ z` into nonempty blocks.

Main results (all from `curr_eq`/`numer_eq` through `numer_eq`, `curr_of_length_ne_one`,
`numer_of_even`, `mem_splits_iff`, `nodup_splits`; nothing is assumed about `negCurrent`):
* `quartic_plus` (B1, `(+,-,+)` branch):
  `S_w J(w) = 2 Σ_{w=uvz} G(K_u,K_z) J(u) J_Q^-(v) J(z)`;
* `quartic_minus` (B2, `(-,+,-)` branch):
  `S_w J_Q^-(w) = -2 Σ_{w=uvz} G(K_v,K_w) J_Q^-(u) J(v) J_Q^-(z)`;
under `hsymm` (symmetric `G`), `hmass` (massless letters) and `hprop` (nonzero propagators of
all odd infixes of length `≥ 3`, including `w`). `hw`, `hodd` are kept in the packet-form
signatures but are not used: `quartic_plus_general`/`quartic_minus_general` hold for every word.

Proof route. The Cayley vertex weight `G(P_odd,P_odd)` is expanded into pairs of odd-position
blocks (`sq_oddSum`, `sq_evenSum`); the only bijection is the cut lemma `sum_splits_cuts3`
(cutting a split of `u` = cutting `u` and splitting the pieces). This gives
`cayleyDefect u = Σ_{u=xyz} R(x)·blockDefect(y)·R(z)` (`cayleyDefect_expansion`) and
`evenDefect u = −Σ M(x)·blockDefect(y)·M(z)` (`evenDefect_expansion`). The literal Cayley
recursion is `cayleyDefect = 0` on the domain (`cayleyDefect_eq_zero`); strong induction on
infix length gives `blockDefect = 0` (`blockDefect_eq_zero`), which is B1 (`blockDefect_eq`).
B2 follows from `S M − RHS₂ = cayleyDefect − evenDefect` (`evenMark_expansion`).

Scope. These are word recursions for the literal finite currents. The quartic action, its
Euler–Lagrange equations and the uniqueness of the quartic perturbiner are NOT formalized here;
no paper equation is proved verbatim, and nothing here is Theorem 1 or `eq:qtds-alln`.
-/

set_option autoImplicit false

namespace YMEYM.QTDSQuarticRecursion131

open YMEYM.CayleyTrees

/-! ## 1. Finite cut enumerations -/

section
variable {α : Type*}

/-- All positional decompositions `l = a ++ c` (both parts possibly empty). -/
def cuts2 : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: l => ([], x :: l) :: (cuts2 l).map fun t => (x :: t.1, t.2)

theorem mem_cuts2 {l : List α} {t : List α × List α} : t ∈ cuts2 l ↔ t.1 ++ t.2 = l := by
  induction l generalizing t with
  | nil =>
    obtain ⟨a, c⟩ := t
    simp [cuts2]
  | cons x l ih =>
    obtain ⟨a, c⟩ := t
    simp only [cuts2, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨a', c'⟩, h, rfl, rfl⟩)
      · simp
      · have h' := ih.mp h
        simp only at h'
        simp [h']
    · intro h
      cases a with
      | nil =>
        left
        simp only [List.nil_append] at h
        exact ⟨rfl, h⟩
      | cons y a' =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨(a', c), ih.mpr h, rfl, rfl⟩

theorem nodup_cuts2 (l : List α) : (cuts2 l).Nodup := by
  induction l with
  | nil => simp [cuts2]
  | cons x l ih =>
    rw [cuts2, List.nodup_cons]
    refine ⟨?_, ih.map ?_⟩
    · simp
    · intro s t h
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact Prod.ext h.1 h.2

/-- All positional decompositions `l = a ++ b ++ c` (all parts possibly empty). -/
def cuts3 : List α → List (List α × List α × List α)
  | [] => [([], [], [])]
  | x :: l => ([], [], x :: l) ::
      ((cuts2 l).map (fun t => ([], x :: t.1, t.2)) ++
        (cuts3 l).map fun t => (x :: t.1, t.2.1, t.2.2))

theorem mem_cuts3 {l : List α} {t : List α × List α × List α} :
    t ∈ cuts3 l ↔ t.1 ++ t.2.1 ++ t.2.2 = l := by
  induction l generalizing t with
  | nil =>
    obtain ⟨a, b, c⟩ := t
    simp [cuts3]
  | cons x l ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [cuts3, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨b', c'⟩, h, rfl, rfl, rfl⟩ | ⟨⟨a', b', c'⟩, h, rfl, rfl, rfl⟩)
      · simp
      · have h' := mem_cuts2.mp h
        simp only at h'
        simp [h']
      · have h' := ih.mp h
        simp only at h'
        simp [← h']
    · intro h
      cases a with
      | nil =>
        cases b with
        | nil =>
          left
          simp only [List.nil_append] at h
          exact ⟨rfl, rfl, h⟩
        | cons y b' =>
          right; left
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨(b', c), mem_cuts2.mpr h, rfl, rfl, rfl⟩
      | cons y a' =>
        right; right
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨(a', b, c), ih.mpr h, rfl, rfl, rfl⟩

theorem nodup_cuts3 (l : List α) : (cuts3 l).Nodup := by
  induction l with
  | nil => simp [cuts3]
  | cons x l ih =>
    rw [cuts3, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨(nodup_cuts2 l).map ?_, ih.map ?_, ?_⟩⟩
    · simp
    · intro s t h
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · intro s t h
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    · intro s hs t ht hst
      simp only [List.mem_map] at hs ht
      obtain ⟨s', -, rfl⟩ := hs
      obtain ⟨t', -, rfl⟩ := ht
      simp at hst

/-- Ordered decompositions `w = u ++ v ++ z` into three nonempty consecutive blocks
(positional; equal letters at different positions give different triples only through
their positions). -/
def triples (w : List α) : List (List α × List α × List α) :=
  (cuts3 w).filter fun t => !t.1.isEmpty && !t.2.1.isEmpty && !t.2.2.isEmpty

theorem mem_triples_iff {w : List α} {t : List α × List α × List α} :
    t ∈ triples w ↔ t.1 ≠ [] ∧ t.2.1 ≠ [] ∧ t.2.2 ≠ [] ∧ t.1 ++ t.2.1 ++ t.2.2 = w := by
  simp only [triples, List.mem_filter, mem_cuts3, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq]
  tauto

theorem nodup_triples (w : List α) : (triples w).Nodup :=
  (nodup_cuts3 w).filter _

section
variable {β : Type*} [AddCommMonoid β]

theorem sum_cuts2_nil (F : List α × List α → β) :
    ((cuts2 ([] : List α)).map F).sum = F ([], []) := by
  simp [cuts2]

theorem sum_cuts2_cons (x : α) (l : List α) (F : List α × List α → β) :
    ((cuts2 (x :: l)).map F).sum = F ([], x :: l) + ((cuts2 l).map fun t => F (x :: t.1, t.2)).sum := by
  simp [cuts2, Function.comp_def]

theorem sum_cuts3_nil (F : List α × List α × List α → β) :
    ((cuts3 ([] : List α)).map F).sum = F ([], [], []) := by
  simp [cuts3]

theorem sum_cuts3_cons (x : α) (l : List α) (F : List α × List α × List α → β) :
    ((cuts3 (x :: l)).map F).sum = F ([], [], x :: l) +
      (((cuts2 l).map fun t => F ([], x :: t.1, t.2)).sum +
        ((cuts3 l).map fun t => F (x :: t.1, t.2.1, t.2.2)).sum) := by
  simp [cuts3, Function.comp_def, List.sum_append]

end
end
/-! ## 2. Generic finite-sum tools -/

section
variable {γ δ β : Type*} [AddCommMonoid β]

theorem iteT {c : Prop} [Decidable c] {γ' : Sort*} {a b : γ'} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem iteF {c : Prop} [Decidable c] {γ' : Sort*} {a b : γ'} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

theorem sum_map_flatMap (l : List γ) (f : γ → List δ) (g : δ → β) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem nodup_flatMap_of_inv {l : List γ} {f : γ → List δ} (g : δ → γ) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup) (hg : ∀ x ∈ l, ∀ y ∈ f x, g y = x) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  have hp : l.Pairwise (· ≠ ·) := hl
  refine hp.imp_of_mem ?_
  intro a b ha hb hab
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro y hya hyb
  exact hab ((hg a ha y hya).symm.trans (hg b hb y hyb))

theorem sum_map_congr_nodup {l₁ l₂ : List δ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (g : δ → β) : (l₁.map g).sum = (l₂.map g).sum :=
  (((List.perm_ext_iff_of_nodup h₁ h₂).mpr h).map g).sum_eq

theorem sum_map_eq_single {l : List δ} (hl : l.Nodup) {x₀ : δ} (hx₀ : x₀ ∈ l) (g : δ → β)
    (hg : ∀ x ∈ l, x ≠ x₀ → g x = 0) : (l.map g).sum = g x₀ := by
  induction l with
  | nil => simp at hx₀
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x = x₀
    · subst hx
      have : (l.map g).sum = 0 := by
        rw [List.sum_eq_zero]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact hg z (List.mem_cons_of_mem _ hz) (fun h => hl.1 (h ▸ hz))
      rw [this, add_zero]
    · have hx₀' : x₀ ∈ l := by
        rcases List.mem_cons.mp hx₀ with h | h
        · exact absurd h.symm hx
        · exact h
      rw [hg x (List.mem_cons_self ..) hx, zero_add,
        ih hl.2 hx₀' (fun y hy hne => hg y (List.mem_cons_of_mem _ hy) hne)]

theorem sum_map_eq_zero_of {l : List δ} (g : δ → β) (hg : ∀ x ∈ l, g x = 0) :
    (l.map g).sum = 0 := by
  rw [List.sum_eq_zero]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact hg z hz

theorem sum_filter_eq_sum_ite (l : List δ) (P : δ → Bool) (g : δ → β) :
    ((l.filter P).map g).sum = (l.map fun x => if P x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : P x
    · simp [hx, ih]
    · simp [hx, ih]

theorem sum_map_ite_const (l : List δ) (P : Prop) [Decidable P] (g : δ → β) :
    (l.map fun x => if P then g x else 0).sum = if P then (l.map g).sum else 0 := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

end
/-! ## 3. The cut lemma: cutting a split of `u` is cutting `u` and splitting the pieces -/

section
variable {α β : Type*}

/-- The enumeration of triples of block lists obtained by cutting `u` and splitting the parts. -/
def splitTriples (u : List α) : List (List (List α) × List (List α) × List (List α)) :=
  (cuts3 u).flatMap fun t => (splits t.1).flatMap fun a => (splits t.2.1).flatMap fun b =>
    (splits t.2.2).map fun c => (a, b, c)

theorem mem_splitTriples {u : List α} {s : List (List α) × List (List α) × List (List α)} :
    s ∈ splitTriples u ↔ s.1 ++ s.2.1 ++ s.2.2 ∈ splits u := by
  obtain ⟨a, b, c⟩ := s
  simp only [splitTriples, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_cuts3,
    mem_splits_iff, List.flatten_append, List.mem_append]
  constructor
  · rintro ⟨⟨x, y, z⟩, hxyz, a', ⟨ha1, ha2⟩, b', ⟨hb1, hb2⟩, c', ⟨hc1, hc2⟩, rfl, rfl, rfl⟩
    simp only at hxyz ha1 hb1 hc1
    refine ⟨by rw [ha1, hb1, hc1, hxyz], ?_⟩
    rintro d ((hd | hd) | hd)
    · exact ha2 d hd
    · exact hb2 d hd
    · exact hc2 d hd
  · rintro ⟨hf, hne⟩
    refine ⟨(a.flatten, b.flatten, c.flatten), hf, a, ⟨rfl, fun d hd => hne d (Or.inl (Or.inl hd))⟩,
      b, ⟨rfl, fun d hd => hne d (Or.inl (Or.inr hd))⟩, c, ⟨rfl, fun d hd => hne d (Or.inr hd)⟩,
      rfl, rfl, rfl⟩

theorem nodup_splitTriples (u : List α) : (splitTriples u).Nodup := by
  refine nodup_flatMap_of_inv (fun s => (s.1.flatten, s.2.1.flatten, s.2.2.flatten))
    (nodup_cuts3 u) ?_ ?_
  · intro t _
    refine nodup_flatMap_of_inv (fun s => s.1) (nodup_splits _) ?_ ?_
    · intro a _
      refine nodup_flatMap_of_inv (fun s => s.2.1) (nodup_splits _) ?_ ?_
      · intro b _
        refine (nodup_splits _).map ?_
        intro c c' h
        simp only [Prod.mk.injEq, true_and] at h
        exact h
      · intro b _ s hs
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
        rfl
    · intro a _ s hs
      obtain ⟨b, -, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
      rfl
  · intro t _ s hs
    obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    rw [mem_splits_iff] at ha hb hc
    simp only [ha.1, hb.1, hc.1]

/-- **The cut lemma.** Summing over all splits `p` of `u` and all cuts `p = a ++ b ++ c` of the
split is the same as cutting `u = x ++ y ++ z` and splitting each part independently. -/
theorem sum_splits_cuts3 [AddCommMonoid β] (u : List α)
    (F : List (List α) × List (List α) × List (List α) → β) :
    ((splits u).map fun p => ((cuts3 p).map F).sum).sum =
      ((cuts3 u).map fun t => ((splits t.1).map fun a => ((splits t.2.1).map fun b =>
        ((splits t.2.2).map fun c => F (a, b, c)).sum).sum).sum).sum := by
  have hL : ((splits u).map fun p => ((cuts3 p).map F).sum).sum =
      (((splits u).flatMap cuts3).map F).sum :=
    (sum_map_flatMap _ _ _).symm
  have hR : ((cuts3 u).map fun t => ((splits t.1).map fun a => ((splits t.2.1).map fun b =>
        ((splits t.2.2).map fun c => F (a, b, c)).sum).sum).sum).sum =
      ((splitTriples u).map F).sum := by
    rw [splitTriples, sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [List.map_map]
    rfl
  rw [hL, hR]
  refine sum_map_congr_nodup ?_ (nodup_splitTriples u) ?_ _
  · exact nodup_flatMap_of_inv (fun s => s.1 ++ s.2.1 ++ s.2.2) (nodup_splits u)
      (fun p _ => nodup_cuts3 p) (fun p _ s hs => mem_cuts3.mp hs)
  · intro s
    rw [mem_splitTriples, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hs⟩
      rw [mem_cuts3] at hs
      rwa [hs]
    · intro hs
      exact ⟨_, hs, mem_cuts3.mpr rfl⟩

/-- The only split of a word into exactly one block is the word itself. -/
theorem sum_splits_length_one [AddCommMonoid β] (x : List α) (f : List (List α) → β)
    (h0 : f [[]] = 0) :
    ((splits x).map fun a => if a.length = 1 then f a else 0).sum = f [x] := by
  cases x with
  | nil => simp [splits, h0]
  | cons y x =>
    rw [sum_map_eq_single (nodup_splits _) (x₀ := [y :: x])]
    · simp
    · rw [mem_splits_iff]
      simp
    · intro a ha hne
      split_ifs with h1
      · exfalso
        apply hne
        rw [mem_splits_iff] at ha
        obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp h1
        simpa using ha.1
      · rfl

end
/-! ## 4. The literal objects: Cayley currents and the finite negative-polarity current -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- **The literal second line of paper `eq:qtds-current-dictionary`:**
`J_Q^-(w) = Σ_{r≥0} (-1)^r Σ_{w = w₁⋯w_{2r+1}, all blocks nonempty} Π J_C(w_j)`,
with `J_C = CayleyTrees.curr G`. Blocks of even length contribute zero automatically
(`curr_of_even`), so no oddness filter on the blocks is imposed. -/
def negCurrent (w : List V) : K :=
  (((splits w).filter fun p => p.length % 2 = 1).map fun p =>
    (-1 : K) ^ ((p.length - 1) / 2) * (p.map (curr G)).prod).sum

/-- Product of the literal Cayley currents of the blocks of a split. -/
def piJ (p : List (List V)) : K := (p.map (curr G)).prod

theorem piJ_nil : piJ G [] = 1 := rfl

theorem piJ_cons (b : List V) (p : List (List V)) : piJ G (b :: p) = curr G b * piJ G p := by
  simp [piJ]

theorem piJ_append (p q : List (List V)) : piJ G (p ++ q) = piJ G p * piJ G q := by
  simp [piJ, List.prod_append]

theorem piJ_singleton (b : List V) : piJ G [b] = curr G b := by
  simp [piJ]

/-- The Cayley current of the empty word vanishes. -/
theorem curr_nil : curr G ([] : List V) = 0 := by
  rw [curr_of_length_ne_one G (by simp), numer_of_even G (by simp)]
  simp

/-- **Even words carry no Cayley current** (also `curr G [] = 0`). -/
theorem curr_of_even {w : List V} (h : w.length % 2 = 0) : curr G w = 0 := by
  rw [curr_of_length_ne_one G (by omega), numer_of_even G h]
  simp

theorem piJ_eq_zero_of_even_block {p : List (List V)} {b : List V} (hb : b ∈ p)
    (h : b.length % 2 = 0) : piJ G p = 0 := by
  unfold piJ
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨b, hb, curr_of_even G h⟩

theorem length_flatten_mod_two {α : Type*} (p : List (List α))
    (h : ∀ b ∈ p, b.length % 2 = 1) : p.flatten.length % 2 = p.length % 2 := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hb := h b (by simp)
    have hp := ih fun c hc => h c (by simp [hc])
    omega

/-- A split of a word of the opposite parity has a block of even length. -/
theorem exists_even_block {α : Type*} {w : List α} {p : List (List α)} (hp : p ∈ splits w)
    (h : w.length % 2 ≠ p.length % 2) : ∃ b ∈ p, b.length % 2 = 0 := by
  by_contra hc
  push Not at hc
  have := length_flatten_mod_two p fun b hb => by have := hc b hb; omega
  rw [(mem_splits_iff.mp hp).1] at this
  exact h this

/-- Signed alternating sums over the splits of parity `π`: `selCurrent 0` is the coefficient
series of `(1 + J²)⁻¹`, `selCurrent 1 = negCurrent` (`negCurrent_eq_selCurrent`). -/
def selCurrent (π : ℕ) (x : List V) : K :=
  ((splits x).map fun a =>
    if a.length % 2 = π then (-1 : K) ^ (a.length / 2) * piJ G a else 0).sum

theorem negCurrent_eq_selCurrent (w : List V) : negCurrent G w = selCurrent G 1 w := by
  unfold negCurrent selCurrent
  rw [sum_filter_eq_sum_ite]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p.length % 2 = 1
  · have e : (p.length - 1) / 2 = p.length / 2 := by omega
    simp [h, e, piJ]
  · simp [h]

theorem selCurrent_zero_nil : selCurrent G 0 ([] : List V) = 1 := by
  simp [selCurrent, splits, piJ]

theorem selCurrent_one_nil : selCurrent G 1 ([] : List V) = 0 := by
  simp [selCurrent, splits]

theorem negCurrent_nil : negCurrent G ([] : List V) = 0 := by
  rw [negCurrent_eq_selCurrent, selCurrent_one_nil]

/-- `J_Q^-` of a single letter is one (the singleton normalization). -/
theorem negCurrent_singleton (v : V) : negCurrent G [v] = 1 := by
  simp [negCurrent, splits, curr_singleton]

/-- **Even words carry no negative-polarity current.** -/
theorem negCurrent_of_even {w : List V} (h : w.length % 2 = 0) : negCurrent G w = 0 := by
  rw [negCurrent_eq_selCurrent]
  unfold selCurrent
  refine sum_map_eq_zero_of _ fun a ha => ?_
  split_ifs with h1
  · obtain ⟨b, hb, hb2⟩ := exists_even_block ha (by omega)
    rw [piJ_eq_zero_of_even_block G hb hb2, mul_zero]
  · rfl

end
/-! ## 5. Momentum weights of a split -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- Momentum of the blocks at 0-based odd positions (the paper's even positions). -/
def evenSum (p : List (List V)) : V := oddSum p.tail

theorem oddSum_nil : oddSum ([] : List (List V)) = 0 := by
  simp [oddSum, alt]

theorem oddSum_singleton (x : List V) : oddSum [x] = total x := by
  simp [oddSum, alt, total]

theorem oddSum_cons_cons (x y : List V) (q : List (List V)) :
    oddSum (x :: y :: q) = total x + oddSum q := by
  simp [oddSum, alt, total, List.sum_append]

theorem evenSum_cons (x : List V) (q : List (List V)) : evenSum (x :: q) = oddSum q := rfl

theorem evenSum_nil : evenSum ([] : List (List V)) = 0 := oddSum_nil

theorem oddSum_cons (x : List V) (q : List (List V)) : oddSum (x :: q) = total x + evenSum q := by
  cases q with
  | nil => simp [oddSum_singleton, evenSum_nil]
  | cons y q => rw [oddSum_cons_cons, evenSum_cons]

/-- Odd and even positions together carry the total momentum. -/
theorem oddSum_add_evenSum (p : List (List V)) : oddSum p + evenSum p = total p.flatten := by
  induction p with
  | nil => simp [oddSum_nil, evenSum_nil, total]
  | cons x q ih =>
    rw [oddSum_cons, evenSum_cons, List.flatten_cons]
    have : total (x ++ q.flatten) = total x + total q.flatten := by
      simp [total, List.sum_append]
    rw [this, ← ih]
    abel

/-- `G(K_{first block}, K_{last block})`, written without `Option`. -/
def headLast (b : List (List V)) : K :=
  G (total (b.take 1).flatten) (total (b.drop (b.length - 1)).flatten)

/-- The pair weight: `S` of a single block, twice the first-last pairing otherwise. -/
def wt (b : List (List V)) : K := (if b.length = 1 then 1 else 2) * headLast G b

/-- Summand of the pair expansion: a cut `(a, b, c)` of a split with `|a| ≡ π` and `|b|` odd
contributes `wt b` (the pairing of the first and last block of `b`). -/
def pairW (π n : ℕ) (b : List (List V)) : K :=
  if n % 2 = π ∧ b.length % 2 = 1 then wt G b else 0

/-- Pair expansion of `G(P,P)` for the momentum `P` of the blocks at positions of parity `π`
(`π = 0`: `oddSum`; `π = 1`: `evenSum`). -/
def selPairs (π : ℕ) (p : List (List V)) : K :=
  ((cuts3 p).map fun t => pairW G π t.1.length t.2.1).sum

/-- Summand of the single-mark expansion. -/
def markW (π n : ℕ) (b : List (List V)) : V :=
  if n % 2 = π ∧ b.length = 1 then total b.flatten else 0

/-- Single-mark expansion of the momentum of the blocks at positions of parity `π`. -/
def selMarks (π : ℕ) (p : List (List V)) : V :=
  ((cuts3 p).map fun t => markW π t.1.length t.2.1).sum

theorem G_sum_left {δ : Type*} (l : List δ) (f : δ → V) (x : V) :
    G ((l.map f).sum) x = (l.map fun i => G (f i) x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem G_sum_right {δ : Type*} (x : V) (l : List δ) (f : δ → V) :
    G x ((l.map f).sum) = (l.map fun i => G x (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem drop_cons_cons_pred {α : Type*} (x y : α) (a : List α) (ha : a ≠ []) :
    (x :: y :: a).drop (a.length + 1 + 1 - 1) = a.drop (a.length - 1) := by
  have h1 : 1 ≤ a.length := List.length_pos_of_ne_nil ha
  have e : a.length + 1 + 1 - 1 = (a.length - 1) + 1 + 1 := by omega
  rw [e]
  rfl

/-- Odd-position momentum as a sum over the odd-length prefixes (their last blocks). -/
theorem oddSum_eq_prefix : ∀ q : List (List V),
    oddSum q = ((cuts2 q).map fun t =>
      if t.1.length % 2 = 1 then total (t.1.drop (t.1.length - 1)).flatten else 0).sum
  | [] => by simp [cuts2, oddSum_nil]
  | [x] => by simp [cuts2, oddSum_singleton]
  | x :: y :: q => by
    rw [oddSum_cons_cons, oddSum_eq_prefix q, sum_cuts2_cons, sum_cuts2_cons]
    simp only [List.length_nil, List.length_cons, Nat.zero_mod, zero_ne_one, ite_false, zero_add]
    congr 1
    · simp
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      by_cases ht : t.1.length % 2 = 1
      · have hne : t.1 ≠ [] := by
          intro h; rw [h] at ht; simp at ht
        have e : (t.1.length + 1 + 1) % 2 = 1 := by omega
        rw [iteT e, iteT ht, drop_cons_cons_pred x y t.1 hne]
      · have e : ¬ (t.1.length + 1 + 1) % 2 = 1 := by omega
        rw [iteF e, iteF ht]

end
/-! ## 6. Pair and mark expansions of the vertex momenta -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

theorem sum_cuts3_cons_len {α β : Type*} [AddCommMonoid β] (x : α) (l : List α)
    (Φ : ℕ → List α → β) :
    ((cuts3 (x :: l)).map fun t => Φ t.1.length t.2.1).sum =
      Φ 0 [] + (((cuts2 l).map fun t => Φ 0 (x :: t.1)).sum +
        ((cuts3 l).map fun t => Φ (t.1.length + 1) t.2.1).sum) := by
  rw [sum_cuts3_cons]
  rfl

theorem wt_singleton (x : List V) : wt G [x] = G (total x) (total x) := by
  simp [wt, headLast]

theorem wt_cons_cons (x y : List V) (a : List (List V)) (ha : a ≠ []) :
    wt G (x :: y :: a) = 2 * G (total x) (total (a.drop (a.length - 1)).flatten) := by
  simp only [wt, headLast, List.length_cons]
  rw [iteF (by omega), drop_cons_cons_pred x y a ha]
  simp

theorem pairW_nil_mid (π n : ℕ) : pairW G π n [] = 0 := by
  simp [pairW]

theorem pairW_zero_succ (n : ℕ) (b : List (List V)) : pairW G 0 (n + 1) b = pairW G 1 n b := by
  unfold pairW
  by_cases h : n % 2 = 1 ∧ b.length % 2 = 1
  · rw [iteT (by omega), iteT h]
  · rw [iteF (by omega), iteF h]

theorem pairW_one_succ (n : ℕ) (b : List (List V)) : pairW G 1 (n + 1) b = pairW G 0 n b := by
  unfold pairW
  by_cases h : n % 2 = 0 ∧ b.length % 2 = 1
  · rw [iteT (by omega), iteT h]
  · rw [iteF (by omega), iteF h]

theorem pairW_one_zero (b : List (List V)) : pairW G 1 0 b = 0 := by
  simp [pairW]

theorem pairW_zero_zero_single (x : List V) : pairW G 0 0 [x] = wt G [x] := by
  simp [pairW]

theorem pairW_zero_zero_cons_cons (x y : List V) (a : List (List V)) :
    pairW G 0 0 (x :: y :: a) = if a.length % 2 = 1 then wt G (x :: y :: a) else 0 := by
  by_cases h : a.length % 2 = 1
  · have hc : (0 % 2 = 0 ∧ (x :: y :: a).length % 2 = 1) := by
      simp only [List.length_cons, Nat.zero_mod, true_and]
      omega
    rw [pairW, iteT hc, iteT h]
  · have hc : ¬(0 % 2 = 0 ∧ (x :: y :: a).length % 2 = 1) := by
      simp only [List.length_cons, Nat.zero_mod, true_and]
      omega
    rw [pairW, iteF hc, iteF h]

theorem markW_nil_mid (π n : ℕ) : markW (V := V) π n [] = 0 := by
  simp [markW]

theorem markW_zero_succ (n : ℕ) (b : List (List V)) : markW 0 (n + 1) b = markW 1 n b := by
  unfold markW
  by_cases h : n % 2 = 1 ∧ b.length = 1
  · rw [iteT (by omega), iteT h]
  · rw [iteF (by omega), iteF h]

theorem markW_one_succ (n : ℕ) (b : List (List V)) : markW 1 (n + 1) b = markW 0 n b := by
  unfold markW
  by_cases h : n % 2 = 0 ∧ b.length = 1
  · rw [iteT (by omega), iteT h]
  · rw [iteF (by omega), iteF h]

theorem markW_one_zero (b : List (List V)) : markW 1 0 b = 0 := by
  simp [markW]

theorem markW_zero_zero_single (x : List V) : markW 0 0 [x] = total x := by
  simp [markW]

theorem markW_zero_zero_cons_cons (x y : List V) (a : List (List V)) :
    markW 0 0 (x :: y :: a) = 0 := by
  simp [markW]

/-- The selected pairs of `x :: y :: q`: the new odd block `x`, its pairings with the later odd
blocks, and the pairs inside `q`. -/
theorem selPairs_zero_cons_cons (x y : List V) (q : List (List V)) :
    selPairs G 0 (x :: y :: q) =
      wt G [x] + ((cuts2 q).map fun t =>
        if t.1.length % 2 = 1 then wt G (x :: y :: t.1) else 0).sum + selPairs G 0 q := by
  unfold selPairs
  rw [sum_cuts3_cons_len]
  simp only [pairW_zero_succ]
  rw [sum_cuts2_cons, sum_cuts3_cons_len]
  simp only [pairW_one_succ, pairW_nil_mid, pairW_one_zero, pairW_zero_zero_single,
    pairW_zero_zero_cons_cons]
  simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]

/-- **Pair expansion of the Cayley vertex momentum** (needs symmetry of `G`):
`G(P_odd, P_odd) = Σ_{t ∈ cuts3 p, |t.1| even, |t.2.1| odd} wt t.2.1`. -/
theorem sq_oddSum (hsymm : ∀ x y : V, G x y = G y x) :
    ∀ p : List (List V), G (oddSum p) (oddSum p) = selPairs G 0 p
  | [] => by simp [selPairs, cuts3, oddSum_nil, pairW]
  | [x] => by simp [selPairs, cuts3, cuts2, oddSum_singleton, pairW, wt, headLast]
  | x :: y :: q => by
    have ih := sq_oddSum hsymm q
    have hc : ((cuts2 q).map fun t =>
        if t.1.length % 2 = 1 then wt G (x :: y :: t.1) else 0).sum =
        2 * G (total x) (oddSum q) := by
      rw [oddSum_eq_prefix q, G_sum_right, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      by_cases ht : t.1.length % 2 = 1
      · have hne : t.1 ≠ [] := by
          intro h; rw [h] at ht; simp at ht
        rw [iteT ht, iteT ht, wt_cons_cons G x y t.1 hne]
      · rw [iteF ht, iteF ht]
        simp
    rw [selPairs_zero_cons_cons, hc, wt_singleton, oddSum_cons_cons, ← ih]
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm (oddSum q) (total x)]
    ring

/-- **Pair expansion of the even-position momentum**: the same with `|t.1|` odd. -/
theorem sq_evenSum (hsymm : ∀ x y : V, G x y = G y x) :
    ∀ p : List (List V), G (evenSum p) (evenSum p) = selPairs G 1 p
  | [] => by simp [selPairs, cuts3, evenSum_nil, pairW]
  | x :: q => by
    rw [evenSum_cons, sq_oddSum G hsymm q]
    unfold selPairs
    rw [sum_cuts3_cons_len]
    simp only [pairW_one_succ, pairW_one_zero]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]

/-- **Single-mark expansion of the odd-position momentum.** -/
theorem oddSum_eq_marks : ∀ p : List (List V), oddSum p = selMarks 0 p
  | [] => by simp [selMarks, cuts3, oddSum_nil, markW]
  | [x] => by simp [selMarks, cuts3, cuts2, oddSum_singleton, markW]
  | x :: y :: q => by
    rw [oddSum_cons_cons, oddSum_eq_marks q]
    unfold selMarks
    rw [sum_cuts3_cons_len]
    simp only [markW_zero_succ]
    rw [sum_cuts2_cons, sum_cuts3_cons_len]
    simp only [markW_one_succ, markW_nil_mid, markW_one_zero, markW_zero_zero_single,
      markW_zero_zero_cons_cons]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add, add_zero]

/-- **Single-mark expansion of the even-position momentum.** -/
theorem evenSum_eq_marks : ∀ p : List (List V), evenSum p = selMarks 1 p
  | [] => by simp [selMarks, cuts3, evenSum_nil, markW]
  | x :: q => by
    rw [evenSum_cons, oddSum_eq_marks q]
    unfold selMarks
    rw [sum_cuts3_cons_len]
    simp only [markW_one_succ, markW_one_zero]
    simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]

end
/-! ## 7. The weighted expansion over cut splits -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

theorem sum_triple_mul {γ : Type*} (l1 l2 l3 : List γ) (f g h : γ → K) (k : K) :
    (l1.map fun a => (l2.map fun b => (l3.map fun c => k * f a * g b * h c).sum).sum).sum =
      k * (l1.map f).sum * (l2.map g).sum * (l3.map h).sum := by
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

theorem sum_map_sub_aux {δ R : Type*} [AddCommGroup R] (l : List δ) (f g : δ → R) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

/-- Pointwise factorization of a cut summand: the sign `(-1)^(|p|/2)` and the current product
split over the three pieces when they have parities `π`, odd, `π`; otherwise both sides vanish. -/
theorem cut_factor (π : ℕ) (hπ : π < 2) (ω : List (List V) → K)
    (hω : ∀ b, b.length % 2 ≠ 1 → ω b = 0) (a b c : List (List V)) :
    (if (a ++ b ++ c).length % 2 = 1 then
        (-1 : K) ^ ((a ++ b ++ c).length / 2) * (if a.length % 2 = π then ω b else 0) *
          piJ G (a ++ b ++ c) else 0) =
      (-1 : K) ^ π * (if a.length % 2 = π then (-1 : K) ^ (a.length / 2) * piJ G a else 0) *
        (if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) * ω b * piJ G b else 0) *
        (if c.length % 2 = π then (-1 : K) ^ (c.length / 2) * piJ G c else 0) := by
  rw [piJ_append, piJ_append]
  simp only [List.length_append]
  by_cases ha : a.length % 2 = π
  · by_cases hb : b.length % 2 = 1
    · by_cases hc : c.length % 2 = π
      · have hodd : (a.length + b.length + c.length) % 2 = 1 := by omega
        have hdiv : (a.length + b.length + c.length) / 2 =
            π + a.length / 2 + b.length / 2 + c.length / 2 := by omega
        rw [iteT hodd, iteT ha, iteT ha, iteT hb, iteT hc, hdiv, pow_add, pow_add, pow_add]
        ring
      · have heven : ¬ (a.length + b.length + c.length) % 2 = 1 := by omega
        rw [iteF heven, iteF hc]
        ring
    · rw [hω b hb, iteF hb]
      simp
  · rw [iteF ha, iteF ha]
    simp

/-- **Weighted expansion.** A signed sum over the odd splits of `u`, weighted by a cut-sum
`W p = Σ_{t ∈ cuts3 p} [|t.1| ≡ π] ω(t.2.1)`, factors through the cuts `u = x ++ y ++ z`
into `selCurrent π x · (signed ω-sum over the splits of y) · selCurrent π z`. -/
theorem weighted_expansion (π : ℕ) (hπ : π < 2) (ω : List (List V) → K)
    (hω : ∀ b, b.length % 2 ≠ 1 → ω b = 0) (W : List (List V) → K)
    (hW : ∀ p, W p = ((cuts3 p).map fun t => if t.1.length % 2 = π then ω t.2.1 else 0).sum)
    (u : List V) :
    ((splits u).map fun p => if p.length % 2 = 1 then
        (-1 : K) ^ (p.length / 2) * W p * piJ G p else 0).sum =
      (-1 : K) ^ π * ((cuts3 u).map fun t => selCurrent G π t.1 *
        ((splits t.2.1).map fun b => if b.length % 2 = 1 then
          (-1 : K) ^ (b.length / 2) * ω b * piJ G b else 0).sum * selCurrent G π t.2.2).sum := by
  set H : List (List V) × List (List V) × List (List V) → K := fun t =>
    if (t.1 ++ t.2.1 ++ t.2.2).length % 2 = 1 then
      (-1 : K) ^ ((t.1 ++ t.2.1 ++ t.2.2).length / 2) *
        (if t.1.length % 2 = π then ω t.2.1 else 0) * piJ G (t.1 ++ t.2.1 ++ t.2.2) else 0
    with hH
  have h1 : ∀ p ∈ splits u, (if p.length % 2 = 1 then
      (-1 : K) ^ (p.length / 2) * W p * piJ G p else 0) = ((cuts3 p).map H).sum := by
    intro p _
    have hc : ∀ t ∈ cuts3 p, H t = if p.length % 2 = 1 then (-1 : K) ^ (p.length / 2) *
        (if t.1.length % 2 = π then ω t.2.1 else 0) * piJ G p else 0 := by
      intro t ht
      rw [mem_cuts3] at ht
      simp only [hH, ht]
    rw [List.map_congr_left hc, hW p]
    split_ifs with hp
    · rw [List.sum_map_mul_right, List.sum_map_mul_left]
    · simp
  rw [List.map_congr_left h1, sum_splits_cuts3 u H, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have h2 : ∀ a b c, H (a, b, c) = (-1 : K) ^ π *
      (if a.length % 2 = π then (-1 : K) ^ (a.length / 2) * piJ G a else 0) *
      (if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) * ω b * piJ G b else 0) *
      (if c.length % 2 = π then (-1 : K) ^ (c.length / 2) * piJ G c else 0) :=
    fun a b c => cut_factor G π hπ ω hω a b c
  simp only [h2]
  rw [sum_triple_mul]
  unfold selCurrent
  ring

/-- `blockDefect y = Σ_{b ∈ splits y, |b| odd} σ(b) wt(b) πJ(b)`; its vanishing is the quartic
`(+,-,+)` word recursion at `y` (`blockDefect_eq`). -/
def blockDefect (y : List V) : K :=
  ((splits y).map fun b => if b.length % 2 = 1 then
    (-1 : K) ^ (b.length / 2) * wt G b * piJ G b else 0).sum

/-- Signed sum of the Cayley vertex weights `G(P_odd,P_odd)` over all odd splits, including the
one-block split; it equals `S_u J(u) + numer u` (`cayleyDefect_eq`). -/
def cayleyDefect (u : List V) : K :=
  ((splits u).map fun p => if p.length % 2 = 1 then
    (-1 : K) ^ (p.length / 2) * G (oddSum p) (oddSum p) * piJ G p else 0).sum

/-- The same with the even-position momentum. -/
def evenDefect (u : List V) : K :=
  ((splits u).map fun p => if p.length % 2 = 1 then
    (-1 : K) ^ (p.length / 2) * G (evenSum p) (evenSum p) * piJ G p else 0).sum

theorem pairW_eq_ite (π n : ℕ) (b : List (List V)) :
    pairW G π n b = if n % 2 = π then (if b.length % 2 = 1 then wt G b else 0) else 0 := by
  unfold pairW
  split_ifs <;> simp_all

theorem blockDefect_eq_sum (y : List V) : blockDefect G y =
    ((splits y).map fun b => if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) *
      (if b.length % 2 = 1 then wt G b else 0) * piJ G b else 0).sum := by
  unfold blockDefect
  congr 1
  refine List.map_congr_left fun b _ => ?_
  split_ifs <;> rfl

/-- **(E1)** `cayleyDefect = R · blockDefect · R` in cut form (needs symmetry of `G`). -/
theorem cayleyDefect_expansion (hsymm : ∀ x y : V, G x y = G y x) (u : List V) :
    cayleyDefect G u = ((cuts3 u).map fun t =>
      selCurrent G 0 t.1 * blockDefect G t.2.1 * selCurrent G 0 t.2.2).sum := by
  have h := weighted_expansion G 0 (by norm_num) (fun b => if b.length % 2 = 1 then wt G b else 0)
    (fun b hb => iteF hb) (fun p => G (oddSum p) (oddSum p))
    (fun p => by
      rw [sq_oddSum G hsymm p]
      unfold selPairs
      congr 1
      refine List.map_congr_left fun t _ => ?_
      rw [pairW_eq_ite]) u
  unfold cayleyDefect
  rw [h, pow_zero, one_mul]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [blockDefect_eq_sum]

/-- **(E2)** `evenDefect = − M · blockDefect · M` in cut form (needs symmetry of `G`). -/
theorem evenDefect_expansion (hsymm : ∀ x y : V, G x y = G y x) (u : List V) :
    evenDefect G u = -((cuts3 u).map fun t =>
      selCurrent G 1 t.1 * blockDefect G t.2.1 * selCurrent G 1 t.2.2).sum := by
  have h := weighted_expansion G 1 (by norm_num) (fun b => if b.length % 2 = 1 then wt G b else 0)
    (fun b hb => iteF hb) (fun p => G (evenSum p) (evenSum p))
    (fun p => by
      rw [sq_evenSum G hsymm p]
      unfold selPairs
      congr 1
      refine List.map_congr_left fun t _ => ?_
      rw [pairW_eq_ite]) u
  unfold evenDefect
  rw [h, pow_one, neg_one_mul]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [blockDefect_eq_sum]

end
/-! ## 8. The Cayley recursion as vanishing of `cayleyDefect`; the B1 induction -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- **(L5)** `cayleyDefect u = S_u J(u) + numer u`: the one-block split gives `S_u J(u)`, the odd
splits with at least three odd blocks give the literal `numer` (`numer_eq`), and splits with an
even block carry `πJ = 0`. No hypothesis. -/
theorem cayleyDefect_eq (u : List V) : cayleyDefect G u = prop G u * curr G u + numer G u := by
  have hone : prop G u * curr G u = ((splits u).map fun p => if p.length = 1 then
      G (oddSum p) (oddSum p) * piJ G p else 0).sum := by
    rw [sum_splits_length_one u (fun p => G (oddSum p) (oddSum p) * piJ G p)
      (by simp [piJ, curr_nil])]
    rw [oddSum_singleton, piJ_singleton, prop]
  rw [hone, numer_eq, oddSplits, sum_filter_eq_sum_ite, ← List.sum_map_add]
  unfold cayleyDefect
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h1 : p.length = 1
  · have hc : ¬ ((p.length % 2 = 1 && 3 ≤ p.length && p.all fun b => b.length % 2 = 1) = true) := by
      simp [h1]
    rw [iteT (by omega : p.length % 2 = 1), iteT h1, iteF hc, h1]
    simp
  · by_cases ho : p.length % 2 = 1
    · by_cases hall : ∀ b ∈ p, b.length % 2 = 1
      · have hc : (p.length % 2 = 1 && 3 ≤ p.length && p.all fun b => b.length % 2 = 1) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          exact ⟨⟨ho, by omega⟩, hall⟩
        have e : (p.length - 1) / 2 = p.length / 2 := by omega
        rw [iteT ho, iteF h1, iteT hc, vertex, e, piJ]
        ring
      · push Not at hall
        obtain ⟨b, hb, hb2⟩ := hall
        have hz : piJ G p = 0 := piJ_eq_zero_of_even_block G hb (by omega)
        have hc : ¬ ((p.length % 2 = 1 && 3 ≤ p.length && p.all fun b => b.length % 2 = 1) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, not_and]
          intro _ hall
          exact hb2 (hall b hb)
        rw [iteT ho, iteF h1, iteF hc, hz]
        simp
    · have hc : ¬ ((p.length % 2 = 1 && 3 ≤ p.length && p.all fun b => b.length % 2 = 1) = true) := by
        simp [ho]
      rw [iteF ho, iteF h1, iteF hc]
      simp

/-- **The domain input.** On every infix `u` of `w` the literal Cayley recursion gives
`cayleyDefect u = 0`: masslessness for one letter, parity for even words, and the nonzero
propagator `S_u ≠ 0` for odd `|u| ≥ 3` (without it Lean's `x / 0 = 0` would fake the value). -/
theorem cayleyDefect_eq_zero (w : List V) (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0)
    {u : List V} (hu : u <:+: w) : cayleyDefect G u = 0 := by
  rw [cayleyDefect_eq]
  by_cases h1 : u.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv : v ∈ w := hu.subset (List.mem_singleton_self v)
    have hn : numer G [v] = 0 := by
      rw [numer_eq]
      simp [oddSplits, splits]
    rw [hn, curr_singleton]
    simp [prop, total, hmass v hv]
  · by_cases he : u.length % 2 = 0
    · rw [curr_of_even G he, numer_of_even G he]
      simp
    · have h3 : 3 ≤ u.length := by omega
      have hp := hprop u hu h3 (by omega)
      rw [curr_of_length_ne_one G h1]
      field_simp
      ring

/-- **B1 on every infix, in defect form.** Strong induction on the length: by (E1) and the domain
input, `0 = Σ_{y = x ++ y' ++ z} R(x)·blockDefect(y')·R(z)`; every term other than
`([], y, [])` has a strictly shorter middle infix, and `R([]) = 1`. -/
theorem blockDefect_eq_zero (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0) :
    ∀ y : List V, y <:+: w → blockDefect G y = 0 := by
  suffices h : ∀ n : ℕ, ∀ y : List V, y.length = n → y <:+: w → blockDefect G y = 0 from
    fun y => h _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hyn hy
    have h0 := cayleyDefect_eq_zero G w hmass hprop hy
    rw [cayleyDefect_expansion G hsymm] at h0
    have hmem : (([] : List V), y, ([] : List V)) ∈ cuts3 y := mem_cuts3.mpr (by simp)
    have hsum := sum_map_eq_single (nodup_cuts3 y) hmem (fun t =>
      selCurrent G 0 t.1 * blockDefect G t.2.1 * selCurrent G 0 t.2.2) (by
        intro t ht hne
        have ht' := mem_cuts3.mp ht
        have hlt : t.2.1.length < n := by
          rw [← hyn, ← ht']
          simp only [List.length_append]
          by_contra hge
          apply hne
          obtain ⟨a, b, c⟩ := t
          simp only at ht' hge ⊢
          have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ha hc
          simp only [List.nil_append, List.append_nil] at ht'
          rw [ht']
        have hinf : t.2.1 <:+: w := (show t.2.1 <:+: y from ⟨t.1, t.2.2, ht'⟩).trans hy
        show selCurrent G 0 t.1 * blockDefect G t.2.1 * selCurrent G 0 t.2.2 = 0
        rw [ih _ hlt t.2.1 rfl hinf]
        ring)
    rw [hsum] at h0
    simpa [selCurrent_zero_nil] using h0

end
/-! ## 9. From the defect form to the packet's triple sums -/

section
theorem sum_cuts3_head_last {γ β : Type*} [AddCommMonoid β] (b : List γ)
    (F : List γ × List γ × List γ → β) :
    ((cuts3 b).map fun t => if t.1.length = 1 ∧ t.2.2.length = 1 then F t else 0).sum =
      if 2 ≤ b.length then F (b.take 1, (b.drop 1).take (b.length - 2), b.drop (b.length - 1))
      else 0 := by
  split_ifs with hb
  · have hmem : (b.take 1, (b.drop 1).take (b.length - 2), b.drop (b.length - 1)) ∈ cuts3 b := by
      rw [mem_cuts3]
      have e : b.drop (b.length - 1) = (b.drop 1).drop (b.length - 2) := by
        rw [List.drop_drop]
        congr 1
        omega
      simp only
      rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [sum_map_eq_single (nodup_cuts3 b) hmem]
    · rw [iteT (by simp only [List.length_take, List.length_drop]; omega)]
    · intro t ht hne
      rw [iteF]
      rintro ⟨h1, h3⟩
      apply hne
      obtain ⟨a, m, c⟩ := t
      simp only at h1 h3
      have ht' := mem_cuts3.mp ht
      simp only at ht'
      subst ht'
      have e1 : (a ++ m ++ c).take 1 = a := by
        rw [List.append_assoc, List.take_left' h1]
      have e2 : ((a ++ m ++ c).drop 1).take ((a ++ m ++ c).length - 2) = m := by
        rw [List.append_assoc, List.drop_left' h1]
        apply List.take_left'
        simp only [List.length_append]
        omega
      have e3 : (a ++ m ++ c).drop ((a ++ m ++ c).length - 1) = c := by
        apply List.drop_left'
        simp only [List.length_append]
        omega
      rw [e1, e2, e3]
  · refine sum_map_eq_zero_of _ fun t ht => iteF ?_
    rintro ⟨h1, h3⟩
    have ht' := mem_cuts3.mp ht
    have hl := congrArg List.length ht'
    simp only [List.length_append] at hl
    omega

theorem sum_cuts3_eq_sum_triples {α β : Type*} [AddCommMonoid β] (y : List α)
    (f : List α × List α × List α → β)
    (hf : ∀ t : List α × List α × List α, (t.1 = [] ∨ t.2.1 = [] ∨ t.2.2 = []) → f t = 0) :
    ((cuts3 y).map f).sum = ((triples y).map f).sum := by
  rw [triples, sum_filter_eq_sum_ite]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases h : t.1 = [] ∨ t.2.1 = [] ∨ t.2.2 = []
  · rw [hf t h]
    simp
  · have hc : (!t.1.isEmpty && !t.2.1.isEmpty && !t.2.2.isEmpty) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      tauto
    rw [iteT hc]

theorem sum_map_neg_aux {δ R : Type*} [AddCommGroup R] (l : List δ) (f : δ → R) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- The head-last summand, written on a cut `(a, m, c)` of a split. -/
def hlTerm (t : List (List V) × List (List V) × List (List V)) : K :=
  if t.2.1.length % 2 = 1 then
    -((-1 : K) ^ (t.2.1.length / 2) * G (total t.1.flatten) (total t.2.2.flatten) *
      piJ G (t.1 ++ t.2.1 ++ t.2.2))
  else 0

/-- Restriction of `hlTerm` to cuts whose outer pieces are single blocks. -/
def hlCut (t : List (List V) × List (List V) × List (List V)) : K :=
  if t.1.length = 1 ∧ t.2.2.length = 1 then hlTerm G t else 0

theorem blockDefect_summand (b : List (List V)) :
    (if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) * wt G b * piJ G b else 0) =
      (if b.length = 1 then headLast G b * piJ G b else 0) +
        2 * ((cuts3 b).map (hlCut G)).sum := by
  have hs := sum_cuts3_head_last b (hlTerm G)
  have hx : 2 ≤ b.length →
      b.take 1 ++ (b.drop 1).take (b.length - 2) ++ b.drop (b.length - 1) = b := by
    intro hb
    have e : b.drop (b.length - 1) = (b.drop 1).drop (b.length - 2) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
  unfold hlCut
  rw [hs]
  by_cases h1 : b.length = 1
  · rw [iteT (by omega), iteT h1, iteF (by omega : ¬ 2 ≤ b.length)]
    simp [wt, h1]
  · by_cases h2 : 2 ≤ b.length
    · rw [iteF h1, iteT h2]
      unfold hlTerm
      have hlen : ((b.drop 1).take (b.length - 2)).length = b.length - 2 := by
        simp only [List.length_take, List.length_drop]
        omega
      simp only
      rw [hlen, hx h2]
      by_cases ho : b.length % 2 = 1
      · rw [iteT ho, iteT (by omega : (b.length - 2) % 2 = 1)]
        have e : b.length / 2 = (b.length - 2) / 2 + 1 := by omega
        rw [e, pow_succ, wt, iteF h1, headLast]
        ring
      · rw [iteF ho, iteF (by omega : ¬ (b.length - 2) % 2 = 1)]
        simp
    · rw [iteF h1, iteF h2, iteF (by omega : ¬ b.length % 2 = 1)]
      simp

/-- Summing `hlCut` over the split cuts of `y = y₁ ++ y₂ ++ y₃` produces
`−G(K_{y₁},K_{y₃}) J(y₁) M(y₂) J(y₃)`. -/
theorem headLast_triple_sum (y1 y2 y3 : List V) :
    ((splits y1).map fun a => ((splits y2).map fun m => ((splits y3).map fun c =>
      hlCut G (a, m, c)).sum).sum).sum =
      -(G (total y1) (total y3) * curr G y1 * negCurrent G y2 * curr G y3) := by
  have hc : ∀ (a m : List (List V)), ((splits y3).map fun c => hlCut G (a, m, c)).sum =
      if a.length = 1 then hlTerm G (a, m, [y3]) else 0 := by
    intro a m
    by_cases ha : a.length = 1
    · have h' : ∀ c ∈ splits y3, hlCut G (a, m, c) =
          if c.length = 1 then hlTerm G (a, m, c) else 0 := by
        intro c _
        unfold hlCut
        simp only [ha, true_and]
      rw [List.map_congr_left h', sum_splits_length_one y3 (fun c => hlTerm G (a, m, c)), iteT ha]
      unfold hlTerm
      split_ifs
      · simp [piJ_append, piJ_singleton, curr_nil]
      · rfl
    · rw [iteF ha]
      refine sum_map_eq_zero_of _ fun c _ => ?_
      unfold hlCut
      rw [iteF]
      intro h
      exact ha h.1
  simp only [hc, sum_map_ite_const]
  rw [sum_splits_length_one y1 (fun a => ((splits y2).map fun m => hlTerm G (a, m, [y3])).sum)]
  · have h' : ∀ m ∈ splits y2, hlTerm G ([y1], m, [y3]) =
        (-(G (total y1) (total y3) * curr G y1 * curr G y3)) *
          (if m.length % 2 = 1 then (-1 : K) ^ (m.length / 2) * piJ G m else 0) := by
      intro m _
      unfold hlTerm
      simp only
      split_ifs
      · simp [piJ_cons, piJ_append, piJ_nil]
        ring
      · simp
    rw [List.map_congr_left h', List.sum_map_mul_left, negCurrent_eq_selCurrent, selCurrent]
    ring
  · refine sum_map_eq_zero_of _ fun m _ => ?_
    unfold hlTerm
    split_ifs
    · simp [piJ_cons, curr_nil]
    · rfl

/-- **(L4)** The block defect in the packet's triple form: `blockDefect y = 0` is exactly the
`(+,-,+)` word recursion at `y`. No hypothesis. -/
theorem blockDefect_eq (y : List V) :
    blockDefect G y = prop G y * curr G y - 2 * ((triples y).map fun t =>
      G (total t.1) (total t.2.2) * curr G t.1 * negCurrent G t.2.1 * curr G t.2.2).sum := by
  have h1 : blockDefect G y =
      ((splits y).map fun b => if b.length = 1 then headLast G b * piJ G b else 0).sum +
        2 * ((splits y).map fun b => ((cuts3 b).map (hlCut G)).sum).sum := by
    unfold blockDefect
    rw [List.map_congr_left (fun b _ => blockDefect_summand G b), List.sum_map_add,
      List.sum_map_mul_left]
  have h2 : ((splits y).map fun b => if b.length = 1 then headLast G b * piJ G b else 0).sum =
      prop G y * curr G y := by
    rw [sum_splits_length_one y (fun b => headLast G b * piJ G b) (by simp [headLast, piJ, curr_nil])]
    simp [headLast, piJ, prop]
  have h3 : ((splits y).map fun b => ((cuts3 b).map (hlCut G)).sum).sum =
      -((triples y).map fun t =>
        G (total t.1) (total t.2.2) * curr G t.1 * negCurrent G t.2.1 * curr G t.2.2).sum := by
    rw [sum_splits_cuts3 y (hlCut G),
      List.map_congr_left (fun t _ => headLast_triple_sum G t.1 t.2.1 t.2.2), sum_map_neg_aux]
    congr 1
    refine sum_cuts3_eq_sum_triples y _ fun t ht => ?_
    rcases ht with h | h | h <;> simp [h, curr_nil, negCurrent_nil]
  rw [h1, h2, h3]
  ring

/-- **(E3)** The `(-,+,-)` right-hand side as a sum over odd splits with a marked even block. -/
theorem evenMark_expansion (u : List V) :
    ((triples u).map fun t =>
      G (total t.2.1) (total u) * negCurrent G t.1 * curr G t.2.1 * negCurrent G t.2.2).sum =
      -((splits u).map fun p => if p.length % 2 = 1 then
        (-1 : K) ^ (p.length / 2) * G (evenSum p) (total u) * piJ G p else 0).sum := by
  have h := weighted_expansion G 1 (by norm_num)
    (fun b => if b.length = 1 then G (total b.flatten) (total u) else 0)
    (fun b hb => iteF (by omega)) (fun p => G (evenSum p) (total u))
    (fun p => by
      rw [evenSum_eq_marks p]
      unfold selMarks
      rw [G_sum_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      by_cases h1 : t.1.length % 2 = 1 <;> by_cases h2 : t.2.1.length = 1 <;>
        simp [markW, h1, h2]) u
  rw [h, pow_one, neg_one_mul, neg_neg]
  rw [← sum_cuts3_eq_sum_triples u _ (fun t ht => by
    rcases ht with h | h | h <;> simp [h, curr_nil, negCurrent_nil])]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have hb : ((splits t.2.1).map fun b => if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) *
      (if b.length = 1 then G (total b.flatten) (total u) else 0) * piJ G b else 0).sum =
      G (total t.2.1) (total u) * curr G t.2.1 := by
    have h' : ∀ b ∈ splits t.2.1, (if b.length % 2 = 1 then (-1 : K) ^ (b.length / 2) *
        (if b.length = 1 then G (total b.flatten) (total u) else 0) * piJ G b else 0) =
        if b.length = 1 then G (total b.flatten) (total u) * piJ G b else 0 := by
      intro b _
      by_cases h1 : b.length = 1
      · rw [iteT (by omega), iteT h1, iteT h1, h1]
        simp
      · rw [iteF h1, iteF h1]
        split_ifs <;> simp
    rw [List.map_congr_left h', sum_splits_length_one _
      (fun b => G (total b.flatten) (total u) * piJ G b) (by simp [piJ, curr_nil])]
    simp [piJ]
  rw [hb, negCurrent_eq_selCurrent, negCurrent_eq_selCurrent]
  ring

end
/-! ## 10. The coupled quartic branch recursions -/

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (G : V →ₗ[K] V →ₗ[K] K)

/-- **B1, general form (every word of the domain).** -/
theorem quartic_plus_general (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0) :
    prop G w * curr G w =
      2 * ((triples w).map fun t =>
        G (total t.1) (total t.2.2) * curr G t.1 * negCurrent G t.2.1 * curr G t.2.2).sum := by
  have h := blockDefect_eq_zero G w hsymm hmass hprop w (List.infix_refl w)
  rw [blockDefect_eq] at h
  linear_combination h

/-- **B2, general form (every word of the domain).** -/
theorem quartic_minus_general (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0) :
    prop G w * negCurrent G w =
      -2 * ((triples w).map fun t =>
        G (total t.2.1) (total w) * negCurrent G t.1 * curr G t.2.1 * negCurrent G t.2.2).sum := by
  rw [evenMark_expansion G w]
  have hC := cayleyDefect_eq_zero G w hmass hprop (List.infix_refl w)
  have hE : evenDefect G w = 0 := by
    rw [evenDefect_expansion G hsymm, sum_map_eq_zero_of, neg_zero]
    intro t ht
    have hinf : t.2.1 <:+: w := ⟨t.1, t.2.2, mem_cuts3.mp ht⟩
    rw [blockDefect_eq_zero G w hsymm hmass hprop t.2.1 hinf]
    ring
  have key : prop G w * negCurrent G w - 2 * ((splits w).map fun p => if p.length % 2 = 1 then
      (-1 : K) ^ (p.length / 2) * G (evenSum p) (total w) * piJ G p else 0).sum =
      cayleyDefect G w - evenDefect G w := by
    rw [negCurrent_eq_selCurrent]
    unfold selCurrent cayleyDefect evenDefect
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← sum_map_sub_aux, ← sum_map_sub_aux]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have htot : total w = oddSum p + evenSum p := by
      rw [oddSum_add_evenSum, (mem_splits_iff.mp hp).1]
    split_ifs with h
    · rw [prop, htot]
      simp only [map_add, LinearMap.add_apply]
      rw [hsymm (evenSum p) (oddSum p)]
      ring
    · simp
  rw [hC, hE, sub_zero] at key
  linear_combination key

/-- **B1 (packet form) — the `(+,-,+)` branch.** `hw` and `hodd` are not needed by the proof
(`quartic_plus_general` holds for every word of the domain); they are kept to match the packet. -/
theorem quartic_plus (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0)
    (hw : 3 ≤ w.length) (hodd : w.length % 2 = 1) :
    prop G w * curr G w =
      2 * ((triples w).map fun t =>
        G (total t.1) (total t.2.2) * curr G t.1 * negCurrent G t.2.1 * curr G t.2.2).sum :=
  quartic_plus_general G w hsymm hmass hprop

/-- **B2 (packet form) — the `(-,+,-)` branch.** `hw` and `hodd` are not needed by the proof. -/
theorem quartic_minus (w : List V) (hsymm : ∀ x y : V, G x y = G y x)
    (hmass : ∀ v ∈ w, G v v = 0)
    (hprop : ∀ u : List V, u <:+: w → 3 ≤ u.length → u.length % 2 = 1 → prop G u ≠ 0)
    (hw : 3 ≤ w.length) (hodd : w.length % 2 = 1) :
    prop G w * negCurrent G w =
      -2 * ((triples w).map fun t =>
        G (total t.2.1) (total w) * negCurrent G t.1 * curr G t.2.1 * negCurrent G t.2.2).sum :=
  quartic_minus_general G w hsymm hmass hprop

end
end YMEYM.QTDSQuarticRecursion131
