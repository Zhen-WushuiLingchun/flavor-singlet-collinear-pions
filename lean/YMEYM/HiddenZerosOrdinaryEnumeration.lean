import YMEYM.HiddenZerosMarkedTree
import YMEYM.QTDSQuarticBridge131

/-! Ordered ordinary quartic subtrees, including the case of an off-shell leaf. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros.Spine

open YMEYM QTDSQuarticRecursion131 QTDSQuarticAction238

def nodeTrees {A : Type*} (L M R : List (Tree A)) : List (Tree A) :=
  L.flatMap fun l => M.flatMap fun m => R.map (Tree.node l m)

theorem mem_nodeTrees {A : Type*} {L M R : List (Tree A)} {t : Tree A} :
    t ∈ nodeTrees L M R ↔
      ∃ l ∈ L, ∃ m ∈ M, ∃ r ∈ R, Tree.node l m r = t := by
  simp only [nodeTrees, List.mem_flatMap, List.mem_map]

private def leftChild {A : Type*} (t : Tree A) : Tree A :=
  match t with
  | .leaf _ => t
  | .node l _ _ => l

private def middleChild {A : Type*} (t : Tree A) : Tree A :=
  match t with
  | .leaf _ => t
  | .node _ m _ => m

theorem nodeTrees_nodup {A : Type*} {L M R : List (Tree A)}
    (hl : L.Nodup) (hm : M.Nodup) (hr : R.Nodup) : (nodeTrees L M R).Nodup := by
  apply nodup_flatMap_of_inv leftChild hl
  · intro l _
    apply nodup_flatMap_of_inv middleChild hm
    · intro m _
      apply hr.map
      intro r r' h
      exact (Tree.node.inj h).2.2
    · intro m _ t ht
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
      rfl
  · intro l _ t ht
    obtain ⟨m, _, h⟩ := List.mem_flatMap.mp ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    rfl

def ordinaryTrees {A : Type*} (w : List A) : List (Tree A) :=
  if w.length = 1 then w.map Tree.leaf else
    (triples w).attach.flatMap fun p =>
      nodeTrees (ordinaryTrees p.val.1) (ordinaryTrees p.val.2.1) (ordinaryTrees p.val.2.2)
termination_by w.length
decreasing_by
  · exact (triples_length_lt p.property).1
  · exact (triples_length_lt p.property).2.1
  · exact (triples_length_lt p.property).2.2

@[simp] theorem ordinaryTrees_single {A : Type*} (a : A) : ordinaryTrees [a] = [Tree.leaf a] := by
  rw [ordinaryTrees]
  rfl

theorem ordinaryTrees_split {A : Type*} (w : List A) (h : w.length ≠ 1) :
    ordinaryTrees w = (triples w).flatMap fun p =>
      nodeTrees (ordinaryTrees p.1) (ordinaryTrees p.2.1) (ordinaryTrees p.2.2) := by
  let f (p : List A × List A × List A) := nodeTrees (ordinaryTrees p.1) (ordinaryTrees p.2.1) (ordinaryTrees p.2.2)
  rw [ordinaryTrees, ite_eq_right h]
  change (triples w).attach.flatMap (f ∘ Subtype.val) = (triples w).flatMap f
  calc
    _ = ((triples w).attach.map Subtype.val).flatMap f := by
      simp only [List.flatMap_map, Function.comp_def]
    _ = _ := by rw [List.attach_map_subtype_val]

theorem word_nonempty {A : Type*} (t : Tree A) : t.word ≠ [] := by
  induction t with
  | leaf a => simp [Tree.word]
  | node l m r hl hm hr => simp [Tree.word, hl]

theorem word_length_odd {A : Type*} (t : Tree A) : t.word.length % 2 = 1 := by
  induction t with
  | leaf a => rfl
  | node l m r hl hm hr =>
    simp only [Tree.word, List.length_append]
    omega

theorem mem_ordinaryTrees {A : Type*} (t : Tree A) (w : List A) :
    t ∈ ordinaryTrees w ↔ t.word = w := by
  induction t generalizing w with
  | leaf a =>
    by_cases h : w.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
      simp [Tree.word]
    · rw [ordinaryTrees_split w h]
      constructor
      · intro ht
        obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp ht
        obtain ⟨_, _, _, _, _, _, bad⟩ := mem_nodeTrees.mp hm
        cases bad
      · intro e
        rw [← e] at h
        exact (h rfl).elim
  | node l m r hl hm hr =>
    by_cases h : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      have hl' := List.length_pos_of_ne_nil (word_nonempty l)
      have hm' := List.length_pos_of_ne_nil (word_nonempty m)
      have hr' := List.length_pos_of_ne_nil (word_nonempty r)
      simp only [ordinaryTrees_single, List.mem_singleton, reduceCtorEq, false_iff]
      intro eq
      have hlen := congrArg List.length eq
      simp only [Tree.word, List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · rw [ordinaryTrees_split w h]
      constructor
      · intro ht
        obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp ht
        obtain ⟨l', h₁, m', h₂, r', h₃, eq⟩ := mem_nodeTrees.mp hmem
        obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj eq
        rw [hl] at h₁
        rw [hm] at h₂
        rw [hr] at h₃
        rw [Tree.word, h₁, h₂, h₃]
        exact (mem_triples_iff.mp hp).2.2.2
      · intro eq
        refine List.mem_flatMap.mpr ⟨(l.word,m.word,r.word), ?_, ?_⟩
        · exact mem_triples_iff.mpr ⟨word_nonempty l, word_nonempty m, word_nonempty r, eq⟩
        · exact mem_nodeTrees.mpr ⟨l, (hl _).mpr rfl, m, (hm _).mpr rfl, r, (hr _).mpr rfl, rfl⟩

theorem ordinaryTrees_even_nil {A : Type*} (w : List A) (h : w.length % 2 = 0) : ordinaryTrees w = [] := by
  cases ht : ordinaryTrees w with
  | nil => rfl
  | cons t ts =>
    have hn : t ∈ ordinaryTrees w := ht.symm ▸ List.mem_cons_self
    have ho := word_length_odd t
    rw [(mem_ordinaryTrees t w).mp hn, h] at ho
    contradiction

private def decomposition {A : Type*} (t : Tree A) : List A × List A × List A :=
  match t with
  | .leaf _ => ([],[],[])
  | .node l m r => (l.word,m.word,r.word)

theorem ordinaryTrees_nodup {A : Type*} (w : List A) : (ordinaryTrees w).Nodup := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      simp
    rw [ordinaryTrees_split w h]
    apply nodup_flatMap_of_inv decomposition (nodup_triples w)
    · intro p hp
      obtain ⟨hL, hM, hR⟩ := triples_length_lt hp
      exact nodeTrees_nodup (ih _ (hlen ▸ hL) p.1 rfl) (ih _ (hlen ▸ hM) p.2.1 rfl)
        (ih _ (hlen ▸ hR) p.2.2 rfl)
    · intro p _ t ht
      obtain ⟨l, hl, m, hm, r, hr, rfl⟩ := mem_nodeTrees.mp ht
      change (l.word,m.word,r.word) = p
      rw [(mem_ordinaryTrees l p.1).mp hl, (mem_ordinaryTrees m p.2.1).mp hm,
        (mem_ordinaryTrees r p.2.2).mp hr]

section Kinematics

variable {A K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def ordinaryVertexWeight (B : LinearMap.BilinForm K V) (b : Bool) (l m r : V) : K :=
  (-1 / B (l+m+r) (l+m+r)) * vertex B b (l,m,r)

theorem ordinaryVertexWeight_actual {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι K)
    (symm : g.IsSymm) (im : K) (phase : im^2 = -1) (b : Bool)
    (l m r : List (ι → K)) :
    ordinaryVertexWeight (Matrix.toBilin' g) b l.sum m.sum r.sum =
      quarticActionPropagator g im (l ++ m ++ r) (!b) * quarticActionVertex g im [l,m,r] (!b) := by
  rw [quarticActionPropagator_eq g phase, vertex_actual g symm im phase]
  simp only [ordinaryVertexWeight, CayleyTrees.total, List.sum_append]

private theorem sum_nodeTrees (k : A → V) (v : Bool → V → V → V → K) (b : Bool) (p : List A × List A × List A) :
    ((nodeTrees (ordinaryTrees p.1) (ordinaryTrees p.2.1) (ordinaryTrees p.2.2)).map (weight k v b)).sum =
      v b (p.1.map k).sum (p.2.1.map k).sum (p.2.2.map k).sum *
        ((ordinaryTrees p.1).map (weight k v b)).sum *
        ((ordinaryTrees p.2.1).map (weight k v (!b))).sum *
        ((ordinaryTrees p.2.2).map (weight k v b)).sum := by
  let v₀ := v b (p.1.map k).sum (p.2.1.map k).sum (p.2.2.map k).sum
  simp only [nodeTrees, sum_map_flatMap, List.map_map, Function.comp_def]
  calc
    _ = ((ordinaryTrees p.1).map fun l => ((ordinaryTrees p.2.1).map fun m =>
          ((ordinaryTrees p.2.2).map fun r => v₀ * weight k v b l * weight k v (!b) m * weight k v b r).sum
          ).sum).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro l hl
        apply congrArg List.sum
        apply List.map_congr_left
        intro m hm
        apply congrArg List.sum
        apply List.map_congr_left
        intro r hr
        have hL := (mem_ordinaryTrees l p.1).mp hl
        have hM := (mem_ordinaryTrees m p.2.1).mp hm
        have hR := (mem_ordinaryTrees r p.2.2).mp hr
        simp only [weight, v₀, momentum, hL, hM, hR]
    _ = _ := by
      simp_rw [mul_assoc, List.sum_map_mul_left]
      simp_rw [List.sum_map_mul_right]
      rfl

noncomputable def currentByPol {ι : Type*} [Fintype ι] (g : Matrix ι ι K) (im : K) (b : Bool)
    (w : List (ι → K)) : K :=
  if b then (quarticCurrents g im w).1 else (quarticCurrents g im w).2

private theorem currentByPol_split {ι : Type*} [Fintype ι] (g : Matrix ι ι K) (im : K) (b : Bool)
    (w : List (ι → K)) (h : w.length ≠ 1) :
    currentByPol g im b w = quarticActionPropagator g im w (!b) *
      ((triples w).map fun p => quarticActionVertex g im [p.1,p.2.1,p.2.2] (!b) *
        currentByPol g im b p.1 * currentByPol g im (!b) p.2.1 * currentByPol g im b p.2.2).sum := by
  cases b with
  | false => simpa [currentByPol] using quarticCurrents_snd_eq g im w h
  | true => simpa [currentByPol] using quarticCurrents_fst_eq g im w h

/-- The signed ordinary tree sum equals the actual quartic current in either child polarity.
The entries of `w.map k` can have arbitrary squared momenta. -/
theorem ordinaryTrees_weight_eq_current {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι K) (symm : g.IsSymm) (im : K) (phase : im^2 = -1)
    (k : A → ι → K) (w : List A) (b : Bool) :
    ((ordinaryTrees w).map (weight k (ordinaryVertexWeight (Matrix.toBilin' g)) b)).sum =
      currentByPol g im b (w.map k) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w b with
  | h n ih =>
    by_cases h : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      simp [weight, currentByPol, quarticCurrents_single]
    rw [ordinaryTrees_split w h, sum_map_flatMap, currentByPol_split g im b _ (by simpa using h),
      QTDSQuarticBridge131.triples_map, List.map_map, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨hL,hM,hR⟩ := triples_length_lt hp
    have hcat := (mem_triples_iff.mp hp).2.2.2
    rw [sum_nodeTrees, ih _ (hlen ▸ hL) p.1 b rfl, ih _ (hlen ▸ hM) p.2.1 (!b) rfl,
      ih _ (hlen ▸ hR) p.2.2 b rfl, ordinaryVertexWeight_actual g symm im phase]
    simp only [← List.map_append, hcat, Function.comp_def]
    ring

theorem ordinaryTrees_weight_eq_JQ (r : ℕ) (s : Fin r → Fin r → K) (im : K)
    (hT : IsTable r s) (phase : im^2 = -1) (b : Bool) (w : List (Fin r)) :
    ((ordinaryTrees w).map (weight (leg K r) (ordinaryVertexWeight (form r s)) b)).sum = JQ r s im b w := by
  have hg : (gmat r s).IsSymm := by
    ext a b
    change s b a / 2 = s a b / 2
    rw [hT.1 a b]
  exact ordinaryTrees_weight_eq_current (gmat r s) hg im phase (leg K r) w b

end Kinematics
end PionProjection.HiddenZeros.Spine
