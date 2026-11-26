import YMEYM.ProperZeroRootDomain135
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
The full generic zero-root edge family.  All free unordered hard edges are
independent coordinates; the distinguished edge {0,1} is fixed by the root
mass equation.  The table is first constructed over an arbitrary field, then
specialized to a rational function field and its finite-dimensional Gram
realization.  This is not the physical configuration predicate of 031.
-/
set_option autoImplicit false

namespace YMEYM.GenericZeroRootKinematics141

open DiskPeriodBG DiskAmputatedSine085 DiskLeadingInsertion
open YMEYM.ProperZeroRootDomain135

noncomputable section

/-- The independent unordered edges, with `{0,1}` omitted. -/
def FreeEdge (m : ℕ) :=
  {e : Fin m × Fin m // e.1 < e.2 ∧ ¬(e.1.val = 0 ∧ e.2.val = 1)}

noncomputable instance (m : ℕ) : Fintype (FreeEdge m) := by
  classical
  unfold FreeEdge
  exact Fintype.subtype
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => e.1 < e.2 ∧ ¬(e.1.val = 0 ∧ e.2.val = 1)))
    (by intro e; simp)

private def special (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

private theorem special_symm (i j : ℕ) : special i j ↔ special j i := by
  unfold special
  tauto

private def freeCondition (m i j : ℕ) : Prop :=
  min i j < max i j ∧ max i j < m ∧ ¬(min i j = 0 ∧ max i j = 1)

private def freeIndex (m i j : ℕ) (h : freeCondition m i j) : FreeEdge m := by
  have hlo : min i j < m := lt_trans h.1 h.2.1
  exact ⟨(⟨min i j, hlo⟩, ⟨max i j, h.2.1⟩), h.1, h.2.2⟩

/-- Symmetric zero-diagonal table of independent free edge values. -/
def rawTable {K : Type*} [CommRing K] (m : ℕ) (v : FreeEdge m → K)
    (i j : ℕ) : K := by
  classical
  exact if h : freeCondition m i j then v (freeIndex m i j h) else 0

theorem rawTable_symm {K : Type*} [CommRing K] (m : ℕ)
    (v : FreeEdge m → K) (i j : ℕ) :
    rawTable m v i j = rawTable m v j i := by
  classical
  have hc : freeCondition m i j ↔ freeCondition m j i := by
    simp [freeCondition, Nat.min_comm, Nat.max_comm]
  by_cases h : freeCondition m i j
  · have h' : freeCondition m j i := hc.mp h
    simp only [rawTable, dif_pos h, dif_pos h']
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      exact Nat.min_comm i j
    · apply Fin.ext
      exact Nat.max_comm i j
  · have h' : ¬ freeCondition m j i := fun h' => h (hc.mpr h')
    simp [rawTable, h, h']

theorem rawTable_diagonal {K : Type*} [CommRing K] (m : ℕ)
    (v : FreeEdge m → K) (i : ℕ) : rawTable m v i i = 0 := by
  simp [rawTable, freeCondition]

private def pulse {K : Type*} [CommRing K] (i j : ℕ) : K := by
  classical
  exact if special i j then 1 else 0

private theorem pulse_symm {K : Type*} [CommRing K] (i j : ℕ) :
    (pulse i j : K) = pulse j i := by
  classical
  have h : special i j = special j i := propext (special_symm i j)
  change (if special i j then (1 : K) else 0) =
    if special j i then (1 : K) else 0
  rw [h]

private theorem pulse_diagonal {K : Type*} [CommRing K] (i : ℕ) :
    (pulse i i : K) = 0 := by
  have h : ¬ special i i := by simp [special]; omega
  simp [pulse, h]

private theorem pulse_ge_left {K : Type*} [CommRing K] (i j : ℕ)
    (hi : 2 ≤ i) : (pulse i j : K) = 0 := by
  have h : ¬ special i j := by simp [special]; omega
  simp [pulse, h]

private theorem pulse_ge_right {K : Type*} [CommRing K] (i j : ℕ)
    (hj : 2 ≤ j) : (pulse i j : K) = 0 := by
  rw [pulse_symm]
  exact pulse_ge_left j i hj

private theorem sp_pulse {K : Type*} [Field K] (i j : ℕ) :
    sp (pulse (K := K)) i j = pulse i j := by
  unfold sp
  split
  · rfl
  · exact pulse_symm j i

private theorem sp_sub {K : Type*} [Field K] (s t : ℕ → ℕ → K)
    (i j : ℕ) :
    sp (fun a b => s a b - t a b) i j = sp s i j - sp t i j := by
  unfold sp
  split <;> rfl

private theorem sp_const_mul {K : Type*} [Field K] (c : K)
    (s : ℕ → ℕ → K) (i j : ℕ) :
    sp (fun a b => c * s a b) i j = c * sp s i j := by
  unfold sp
  split <;> rfl

private theorem list_sum_map_sub {K : Type*} [Field K] (U : List ℕ)
    (f g : ℕ → K) :
    (U.map (fun x => f x - g x)).sum =
      (U.map f).sum - (U.map g).sum := by
  induction U with
  | nil => simp
  | cons a U ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sA_sub {K : Type*} [Field K] (s t : ℕ → ℕ → K)
    (U : List ℕ) :
    sA (fun i j => s i j - t i j) U = sA s U - sA t U := by
  induction U with
  | nil => simp [sA]
  | cons a U ih =>
    simp only [sA, sp_sub, ih, list_sum_map_sub]
    ring

private theorem sA_const_mul {K : Type*} [Field K] (c : K)
    (s : ℕ → ℕ → K) (U : List ℕ) :
    sA (fun i j => c * s i j) U = c * sA s U := by
  induction U with
  | nil => simp [sA]
  | cons a U ih =>
    simp only [sA, sp_const_mul, ih, List.sum_map_mul_left]
    ring

/-- The first two letters of the natural range are precisely the omitted
edge endpoints. -/
private theorem range_split (m : ℕ) (hm : 2 ≤ m) :
    List.range m = 0 :: 1 :: (List.range (m - 2)).map (2 + ·) := by
  have he : m = 2 + (m - 2) := by omega
  conv_lhs => rw [he]
  simp [List.range_add, List.range_succ]

private theorem pulse_mass_range {K : Type*} [Field K] (m : ℕ)
    (hm : 2 ≤ m) : sA (pulse (K := K)) (List.range m) = 1 := by
  rw [range_split m hm]
  let T := (List.range (m - 2)).map (2 + ·)
  have hT : ∀ x ∈ T, 2 ≤ x := by
    intro x hx
    simp only [T, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    omega
  have hzero : ∀ U : List ℕ, (∀ x ∈ U, 2 ≤ x) → sA (pulse (K := K)) U = 0 := by
    intro U
    induction U with
    | nil => intro _; simp [sA]
    | cons a U ih =>
      intro h
      have ha : 2 ≤ a := h a (by simp)
      have hU : ∀ x ∈ U, 2 ≤ x := by
        intro x hx
        exact h x (by simp [hx])
      have hz : (U.map (sp (pulse (K := K)) a)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hx2 := hU x hx
        rw [sp_pulse]
        exact pulse_ge_left a x ha
      simp only [sA, hz, ih hU, add_zero]
  have h0 : (T.map (sp (pulse (K := K)) 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx2 := hT x hx
    rw [sp_pulse]
    exact pulse_ge_right 0 x hx2
  have h1 : (T.map (sp (pulse (K := K)) 1)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx2 := hT x hx
    rw [sp_pulse]
    exact pulse_ge_right 1 x hx2
  change sp (pulse (K := K)) 0 1 + (T.map (sp (pulse (K := K)) 0)).sum +
    ((T.map (sp (pulse (K := K)) 1)).sum + sA (pulse (K := K)) T) = 1
  rw [h0, h1, hzero T hT]
  simp [sp_pulse, pulse, special]

/-- The unique dependent edge is the negative mass of the free-edge table. -/
def assembled {K : Type*} [Field K] (m : ℕ) (v : FreeEdge m → K)
    (i j : ℕ) : K :=
  rawTable m v i j - sA (rawTable m v) (List.range m) * pulse i j

theorem assembled_symm {K : Type*} [Field K] (m : ℕ)
    (v : FreeEdge m → K) (i j : ℕ) :
    assembled m v i j = assembled m v j i := by
  simp [assembled, rawTable_symm, pulse_symm]

theorem assembled_diagonal {K : Type*} [Field K] (m : ℕ)
    (v : FreeEdge m → K) (i : ℕ) : assembled m v i i = 0 := by
  simp [assembled, rawTable_diagonal, pulse_diagonal]

theorem assembled_root_zero {K : Type*} [Field K] (m : ℕ)
    (hm : 2 ≤ m) (v : FreeEdge m → K) :
    sA (assembled m v) (List.range m) = 0 := by
  unfold assembled
  rw [sA_sub, sA_const_mul, pulse_mass_range m hm]
  ring

/-! A ring-level copy of the pair-mass recursion is needed because the
polynomial coordinate ring is not a field, while the paper's `sA` is declared
under a field assumption. The following comparison is by structural induction,
not an additional mass axiom. -/

def spRing {K : Type*} [CommRing K] (s : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i ≤ j then s i j else s j i

def massRing {K : Type*} [CommRing K] (s : ℕ → ℕ → K) : List ℕ → K
  | [] => 0
  | a :: U => (U.map (spRing s a)).sum + massRing s U

theorem massRing_field {K : Type*} [Field K] (s : ℕ → ℕ → K)
    (U : List ℕ) : massRing s U = sA s U := by
  induction U with
  | nil => rfl
  | cons a U ih => simp only [massRing, sA, ih]; rfl

private theorem list_sum_map_hom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : List ℕ) (g : ℕ → R) :
    f ((U.map g).sum) = (U.map (fun x => f (g x))).sum := by
  induction U with
  | nil => simp
  | cons a U ih => simp [ih]

private theorem spRing_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → ℕ → R) (i j : ℕ) :
    f (spRing s i j) = spRing (fun a b => f (s a b)) i j := by
  by_cases h : i ≤ j <;> simp [spRing, h]

theorem massRing_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → ℕ → R) (U : List ℕ) :
    f (massRing s U) = massRing (fun i j => f (s i j)) U := by
  induction U with
  | nil => simp [massRing]
  | cons a U ih =>
    simp only [massRing, map_add, list_sum_map_hom, ih]
    rw [List.map_congr_left (fun b _ => spRing_map f s a b)]

/-- The polynomial coordinate ring and its rational function field. -/
abbrev CoordinateRing (m : ℕ) := MvPolynomial (FreeEdge m) ℚ
abbrev GenericField (m : ℕ) := FractionRing (CoordinateRing m)

/-- The polynomial table, including the eliminated `{0,1}` edge. -/
def ringAssembled {K : Type*} [CommRing K] (m : ℕ) (v : FreeEdge m → K)
    (i j : ℕ) : K :=
  rawTable m v i j - massRing (rawTable m v) (List.range m) * pulse i j

theorem ringAssembled_field {K : Type*} [Field K] (m : ℕ)
    (v : FreeEdge m → K) (i j : ℕ) :
    ringAssembled m v i j = assembled m v i j := by
  simp [ringAssembled, assembled, massRing_field]

private theorem rawTable_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) (v : FreeEdge m → R) (i j : ℕ) :
    f (rawTable m v i j) = rawTable m (fun e => f (v e)) i j := by
  classical
  by_cases h : freeCondition m i j <;> simp [rawTable, h]

private theorem pulse_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : ℕ) : f (pulse (K := R) i j) = pulse (K := S) i j := by
  classical
  by_cases h : special i j <;> simp [pulse, h]

theorem ringAssembled_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) (v : FreeEdge m → R) (i j : ℕ) :
    f (ringAssembled m v i j) =
      ringAssembled m (fun e => f (v e)) i j := by
  simp only [ringAssembled, map_sub, map_mul, rawTable_map,
    massRing_map, pulse_map]

def polynomialTable (m : ℕ) : ℕ → ℕ → CoordinateRing m :=
  ringAssembled m (MvPolynomial.X : FreeEdge m → CoordinateRing m)

def polynomialMass (m : ℕ) (U : List ℕ) : CoordinateRing m :=
  massRing (polynomialTable m) U

def rationalTable (m : ℕ) : ℕ → ℕ → GenericField m :=
  assembled m (fun e => algebraMap (CoordinateRing m) (GenericField m)
    (MvPolynomial.X e))

theorem polynomialMass_fraction (m : ℕ) (U : List ℕ) :
    algebraMap (CoordinateRing m) (GenericField m) (polynomialMass m U) =
      sA (rationalTable m) U := by
  let f := algebraMap (CoordinateRing m) (GenericField m)
  have h := massRing_map f (polynomialTable m) U
  rw [massRing_field] at h
  change f (massRing (polynomialTable m) U) = sA (rationalTable m) U
  rw [h]
  congr 1
  funext i j
  change f (ringAssembled m (MvPolynomial.X : FreeEdge m → CoordinateRing m)
    i j) = assembled m (fun e => f (MvPolynomial.X e)) i j
  rw [ringAssembled_map, ringAssembled_field]

private theorem sp_of_symm {K : Type*} [Field K]
    (s : ℕ → ℕ → K) (hs : ∀ i j, s i j = s j i) (i j : ℕ) :
    sp s i j = s i j := by
  unfold sp
  split
  · rfl
  · exact hs j i

private theorem sA_congr_on {K : Type*} [Field K]
    (s t : ℕ → ℕ → K) (U : List ℕ) (hU : U.Nodup)
    (h : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → sp s i j = sp t i j) :
    sA s U = sA t U := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have ha : a ∉ U := (List.nodup_cons.mp hU).1
    have hUn : U.Nodup := (List.nodup_cons.mp hU).2
    have ht : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → sp s i j = sp t i j := by
      intro i hi j hj hij
      exact h i (by simp [hi]) j (by simp [hj]) hij
    have hf : (U.map (sp s a)).sum = (U.map (sp t a)).sum := by
      congr 1
      apply List.map_congr_left
      intro b hb
      exact h a (by simp) b (by simp [hb]) (fun hab => ha (hab ▸ hb))
    simp only [sA, hf, ih hUn ht]

private theorem sA_all_one (U : List ℕ) :
    sA (fun _ _ => (1 : ℚ)) U = pairQ U.length := by
  induction U with
  | nil => simp [sA, pairQ]
  | cons a U ih =>
    have he : ∀ b, sp (fun _ _ => (1 : ℚ)) a b = 1 := by
      intro b
      unfold sp
      split <;> rfl
    have hs : (U.map (sp (fun _ _ => (1 : ℚ)) a)).sum = (U.length : ℚ) := by
      calc
        _ = (U.map (fun _ => (1 : ℚ))).sum :=
          congrArg List.sum (List.map_congr_left (fun b _ => he b))
        _ = _ := by simp
    simp only [sA, hs, ih, List.length_cons]
    unfold pairQ
    push_cast
    ring

private theorem raw_one_entry (m i j : ℕ) (hi : i < m) (hj : j < m)
    (hij : i ≠ j) :
    rawTable m (fun _ : FreeEdge m => (1 : ℚ)) i j =
      (1 : ℚ) - pulse i j := by
  by_cases hs : special i j
  · have hc : ¬freeCondition m i j := by
      unfold freeCondition special at *
      omega
    simp [rawTable, hc, pulse, hs]
  · have hc : freeCondition m i j := by
      unfold freeCondition special at *
      omega
    simp [rawTable, hc, pulse, hs]

private theorem raw_one_mass (m : ℕ) (hm : 2 ≤ m) :
    sA (rawTable m (fun _ : FreeEdge m => (1 : ℚ))) (List.range m) =
      pairQ m - 1 := by
  have hc := sA_congr_on
    (rawTable m (fun _ : FreeEdge m => (1 : ℚ)))
    (fun i j => (1 : ℚ) - pulse i j)
    (List.range m) (List.nodup_range)
  have hp : ∀ i ∈ List.range m, ∀ j ∈ List.range m, i ≠ j →
      sp (rawTable m (fun _ : FreeEdge m => (1 : ℚ))) i j =
        sp (fun a b => (1 : ℚ) - pulse a b) i j := by
    intro i hi j hj hij
    rw [sp_of_symm _ (rawTable_symm m _) i j,
      sp_of_symm _ (fun a b => by simp [pulse_symm a b]) i j]
    exact raw_one_entry m i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij
  rw [hc hp, sA_sub, sA_all_one, pulse_mass_range m hm]
  simp

private theorem assembled_one_entry (m i j : ℕ) (hm : 2 ≤ m)
    (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    assembled m (fun _ : FreeEdge m => (1 : ℚ)) i j =
      edgeTable 0 1 m i j := by
  classical
  rw [assembled, raw_one_mass m hm, raw_one_entry m i j hi hj hij]
  by_cases hs : special i j
  · have hs' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := hs
    simp [pulse, edgeTable, hs, hs']
  · have hs' : ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := hs
    simp [pulse, edgeTable, hs, hs']

/-- Evaluation at the all-one free-edge assignment. -/
def evaluateOne (m : ℕ) : CoordinateRing m →+* ℚ :=
  MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ => 1)

private theorem evaluateOne_X (m : ℕ) (e : FreeEdge m) :
    evaluateOne m (MvPolynomial.X e) = 1 := by
  simp [evaluateOne]

theorem polynomialMass_evaluateOne (m : ℕ) (hm : 2 ≤ m)
    (U : List ℕ) (hU : U.Nodup)
    (hmem : ∀ i ∈ U, i < m) :
    evaluateOne m (polynomialMass m U) =
      if 0 ∈ U ∧ 1 ∈ U then pairQ U.length - pairQ m else pairQ U.length := by
  have hmap := massRing_map (evaluateOne m) (polynomialTable m) U
  rw [massRing_field] at hmap
  have heval : ∀ i j, evaluateOne m (polynomialTable m i j) =
      assembled m (fun _ : FreeEdge m => (1 : ℚ)) i j := by
    intro i j
    change evaluateOne m
      (ringAssembled m (MvPolynomial.X : FreeEdge m → CoordinateRing m) i j) = _
    rw [ringAssembled_map, ringAssembled_field]
    simp [evaluateOne_X]
  have hc : sA (fun i j => evaluateOne m (polynomialTable m i j)) U =
      sA (edgeTable 0 1 m) U := by
    apply sA_congr_on _ _ U hU
    intro i hi j hj hij
    rw [sp_of_symm _ (fun a b => by
      rw [heval a b, heval b a]; exact assembled_symm m _ a b) i j]
    rw [sp_of_symm _ (by
      intro a b
      have hp : ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ↔
          ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0)) := by tauto
      by_cases h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      · simp [edgeTable, h, hp.mp h]
      · have h' : ¬((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0)) :=
          fun h' => h (hp.mpr h')
        simp [edgeTable, h, h']) i j]
    rw [heval]
    exact assembled_one_entry m i j hm (hmem i hi) (hmem j hj) hij
  change evaluateOne m (massRing (polynomialTable m) U) = _
  rw [hmap, hc]
  exact edgeTable_mass 0 1 m (by decide) U hU

private theorem pairQ_positive {n : ℕ} (hn : 2 ≤ n) :
    0 < pairQ n := by
  have h : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  unfold pairQ
  have h0 : (0 : ℚ) < (n : ℚ) := by linarith
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  positivity

private theorem pairQ_strict {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    pairQ k < pairQ m := by
  have h : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hlt : (k : ℚ) < (m : ℚ) := by exact_mod_cast hkm
  have hp : (0 : ℚ) < ((m : ℚ) - (k : ℚ)) *
      ((m : ℚ) + (k : ℚ) - 1) :=
    mul_pos (by linarith) (by linarith)
  unfold pairQ
  nlinarith

/-- Every proper channel mass is a nonzero polynomial. This is witnessed by
the all-one specialization and the exact 135 binomial mass formula. -/
theorem polynomialMass_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (U : List ℕ) (hU : U.Nodup) (hmem : ∀ i ∈ U, i < m)
    (h2 : 2 ≤ U.length) (hlt : U.length < m) :
    polynomialMass m U ≠ 0 := by
  have he := polynomialMass_evaluateOne m hm U hU hmem
  intro hz
  have hzero : evaluateOne m (polynomialMass m U) = 0 := by simp [hz]
  rw [he] at hzero
  by_cases hp : 0 ∈ U ∧ 1 ∈ U
  · rw [if_pos hp] at hzero
    have hltq := pairQ_strict h2 hlt
    linarith
  · rw [if_neg hp] at hzero
    have hpos := pairQ_positive h2
    linarith

theorem rationalTable_root_zero (m : ℕ) (hm : 2 ≤ m) :
    sA (rationalTable m) (List.range m) = 0 :=
  assembled_root_zero m hm _

theorem polynomialMass_root_zero (m : ℕ) (hm : 2 ≤ m) :
    polynomialMass m (List.range m) = 0 := by
  apply IsFractionRing.injective (CoordinateRing m) (GenericField m)
  rw [map_zero, polynomialMass_fraction, rationalTable_root_zero m hm]

theorem rationalTable_proper_regular (m : ℕ) (hm : 2 ≤ m) :
    ProperRegular (rationalTable m) (List.range m) := by
  intro U hU hlt
  intro W hW hW2
  have hWr : W.Sublist (List.range m) := hW.trans hU
  have hWnodup : W.Nodup := List.nodup_range.sublist hWr
  have hWmem : ∀ i ∈ W, i < m := by
    intro i hi
    exact List.mem_range.mp (hWr.subset hi)
  have hWlt : W.length < m := by
    have hle := hW.length_le
    simpa using lt_of_le_of_lt hle hlt
  have hpoly := polynomialMass_ne_zero m hm W hWnodup hWmem hW2 hWlt
  have hfrac := (IsFractionRing.injective (CoordinateRing m) (GenericField m)).ne hpoly
  rw [polynomialMass_fraction] at hfrac
  simpa using hfrac

private theorem sA_snoc_local {K : Type*} [Field K]
    (s : ℕ → ℕ → K) (U : List ℕ) (x : ℕ) :
    sA s (U ++ [x]) = (U.map (sp s x)).sum + sA s U := by
  rw [DiskLeadingDuality.sA_perm s List.perm_append_comm]
  rfl

/-- For a symmetric zero-diagonal table, the ordered double sum is twice
the actual 029 Mandelstam mass of the full natural word. -/
theorem double_sum_eq_two_mass {K : Type*} [Field K]
    (s : ℕ → ℕ → K) (hs : ∀ i j, s i j = s j i)
    (hd : ∀ i, s i i = 0) (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, s i j) =
      2 * sA s (List.range m) := by
  induction m with
  | zero => simp [sA]
  | succ m ih =>
    have hcross : (List.range m |>.map (sp s m)).sum =
        ∑ j ∈ Finset.range m, s m j := by
      have hsp : ∀ j, sp s m j = s m j := sp_of_symm s hs m
      rw [List.map_congr_left (fun j _ => hsp j)]
      rw [← List.sum_toFinset _ List.nodup_range]
      rw [List.toFinset_range]
    rw [List.range_succ, sA_snoc_local, hcross]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    have hcol : (∑ i ∈ Finset.range m, s i m) =
        ∑ j ∈ Finset.range m, s m j := by
      apply Finset.sum_congr rfl
      intro i _
      exact hs i m
    rw [hcol, hd m, ih]
    ring

/-- The original `sA` counts each strict hard pair exactly once. -/
theorem strict_sum_eq_mass {K : Type*} [Field K]
    (s : ℕ → ℕ → K) (hs : ∀ i j, s i j = s j i) (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      if i < j then s i j else 0) = sA s (List.range m) := by
  induction m with
  | zero => simp [sA]
  | succ m ih =>
    have hcross : (List.range m |>.map (sp s m)).sum =
        ∑ i ∈ Finset.range m, s i m := by
      have hsp : ∀ i, sp s m i = s i m := by
        intro i
        rw [sp_of_symm s hs]
        exact hs m i
      rw [List.map_congr_left (fun i _ => hsp i)]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [List.range_succ, sA_snoc_local, hcross]
    simp only [Finset.sum_range_succ]
    have hlast : (∑ j ∈ Finset.range m, if m < j then s m j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hlt := Finset.mem_range.mp hj
      simp [Nat.not_lt.mpr (Nat.le_of_lt hlt)]
    rw [hlast]
    simp only [Nat.lt_irrefl, ite_false, add_zero]
    have hnew : (∑ i ∈ Finset.range m,
        ((∑ j ∈ Finset.range m, if i < j then s i j else 0) +
          if i < m then s i m else 0)) =
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i < j then s i j else 0) + ∑ i ∈ Finset.range m, s i m := by
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hnew, ih]
    ring

/-- The mass of the raw table is literally the sum of all independent edge
coordinates. Hence the eliminated edge is minus that sum. -/
theorem rawTable_mass_eq_free_sum {K : Type*} [Field K]
    (m : ℕ) (v : FreeEdge m → K) :
    sA (rawTable m v) (List.range m) = ∑ e : FreeEdge m, v e := by
  classical
  let p : Fin m × Fin m → Prop := fun e =>
    e.1 < e.2 ∧ ¬(e.1.val = 0 ∧ e.2.val = 1)
  have hconvert :
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then rawTable m v i.val j.val else 0) =
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        if i < j then rawTable m v i j else 0) := by
    calc
      _ = ∑ i ∈ Finset.range m, ∑ j : Fin m,
          if i < j.val then rawTable m v i j.val else 0 := by
            simpa only [Fin.lt_def] using Fin.sum_univ_eq_sum_range
              (fun i => ∑ j : Fin m,
                if i < j.val then rawTable m v i j.val else 0) m
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Fin.sum_univ_eq_sum_range
          (fun j => if i < j then rawTable m v i j else 0) m
  have hterm (e : Fin m × Fin m) :
      (if e.1 < e.2 then rawTable m v e.1.val e.2.val else 0) =
      (if p e then rawTable m v e.1.val e.2.val else 0) := by
    by_cases hlt : e.1 < e.2
    · by_cases hsp : e.1.val = 0 ∧ e.2.val = 1
      · have hc : ¬freeCondition m e.1.val e.2.val := by
          unfold freeCondition
          omega
        have hr : rawTable m v e.1.val e.2.val = 0 := by
          simp [rawTable, hc]
        rw [hr]
        simp [p, hlt, hsp]
      · simp [p, hlt, hsp]
    · simp [p, hlt]
  have hfree (e : FreeEdge m) :
      rawTable m v e.1.1.val e.1.2.val = v e := by
    have hc : freeCondition m e.1.1.val e.1.2.val := by
      unfold freeCondition
      have hlt := e.2.1
      have hne := e.2.2
      have hi := e.1.1.isLt
      have hj := e.1.2.isLt
      omega
    simp only [rawTable, dite_eq_left hc]
    congr 1
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp [freeIndex, Nat.min_eq_left (le_of_lt e.2.1)]
    · simp [freeIndex, Nat.max_eq_right (le_of_lt e.2.1)]
  rw [← strict_sum_eq_mass (rawTable m v) (rawTable_symm m v), ← hconvert]
  have hprod : (∑ i : Fin m, ∑ j : Fin m,
      if i < j then rawTable m v i.val j.val else 0) =
      ∑ e : Fin m × Fin m,
        if e.1 < e.2 then rawTable m v e.1.val e.2.val else 0 :=
    (Fintype.sum_prod_type (fun e : Fin m × Fin m =>
      if e.1 < e.2 then rawTable m v e.1.val e.2.val else 0)).symm
  rw [hprod]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsub :
      (∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter p,
        rawTable m v e.1.val e.2.val) =
      ∑ e : FreeEdge m, rawTable m v e.1.1.val e.1.2.val := by
    apply Finset.sum_subtype
    intro e
    simp [p, FreeEdge]
  rw [hsub]
  apply Finset.sum_congr rfl
  intro e he
  exact hfree e

theorem assembled_special_eq_neg_sum {K : Type*} [Field K]
    (m : ℕ) (hm : 2 ≤ m) (v : FreeEdge m → K) :
    assembled m v 0 1 = -(∑ e : FreeEdge m, v e) := by
  have hc : ¬freeCondition m 0 1 := by simp [freeCondition]
  simp [assembled, rawTable, hc, pulse, special, rawTable_mass_eq_free_sum]

theorem polynomialTable_special_eq_neg_sum (m : ℕ) (hm : 2 ≤ m) :
    polynomialTable m 0 1 =
      -(∑ e : FreeEdge m, (MvPolynomial.X e : CoordinateRing m)) := by
  let f := algebraMap (CoordinateRing m) (GenericField m)
  apply IsFractionRing.injective (CoordinateRing m) (GenericField m)
  change f (ringAssembled m
    (MvPolynomial.X : FreeEdge m → CoordinateRing m) 0 1) = _
  rw [ringAssembled_map, ringAssembled_field,
    assembled_special_eq_neg_sum m hm]
  simp only [map_neg, map_sum]
  rfl

theorem polynomialTable_free_eq_X (m : ℕ) (e : FreeEdge m) :
    polynomialTable m e.1.1.val e.1.2.val = MvPolynomial.X e := by
  have hsp : ¬ special e.1.1.val e.1.2.val := by
    unfold special
    have hlt := e.2.1
    have hne := e.2.2
    omega
  have hp : (pulse e.1.1.val e.1.2.val : CoordinateRing m) = 0 := by
    simp [pulse, hsp]
  have hc : freeCondition m e.1.1.val e.1.2.val := by
    unfold freeCondition
    have hlt := e.2.1
    have hne := e.2.2
    have hi := e.1.1.isLt
    have hj := e.1.2.isLt
    omega
  simp only [polynomialTable, ringAssembled, hp, mul_zero, sub_zero,
    rawTable, dite_eq_left hc]
  congr 1
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · simp [freeIndex, Nat.min_eq_left (le_of_lt e.2.1)]
  · simp [freeIndex, Nat.max_eq_right (le_of_lt e.2.1)]

theorem rationalTable_special_eq_neg_sum (m : ℕ) (hm : 2 ≤ m) :
    rationalTable m 0 1 =
      -(∑ e : FreeEdge m,
        algebraMap (CoordinateRing m) (GenericField m) (MvPolynomial.X e)) :=
  assembled_special_eq_neg_sum m hm _

def gramMatrix (m : ℕ) :
    Matrix (Fin m) (Fin m) (GenericField m) :=
  fun a b => rationalTable m a.val b.val / 2

def gram (m : ℕ) :
    LinearMap.BilinForm (GenericField m) (Fin m → GenericField m) :=
  Matrix.toBilin' (gramMatrix m)

def gramLeg (m : ℕ) (i : Fin m) : Fin m → GenericField m :=
  Pi.single i 1

def gramParent (m : ℕ) : Fin m → GenericField m :=
  -(∑ i : Fin m, gramLeg m i)

theorem gram_leg_pair (m : ℕ) (i j : Fin m) :
    2 * gram m (gramLeg m i) (gramLeg m j) =
      rationalTable m i.val j.val := by
  change 2 * (Matrix.toBilin' (gramMatrix m)) (Pi.single i 1)
      (Pi.single j 1) = rationalTable m i.val j.val
  rw [Matrix.toBilin'_single]
  simp [gramMatrix]
  ring

theorem rationalTable_symmetric (m : ℕ) (i j : ℕ) :
    rationalTable m i j = rationalTable m j i :=
  assembled_symm m _ i j

theorem rationalTable_diagonal (m : ℕ) (i : ℕ) :
    rationalTable m i i = 0 :=
  assembled_diagonal m _ i

theorem gram_symmetric (m : ℕ) (x y : Fin m → GenericField m) :
    gram m x y = gram m y x := by
  simp only [gram, Matrix.toBilin'_apply, gramMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rationalTable_symmetric m i.val j.val]
  ring

theorem gram_leg_null (m : ℕ) (i : Fin m) :
    gram m (gramLeg m i) (gramLeg m i) = 0 := by
  have h := gram_leg_pair m i i
  rw [rationalTable_diagonal] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem gram_conservation (m : ℕ) :
    (∑ i : Fin m, gramLeg m i) + gramParent m = 0 := by
  simp [gramParent]

theorem gram_parent_null (m : ℕ) (hm : 2 ≤ m) :
    gram m (gramParent m) (gramParent m) = 0 := by
  have hsum : gram m (gramParent m) (gramParent m) =
      ∑ i : Fin m, ∑ j : Fin m, rationalTable m i.val j.val / 2 := by
    simp [gramParent, map_sum, LinearMap.sum_apply, gram, gramLeg,
      Matrix.toBilin'_single, gramMatrix]
  rw [hsum]
  have hzero := double_sum_eq_two_mass (rationalTable m)
    (rationalTable_symmetric m) (rationalTable_diagonal m) m
  rw [rationalTable_root_zero m hm] at hzero
  have hf : (∑ i : Fin m, ∑ j : Fin m, rationalTable m i.val j.val) = 0 := by
    have hc : (∑ i : Fin m, ∑ j : Fin m, rationalTable m i.val j.val) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, rationalTable m i j := by
      calc
        _ = ∑ i ∈ Finset.range m, ∑ j : Fin m, rationalTable m i j.val :=
          Fin.sum_univ_eq_sum_range
            (fun i => ∑ j : Fin m, rationalTable m i j.val) m
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Fin.sum_univ_eq_sum_range (fun j => rationalTable m i j) m
    rw [hc]
    simpa using hzero
  calc
    (∑ i : Fin m, ∑ j : Fin m, rationalTable m i.val j.val / 2) =
        (∑ i : Fin m, ∑ j : Fin m, rationalTable m i.val j.val) / 2 := by
          simp only [Finset.sum_div]
    _ = 0 := by rw [hf]; simp

/-! Rational-point universality of the eliminated-edge coordinates. -/

def rationalAssignment (m : ℕ) (t : ℕ → ℕ → ℚ) : FreeEdge m → ℚ :=
  fun e => t e.1.1.val e.1.2.val

private theorem assembled_free_entry (m : ℕ) (t : ℕ → ℕ → ℚ)
    (ht : ∀ i j, t i j = t j i)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hij : i ≠ j) (hsp : ¬special i j) :
    assembled m (rationalAssignment m t) i j = t i j := by
  have hc : freeCondition m i j := by
    unfold freeCondition special at *
    omega
  have hp : (pulse i j : ℚ) = 0 := by simp [pulse, hsp]
  simp only [assembled, hp, mul_zero, sub_zero, rawTable]
  rw [dite_eq_left hc]
  change t (min i j) (max i j) = t i j
  rcases lt_or_gt_of_ne hij with h | h
  · simp [Nat.min_eq_left (le_of_lt h), Nat.max_eq_right (le_of_lt h)]
  · rw [Nat.min_eq_right (le_of_lt h), Nat.max_eq_left (le_of_lt h)]
    exact ht j i

private theorem zero_root_unique_special (m : ℕ) (hm : 2 ≤ m)
    (s t : ℕ → ℕ → ℚ)
    (hs : ∀ i j, s i j = s j i) (ht : ∀ i j, t i j = t j i)
    (hrS : sA s (List.range m) = 0)
    (hrT : sA t (List.range m) = 0)
    (hfree : ∀ i j, i < m → j < m → i ≠ j → ¬special i j → s i j = t i j) :
    ∀ i j, i < m → j < m → i ≠ j → s i j = t i j := by
  let c := s 0 1 - t 0 1
  have hpair : ∀ i j, i < m → j < m → i ≠ j →
      s i j - t i j = c * pulse i j := by
    intro i j hi hj hij
    by_cases hp : special i j
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [c, pulse, special]
      · rw [hs 1 0, ht 1 0]
        simp [c, pulse, special]
    · rw [hfree i j hi hj hij hp]
      simp [pulse, hp]
  have hmass : sA (fun i j => s i j - t i j) (List.range m) =
      sA (fun i j => c * pulse i j) (List.range m) := by
    apply sA_congr_on _ _ _ List.nodup_range
    intro i hi j hj hij
    rw [sp_of_symm _ (fun a b => by rw [hs a b, ht a b]) i j,
      sp_of_symm _ (fun a b => by rw [pulse_symm a b]) i j]
    exact hpair i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij
  rw [sA_sub, hrS, hrT, sub_self, sA_const_mul,
    pulse_mass_range m hm, mul_one] at hmass
  have hc : c = 0 := hmass.symm
  intro i j hi hj hij
  have hp := hpair i j hi hj hij
  rw [hc, zero_mul, sub_eq_zero] at hp
  exact hp

/-- Every rational symmetric zero-diagonal table with zero whole-word mass
is obtained by evaluating the free-edge coordinates. Equality is asserted on
the finite hard-label range; values outside it are irrelevant. -/
theorem rational_zero_root_parameterization (m : ℕ) (hm : 2 ≤ m)
    (t : ℕ → ℕ → ℚ) (ht : ∀ i j, t i j = t j i)
    (hd : ∀ i, t i i = 0) (hr : sA t (List.range m) = 0) :
    ∀ i j, i < m → j < m →
      assembled m (rationalAssignment m t) i j = t i j := by
  intro i j hi hj
  by_cases hij : i = j
  · subst j
    rw [assembled_diagonal, hd]
  · exact zero_root_unique_special m hm
      (assembled m (rationalAssignment m t)) t
      (assembled_symm m _) ht (assembled_root_zero m hm _) hr
      (fun a b ha hb hab hsp => assembled_free_entry m t ht a b ha hb hab hsp)
      i j hi hj hij

/-- The same surjectivity statement as evaluation of the polynomial family. -/
def evaluateRational (m : ℕ) (t : ℕ → ℕ → ℚ) : CoordinateRing m →+* ℚ :=
  MvPolynomial.eval₂Hom (RingHom.id ℚ) (rationalAssignment m t)

theorem polynomialTable_evaluateRational (m : ℕ) (hm : 2 ≤ m)
    (t : ℕ → ℕ → ℚ) (ht : ∀ i j, t i j = t j i)
    (hd : ∀ i, t i i = 0) (hr : sA t (List.range m) = 0)
    (i j : ℕ) (hi : i < m) (hj : j < m) :
    evaluateRational m t (polynomialTable m i j) = t i j := by
  change evaluateRational m t
    (ringAssembled m (MvPolynomial.X : FreeEdge m → CoordinateRing m) i j) = _
  rw [ringAssembled_map, ringAssembled_field]
  have hx : ∀ e : FreeEdge m, evaluateRational m t (MvPolynomial.X e) =
      rationalAssignment m t e := by
    intro e
    simp [evaluateRational]
  simp_rw [hx]
  exact rational_zero_root_parameterization m hm t ht hd hr i j hi hj

end
end YMEYM.GenericZeroRootKinematics141
