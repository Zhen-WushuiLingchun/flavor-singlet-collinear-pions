import YMEYM.CayleyKinetic
import YMEYM.CayleySingleSoft

/-!
# Recursion with vertices extracted from the kinetic action

Each vertex is evaluated from the actual matrix action, with the root
momentum set to minus the sum of its children. Its equality with the
closed-form Cayley vertex is proved before comparing the two recursions.

The ordered partition rule and propagator are the planar tree prescription.
This file does not prove the equivalence of that prescription with a path
integral, nor does it establish a disk or string relation.
-/

namespace YMEYM.CayleyActionRecursion

noncomputable section

open CayleyTrees CayleyKinetic ChiralAction

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Child block totals followed by the momentum-conserving root. -/
def vertexMomenta (p : List (List (ι → K))) : Fin (p.length+1) → ι → K :=
  Fin.snoc (fun j : Fin p.length => total (p.get j)) (-total p.flatten)

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_children (p : List (List (ι → K))) :
    (fun j : Fin p.length => vertexMomenta p j.castSucc) = fun j => total (p.get j) := by
  funext j
  simp [vertexMomenta]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem vertexMomenta_conservation (p : List (List (ι → K))) :
    (∑ j : Fin (p.length+1), vertexMomenta p j) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [vertexMomenta, Fin.snoc_castSucc, Fin.snoc_last]
  have h : (∑ j : Fin p.length, total (p.get j)) = total p.flatten := by
    rw [← List.sum_ofFn]
    simp [total]
  rw [h, add_neg_cancel]

/-- The vertex is the squarefree coefficient of the differentiated kinetic
action, with its common Cayley scale removed. -/
def actionVertex (g : Matrix ι ι K) (c a : K) (p : List (List (ι → K))) : K :=
  MvPowerSeries.coeff (sqf (p.length+1))
    (kineticTraceAll g (vertexMomenta p) c) / (8*a^(p.length+1))

omit [CharZero K] [DecidableEq ι] in
/-- The absence of odd-valency vertices is derived from the action, rather
than set to zero in the vertex definition. -/
theorem actionVertex_even_children_zero (g : Matrix ι ι K) (c a : K)
    (p : List (List (ι → K))) (hp : Even p.length) : actionVertex g c a p = 0 := by
  have ho : Odd (p.length+1) := by
    rw [Nat.odd_iff]
    have he := Nat.even_iff.mp hp
    omega
  rw [actionVertex, coefficient_kineticTraceAll_odd g (vertexMomenta p) c ho, zero_div]

/-- Extraction of a genuine action coefficient yields the exact vertex in
every allowed internal partition, including off-shell child momenta. -/
theorem actionVertex_eq_odd_vertex (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (p : List (List (ι → K)))
    (hodd : p.length%2=1) (h1 : 1≤p.length) :
    actionVertex g c a p = vertex (Matrix.toBilin' g) p := by
  have hn : Even (p.length+1) := by
    rw [Nat.even_iff]
    omega
  rw [actionVertex, kineticTraceAll_even _ _ _ hn,
    kinetic_eq_recursive_vertex g (vertexMomenta p) c a hca ha hn h1
      (vertexMomenta_conservation p), vertexMomenta_children]
  have hw : List.ofFn (fun j : Fin p.length => total (p.get j)) = p.map total := by
    change List.ofFn (total ∘ p.get) = p.map total
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hw]
  simp only [vertex, List.length_map]
  congr 2
  · simp [oddSum, alt_map, total, Function.comp_def]
  · simp [oddSum, alt_map, total, Function.comp_def]

theorem actionVertex_eq_vertex (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) {w : List (ι → K)} {p : List (List (ι → K))}
    (hp : p ∈ oddSplits w) : actionVertex g c a p = vertex (Matrix.toBilin' g) p := by
  have hs := mem_oddSplits_iff.mp hp
  exact actionVertex_eq_odd_vertex g c a hca ha p hs.2.2.1 (by omega)

/-- The inverse propagator is extracted from the quadratic action term. -/
def actionPropagator (g : Matrix ι ι K) (c a : K) (w : List (ι → K)) : K :=
  actionVertex g c a [[total w]]

theorem actionPropagator_eq_prop (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (w : List (ι → K)) :
    actionPropagator g c a w = prop (Matrix.toBilin' g) w := by
  rw [actionPropagator, actionVertex_eq_odd_vertex g c a hca ha _ (by simp) (by simp)]
  simp [vertex, oddSum, alt, prop]

/-- The planar current recursion, using extracted action coefficients. -/
def actionCurrFuel (g : Matrix ι ι K) (c a : K) : ℕ → List (ι → K) → K
  | 0,_ => 0
  | d+1,w => if w.length=1 then 1 else
      -((oddSplits w).map fun p => actionVertex g c a p *
        (p.map (actionCurrFuel g c a d)).prod).sum / actionPropagator g c a w

/-- The amputated numerator uses the action vertex at the root too. -/
def actionNumerFuel (g : Matrix ι ι K) (c a : K) (d : ℕ) (w : List (ι → K)) : K :=
  ((oddSplits w).map fun p => actionVertex g c a p * (p.map (actionCurrFuel g c a d)).prod).sum

theorem actionCurrFuel_eq_currFuel (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) : ∀ d w,
    actionCurrFuel g c a d w = currFuel (Matrix.toBilin' g) d w := by
  intro d
  induction d with
  | zero => intro w; rfl
  | succ d ih =>
    intro w
    simp only [actionCurrFuel, currFuel, actionPropagator_eq_prop g c a hca ha]
    split_ifs
    · rfl
    · congr 3
      apply List.map_congr_left
      intro p hp
      rw [actionVertex_eq_vertex g c a hca ha hp]
      rw [show actionCurrFuel g c a d = currFuel (Matrix.toBilin' g) d from funext ih]

theorem actionNumerFuel_eq_numerFuel (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (d : ℕ) (w : List (ι → K)) :
    actionNumerFuel g c a d w = numerFuel (Matrix.toBilin' g) d w := by
  unfold actionNumerFuel numerFuel
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [actionVertex_eq_vertex g c a hca ha hp]
  rw [show actionCurrFuel g c a d = currFuel (Matrix.toBilin' g) d from
    funext (actionCurrFuel_eq_currFuel g c a hca ha d)]

def actionCurrent (g : Matrix ι ι K) (c a : K) (w : List (ι → K)) : K :=
  actionCurrFuel g c a w.length w

def actionNumerator (g : Matrix ι ι K) (c a : K) (w : List (ι → K)) : K :=
  actionNumerFuel g c a w.length w

theorem actionCurrent_eq_current (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (w : List (ι → K)) :
    actionCurrent g c a w = curr (Matrix.toBilin' g) w :=
  actionCurrFuel_eq_currFuel g c a hca ha _ _

theorem actionNumerator_eq_numerator (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (w : List (ι → K)) :
    actionNumerator g c a w = numer (Matrix.toBilin' g) w :=
  actionNumerFuel_eq_numerFuel g c a hca ha _ _

/-- The actual action-generated amputated numerator inherits the proved
arbitrary-length soft identity. The root propagator may vanish. -/
theorem actionNumerator_single_soft (g : Matrix ι ι K) (c a : K)
    (hca : c^2 = -a^2) (ha : a≠0) (L R : List (ι → K))
    (hnull : ∀ v ∈ L++R, Matrix.toBilin' g v v = 0)
    (hreg : CayleySingleSoft.Reg (Matrix.toBilin' g) (L++0::R))
    (hodd : (L++0::R).length%2=1) :
    actionNumerator g c a (L++0::R) = if L.length%2=1 then
      -prop (Matrix.toBilin' g) (L++0::R) * actionCurrent g c a L * actionCurrent g c a R else 0 := by
  simp only [actionNumerator_eq_numerator g c a hca ha, actionCurrent_eq_current g c a hca ha]
  exact CayleySingleSoft.numer_soft L R hnull hreg hodd

end

end YMEYM.CayleyActionRecursion
